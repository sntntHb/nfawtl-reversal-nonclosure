/-!
# Non-Closure of L(NFAwtl) under Reversal (ARXC-30114)

Formal resolution of the 14-year-old open problem from Nagy & Otto (2012,
J. Comput. Syst. Sci. 78(3), pp. 780-806), highlighted as the sole remaining open
closure question (`?`) in Table 1 of Kutrib, Malcher & Wendlandt (NCMA 2026,
EPTCS 446, arXiv:2606.26683v1, tracked as `ARXC-30114`).

## Main Result
The family of languages accepted by returning nondeterministic finite automata
with translucent input letters (`NFAwtl`) is **not** closed under reversal.
Moreover, this non-closure already holds for a 6-state, 6-symbol deterministic
non-repetitive returning automaton `M_witness ∈ DFAwtl ⊆ NFAwtl`, whose reversed
language `LangRev (Lang M_witness)` is not accepted by any `NFAwtl` (and in fact
not even by any repetitive returning `RNFAwtl` that allows arbitrary endmarker
state transitions `deltaEnd` and non-empty-tape acceptance).

Zero external imports, zero `sorry`, zero custom axioms.
-/

namespace NFAwtlReversal

/-! ## Section 1: Formal Model of Returning Finite Automata with Translucent Letters -/

structure NFAwtl (Q α : Type) where
  q0 : Q
  tau : Q → α → Bool
  delta : Q → α → Q → Prop
  deltaEnd : Q → Q → Prop
  acceptEnd : Q → Prop

def IsDeterministic {Q α : Type} (M : NFAwtl Q α) : Prop :=
  (∀ q a p₁ p₂, M.delta q a p₁ → M.delta q a p₂ → p₁ = p₂) ∧
  (∀ q p₁ p₂, M.deltaEnd q p₁ → M.deltaEnd q p₂ → p₁ = p₂) ∧
  (∀ q p, ¬ (M.deltaEnd q p ∧ M.acceptEnd q))

def IsNonRepetitive {Q α : Type} (M : NFAwtl Q α) : Prop :=
  ∀ q p, ¬ M.deltaEnd q p

inductive Config (Q α : Type) where
  | state (q : Q) (w : List α)
  | accept
  deriving DecidableEq, Repr

def AllTranslucent {Q α : Type} (tau : Q → α → Bool) (q : Q) (w : List α) : Prop :=
  ∀ a ∈ w, tau q a = true

theorem allTranslucent_nil {Q α : Type} (tau : Q → α → Bool) (q : Q) :
    AllTranslucent tau q [] := by
  intro _ h
  cases h

theorem allTranslucent_cons {Q α : Type} {tau : Q → α → Bool} {q : Q} {a : α} {xs : List α} :
    AllTranslucent tau q (a :: xs) ↔ tau q a = true ∧ AllTranslucent tau q xs := by
  constructor
  · intro h
    refine ⟨h a (by simp), fun b hb => h b (by simp [hb])⟩
  · rintro ⟨ha, hxs⟩ b hb
    simp only [List.mem_cons] at hb
    rcases hb with rfl | hb
    · exact ha
    · exact hxs b hb

theorem allTranslucent_append {Q α : Type} {tau : Q → α → Bool} {q : Q} {u v : List α} :
    AllTranslucent tau q (u ++ v) ↔ AllTranslucent tau q u ∧ AllTranslucent tau q v := by
  constructor
  · intro h
    exact ⟨fun a ha => h a (by simp [ha]), fun a ha => h a (by simp [ha])⟩
  · rintro ⟨hu, hv⟩ a ha
    simp only [List.mem_append] at ha
    rcases ha with ha | ha
    · exact hu a ha
    · exact hv a ha

theorem allTranslucent_mono {Q α : Type} {tau : Q → α → Bool} {q : Q} {u v : List α}
    (hsub : ∀ a, a ∈ u → a ∈ v) (hv : AllTranslucent tau q v) :
    AllTranslucent tau q u :=
  fun a ha => hv a (hsub a ha)

inductive Step {Q α : Type} (M : NFAwtl Q α) : Config Q α → Config Q α → Prop where
  | read (q p : Q) (x y : List α) (a : α) :
      AllTranslucent M.tau q x →
      M.tau q a = false →
      M.delta q a p →
      Step M (.state q (x ++ a :: y)) (.state p (x ++ y))
  | endMove (q p : Q) (v : List α) :
      AllTranslucent M.tau q v →
      M.deltaEnd q p →
      Step M (.state q v) (.state p v)
  | endAccept (q : Q) (v : List α) :
      AllTranslucent M.tau q v →
      M.acceptEnd q →
      Step M (.state q v) .accept

inductive Steps {Q α : Type} (M : NFAwtl Q α) : Config Q α → Config Q α → Prop where
  | refl (c : Config Q α) : Steps M c c
  | head {c₁ c₂ c₃ : Config Q α} : Step M c₁ c₂ → Steps M c₂ c₃ → Steps M c₁ c₃

theorem Steps.trans {Q α : Type} {M : NFAwtl Q α} {c₁ c₂ c₃ : Config Q α}
    (h₁ : Steps M c₁ c₂) (h₂ : Steps M c₂ c₃) : Steps M c₁ c₃ := by
  induction h₁ with
  | refl => exact h₂
  | head s _ ih => exact .head s (ih h₂)

inductive StepsN {Q α : Type} (M : NFAwtl Q α) : Nat → Config Q α → Config Q α → Prop where
  | zero (c : Config Q α) : StepsN M 0 c c
  | succ {n : Nat} {c₁ c₂ c₃ : Config Q α} :
      Step M c₁ c₂ → StepsN M n c₂ c₃ → StepsN M (n + 1) c₁ c₃

theorem Step.inv_state {Q α : Type} {M : NFAwtl Q α} {q : Q} {w : List α} {c₂ : Config Q α}
    (h : Step M (.state q w) c₂) :
    (∃ p x y a, w = x ++ a :: y ∧ AllTranslucent M.tau q x ∧ M.tau q a = false ∧
      M.delta q a p ∧ c₂ = .state p (x ++ y)) ∨
    (∃ p, AllTranslucent M.tau q w ∧ M.deltaEnd q p ∧ c₂ = .state p w) ∨
    (AllTranslucent M.tau q w ∧ M.acceptEnd q ∧ c₂ = .accept) := by
  cases h with
  | read _ p x y a hx ha hdel =>
      left; exact ⟨p, x, y, a, rfl, hx, ha, hdel, rfl⟩
  | endMove _ p v hv hdel =>
      right; left; exact ⟨p, hv, hdel, rfl⟩
  | endAccept _ v hv ha =>
      right; right; exact ⟨hv, ha, rfl⟩

theorem StepsN.inv_state {Q α : Type} {M : NFAwtl Q α} {n : Nat} {q : Q} {w : List α}
    (h : StepsN M (n + 1) (.state q w) .accept) :
    ∃ c₂, Step M (.state q w) c₂ ∧ StepsN M n c₂ .accept := by
  cases h with
  | succ hs hr => exact ⟨_, hs, hr⟩

theorem StepsN.toSteps {Q α : Type} {M : NFAwtl Q α} {n : Nat} {c₁ c₂ : Config Q α}
    (h : StepsN M n c₁ c₂) : Steps M c₁ c₂ := by
  induction h with
  | zero => exact .refl _
  | succ s _ ih => exact .head s ih

theorem Steps.toStepsN {Q α : Type} {M : NFAwtl Q α} {c₁ c₂ : Config Q α}
    (h : Steps M c₁ c₂) : ∃ n, StepsN M n c₁ c₂ := by
  induction h with
  | refl => exact ⟨0, .zero _⟩
  | head s _ ih =>
      rcases ih with ⟨n, hn⟩
      exact ⟨n + 1, .succ s hn⟩

def Lang {Q α : Type} (M : NFAwtl Q α) : List α → Prop :=
  fun w => Steps M (.state M.q0 w) .accept

def LangRev {α : Type} (L : List α → Prop) : List α → Prop :=
  fun w => L w.reverse

def IsFinite (Q : Type) : Prop :=
  ∃ n : Nat, ∃ enc : Q → Fin n, Function.Injective enc

def IsNFAwtlLang {α : Type} (L : List α → Prop) : Prop :=
  ∃ (Q : Type), IsFinite Q ∧ ∃ (M : NFAwtl Q α), ∀ w, L w ↔ Lang M w

def IsDFAwtlLang {α : Type} (L : List α → Prop) : Prop :=
  ∃ (Q : Type), IsFinite Q ∧ ∃ (M : NFAwtl Q α),
    IsDeterministic M ∧ IsNonRepetitive M ∧ ∀ w, L w ↔ Lang M w

theorem unique_first_visible {α : Type} (f : α → Bool)
    {x₁ x₂ y₁ y₂ : List α} {a₁ a₂ : α}
    (hx₁ : ∀ b ∈ x₁, f b = true) (ha₁ : f a₁ = false)
    (hx₂ : ∀ b ∈ x₂, f b = true) (ha₂ : f a₂ = false)
    (heq : x₁ ++ a₁ :: y₁ = x₂ ++ a₂ :: y₂) :
    x₁ = x₂ ∧ a₁ = a₂ ∧ y₁ = y₂ := by
  induction x₁ generalizing x₂ with
  | nil =>
      cases x₂ with
      | nil =>
          simp only [List.nil_append, List.cons.injEq] at heq
          exact ⟨rfl, heq.1, heq.2⟩
      | cons b₂ x₂' =>
          simp only [List.nil_append, List.cons_append, List.cons.injEq] at heq
          have hb₂ : f b₂ = true := hx₂ b₂ (by simp)
          rw [← heq.1, ha₁] at hb₂
          contradiction
  | cons b₁ x₁' ih =>
      cases x₂ with
      | nil =>
          simp only [List.cons_append, List.nil_append, List.cons.injEq] at heq
          have hb₁ : f b₁ = true := hx₁ b₁ (by simp)
          rw [heq.1, ha₂] at hb₁
          contradiction
      | cons b₂ x₂' =>
          simp only [List.cons_append, List.cons.injEq] at heq
          rcases heq with ⟨rfl, heq'⟩
          have ⟨h1, h2, h3⟩ := ih (fun b hb => hx₁ b (by simp [hb]))
                                  (fun b hb => hx₂ b (by simp [hb])) heq'
          exact ⟨congrArg (b₁ :: ·) h1, h2, h3⟩

theorem split_list_append {α : Type} {x y u w : List α} {a : α}
    (h : x ++ a :: y = u ++ w) :
    (∃ u₂, u = x ++ a :: u₂ ∧ y = u₂ ++ w) ∨
    (∃ x₂, x = u ++ x₂ ∧ w = x₂ ++ a :: y) := by
  induction x generalizing u with
  | nil =>
      cases u with
      | nil =>
          right
          exact ⟨[], rfl, by simpa using h.symm⟩
      | cons u₀ u' =>
          left
          simp only [List.nil_append, List.cons_append, List.cons.injEq] at h
          exact ⟨u', by rw [h.1]; rfl, h.2⟩
  | cons x₀ x' ih =>
      cases u with
      | nil =>
          right
          exact ⟨x₀ :: x', rfl, by simpa using h.symm⟩
      | cons u₀ u' =>
          simp only [List.cons_append, List.cons.injEq] at h
          rcases ih h.2 with ⟨u₂, hu, hy⟩ | ⟨x₂, hx, hw⟩
          · left
            refine ⟨u₂, ?_, hy⟩
            rw [← h.1, hu]; rfl
          · right
            refine ⟨x₂, ?_, hw⟩
            rw [← h.1, hx]; rfl

theorem eq_replicate_of_all_eq {α : Type} {v : α} {xs : List α}
    (h : ∀ a ∈ xs, a = v) : xs = List.replicate xs.length v := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
      have hx : x = v := h x (by simp)
      have hxs : xs = List.replicate xs.length v := ih (fun a ha => h a (by simp [ha]))
      rw [hx]
      simp [List.replicate]
      exact hxs

/-! ## Section 2: Witness Automaton `M_witness` -/

inductive Sym where
  | z0 | z1 | b0 | b1 | c | hash
  deriving DecidableEq, Repr

inductive WState where
  | q0 | q1 | q10 | q11 | q2 | qf
  deriving DecidableEq, Repr

def wTau : WState → Sym → Bool
  | .q0, .b0 => true
  | .q0, .b1 => true
  | .q0, _   => false
  | .q1, .b0 => true
  | .q1, .b1 => true
  | .q1, .c  => true
  | .q1, _   => false
  | .q10, .z0 => true
  | .q10, .z1 => true
  | .q10, _   => false
  | .q11, .z0 => true
  | .q11, .z1 => true
  | .q11, _   => false
  | .q2, _ => false
  | .qf, _ => false

def wDelta : WState → Sym → WState → Prop
  | .q0,  .z0,   .q1  => True
  | .q1,  .z0,   .q10 => True
  | .q1,  .z1,   .q11 => True
  | .q1,  .hash, .q2  => True
  | .q10, .b0,   .q1  => True
  | .q11, .b1,   .q1  => True
  | .q2,  .c,    .qf  => True
  | _,    _,     _    => False

def wAcceptEnd : WState → Prop
  | .qf => True
  | _   => False

def M_witness : NFAwtl WState Sym where
  q0 := .q0
  tau := wTau
  delta := wDelta
  deltaEnd := fun _ _ => False
  acceptEnd := wAcceptEnd

def wStateEnc : WState → Fin 6
  | .q0  => ⟨0, by decide⟩
  | .q1  => ⟨1, by decide⟩
  | .q10 => ⟨2, by decide⟩
  | .q11 => ⟨3, by decide⟩
  | .q2  => ⟨4, by decide⟩
  | .qf  => ⟨5, by decide⟩

theorem wState_finite : IsFinite WState := by
  refine ⟨6, wStateEnc, fun x y h => ?_⟩
  cases x <;> cases y <;> simp [wStateEnc] at h <;> rfl

theorem M_witness_det : IsDeterministic M_witness := by
  refine ⟨?_, ?_, ?_⟩
  · intro q a p₁ p₂ h₁ h₂
    cases q <;> cases a <;> cases p₁ <;> cases p₂ <;> simp [M_witness, wDelta] at h₁ h₂ <;> rfl
  · intro q p₁ p₂ h₁
    cases h₁
  · intro q p h
    exact h.1

theorem M_witness_nonrep : IsNonRepetitive M_witness := by
  intro q p h
  exact h

theorem witness_in_DFAwtl : IsDFAwtlLang (Lang M_witness) :=
  ⟨WState, wState_finite, M_witness, M_witness_det, M_witness_nonrep, fun _ => Iff.rfl⟩

theorem witness_in_NFAwtl : IsNFAwtlLang (Lang M_witness) :=
  ⟨WState, wState_finite, M_witness, fun _ => Iff.rfl⟩

/-! ## Section 3: Exact Membership and Non-Membership Lemmas for `L(M_witness)^R` -/

def encBit : Bool → Sym
  | false => .z0
  | true  => .z1

def encBar : Bool → Sym
  | false => .b0
  | true  => .b1

def encBits : List Bool → List Sym := List.map encBit
def encBars : List Bool → List Sym := List.map encBar

def zGood (s : List Bool) : List Sym :=
  .hash :: (encBits s).reverse ++ [.c, .z0] ++ (encBars s).reverse

def zBad (s : List Bool) : List Sym :=
  .hash :: (encBits s).reverse ++ [.z0, .c] ++ (encBars s).reverse

def zMix (s s' : List Bool) : List Sym :=
  .hash :: (encBits s).reverse ++ [.c, .z0] ++ (encBars s').reverse

theorem allTranslucent_encBars_q0 (s : List Bool) :
    AllTranslucent wTau .q0 (encBars s) := by
  intro a ha
  simp only [encBars, List.mem_map] at ha
  rcases ha with ⟨b, _, rfl⟩
  cases b <;> rfl

theorem allTranslucent_encBars_q1 (s : List Bool) :
    AllTranslucent wTau .q1 (encBars s) := by
  intro a ha
  simp only [encBars, List.mem_map] at ha
  rcases ha with ⟨b, _, rfl⟩
  cases b <;> rfl

theorem allTranslucent_encBits_q10 (s : List Bool) :
    AllTranslucent wTau .q10 (encBits s) := by
  intro a ha
  simp only [encBits, List.mem_map] at ha
  rcases ha with ⟨b, _, rfl⟩
  cases b <;> rfl

theorem allTranslucent_encBits_q11 (s : List Bool) :
    AllTranslucent wTau .q11 (encBits s) := by
  intro a ha
  simp only [encBits, List.mem_map] at ha
  rcases ha with ⟨b, _, rfl⟩
  cases b <;> rfl

theorem witness_q1_loop (s : List Bool) :
    Steps M_witness (.state .q1 (encBars s ++ [.c] ++ encBits s ++ [.hash]))
                    (.state .q1 [.c, .hash]) := by
  induction s with
  | nil =>
      simp [encBars, encBits]
      exact .refl _
  | cons b s ih =>
      have hxbars : AllTranslucent wTau .q1 (encBars (b :: s) ++ [Sym.c]) := by
        rw [allTranslucent_append]
        refine ⟨allTranslucent_encBars_q1 (b :: s), ?_⟩
        intro a ha
        simp only [List.mem_singleton] at ha
        subst ha
        rfl
      cases b
      · have step1 : Step M_witness
            (.state .q1 (encBars (false :: s) ++ [Sym.c] ++ encBits (false :: s) ++ [Sym.hash]))
            (.state .q10 (encBars (false :: s) ++ [Sym.c] ++ encBits s ++ [Sym.hash])) := by
          have h := Step.read (M := M_witness) .q1 .q10
            (encBars (false :: s) ++ [Sym.c]) (encBits s ++ [Sym.hash]) Sym.z0
            hxbars (by rfl) (by simp [M_witness, wDelta])
          simpa [encBits, encBit, List.append_assoc] using h
        have step2 : Step M_witness
            (.state .q10 (encBars (false :: s) ++ [Sym.c] ++ encBits s ++ [Sym.hash]))
            (.state .q1 (encBars s ++ [Sym.c] ++ encBits s ++ [Sym.hash])) := by
          have h := Step.read (M := M_witness) .q10 .q1
            ([] : List Sym) (encBars s ++ [Sym.c] ++ encBits s ++ [Sym.hash]) Sym.b0
            (allTranslucent_nil wTau .q10) (by rfl) (by simp [M_witness, wDelta])
          simpa [encBars, encBar, List.append_assoc] using h
        exact .head step1 (.head step2 ih)
      · have step1 : Step M_witness
            (.state .q1 (encBars (true :: s) ++ [Sym.c] ++ encBits (true :: s) ++ [Sym.hash]))
            (.state .q11 (encBars (true :: s) ++ [Sym.c] ++ encBits s ++ [Sym.hash])) := by
          have h := Step.read (M := M_witness) .q1 .q11
            (encBars (true :: s) ++ [Sym.c]) (encBits s ++ [Sym.hash]) Sym.z1
            hxbars (by rfl) (by simp [M_witness, wDelta])
          simpa [encBits, encBit, List.append_assoc] using h
        have step2 : Step M_witness
            (.state .q11 (encBars (true :: s) ++ [Sym.c] ++ encBits s ++ [Sym.hash]))
            (.state .q1 (encBars s ++ [Sym.c] ++ encBits s ++ [Sym.hash])) := by
          have h := Step.read (M := M_witness) .q11 .q1
            ([] : List Sym) (encBars s ++ [Sym.c] ++ encBits s ++ [Sym.hash]) Sym.b1
            (allTranslucent_nil wTau .q11) (by rfl) (by simp [M_witness, wDelta])
          simpa [encBars, encBar, List.append_assoc] using h
        exact .head step1 (.head step2 ih)

theorem zGood_mem (s : List Bool) : LangRev (Lang M_witness) (zGood s) := by
  unfold LangRev Lang
  have hrev : (zGood s).reverse = encBars s ++ [Sym.z0, Sym.c] ++ encBits s ++ [Sym.hash] := by
    simp [zGood, List.reverse_cons, List.reverse_append, List.append_assoc]
  rw [hrev]
  have step0 : Step M_witness
      (.state .q0 (encBars s ++ [Sym.z0, Sym.c] ++ encBits s ++ [Sym.hash]))
      (.state .q1 (encBars s ++ [Sym.c] ++ encBits s ++ [Sym.hash])) := by
    have h := Step.read (M := M_witness) .q0 .q1
      (encBars s) ([Sym.c] ++ encBits s ++ [Sym.hash]) Sym.z0
      (allTranslucent_encBars_q0 s) (by rfl) (by simp [M_witness, wDelta])
    simpa [List.append_assoc] using h
  have stepHash : Step M_witness (.state .q1 [Sym.c, Sym.hash]) (.state .q2 [Sym.c]) := by
    have hc : AllTranslucent wTau .q1 [Sym.c] := by
      intro a ha
      simp only [List.mem_singleton] at ha
      subst ha
      rfl
    simpa using Step.read (M := M_witness) .q1 .q2 [Sym.c] ([] : List Sym) Sym.hash hc (by rfl) (by simp [M_witness, wDelta])
  have stepC : Step M_witness (.state .q2 [Sym.c]) (.state .qf []) := by
    simpa using Step.read (M := M_witness) .q2 .qf ([] : List Sym) ([] : List Sym) Sym.c
      (allTranslucent_nil wTau .q2) (by rfl) (by simp [M_witness, wDelta])
  have stepAcc : Step M_witness (.state WState.qf ([] : List Sym)) .accept :=
    Step.endAccept WState.qf ([] : List Sym) (allTranslucent_nil wTau .qf) trivial
  exact .head step0 ((witness_q1_loop s).trans (.head stepHash (.head stepC (.head stepAcc (.refl _)))))

theorem zBad_not_mem (s : List Bool) : ¬ LangRev (Lang M_witness) (zBad s) := by
  unfold LangRev Lang
  have hrev : (zBad s).reverse = encBars s ++ Sym.c :: (Sym.z0 :: (encBits s ++ [Sym.hash])) := by
    simp [zBad, List.reverse_cons, List.reverse_append, List.append_assoc]
  rw [hrev]
  intro hsteps
  cases hsteps with
  | head hstep _ =>
      rcases Step.inv_state hstep with ⟨p, x', y', a', heq, hx', ha', hdel, _⟩ | ⟨p, _, hdel, _⟩ | ⟨_, ha, _⟩
      · have hufv := unique_first_visible (wTau .q0) hx' ha'
          (allTranslucent_encBars_q0 s) (by rfl) heq.symm
        rcases hufv with ⟨_, rfl, _⟩
        cases p <;> simp [M_witness, wDelta] at hdel
      · cases hdel
      · exact ha

/-! ### Invariant 1: No `.b0` or `.b1` appears after `.c` in any accepted tape of `M_witness` -/

def NoBarAfterC (w : List Sym) : Prop :=
  ∀ u v x, w = u ++ .c :: v → x ∈ v → x ≠ .b0 ∧ x ≠ .b1

theorem noBarAfterC_insert_nonC_nonBar {x y : List Sym} {a : Sym}
    (hac : a ≠ .c) (hab0 : a ≠ .b0) (hab1 : a ≠ .b1)
    (hxy : NoBarAfterC (x ++ y)) : NoBarAfterC (x ++ a :: y) := by
  intro u v s heq hs
  rcases split_list_append heq with ⟨u₂, _, hy⟩ | ⟨x₂, hx', hv⟩
  · exact hxy (x ++ u₂) v s (by simp [hy, List.append_assoc]) hs
  · cases x₂ with
    | nil =>
        simp only [List.nil_append, List.cons.injEq] at hv
        exact absurd hv.1.symm hac
    | cons x₂₀ x₂' =>
        simp only [List.cons_append, List.cons.injEq] at hv
        rcases hv with ⟨rfl, hv'⟩
        have hs' : s ∈ x₂' ++ a :: y := by rw [← hv']; exact hs
        simp only [List.mem_append, List.mem_cons] at hs'
        rcases hs' with hs1 | rfl | hs2
        · exact hxy u (x₂' ++ y) s (by rw [hx', List.append_assoc]; rfl) (by simp [hs1])
        · exact ⟨hab0, hab1⟩
        · exact hxy u (x₂' ++ y) s (by rw [hx', List.append_assoc]; rfl) (by simp [hs2])

theorem noBarAfterC_insert_beforeC {x y : List Sym} {a : Sym}
    (hx : ∀ b ∈ x, b ≠ .c) (hac : a ≠ .c)
    (hxy : NoBarAfterC (x ++ y)) : NoBarAfterC (x ++ a :: y) := by
  intro u v s heq hs
  rcases split_list_append heq with ⟨u₂, _, hy⟩ | ⟨x₂, hx', hv⟩
  · exact hxy (x ++ u₂) v s (by simp [hy, List.append_assoc]) hs
  · cases x₂ with
    | nil =>
        simp only [List.nil_append, List.cons.injEq] at hv
        exact absurd hv.1.symm hac
    | cons x₂₀ x₂' =>
        simp only [List.cons_append, List.cons.injEq] at hv
        have hmem : x₂₀ ∈ x := by rw [hx']; simp
        exact absurd hv.1.symm (hx x₂₀ hmem)

theorem noBarAfterC_qf {n : Nat} {w : List Sym}
    (h : StepsN M_witness n (.state .qf w) .accept) : w = [] := by
  cases n with
  | zero => cases h
  | succ m =>
      rcases StepsN.inv_state h with ⟨c₂, hstep, _⟩
      rcases Step.inv_state hstep with ⟨p, _, _, a, _, _, _, hdel, _⟩ | ⟨p, _, hdel, _⟩ | ⟨hv, _, _⟩
      · cases a <;> cases p <;> simp [M_witness, wDelta] at hdel
      · cases hdel
      · cases w with
        | nil => rfl
        | cons w₀ _ =>
            have hf := hv w₀ (by simp)
            simp [M_witness, wTau] at hf

theorem noBarAfterC_stepN {n : Nat} {q : WState} {w : List Sym}
    (h : StepsN M_witness n (.state q w) .accept) : NoBarAfterC w := by
  induction n generalizing q w with
  | zero => cases h
  | succ n ih =>
      rcases StepsN.inv_state h with ⟨c₂, hstep, hrest⟩
      rcases Step.inv_state hstep with ⟨p, x, y, a, hw, hx, ha, hdel, hc2⟩ | ⟨p, _, hdel, _⟩ | ⟨hv, hacc, _⟩
      · subst hc2
        subst hw
        have hxy : NoBarAfterC (x ++ y) := ih hrest
        cases q
        · -- q0
          cases a <;> cases p <;> simp [M_witness, wDelta] at hdel
          exact noBarAfterC_insert_beforeC
            (fun b hb heq => by subst heq; have := hx .c hb; simp [M_witness, wTau] at this)
            (by decide) hxy
        · -- q1
          cases a <;> cases p <;> simp [M_witness, wDelta] at hdel
          · exact noBarAfterC_insert_nonC_nonBar (by decide) (by decide) (by decide) hxy
          · exact noBarAfterC_insert_nonC_nonBar (by decide) (by decide) (by decide) hxy
          · exact noBarAfterC_insert_nonC_nonBar (by decide) (by decide) (by decide) hxy
        · -- q10
          cases a <;> cases p <;> simp [M_witness, wDelta] at hdel
          exact noBarAfterC_insert_beforeC
            (fun b hb heq => by subst heq; have := hx .c hb; simp [M_witness, wTau] at this)
            (by decide) hxy
        · -- q11
          cases a <;> cases p <;> simp [M_witness, wDelta] at hdel
          exact noBarAfterC_insert_beforeC
            (fun b hb heq => by subst heq; have := hx .c hb; simp [M_witness, wTau] at this)
            (by decide) hxy
        · -- q2
          cases a <;> cases p <;> simp [M_witness, wDelta] at hdel
          have hnil : x ++ y = [] := noBarAfterC_qf hrest
          cases x with
          | cons _ _ => simp at hnil
          | nil =>
              cases y with
              | cons _ _ => simp at hnil
              | nil =>
                  intro u v s heq hs
                  cases u with
                  | nil =>
                      simp only [List.nil_append, List.cons.injEq] at heq
                      rw [← heq.2] at hs
                      cases hs
                  | cons _ u' =>
                      simp only [List.cons_append, List.nil_append, List.cons.injEq] at heq
                      have hlen := congrArg List.length heq.2
                      simp at hlen
        · -- qf
          cases a <;> cases p <;> simp [M_witness, wDelta] at hdel
      · cases hdel
      · cases q <;> simp [M_witness, wAcceptEnd] at hacc
        intro _ _ _ heq
        have hmem : Sym.c ∈ w := by rw [heq]; simp
        have hf := hv .c hmem
        simp [M_witness, wTau] at hf

theorem zPrime_not_mem (s : List Bool) (bx : Sym) (hbx : bx = .b0 ∨ bx = .b1)
    (rest : List Sym) :
    ¬ LangRev (Lang M_witness) (.hash :: (encBits s).reverse ++ bx :: .c :: .z0 :: rest) := by
  unfold LangRev Lang
  intro hsteps
  rcases hsteps.toStepsN with ⟨n, hn⟩
  have hnobar := noBarAfterC_stepN hn
  have hrev : (.hash :: (encBits s).reverse ++ bx :: .c :: .z0 :: rest).reverse =
      rest.reverse ++ .z0 :: .c :: bx :: (encBits s ++ [.hash]) := by
    simp [List.reverse_cons, List.reverse_append, List.append_assoc]
  rw [hrev] at hnobar
  have hcontr := hnobar (rest.reverse ++ [.z0]) (bx :: (encBits s ++ [.hash])) bx
    (by simp [List.append_assoc]) (by simp)
  rcases hbx with rfl | rfl
  · exact hcontr.1 rfl
  · exact hcontr.2 rfl

/-! ### Invariant 2: Exact bit-vs-bar projection equality on accepted tapes of `M_witness` -/

def projBits : List Sym → List Bool
  | [] => []
  | .z0 :: xs => false :: projBits xs
  | .z1 :: xs => true :: projBits xs
  | _ :: xs => projBits xs

def projBars : List Sym → List Bool
  | [] => []
  | .b0 :: xs => false :: projBars xs
  | .b1 :: xs => true :: projBars xs
  | _ :: xs => projBars xs

theorem projBits_append (u v : List Sym) : projBits (u ++ v) = projBits u ++ projBits v := by
  induction u with
  | nil => rfl
  | cons a u ih => cases a <;> simp [projBits, ih]

theorem projBars_append (u v : List Sym) : projBars (u ++ v) = projBars u ++ projBars v := by
  induction u with
  | nil => rfl
  | cons a u ih => cases a <;> simp [projBars, ih]

theorem projBits_encBits (s : List Bool) : projBits (encBits s) = s := by
  induction s with
  | nil => rfl
  | cons b s ih =>
      cases b
      · simpa [encBits, encBit, projBits] using ih
      · simpa [encBits, encBit, projBits] using ih

theorem projBits_encBars (s : List Bool) : projBits (encBars s) = [] := by
  induction s with
  | nil => rfl
  | cons b s ih =>
      cases b
      · simpa [encBars, encBar, projBits] using ih
      · simpa [encBars, encBar, projBits] using ih

theorem projBars_encBars (s : List Bool) : projBars (encBars s) = s := by
  induction s with
  | nil => rfl
  | cons b s ih =>
      cases b
      · simpa [encBars, encBar, projBars] using ih
      · simpa [encBars, encBar, projBars] using ih

theorem projBars_encBits (s : List Bool) : projBars (encBits s) = [] := by
  induction s with
  | nil => rfl
  | cons b s ih =>
      cases b
      · simpa [encBits, encBit, projBars] using ih
      · simpa [encBits, encBit, projBars] using ih

def StateProjInv (q : WState) (w : List Sym) : Prop :=
  match q with
  | .q0  => projBits w = false :: projBars w
  | .q1  => projBits w = projBars w
  | .q10 => false :: projBits w = projBars w
  | .q11 => true :: projBits w = projBars w
  | .q2  => projBits w = [] ∧ projBars w = []
  | .qf  => projBits w = [] ∧ projBars w = []

theorem projBits_eq_nil_of_all_q0 {x : List Sym} (hx : AllTranslucent wTau .q0 x) :
    projBits x = [] := by
  induction x with
  | nil => rfl
  | cons a x ih =>
      have ha := hx a (by simp)
      have hx' : AllTranslucent wTau .q0 x := fun b hb => hx b (by simp [hb])
      cases a <;> simp [wTau] at ha
      · simp [projBits, ih hx']
      · simp [projBits, ih hx']

theorem projBits_eq_nil_of_all_q1 {x : List Sym} (hx : AllTranslucent wTau .q1 x) :
    projBits x = [] := by
  induction x with
  | nil => rfl
  | cons a x ih =>
      have ha := hx a (by simp)
      have hx' : AllTranslucent wTau .q1 x := fun b hb => hx b (by simp [hb])
      cases a <;> simp [wTau] at ha
      · simp [projBits, ih hx']
      · simp [projBits, ih hx']
      · simp [projBits, ih hx']

theorem projBars_eq_nil_of_all_q10 {x : List Sym} (hx : AllTranslucent wTau .q10 x) :
    projBars x = [] := by
  induction x with
  | nil => rfl
  | cons a x ih =>
      have ha := hx a (by simp)
      have hx' : AllTranslucent wTau .q10 x := fun b hb => hx b (by simp [hb])
      cases a <;> simp [wTau] at ha <;> simp [projBars, ih hx']

theorem projBars_eq_nil_of_all_q11 {x : List Sym} (hx : AllTranslucent wTau .q11 x) :
    projBars x = [] := by
  induction x with
  | nil => rfl
  | cons a x ih =>
      have ha := hx a (by simp)
      have hx' : AllTranslucent wTau .q11 x := fun b hb => hx b (by simp [hb])
      cases a <;> simp [wTau] at ha <;> simp [projBars, ih hx']

theorem stateProjInv_stepN {n : Nat} {q : WState} {w : List Sym}
    (h : StepsN M_witness n (.state q w) .accept) : StateProjInv q w := by
  induction n generalizing q w with
  | zero => cases h
  | succ n ih =>
      rcases StepsN.inv_state h with ⟨c₂, hstep, hrest⟩
      rcases Step.inv_state hstep with ⟨p, x, y, a, hw, hx, _, hdel, hc2⟩ | ⟨_, _, hdel, _⟩ | ⟨hv, hacc, _⟩
      · subst hc2
        subst hw
        have hp := ih hrest
        cases q
        · -- q0
          cases a <;> cases p <;> simp [M_witness, wDelta] at hdel
          have hx0 : projBits x = [] := projBits_eq_nil_of_all_q0 hx
          simp only [StateProjInv] at hp ⊢
          rw [projBits_append, projBars_append]
          rw [projBits_append, projBars_append] at hp
          rw [hx0, List.nil_append] at hp ⊢
          simp [projBits, projBars, hp]
        · -- q1
          cases a <;> cases p <;> simp [M_witness, wDelta] at hdel
          · -- z0 -> q10
            have hx0 : projBits x = [] := projBits_eq_nil_of_all_q1 hx
            simp only [StateProjInv] at hp ⊢
            rw [projBits_append, projBars_append]
            rw [projBits_append, projBars_append] at hp
            rw [hx0, List.nil_append] at hp ⊢
            simpa [projBits, projBars] using hp
          · -- z1 -> q11
            have hx0 : projBits x = [] := projBits_eq_nil_of_all_q1 hx
            simp only [StateProjInv] at hp ⊢
            rw [projBits_append, projBars_append]
            rw [projBits_append, projBars_append] at hp
            rw [hx0, List.nil_append] at hp ⊢
            simpa [projBits, projBars] using hp
          · -- hash -> q2
            simp only [StateProjInv] at hp ⊢
            rcases hp with ⟨hpb, hpbar⟩
            rw [projBits_append] at hpb
            rw [projBars_append] at hpbar
            rw [projBits_append, projBars_append]
            simp [projBits, projBars, hpb, hpbar]
        · -- q10
          cases a <;> cases p <;> simp [M_witness, wDelta] at hdel
          have hx0 : projBars x = [] := projBars_eq_nil_of_all_q10 hx
          simp only [StateProjInv] at hp ⊢
          rw [projBits_append, projBars_append]
          rw [projBits_append, projBars_append] at hp
          rw [hx0, List.nil_append] at hp ⊢
          simp [projBits, projBars, hp]
        · -- q11
          cases a <;> cases p <;> simp [M_witness, wDelta] at hdel
          have hx0 : projBars x = [] := projBars_eq_nil_of_all_q11 hx
          simp only [StateProjInv] at hp ⊢
          rw [projBits_append, projBars_append]
          rw [projBits_append, projBars_append] at hp
          rw [hx0, List.nil_append] at hp ⊢
          simp [projBits, projBars, hp]
        · -- q2
          cases a <;> cases p <;> simp [M_witness, wDelta] at hdel
          simp only [StateProjInv] at hp ⊢
          rcases hp with ⟨hpb, hpbar⟩
          rw [projBits_append] at hpb
          rw [projBars_append] at hpbar
          rw [projBits_append, projBars_append]
          simp [projBits, projBars, hpb, hpbar]
        · -- qf
          cases a <;> cases p <;> simp [M_witness, wDelta] at hdel
      · cases hdel
      · cases q <;> simp [M_witness, wAcceptEnd] at hacc
        cases w with
        | nil => simp [StateProjInv, projBits, projBars]
        | cons v₀ _ =>
            have hf := hv v₀ (by simp)
            simp [M_witness, wTau] at hf

theorem zMix_not_mem (s s' : List Bool) (hne : s ≠ s') :
    ¬ LangRev (Lang M_witness) (zMix s s') := by
  unfold LangRev Lang
  intro hsteps
  rcases hsteps.toStepsN with ⟨n, hn⟩
  have hinv := stateProjInv_stepN hn
  have hrev : (zMix s s').reverse = encBars s' ++ [.z0, .c] ++ encBits s ++ [.hash] := by
    simp [zMix, List.reverse_cons, List.reverse_append, List.append_assoc]
  rw [hrev] at hinv
  simp only [StateProjInv] at hinv
  rw [projBits_append, projBits_append, projBits_append, projBits_encBars] at hinv
  rw [projBars_append, projBars_append, projBars_append, projBars_encBars] at hinv
  simp [projBits, projBars, projBits_encBits, projBars_encBits] at hinv
  exact hne hinv

/-! ## Section 4: Master Split Lemma for Any Arbitrary `NFAwtl` (or `RNFAwtl`) -/

def mkPrefix (b : Bool) (u : List Sym) : List Sym :=
  (if b then [.hash] else []) ++ u

@[simp] theorem mkPrefix_false (u : List Sym) : mkPrefix false u = u := rfl
@[simp] theorem mkPrefix_true (u : List Sym) : mkPrefix true u = .hash :: u := rfl

def SplitOutcome {Q : Type} (M : NFAwtl Q Sym) (s : List Bool)
    (q : Q) (b : Bool) (u : List Sym) : Prop :=
  (∃ q' : Q, ∃ b' : Bool, ∃ m : Nat, m ≤ u.length ∧
    (∀ s' : List Bool, false ∈ s' → true ∈ s' →
      Steps M (.state q (mkPrefix b u ++ [.c, .z0] ++ (encBars s').reverse))
              (.state q' (mkPrefix b' (List.replicate m .z1) ++ [.c, .z0] ++ (encBars s').reverse))) ∧
    Steps M (.state q' (mkPrefix b' (List.replicate m .z1) ++ [.c, .z0] ++ (encBars s).reverse)) .accept)
  ∨
  Steps M (.state q (mkPrefix b u ++ [.z0, .c] ++ (encBars s).reverse)) .accept
  ∨
  (∃ bx : Sym, ∃ rest : List Sym, (bx = .b0 ∨ bx = .b1) ∧ (∀ a ∈ rest, a = .b0 ∨ a = .b1) ∧
    Steps M (.state q (mkPrefix b u ++ bx :: .c :: .z0 :: rest)) .accept)

theorem mem_encBars_rev_of_mem {b : Bool} {s : List Bool} (hb : b ∈ s) :
    encBar b ∈ (encBars s).reverse := by
  rw [List.mem_reverse]
  exact List.mem_map.mpr ⟨b, hb, rfl⟩

theorem all_bar_encBars_rev (s : List Bool) :
    ∀ a ∈ (encBars s).reverse, a = .b0 ∨ a = .b1 := by
  intro a ha
  rw [List.mem_reverse] at ha
  simp only [encBars, List.mem_map] at ha
  rcases ha with ⟨b, _, rfl⟩
  cases b <;> simp [encBar]

theorem bar_tau_true_of_allTranslucent {Q : Type} (M : NFAwtl Q Sym) {q : Q} {s : List Bool}
    (hf : false ∈ s) (ht : true ∈ s)
    (hbars : AllTranslucent M.tau q (encBars s).reverse) :
    M.tau q .b0 = true ∧ M.tau q .b1 = true :=
  ⟨hbars .b0 (mem_encBars_rev_of_mem hf), hbars .b1 (mem_encBars_rev_of_mem ht)⟩

theorem all_sublist_of_eq_bar {Q : Type} (M : NFAwtl Q Sym) {q : Q}
    (hb0 : M.tau q .b0 = true) (hb1 : M.tau q .b1 = true)
    {xs : List Sym} (hxs : ∀ a ∈ xs, a = .b0 ∨ a = .b1) :
    AllTranslucent M.tau q xs := by
  intro a ha
  rcases hxs a ha with rfl | rfl <;> assumption

theorem prepend_endMove_split {Q : Type} {M : NFAwtl Q Sym} {q p : Q} {b : Bool} {u : List Sym}
    {s : List Bool} (hf : false ∈ s) (ht : true ∈ s)
    (htau_p : AllTranslucent M.tau q (mkPrefix b u))
    (htau_c : M.tau q .c = true) (htau_z0 : M.tau q .z0 = true)
    (htau_bars : AllTranslucent M.tau q (encBars s).reverse)
    (hdel : M.deltaEnd q p)
    (hout : SplitOutcome M s p b u) :
    SplitOutcome M s q b u := by
  have ⟨hb0, hb1⟩ := bar_tau_true_of_allTranslucent M hf ht htau_bars
  rcases hout with ⟨q', b', m, hm, htrans, hacc⟩ | hbad | ⟨bx, rest, hbx, hrest, hzp⟩
  · left
    refine ⟨q', b', m, hm, fun s' hf' ht' => ?_, hacc⟩
    have hbars' : AllTranslucent M.tau q (encBars s').reverse :=
      all_sublist_of_eq_bar M hb0 hb1 (all_bar_encBars_rev s')
    have hall : AllTranslucent M.tau q (mkPrefix b u ++ [.c, .z0] ++ (encBars s').reverse) := by
      rw [allTranslucent_append, allTranslucent_append]
      exact ⟨⟨htau_p, allTranslucent_cons.mpr ⟨htau_c, allTranslucent_cons.mpr ⟨htau_z0, allTranslucent_nil _ _⟩⟩⟩, hbars'⟩
    exact .head (Step.endMove q p _ hall hdel) (htrans s' hf' ht')
  · right; left
    have hall : AllTranslucent M.tau q (mkPrefix b u ++ [.z0, .c] ++ (encBars s).reverse) := by
      rw [allTranslucent_append, allTranslucent_append]
      exact ⟨⟨htau_p, allTranslucent_cons.mpr ⟨htau_z0, allTranslucent_cons.mpr ⟨htau_c, allTranslucent_nil _ _⟩⟩⟩, htau_bars⟩
    exact .head (Step.endMove q p _ hall hdel) hbad
  · right; right
    refine ⟨bx, rest, hbx, hrest, ?_⟩
    have hbx_t : M.tau q bx = true := by rcases hbx with rfl | rfl <;> assumption
    have hrest_t : AllTranslucent M.tau q rest := all_sublist_of_eq_bar M hb0 hb1 hrest
    have hall : AllTranslucent M.tau q (mkPrefix b u ++ bx :: .c :: .z0 :: rest) := by
      rw [allTranslucent_append]
      exact ⟨htau_p, allTranslucent_cons.mpr ⟨hbx_t, allTranslucent_cons.mpr ⟨htau_c, allTranslucent_cons.mpr ⟨htau_z0, hrest_t⟩⟩⟩⟩
    exact .head (Step.endMove q p _ hall hdel) hzp

theorem prepend_read_prefix_split {Q : Type} {M : NFAwtl Q Sym} {q p : Q}
    {b b1 : Bool} {u u1 x : List Sym} {a : Sym} {s : List Bool}
    (_hf : false ∈ s) (_ht : true ∈ s)
    (hx : AllTranslucent M.tau q x) (ha : M.tau q a = false) (hdel : M.delta q a p)
    (hpre_old : ∀ s' : List Bool, ∃ y' : List Sym,
      mkPrefix b u ++ [.c, .z0] ++ (encBars s').reverse = x ++ a :: y' ∧
      x ++ y' = mkPrefix b1 u1 ++ [.c, .z0] ++ (encBars s').reverse)
    (hbad_eq : ∃ ybad : List Sym,
      mkPrefix b u ++ [.z0, .c] ++ (encBars s).reverse = x ++ a :: ybad ∧
      x ++ ybad = mkPrefix b1 u1 ++ [.z0, .c] ++ (encBars s).reverse)
    (hzp_eq : ∀ bx rest : List Sym,
      ∃ yzp : List Sym,
      mkPrefix b u ++ bx ++ rest = x ++ a :: yzp ∧
      x ++ yzp = mkPrefix b1 u1 ++ bx ++ rest)
    (hu_le : u1.length ≤ u.length)
    (hout : SplitOutcome M s p b1 u1) :
    SplitOutcome M s q b u := by
  rcases hout with ⟨q', b', m, hm, htrans, hacc⟩ | hbad | ⟨bx, rest, hbx, hrest, hzp⟩
  · left
    refine ⟨q', b', m, Nat.le_trans hm hu_le, fun s' hf' ht' => ?_, hacc⟩
    rcases hpre_old s' with ⟨y', hold, hnew⟩
    have step1 : Step M (.state q (mkPrefix b u ++ [.c, .z0] ++ (encBars s').reverse))
                        (.state p (mkPrefix b1 u1 ++ [.c, .z0] ++ (encBars s').reverse)) := by
      rw [hold, ← hnew]
      exact Step.read q p x y' a hx ha hdel
    exact .head step1 (htrans s' hf' ht')
  · right; left
    rcases hbad_eq with ⟨ybad, hold, hnew⟩
    have step1 : Step M (.state q (mkPrefix b u ++ [.z0, .c] ++ (encBars s).reverse))
                        (.state p (mkPrefix b1 u1 ++ [.z0, .c] ++ (encBars s).reverse)) := by
      rw [hold, ← hnew]
      exact Step.read q p x ybad a hx ha hdel
    exact .head step1 hbad
  · right; right
    refine ⟨bx, rest, hbx, hrest, ?_⟩
    rcases hzp_eq [bx, .c, .z0] rest with ⟨yzp, hold, hnew⟩
    have step1 : Step M (.state q (mkPrefix b u ++ bx :: .c :: .z0 :: rest))
                        (.state p (mkPrefix b1 u1 ++ bx :: .c :: .z0 :: rest)) := by
      have hold' : mkPrefix b u ++ bx :: .c :: .z0 :: rest = x ++ a :: yzp := by
        simpa [List.cons_append, List.append_assoc] using hold
      have hnew' : x ++ yzp = mkPrefix b1 u1 ++ bx :: .c :: .z0 :: rest := by
        simpa [List.cons_append, List.append_assoc] using hnew
      rw [hold', ← hnew']
      exact Step.read q p x yzp a hx ha hdel
    exact .head step1 hzp

theorem master_split {Q : Type} (M : NFAwtl Q Sym) (s : List Bool)
    (hf : false ∈ s) (ht : true ∈ s)
    (n : Nat) (q : Q) (b : Bool) (u : List Sym)
    (hu : ∀ a ∈ u, a = .z0 ∨ a = .z1)
    (hsteps : StepsN M n (.state q (mkPrefix b u ++ [.c, .z0] ++ (encBars s).reverse)) .accept) :
    SplitOutcome M s q b u := by
  induction n generalizing q b u with
  | zero => cases hsteps
  | succ n ih =>
      by_cases hz0 : .z0 ∈ u
      · rcases StepsN.inv_state hsteps with ⟨c₂, hstep, hrest⟩
        rcases Step.inv_state hstep with ⟨p, x, y, a, hweq, hx, ha, hdel, hc2⟩ | ⟨p, hv, hdel, hc2⟩ | ⟨hv, ha, _⟩
        · subst hc2
          have heq : x ++ a :: y = mkPrefix b u ++ (.c :: .z0 :: (encBars s).reverse) := by
            simpa [List.append_assoc] using hweq.symm
          rcases split_list_append heq with ⟨u₂, hu_eq, hy_eq⟩ | ⟨x₂, hx_eq, htail_eq⟩
          · -- Case A: `a` is inside `mkPrefix b u`!
            cases b
            · -- b = false: mkPrefix false u = u = x ++ a :: u₂
              rw [mkPrefix_false] at hu_eq
              have hu1 : ∀ e ∈ x ++ u₂, e = .z0 ∨ e = .z1 := by
                intro e he
                apply hu e
                rw [hu_eq]
                simp only [List.mem_append, List.mem_cons] at he ⊢
                rcases he with he | he
                · left; exact he
                · right; right; exact he
              have hy' : y = u₂ ++ [.c, .z0] ++ (encBars s).reverse := by
                simpa [List.append_assoc] using hy_eq
              have hrest' : StepsN M n (.state p (mkPrefix false (x ++ u₂) ++ [.c, .z0] ++ (encBars s).reverse)) .accept := by
                simpa [mkPrefix, hy', List.append_assoc] using hrest
              have hout := ih p false (x ++ u₂) hu1 hrest'
              refine prepend_read_prefix_split (b := false) (b1 := false) (u := u) (u1 := x ++ u₂)
                hf ht hx ha hdel ?_ ?_ ?_ ?_ hout
              · intro s'
                refine ⟨u₂ ++ [.c, .z0] ++ (encBars s').reverse, ?_, ?_⟩
                · simp [hu_eq, List.append_assoc]
                · simp [List.append_assoc]
              · refine ⟨u₂ ++ [.z0, .c] ++ (encBars s).reverse, ?_, ?_⟩
                · simp [hu_eq, List.append_assoc]
                · simp [List.append_assoc]
              · intro bx rest
                refine ⟨u₂ ++ bx ++ rest, ?_, ?_⟩
                · simp [hu_eq, List.append_assoc]
                · simp [List.append_assoc]
              · rw [hu_eq]; simp [List.length_append]
            · -- b = true: mkPrefix true u = .hash :: u = x ++ a :: u₂
              cases x with
              | nil =>
                  rw [mkPrefix_true, List.nil_append, List.cons.injEq] at hu_eq
                  rcases hu_eq with ⟨rfl, rfl⟩
                  have hy' : y = u ++ [.c, .z0] ++ (encBars s).reverse := by
                    simpa [List.append_assoc] using hy_eq
                  have hrest' : StepsN M n (.state p (mkPrefix false u ++ [.c, .z0] ++ (encBars s).reverse)) .accept := by
                    simpa [mkPrefix, hy', List.append_assoc] using hrest
                  have hout := ih p false u hu hrest'
                  refine prepend_read_prefix_split (b := true) (b1 := false) (u := u) (u1 := u)
                    hf ht hx ha hdel ?_ ?_ ?_ (Nat.le_refl _) hout
                  · intro s'; refine ⟨u ++ [.c, .z0] ++ (encBars s').reverse, by simp [List.append_assoc], by simp⟩
                  · refine ⟨u ++ [.z0, .c] ++ (encBars s).reverse, by simp [List.append_assoc], by simp⟩
                  · intro bx rest; refine ⟨u ++ bx ++ rest, by simp [List.append_assoc], by simp⟩
              | cons x₀ x' =>
                  rw [mkPrefix_true, List.cons_append, List.cons.injEq] at hu_eq
                  rcases hu_eq with ⟨rfl, hu_eq'⟩
                  have hu1 : ∀ e ∈ x' ++ u₂, e = .z0 ∨ e = .z1 := by
                    intro e he
                    apply hu e
                    rw [hu_eq']
                    simp only [List.mem_append, List.mem_cons] at he ⊢
                    rcases he with he | he
                    · left; exact he
                    · right; right; exact he
                  have hy' : y = u₂ ++ [.c, .z0] ++ (encBars s).reverse := by
                    simpa [List.append_assoc] using hy_eq
                  have hrest' : StepsN M n (.state p (mkPrefix true (x' ++ u₂) ++ [.c, .z0] ++ (encBars s).reverse)) .accept := by
                    simpa [mkPrefix, hy', List.append_assoc] using hrest
                  have hout := ih p true (x' ++ u₂) hu1 hrest'
                  refine prepend_read_prefix_split (b := true) (b1 := true) (u := u) (u1 := x' ++ u₂)
                    hf ht hx ha hdel ?_ ?_ ?_ ?_ hout
                  · intro s'
                    refine ⟨u₂ ++ [.c, .z0] ++ (encBars s').reverse, ?_, ?_⟩
                    · simp [hu_eq', List.append_assoc]
                    · simp [List.append_assoc]
                  · refine ⟨u₂ ++ [.z0, .c] ++ (encBars s).reverse, ?_, ?_⟩
                    · simp [hu_eq', List.append_assoc]
                    · simp [List.append_assoc]
                  · intro bx rest
                    refine ⟨u₂ ++ bx ++ rest, ?_, ?_⟩
                    · simp [hu_eq', List.append_assoc]
                    · simp [List.append_assoc]
                  · rw [hu_eq']; simp [List.length_append]
          · -- Case B: `a` is at or after `.c`! Note `mkPrefix b u` is a prefix of `x`, so `.z0 ∈ x`, hence `M.tau q .z0 = true`!
            have hz0_in_x : Sym.z0 ∈ x := by
              rw [hx_eq]
              apply List.mem_append_left
              simp only [mkPrefix, List.mem_append]
              right; exact hz0
            have htau_z0 : M.tau q .z0 = true := hx .z0 hz0_in_x
            cases x₂ with
            | nil =>
                -- `a = .c`, `x = mkPrefix b u`, `y = .z0 :: (encBars s).reverse`
                simp only [List.nil_append, List.cons.injEq] at htail_eq
                rcases htail_eq with ⟨rfl, rfl⟩
                rw [List.append_nil] at hx_eq
                subst hx_eq
                right; left
                have hall : AllTranslucent M.tau q (mkPrefix b u ++ [.z0]) := by
                  rw [allTranslucent_append]
                  exact ⟨hx, allTranslucent_cons.mpr ⟨htau_z0, allTranslucent_nil _ _⟩⟩
                have step1 : Step M (.state q (mkPrefix b u ++ [.z0, .c] ++ (encBars s).reverse))
                                    (.state p (mkPrefix b u ++ (.z0 :: (encBars s).reverse))) := by
                  have h := Step.read q p (mkPrefix b u ++ [.z0]) (encBars s).reverse .c hall ha hdel
                  simpa [List.append_assoc] using h
                exact .head step1 (by simpa [List.append_assoc] using hrest.toSteps)
            | cons x₂₀ x₂' =>
                cases x₂' with
                | nil =>
                    -- `a = .z0`, impossible because `M.tau q .z0 = true` while `ha : M.tau q .z0 = false`!
                    simp only [List.cons_append, List.nil_append, List.cons.injEq] at htail_eq
                    rcases htail_eq with ⟨_, rfl, _⟩
                    rw [htau_z0] at ha
                    contradiction
                | cons x₂₁ bp =>
                    -- `a` is inside `(encBars s).reverse = bp ++ a :: y`!
                    simp only [List.cons_append, List.cons.injEq] at htail_eq
                    rcases htail_eq with ⟨rfl, rfl, hbars_eq⟩
                    have hx_pre : AllTranslucent M.tau q (mkPrefix b u) := by
                      intro e he
                      apply hx e
                      rw [hx_eq]
                      exact List.mem_append_left _ he
                    have ha_mem : a ∈ (encBars s).reverse := by
                      rw [hbars_eq]; simp
                    have ha_bar : a = .b0 ∨ a = .b1 := all_bar_encBars_rev s a ha_mem
                    have hrest_bar : ∀ e ∈ bp ++ y, e = .b0 ∨ e = .b1 := by
                      intro e he
                      apply all_bar_encBars_rev s e
                      rw [hbars_eq]
                      simp only [List.mem_append, List.mem_cons] at he ⊢
                      rcases he with he | he
                      · left; exact he
                      · right; right; exact he
                    right; right
                    refine ⟨a, bp ++ y, ha_bar, hrest_bar, ?_⟩
                    have step1 : Step M (.state q (mkPrefix b u ++ a :: .c :: .z0 :: (bp ++ y)))
                                        (.state p (mkPrefix b u ++ .c :: .z0 :: bp ++ y)) := by
                      simpa [List.append_assoc] using
                        Step.read q p (mkPrefix b u) (.c :: .z0 :: (bp ++ y)) a hx_pre ha hdel
                    have heq_rest : mkPrefix b u ++ .c :: .z0 :: bp ++ y = x ++ y := by
                      rw [hx_eq]
                    rw [heq_rest] at step1
                    exact .head step1 hrest.toSteps
        · -- endMove
          subst hc2
          have hv_split : AllTranslucent M.tau q (mkPrefix b u) ∧
              M.tau q .c = true ∧ M.tau q .z0 = true ∧
              AllTranslucent M.tau q (encBars s).reverse := by
            rw [allTranslucent_append, allTranslucent_append] at hv
            rcases hv with ⟨⟨hp, hcz⟩, hbars⟩
            rw [allTranslucent_cons, allTranslucent_cons] at hcz
            exact ⟨hp, hcz.1, hcz.2.1, hbars⟩
          have hout := ih p b u hu hrest
          exact prepend_endMove_split hf ht hv_split.1 hv_split.2.1 hv_split.2.2.1 hv_split.2.2.2 hdel hout
        · -- endAccept
          right; left
          have hall : AllTranslucent M.tau q (mkPrefix b u ++ [.z0, .c] ++ (encBars s).reverse) := by
            rw [allTranslucent_append, allTranslucent_append] at hv ⊢
            rcases hv with ⟨⟨h1, h2⟩, h3⟩
            refine ⟨⟨h1, ?_⟩, h3⟩
            intro a ha
            apply h2 a
            simp only [List.mem_cons] at ha ⊢
            rcases ha with rfl | rfl | ha'
            · right; left; rfl
            · left; rfl
            · cases ha'
          exact .head (Step.endAccept q _ hall ha) (.refl _)
      · -- Base case: `.z0 ∉ u`, so every element of `u` is `.z1`!
        left
        have hu1 : u = List.replicate u.length .z1 := by
          apply eq_replicate_of_all_eq
          intro a ha
          rcases hu a ha with rfl | rfl
          · exact absurd ha hz0
          · rfl
        refine ⟨q, b, u.length, Nat.le_refl _, ?_, ?_⟩
        · intro s' _ _
          rw [← hu1]
          exact .refl _
        · rw [← hu1]
          exact hsteps.toSteps

/-! ## Section 5: Pigeonhole and Final Contradiction -/

theorem pigeonhole_fin {A B : Nat} (f : Fin A → Fin B) (hBA : B < A) :
    ∃ i j : Fin A, i ≠ j ∧ f i = f j := by
  induction B generalizing A with
  | zero =>
      have ⟨i⟩ : Nonempty (Fin A) := ⟨⟨0, hBA⟩⟩
      exact (Fin.elim0 (f i))
  | succ B ih =>
      by_cases hex : ∃ i j : Fin A, i ≠ j ∧ f i = f j
      · exact hex
      · cases A with
        | zero => omega
        | succ A' =>
            have hBA' : B < A' := by omega
            -- Check if any i maps to ⟨B, Nat.lt_succ_self B⟩
            by_cases hhit : ∃ k : Fin (A' + 1), (f k).val = B
            · rcases hhit with ⟨k, hk⟩
              -- Remove index k using an injection Fin A' -> Fin (A' + 1) avoiding k
              let skipK : Fin A' → Fin (A' + 1) := fun idx =>
                if hlt : idx.val < k.val then ⟨idx.val, Nat.lt_trans hlt k.isLt⟩
                else ⟨idx.val + 1, Nat.succ_lt_succ idx.isLt⟩
              have hskip_inj : Function.Injective skipK := by
                intro x y hxy
                dsimp [skipK] at hxy
                by_cases hx : x.val < k.val <;> by_cases hy : y.val < k.val
                · simp [hx, hy] at hxy; exact Fin.ext hxy
                · simp [hx, hy] at hxy; omega
                · simp [hx, hy] at hxy; omega
                · simp [hx, hy] at hxy; exact Fin.ext (by omega)
              have hskip_ne : ∀ x : Fin A', skipK x ≠ k := by
                intro x hx
                dsimp [skipK] at hx
                by_cases hlt : x.val < k.val
                · simp [hlt] at hx
                  have hxv : x.val = k.val := congrArg Fin.val hx
                  omega
                · simp [hlt] at hx
                  have hxv : x.val + 1 = k.val := congrArg Fin.val hx
                  omega
              let g : Fin A' → Fin B := fun x =>
                ⟨(f (skipK x)).val, by
                  have hlt := (f (skipK x)).isLt
                  have hne : (f (skipK x)).val ≠ B := by
                    intro hB
                    have hfeq : f (skipK x) = f k := Fin.ext (by omega)
                    exact hex ⟨skipK x, k, hskip_ne x, hfeq⟩
                  omega⟩
              rcases ih g hBA' with ⟨x, y, hxy, hgxy⟩
              exact ⟨skipK x, skipK y, fun h => hxy (hskip_inj h),
                Fin.ext (congrArg (fun z : Fin B => z.val) hgxy)⟩
            · let g : Fin (A' + 1) → Fin B := fun x =>
                ⟨(f x).val, by
                  have hlt := (f x).isLt
                  have hne : (f x).val ≠ B := fun hB => hhit ⟨x, hB⟩
                  omega⟩
              have ⟨x, y, hxy, hgxy⟩ := ih g (by omega)
              exact ⟨x, y, hxy, Fin.ext (congrArg (fun z : Fin B => z.val) hgxy)⟩

def bitsOfNat : Nat → Nat → List Bool
  | 0, _     => []
  | m + 1, k => (k % 2 == 1) :: bitsOfNat m (k / 2)

theorem bitsOfNat_inj (m : Nat) :
    ∀ {i j : Nat}, i < 2 ^ m → j < 2 ^ m → bitsOfNat m i = bitsOfNat m j → i = j := by
  induction m with
  | zero =>
      intro i j hi hj _
      simp at hi hj
      omega
  | succ m ih =>
      intro i j hi hj heq
      simp only [bitsOfNat, List.cons.injEq] at heq
      have hpow : 2 ^ (m + 1) = 2 ^ m * 2 := Nat.pow_succ 2 m
      have hi2 : i / 2 < 2 ^ m := by omega
      have hj2 : j / 2 < 2 ^ m := by omega
      have hdiv := ih hi2 hj2 heq.2
      have hmod : i % 2 = j % 2 := by
        have h1 := heq.1
        cases hi0 : i % 2 == 1 <;> cases hj0 : j % 2 == 1 <;> simp_all <;> omega
      omega

def witnessBits (N : Nat) (i : Fin (2 ^ (N + 5))) : List Bool :=
  false :: true :: bitsOfNat (N + 5) i.val

theorem witnessBits_inj (N : Nat) : Function.Injective (witnessBits N) := by
  intro i j hij
  simp only [witnessBits, List.cons.injEq, true_and] at hij
  exact Fin.ext (bitsOfNat_inj (N + 5) i.isLt j.isLt hij)

theorem nat_le_two_pow (n : Nat) : n ≤ 2 ^ n := by
  induction n with
  | zero => decide
  | succ n ih =>
      have hpow : 2 ^ (n + 1) = 2 ^ n + 2 ^ n := by rw [Nat.pow_succ]; omega
      have hpos : 1 ≤ 2 ^ n := Nat.one_le_two_pow
      omega

theorem pow_two_ge_quad (N : Nat) : N * (N + 8) + 16 ≤ 16 * 2 ^ N := by
  induction N with
  | zero => decide
  | succ n ih =>
      have hpow : 2 ^ (n + 1) = 2 * 2 ^ n := by rw [Nat.pow_succ, Nat.mul_comm]
      have hn : n ≤ 2 ^ n := nat_le_two_pow n
      have hmul : (n + 1) * (n + 1 + 8) = n * (n + 8) + 2 * n + 9 := by
        rw [Nat.add_mul, Nat.one_mul]
        have hstep : n * (n + 1 + 8) = n * (n + 8) + n := by
          rw [show n + 1 + 8 = (n + 8) + 1 by omega, Nat.mul_succ]
        rw [hstep]
        omega
      omega

theorem bitsOfNat_len (m k : Nat) : (bitsOfNat m k).length = m := by
  induction m generalizing k with
  | zero => rfl
  | succ m ih => simp [bitsOfNat, ih]

theorem card_bound (N : Nat) : N * 2 * (N + 8) < 2 ^ (N + 5) := by
  have h1 := pow_two_ge_quad N
  have h32 : (2 ^ 5 : Nat) = 32 := by decide
  have h2 : 2 ^ (N + 5) = 32 * 2 ^ N := by
    rw [Nat.pow_add, h32, Nat.mul_comm]
  have hquad : N * 2 * (N + 8) = 2 * (N * (N + 8)) := by
    rw [Nat.mul_assoc, Nat.mul_comm 2 (N + 8), ← Nat.mul_assoc, Nat.mul_comm (N * (N + 8)) 2]
  omega

theorem witnessBits_false_mem (N : Nat) (i : Fin (2 ^ (N + 5))) : false ∈ witnessBits N i := by
  simp [witnessBits]

theorem witnessBits_true_mem (N : Nat) (i : Fin (2 ^ (N + 5))) : true ∈ witnessBits N i := by
  simp [witnessBits]

theorem witnessBits_len (N : Nat) (i : Fin (2 ^ (N + 5))) : (witnessBits N i).length = N + 7 := by
  simp [witnessBits, bitsOfNat_len]

theorem pack_bound {qv N mv bv : Nat} (hq : qv < N) (hb : bv < 2) (hm : mv < N + 8) :
    (qv * 2 + bv) * (N + 8) + mv < N * 2 * (N + 8) := by
  have hqb : qv * 2 + bv + 1 ≤ N * 2 := by omega
  have hmul : (qv * 2 + bv + 1) * (N + 8) ≤ N * 2 * (N + 8) :=
    Nat.mul_le_mul_right (N + 8) hqb
  rw [Nat.add_mul, Nat.one_mul] at hmul
  omega

theorem pack_inj {N q₁ q₂ b₁ b₂ m₁ m₂ : Nat}
    (hb₁ : b₁ < 2) (hb₂ : b₂ < 2) (hm₁ : m₁ < N + 8) (hm₂ : m₂ < N + 8)
    (heq : (q₁ * 2 + b₁) * (N + 8) + m₁ = (q₂ * 2 + b₂) * (N + 8) + m₂) :
    q₁ = q₂ ∧ b₁ = b₂ ∧ m₁ = m₂ := by
  have hdiv : ((q₁ * 2 + b₁) * (N + 8) + m₁) / (N + 8) = q₁ * 2 + b₁ := by
    rw [Nat.add_comm, Nat.mul_comm (q₁ * 2 + b₁) (N + 8), Nat.add_mul_div_left _ _ (by omega),
        Nat.div_eq_of_lt hm₁, Nat.zero_add]
  have hdiv2 : ((q₂ * 2 + b₂) * (N + 8) + m₂) / (N + 8) = q₂ * 2 + b₂ := by
    rw [Nat.add_comm, Nat.mul_comm (q₂ * 2 + b₂) (N + 8), Nat.add_mul_div_left _ _ (by omega),
        Nat.div_eq_of_lt hm₂, Nat.zero_add]
  have hqbe : q₁ * 2 + b₁ = q₂ * 2 + b₂ := hdiv.symm.trans ((congrArg (· / (N + 8)) heq).trans hdiv2)
  have hm : m₁ = m₂ := by
    have hmul : (q₁ * 2 + b₁) * (N + 8) = (q₂ * 2 + b₂) * (N + 8) := congrArg (· * (N + 8)) hqbe
    omega
  exact ⟨by omega, by omega, hm⟩

theorem bool_ite_lt_two (b : Bool) : (if b then 1 else 0) < 2 := by
  cases b <;> decide

theorem rev_witness_not_nfawtl : ¬ IsNFAwtlLang (LangRev (Lang M_witness)) := by
  rintro ⟨Q, ⟨N, enc, henc_inj⟩, M, hM⟩
  have hGoodAll : ∀ s : List Bool, Lang M (zGood s) :=
    fun s => (hM (zGood s)).mp (zGood_mem s)
  have hBadAll : ∀ s : List Bool, ¬ Lang M (zBad s) :=
    fun s h => zBad_not_mem s ((hM (zBad s)).mpr h)
  have hPrimeAll : ∀ s bx, (bx = .b0 ∨ bx = .b1) → ∀ rest,
      ¬ Lang M (.hash :: (encBits s).reverse ++ bx :: .c :: .z0 :: rest) :=
    fun s bx hbx rest h => zPrime_not_mem s bx hbx rest ((hM _).mpr h)
  have hMixAll : ∀ s s', s ≠ s' → ¬ Lang M (zMix s s') :=
    fun s s' hne h => zMix_not_mem s s' hne ((hM (zMix s s')).mpr h)
  have hSplit : ∀ i : Fin (2 ^ (N + 5)),
      ∃ q' : Q, ∃ b' : Bool, ∃ m : Fin (N + 8),
        (∀ s' : List Bool, false ∈ s' → true ∈ s' →
          Steps M (.state M.q0 (mkPrefix true (encBits (witnessBits N i)).reverse ++ [.c, .z0] ++ (encBars s').reverse))
                  (.state q' (mkPrefix b' (List.replicate m.val .z1) ++ [.c, .z0] ++ (encBars s').reverse))) ∧
        Steps M (.state q' (mkPrefix b' (List.replicate m.val .z1) ++ [.c, .z0] ++ (encBars (witnessBits N i)).reverse)) .accept := by
    intro i
    let s := witnessBits N i
    have hs_good : Lang M (zGood s) := hGoodAll s
    rcases hs_good.toStepsN with ⟨n, hn⟩
    have hu : ∀ a ∈ (encBits s).reverse, a = .z0 ∨ a = .z1 := by
      intro a ha
      rw [List.mem_reverse] at ha
      simp only [encBits, List.mem_map] at ha
      rcases ha with ⟨b, _, rfl⟩
      cases b <;> simp [encBit]
    have hz_eq : zGood s = mkPrefix true (encBits s).reverse ++ [.c, .z0] ++ (encBars s).reverse := by
      simp [zGood, mkPrefix]
    rw [hz_eq] at hn
    have hout := master_split M s (witnessBits_false_mem N i) (witnessBits_true_mem N i)
      n M.q0 true (encBits s).reverse hu hn
    rcases hout with ⟨q', b', m, hm, htrans, hacc⟩ | hbad | ⟨bx, rest, hbx, _, hzp⟩
    · have hm_lt : m < N + 8 := by
        have hlen1 : ((encBits s).reverse).length = s.length := by simp [encBits]
        have hlen2 : s.length = N + 7 := witnessBits_len N i
        omega
      exact ⟨q', b', ⟨m, hm_lt⟩, htrans, hacc⟩
    · exfalso
      apply hBadAll s
      unfold Lang
      simpa [zBad, mkPrefix] using hbad
    · exfalso
      apply hPrimeAll s bx hbx rest
      unfold Lang
      simpa [mkPrefix] using hzp
  let qf : Fin (2 ^ (N + 5)) → Q := fun i => Classical.choose (hSplit i)
  let bf : Fin (2 ^ (N + 5)) → Bool := fun i => Classical.choose (Classical.choose_spec (hSplit i))
  let mf : Fin (2 ^ (N + 5)) → Fin (N + 8) := fun i =>
    Classical.choose (Classical.choose_spec (Classical.choose_spec (hSplit i)))
  let pack : Fin (2 ^ (N + 5)) → Fin (N * 2 * (N + 8)) := fun i =>
    let qv := (enc (qf i)).val
    let bv := if bf i then 1 else 0
    let mv := (mf i).val
    ⟨(qv * 2 + bv) * (N + 8) + mv,
      pack_bound (enc (qf i)).isLt (bool_ite_lt_two (bf i)) (mf i).isLt⟩
  rcases pigeonhole_fin pack (card_bound N) with ⟨i, j, hij, hpack⟩
  have hpack_val := congrArg Fin.val hpack
  have hp_inj := pack_inj
    (hb₁ := bool_ite_lt_two (bf i)) (hb₂ := bool_ite_lt_two (bf j))
    (mf i).isLt (mf j).isLt hpack_val
  have hqeq : qf i = qf j := henc_inj (Fin.ext hp_inj.1)
  have hbeq : bf i = bf j := by
    cases hbi : bf i <;> cases hbj : bf j <;> simp [hbi, hbj] at hp_inj <;> rfl
  have hmeq : (mf i).val = (mf j).val := hp_inj.2.2
  have hspec_i := Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (hSplit i)))
  have hspec_j := Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (hSplit j)))
  have step_ij :
      Steps M (.state M.q0 (mkPrefix true (encBits (witnessBits N i)).reverse ++ [.c, .z0] ++ (encBars (witnessBits N j)).reverse))
              (.state (qf i) (mkPrefix (bf i) (List.replicate (mf i).val .z1) ++ [.c, .z0] ++ (encBars (witnessBits N j)).reverse)) :=
    hspec_i.1 (witnessBits N j) (witnessBits_false_mem N j) (witnessBits_true_mem N j)
  have tail_jj :
      Steps M (.state (qf j) (mkPrefix (bf j) (List.replicate (mf j).val .z1) ++ [.c, .z0] ++ (encBars (witnessBits N j)).reverse))
              .accept :=
    hspec_j.2
  rw [← hqeq, ← hbeq, ← hmeq] at tail_jj
  have hmix : Lang M (zMix (witnessBits N i) (witnessBits N j)) := by
    unfold Lang
    have hzeq : zMix (witnessBits N i) (witnessBits N j) =
        mkPrefix true (encBits (witnessBits N i)).reverse ++ [.c, .z0] ++ (encBars (witnessBits N j)).reverse := by
      simp [zMix, mkPrefix]
    rw [hzeq]
    exact step_ij.trans tail_jj
  have hne : witnessBits N i ≠ witnessBits N j := fun h => hij (witnessBits_inj N h)
  exact hMixAll (witnessBits N i) (witnessBits N j) hne hmix

theorem nfawtl_not_closed_under_reversal_explicit :
    IsDFAwtlLang (Lang M_witness) ∧
    IsNFAwtlLang (Lang M_witness) ∧
    ¬ IsNFAwtlLang (LangRev (Lang M_witness)) :=
  ⟨witness_in_DFAwtl, witness_in_NFAwtl, rev_witness_not_nfawtl⟩

theorem nfawtl_not_closed_under_reversal :
    ∃ L : List Sym → Prop,
      IsDFAwtlLang L ∧ IsNFAwtlLang L ∧ ¬ IsNFAwtlLang (LangRev L) :=
  ⟨Lang M_witness, nfawtl_not_closed_under_reversal_explicit⟩

end NFAwtlReversal

