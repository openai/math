module

public import OAI.Geometry.Langlands.EF.VolumeTac.Tac
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-! # Elementary trivalent factors and gates -/

@[expose] public section

noncomputable section

namespace OAI.Geometry.Langlands.EF

variable {σ : Type} {O : Slots σ} {α β γ : Type} [Bits α] [Bits β] [Bits γ]
  {m n : ℕ}

@[tv_rule] lemma TC.fst : TC 0 (@Prod.fst α β) := .rewire .fst

@[tv_rule] lemma TC.snd : TC 0 (@Prod.snd α β) := .rewire .snd

@[tv_rule] lemma TC.bitFunc : TC 0 (fun x : α => bits x) := .rewire .bitFunc

@[tv_rule] lemma TC.ofBits : TC 0 (fun x : pos α → Bool => bits.symm x) := .rewire .ofBits

lemma iv_small (P : Prop) : (iv P).natAbs ≤ 1 := by unfold iv; split <;> simp

lemma TV.gate {t : Triple → ℤ} (h : ∀ i, (t i).natAbs ≤ 1) : TV 1 t :=
  TV.factor ⟨_, .id, t, h⟩

lemma TV.ivGate (p : Triple → Prop) : TV 1 (fun x => iv (p x)) :=
  TV.gate (fun _ => iv_small _)

lemma TV.small {k : ℤ} (h : k.natAbs ≤ 1) : TV 1 (fun _ : α => k) :=
  TV.factor ⟨_, .const (true, true, true), fun _ => k, fun _ => h⟩

attribute [tv_rule] TV.one

@[tv_rule] lemma TV.zero : TV 1 (fun _ : α => 0) := TV.small (by simp)

@[tv_rule] lemma TV.negOne : TV 1 (fun _ : α => -1) := TV.small (by simp)

lemma iv_and (P Q : Prop) : iv (P ∧ Q) = iv P * iv Q := by
  by_cases p : P <;> simp [p]

lemma iv_forall {ι : Type} [Finite ι] (p : ι → Prop) :
    iv (∀ i, p i) = ∏ᶠ i, iv (p i) := by
  classical
  let := Fintype.ofFinite ι
  rw [finprod_eq_prod_of_fintype]
  by_cases h : ∀ i, p i
  · simp [h]
  obtain ⟨i, hi⟩ := not_forall.mp h
  rw [Finset.prod_eq_zero (Finset.mem_univ i)]
  · simp [iv, h]
  · simp [hi]

@[tv_rule] lemma TV.eq : TV (width α) (fun x : α × α => iv (x.1 = x.2)) := by
  have hb : TV 1 (fun x : Bool × Bool => iv (x.1 = x.2)) :=
    TV.factor ⟨_, .pair .fst (.pair .snd (.const true)),
      fun x => iv (x.1 = x.2.1), fun _ => iv_small _⟩
  have hs : TV (width α) (fun x : α × α =>
      ∏ᶠ i, iv (bits x.1 i = bits x.2 i)) := by
    tvolume [hb]
    let := Fintype.ofFinite (pos α)
    simp [finsum_eq_sum_of_fintype, width, Nat.card_eq_fintype_card]
  refine hs.congr fun x => ?_
  simp [← iv_forall, ← funext_iff]

lemma TC.graph {f : α → β} (h : TC n f) :
    TV (n + width β) (fun x : α × β => iv (f x.1 = x.2)) := by
  tvolume [h]; simp [Nat.add_comm]

lemma TC'.graph {f : σ → α → β} (h : TC' O n f) :
    TV' O (n + width β) (fun s (x : α × β) => iv (f s x.1 = x.2)) := by
  tvolume [h]; simp [Nat.add_comm]

lemma TC.bool2 (f : Bool → Bool → Bool) :
    TC 2 (fun x : Bool × Bool => f x.1 x.2) := by
  have h : TV 1 (fun x : (Bool × Bool) × Bool => iv (f x.1.1 x.1.2 = x.2)) :=
    TV.factor ⟨_, .pair (.comp .fst .fst) (.pair (.comp .snd .fst) .snd),
      fun x => iv (f x.1 x.2.1 = x.2.2), fun _ => iv_small _⟩
  simpa using (TC.ofGraph (f := fun x : Bool × Bool => f x.1 x.2) h)

@[tv_rule] lemma TC.and : TC 2 (fun x : Bool × Bool => x.1 && x.2) := TC.bool2 _

@[tv_rule] lemma TC.or : TC 2 (fun x : Bool × Bool => x.1 || x.2) := TC.bool2 _

@[tv_rule] lemma TC.xor : TC 2 (fun x : Bool × Bool => Bool.xor x.1 x.2) := TC.bool2 _

@[tv_rule] lemma TC.not : TC 2 (!·) :=
  ((TC.bool2 (fun x _ => !x)).comp (.rewire (.pair .id .id)))

lemma TC.selectBit : TC 3 (fun x : Triple => bif x.1 then x.2.1 else x.2.2) := by
  let g (b : Bool) (y : Triple) := iv (y.1 = b → y.2.1 = y.2.2)
  have h (b : Bool) : TV 1 (g b) := TV.ivGate _
  have ht : TV 2 (fun x : Triple × Bool =>
      g true (x.1.1, x.1.2.1, x.2) * g false (x.1.1, x.1.2.2, x.2)) := by
    tvolume [h]
    decide
  rw [show (3 : ℕ) = 2 + width Bool by simp]
  exact TC.ofGraph (ht.congr (by rintro ⟨⟨b, _, _⟩, _⟩; cases b <;> simp [g]))

@[tv_rule] lemma TC.cond :
    TC (3 * width α) (fun x : Bool × α × α => bif x.1 then x.2.1 else x.2.2) := by
  have h : TC (3 * width α) (fun x : Bool × α × α =>
      bits.symm (fun i => bif x.1 then bits x.2.1 i else bits x.2.2 i)) := by
    tvolume [TC.selectBit]
    let := Fintype.ofFinite (pos α)
    simp [finsum_eq_sum_of_fintype, width, Nat.card_eq_fintype_card, Nat.mul_comm]
  refine h.congr ?_
  rintro ⟨b, _, _⟩
  cases b <;> simp

/-- Boolean universal quantification on a finite index type. -/
def every {ι : Type} (f : ι → Bool) : Bool := by
  classical
  exact decide (∀ i, f i = true)

@[simp] lemma every_eq_true {ι : Type} (f : ι → Bool) :
    every f = true ↔ ∀ i, f i = true := by simp [every]

@[tv_rule] lemma TC.every {ι : Type} [Finite ι] :
    TC (2 * Nat.card ι) (@every ι) := by
  classical
  let g (s : Finset ι) (x : ι → Bool) := decide (∀ i ∈ s, x i = true)
  have h (s : Finset ι) : TC (2 * s.card) (g s) := by
    induction s using Finset.induction_on with
    | empty => simpa [g] using (TC.rewire (α := ι → Bool) (.const true))
    | @insert i s hi ih =>
      have h' : TC (2 * (insert i s).card) (fun x => x i && g s x) := by
        tvolume [ih]
        simp only [Finset.card_insert_of_notMem hi]; omega
      exact h'.congr (by simp [g])
  let := Fintype.ofFinite ι
  rw [Nat.card_eq_fintype_card, ← Finset.card_univ]
  exact (h _).congr (by intro f; simp [g, EF.every])

/-- Boolean equality, avoiding decidability instance matching issues. -/
def same {A : Type} (x y : A) : Bool := by
  classical
  exact decide (x = y)

@[simp] lemma same_eq_true {A : Type} (x y : A) : same x y = true ↔ x = y := by simp [same]

@[tv_rule] lemma TC.same :
    TC (4 * width α) (fun x : α × α => same x.1 x.2) := by
  have h : TC (4 * width α) (fun x : α × α =>
      EF.every (fun i => EF.same (bits x.1 i) (bits x.2 i))) := by
    tvolume [TC.bool2 (EF.same (A := Bool))]
    let := Fintype.ofFinite (pos α)
    simp [finsum_eq_sum_of_fintype, width, Nat.card_eq_fintype_card]
    omega
  refine h.congr ?_
  intro x
  rw [Bool.eq_iff_iff]
  simp [← funext_iff]

section
variable {A : Type}

/-- States (including initial) of a left fold. -/
def states (n : ℕ) (f : A → Fin n → A) (x : A) (i : Fin (n + 1)) : A :=
  Fin.foldl i.val (fun y j => f y ⟨j.val, by omega⟩) x

@[simp] lemma states_zero (f : A → Fin n → A) (x) : states n f x 0 = x :=
  Fin.foldl_zero _ _

lemma states_succ (f : A → Fin n → A) (x) (i : Fin n) :
    states n f x i.succ = f (states n f x i.castSucc) i :=
  Fin.foldl_succ_last (fun y j => f y ⟨j.val, by omega⟩) x

lemma states_last (f : A → Fin n → A) (x) :
    states n f x (Fin.last n) = Fin.foldl n f x := rfl
end

def addLast {A : Type} (xs : Fin n → A) (x : A) : Fin (n + 1) → A :=
  Fin.snoc xs x

@[tv_rule] lemma TC.addLast : TC 0 (fun x : (Fin n → α) × α => addLast x.1 x.2) := by
  apply TC.rewire
  apply Rewire.pi
  intro i
  cases i using Fin.lastCases with
  | last => simpa [EF.addLast] using Rewire.snd
  | cast i => simpa [EF.addLast] using (Rewire.eval i).comp .fst

lemma TC'.states {init : σ → α → β} {f : σ → α → β → Fin n → β} {c : ℕ}
    (h : TC' O m init)
    (hf : ∀ i, TC' O c (fun s (x : α × β) => f s x.1 x.2 i)) :
    TC' O (m + n * c) (fun s x => states n (f s x) (init s x)) := by
  induction n with
  | zero =>
    have h₀ : TC' O (m + 0 * c) (fun s x (_ : Fin 1) => init s x) := by
      tvolume [h]; simp [finsum_eq_sum_of_fintype]
    refine h₀.congr (fun s x => funext fun i => ?_)
    rw [Subsingleton.elim i 0]
    exact (states_zero ..).symm
  | succ n ih =>
    let ys (s : σ) (x : α) := EF.states n (fun y i => f s x y i.castSucc) (init s x)
    have hy : TC' O (m + n * c) ys := ih (fun i => hf i.castSucc)
    have h₁ : TC' O (m + (n + 1) * c) (fun s x =>
        let y := ys s x
        addLast y (f s x (y (Fin.last n)) (Fin.last n))) := by
      tvolume [hy, hf (Fin.last n)]
      simp [Nat.succ_mul]
      omega
    refine h₁.congr fun s x => funext fun i => ?_
    cases i using Fin.lastCases with
    | last =>
      simp only [addLast, Fin.snoc_last]
      exact (states_succ _ _ (Fin.last n)).symm
    | cast i =>
      simp only [addLast, Fin.snoc_castSucc]
      rfl

lemma TC'.foldl {init : σ → α → β} {f : σ → α → β → Fin n → β} {c : ℕ}
    (h : TC' O m init)
    (hf : ∀ i, TC' O c (fun s (x : α × β) => f s x.1 x.2 i)) :
    TC' O (m + n * c) (fun s x => Fin.foldl n (f s x) (init s x)) :=
  VolumeTac.proj (TC'.states (f := f) h hf) (Fin.last n)

lemma TC.states {init : α → β} {f : α → β → Fin n → β} {c : ℕ}
    (h : TC m init)
    (hf : ∀ i, TC c (fun x : α × β => f x.1 x.2 i)) :
    TC (m + n * c) (fun x => states n (f x) (init x)) := TC'.states h hf

lemma TC.foldl {init : α → β} {f : α → β → Fin n → β} {c : ℕ}
    (h : TC m init)
    (hf : ∀ i, TC c (fun x : α × β => f x.1 x.2 i)) :
    TC (m + n * c) (fun x => Fin.foldl n (f x) (init x)) := TC'.foldl h hf

lemma TV.small_eval {T : α → ℤ} (h : TV n T) (x : α) :
    (T x).natAbs ≤ 2 ^ n := by
  classical
  obtain ⟨H, iH, V, iV, F, c, t⟩ := tv_iff.1 h
  let := Fintype.ofFinite V
  let := Fintype.ofFinite H
  simp only [t, finsum_eq_sum_of_fintype, finprod_eq_prod_of_fintype]
  have card : ∑ _ : H, 1 ≤ 2 ^ n := by
    rw [Finset.sum_const, Finset.card_univ, ← Nat.card_eq_fintype_card, Bits.card]
    simpa using Nat.pow_le_pow_right (by decide : 0 < 2) (show width H ≤ n by omega)
  refine (Int.natAbs_sum_le ..).trans ((Finset.sum_le_sum ?_).trans card)
  intro y _
  induction (Finset.univ : Finset V) using Finset.induction_on with
  | empty => simp
  | @insert v S hv ih =>
    rw [Finset.prod_insert hv, Int.natAbs_mul]
    exact (Nat.mul_le_mul ((F v).small _) ih).trans (by simp)

/-- Direct small-table bound. -/
lemma TV.table (T : α → ℤ) (h : ∀ x, (T x).natAbs ≤ 1) :
    TV (2 ^ width α * (4 * width α + 1)) T := by
  classical
  let := Fintype.ofFinite α
  have one (v : α) : TV (4 * width α + 1) (fun x => if x = v then T v else 1) := by
    have hf : TV 1 (fun b : Bool => if b then T v else 1) :=
      TV.factor ⟨_, .pair .id (.const (true, true)), fun x => if x.1 then T v else 1,
        by intro; split; exact h _; simp⟩
    have ht : TC (4 * width α) (fun x => same x v) := by tvolume; simp
    refine ((hf.comp ht).mono (by omega)).congr (fun x => ?_)
    simp
  refine ((TV.finprod one).mono ?_).congr (fun x => ?_)
  · simp [finsum_eq_sum_of_fintype, ← Bits.card, Nat.card_eq_fintype_card]
  · simp [finprod_eq_prod_of_fintype]

lemma TV.guard {T : α → ℤ} (h : TV n T) (b : Bool) :
    TV (272 * n) (fun x : Bool × α => if x.1 = b then T x.2 else 1) := by
  classical
  obtain ⟨H, iH, V, iV, F, c, t⟩ := tv_iff.1 h
  let := Fintype.ofFinite H
  let := Fintype.ofFinite V
  have gate (v : V) : TV 272
      (fun x : (Bool × α) × H => if x.1.1 = b then (F v).eval (x.1.2, x.2) else 1) := by
    have ht : TV 272
        (fun x : Bool × Triple => if x.1 = b then (F v).tab x.2 else 1) := by
      refine (TV.table _ ?_).mono ?_
      · intro; split; exact (F v).small _; simp
      · simp [Triple]
    exact ht.rewire (.pair (.comp .fst .fst)
      ((F v).rewire.comp (.pair (.comp .snd .fst) .snd)))
  let z : H := bits.symm (fun _ => false)
  have check : TV (4 * width H)
      (fun x : (Bool × α) × H => if x.1.1 = b then 1 else iv (x.2 = z)) := by
    cases b with
    | true =>
      have ht : TV (4 * width H)
          (fun x : (Bool × α) × H => iv (x.2 = bif x.1.1 then x.2 else z)) := by
        tvolume; omega
      refine ht.congr ?_
      rintro ⟨⟨c, _⟩, _⟩
      cases c <;> simp
    | false =>
      have ht : TV (4 * width H)
          (fun x : (Bool × α) × H => iv (x.2 = bif x.1.1 then z else x.2)) := by
        tvolume; omega
      refine ht.congr ?_
      rintro ⟨⟨c, _⟩, _⟩
      cases c <;> simp
  refine (((TV.finprod gate).mul check).trace.mono ?_).congr (fun x => ?_)
  · rw [Nat.card_eq_fintype_card] at c
    simp [finsum_eq_sum_of_fintype]
    omega
  · by_cases hb : x.1 = b
    · simp [hb, t]
    · simp [hb, finsum_eq_sum_of_fintype, iv]

lemma TV.add {T U : α → ℤ} (h : TV n T) (g : TV m U) :
    TV (272 * (n + m) + 1) (fun x => T x + U x) := by
  have hv := ((h.guard false).mul (g.guard true)).rewire
    (show Rewire (fun x : α × Bool => (x.2, x.1)) from .pair .snd .fst)
  refine (hv.trace.mono ?_).congr ?_
  · simp [Nat.mul_add]
  · intro x
    simp [finsum_eq_sum_of_fintype, add_comm]

end OAI.Geometry.Langlands.EF
