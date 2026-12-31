module

public import OAI.NumberTheory.Langlands.LieQuotient.Quotient
public import OAI.NumberTheory.Langlands.MatrixLieAlgebra
public import OAI.NumberTheory.Langlands.Profile.Basic

/-!
# Gentle seams

Lie-Lipschitz compact profiles. A EdgeShape certificate controls seminorms
(pointwise height and translation variation). A Bound certificate
also controls the support region. We charge logarithmically for
the ratio of translation variation to height: cf. `Rates`.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP

open scoped NNReal

variable {K : Type} [Group K] [TopologicalSpace K] [MeasurableSpace K]

/-- Height ≤ `H`, variations ≤ `H * exp L` per unit time or unit speed
along one-parameter flows in `q`. In particular this forces
factorization through `q` (use a stationary flow). -/
structure EdgeShape (q : LieQuotient K) (H L : ℝ) (F : Profile K) : Prop where
  height_nonneg : 0 ≤ H
  one_le_lip : 1 ≤ L
  height (x) : F x ≤ H
  lip (x y : TimeGroup K) (X : LieAlg q.G) (h : q.proj y.2 = LieAlg.exp X) :
    |F (x * y) - F x| ≤ H * Real.exp L * (|y.1.toAdd| + ‖X‖)

structure Bound (q : LieQuotient K) (A H L : ℝ) (F : Profile K) : Prop
    extends EdgeShape q H L F where
  one_le : 1 ≤ A
  region (x : TimeGroup K) : 0 < F x → Real.exp |x.1.toAdd| ≤ A

def GentleAt (q : LieQuotient K) (F : Profile K) : Prop :=
  ∃ A H L, Bound q A H L F

def Gentle (F : Profile K) : Prop := ∃ q, GentleAt q F

variable {q : LieQuotient K} {A H L : ℝ} {F : Profile K}

theorem Bound.gentleAt (h : Bound q A H L F) : GentleAt q F := ⟨_, _, _, h⟩

theorem GentleAt.gentle (h : GentleAt q F) : Gentle F := ⟨_, h⟩
theorem Bound.gentle (h : Bound q A H L F) : Gentle F := h.gentleAt.gentle

theorem EdgeShape.bound (h : EdgeShape q H L F) : ∃ A, Bound q A H L F := by
  let f : TimeGroup K → ℝ := fun x => Real.exp |x.1.toAdd|
  have hc : Continuous f := by unfold f; fun_prop
  obtain ⟨A, hA⟩ := (F.hasCompactSupport.image hc).bddAbove
  refine ⟨max A 1, h, le_max_right _ _, fun x hx ↦ (hA ?_).trans (le_max_left _ _)⟩
  exact ⟨x, subset_tsupport _ hx.ne', rfl⟩

theorem EdgeShape.gentleAt (h : EdgeShape q H L F) : GentleAt q F :=
  h.bound.choose_spec.gentleAt

theorem EdgeShape.gentle (h : EdgeShape q H L F) : Gentle F := h.gentleAt.gentle

namespace EdgeShape

theorem mono {H' L'} (h : EdgeShape q H L F) (hH : H ≤ H') (hL : L ≤ L') :
    EdgeShape q H' L' F where
  height_nonneg := h.height_nonneg.trans hH
  one_le_lip := h.one_le_lip.trans hL
  height x := (h.height x).trans hH
  lip x y X hh := (h.lip x y X hh).trans (mul_le_mul_of_nonneg_right
    (mul_le_mul hH (Real.exp_le_exp.mpr hL) (Real.exp_pos _).le (h.height_nonneg.trans hH))
    (by positivity))

theorem zero (q : LieQuotient K) (hH : 0 ≤ H) (hL : 1 ≤ L) : EdgeShape q H L 0 := by
  refine ⟨hH, hL, fun _ ↦ hH, ?_⟩
  intro x y X _
  rw [Profile.zero_apply, Profile.zero_apply, sub_self, abs_zero]
  positivity

theorem smul (h : EdgeShape q H L F) (r : ℝ≥0) : EdgeShape q (r * H) L (r • F) where
  height_nonneg := mul_nonneg r.coe_nonneg h.height_nonneg
  one_le_lip := h.one_le_lip
  height x := mul_le_mul_of_nonneg_left (h.height x) r.coe_nonneg
  lip x y X hh := by
    rw [Profile.smul_apply, Profile.smul_apply, ← mul_sub, abs_mul,
      abs_of_nonneg r.coe_nonneg, mul_assoc (r : ℝ), mul_assoc]
    exact mul_le_mul_of_nonneg_left (h.lip x y X hh) r.coe_nonneg

variable {G : Profile K} {H' : ℝ}

theorem add (h : EdgeShape q H L F) (h' : EdgeShape q H' L G) : EdgeShape q (H+H') L (F+G) where
  height_nonneg := add_nonneg h.height_nonneg h'.height_nonneg
  one_le_lip := h.one_le_lip
  height x := add_le_add (h.height x) (h'.height x)
  lip x y X hh := by
    rw [Profile.add_apply, Profile.add_apply, add_sub_add_comm, add_mul, add_mul]
    exact (abs_add_le _ _).trans (add_le_add (h.lip x y X hh) (h'.lip x y X hh))


theorem sub (h : EdgeShape q H L F) (h' : EdgeShape q H' L G) : EdgeShape q (H+H') L (F-G) where
  height_nonneg := add_nonneg h.height_nonneg h'.height_nonneg
  one_le_lip := h.one_le_lip
  height x := (show (F-G) x ≤ F x from tsub_le_self (a := F) (b := G) x).trans
    ((h.height x).trans (le_add_of_nonneg_right h'.height_nonneg))
  lip x y X hh := by
    refine (abs_max_sub_max_le_abs ..).trans ?_
    rw [Pi.sub_apply, Pi.sub_apply, sub_sub_sub_comm, add_mul, add_mul]
    exact (abs_sub ..).trans (add_le_add (h.lip x y X hh) (h'.lip x y X hh))

theorem sup (h : EdgeShape q H L F) (h' : EdgeShape q H L G) : EdgeShape q H L (F ⊔ G) where
  height_nonneg := h.height_nonneg
  one_le_lip := h.one_le_lip
  height x := sup_le (h.height x) (h'.height x)
  lip x y X hh := (abs_max_sub_max_le_max ..).trans
    (max_le (h.lip x y X hh) (h'.lip x y X hh))

theorem inf (h : EdgeShape q H L F) (h' : EdgeShape q H L G) : EdgeShape q H L (F ⊓ G) where
  height_nonneg := h.height_nonneg
  one_le_lip := h.one_le_lip
  height x := inf_le_of_left_le (h.height x)
  lip x y X hh := (abs_min_sub_min_le_max ..).trans
    (max_le (h.lip x y X hh) (h'.lip x y X hh))

end EdgeShape

namespace Bound

theorem mono {A' H' L'} (h : Bound q A H L F) (hA : A ≤ A') (hH : H ≤ H') (hL : L ≤ L') :
    Bound q A' H' L' F := by
  exact ⟨h.toEdgeShape.mono hH hL, h.one_le.trans hA, fun x hx ↦ (h.region x hx).trans hA⟩

theorem zero (q : LieQuotient K) (hA : 1 ≤ A) (hH : 0 ≤ H) (hL : 1 ≤ L) :
    Bound q A H L 0 := ⟨EdgeShape.zero q hH hL, hA, by simp⟩

variable {G : Profile K} {H' : ℝ}

theorem smul (h : Bound q A H L F) (r : ℝ≥0) : Bound q A (r * H) L (r • F) :=
  ⟨h.toEdgeShape.smul r, h.one_le,
   fun x hx ↦ h.region x (pos_of_mul_pos_right hx r.coe_nonneg)⟩

theorem smul_le_one (h : Bound q A H L F) {r : ℝ≥0} (hr : r ≤ 1) :
    Bound q A H L (r • F) :=
  (h.smul r).mono le_rfl (mul_le_of_le_one_left h.height_nonneg hr) le_rfl

theorem add (h : Bound q A H L F) (h' : Bound q A H' L G) :
    Bound q A (H+H') L (F+G) := by
  refine ⟨h.toEdgeShape.add h'.toEdgeShape, h.one_le, fun x hx ↦ ?_⟩
  rcases (F.nonneg_apply x).eq_or_lt with he | he
  · rw [Profile.add_apply, ← he, zero_add] at hx
    exact h'.region x hx
  exact h.region x he

theorem sub (h : Bound q A H L F) (h' : Bound q A H' L G) :
    Bound q A (H+H') L (F-G) :=
  ⟨h.toEdgeShape.sub h'.toEdgeShape, h.one_le, fun x hx ↦
    h.region x (hx.trans_le (tsub_le_self (a := F) (b := G) x))⟩

theorem sup (h : Bound q A H L F) (h' : Bound q A H L G) :
    Bound q A H L (F ⊔ G) :=
  ⟨h.toEdgeShape.sup h'.toEdgeShape, h.one_le, fun x hx ↦
    (lt_sup_iff.mp hx).elim (h.region x) (h'.region x)⟩

theorem inf (h : Bound q A H L F) (h' : Bound q A H L G) :
    Bound q A H L (F ⊓ G) :=
  ⟨h.toEdgeShape.inf h'.toEdgeShape, h.one_le, fun x hx ↦ h.region x (hx.trans_le inf_le_left)⟩

theorem add_of_apart (h : Bound q A H L F) (h' : Bound q A H L G) (hd : F ⊓ G = 0) :
    Bound q A H L (F + G) := by
  have : F + G = F ⊔ G := by
    ext x
    have hz := congrArg (fun A : Profile K ↦ A x) hd
    simp only [Profile.inf_apply, Profile.zero_apply] at hz
    simpa [hz, add_zero] using (max_add_min (F x) (G x)).symm
  rw [this]
  exact h.sup h'

/-- Disjoint sum does not lose in height or variations. -/
theorem sum_apart {ι : Type*} (s : Finset ι) {f : ι → Profile K}
    (hA : 1 ≤ A) (hH : 0 ≤ H) (hL : 1 ≤ L) (hf : ∀ i ∈ s, Bound q A H L (f i))
    (hd : (s : Set ι).Pairwise fun i j ↦ f i ⊓ f j = 0) :
    Bound q A H L (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty]; exact .zero q hA hH hL
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi]
    apply (hf i (by simp)).add_of_apart
    · exact ih (fun j hj ↦ hf j (by simp [hj])) (hd.mono (by simp))
    ext x
    simp only [Profile.inf_apply, Profile.zero_apply]
    rcases ((f i).nonneg_apply x).eq_or_lt with he | he
    · rw [← he]
      exact inf_eq_left.mpr (Profile.nonneg ..)
    rw [Profile.sum_apply, Finset.sum_eq_zero]
    · exact inf_eq_right.mpr he.le
    intro j hj
    have hz := hd (show i ∈ (↑(insert i s) : Set ι) from by simp)
      (show j ∈ (↑(insert i s) : Set ι) from by simp [hj]) (by rintro rfl; contradiction)
    have hp := congrArg (fun g : Profile K ↦ g x) hz
    exact le_antisymm (le_of_not_gt fun hj' ↦ (lt_min he hj').ne' hp) ((f j).nonneg x)

end Bound

end OAI.NumberTheory.Langlands.BlochKato.TP
