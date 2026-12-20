module

public import OAI.NumberTheory.BSD.C14.Dual.Mixed
public import OAI.NumberTheory.BSD.C14.Cost.Tensor
public import OAI.NumberTheory.BSD.C14.Cost.Fork
import OAI.NumberTheory.BSD.C14.Cost.Submod
import OAI.NumberTheory.RankCircuits.Cash
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Lift cost with sectors

Only need a direct decomposition that remains direct under specialization;
the blocks needn't be neutral or even rational!

Lift price of mixtures is submodular on families specializing with meets and
joins intact, as needed for the turned convexity. For detection we need
mixtures of more general cuts (rational, but not necessarily commuting
with specialization). Here `sectorPrice` adds a correction to pay the
specialization defect.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.C14
open ShaFiniteness Stage Obj HeckeWeil.AR
open scoped HeckeWeil.AR.DualLen

variable {A : AC} [A.Tensor] (v : A.Place) (t : ℝ) (Z B : A.Bundle)
  {ι : Type*} [Fintype ι] (b : Blocks Z.DCut ι)

def surcharge (X : ι → B.DCut) : ℝ :=
  2 * ∑ i, len (b.block i) * B.fee (X i)

def sectorPrice (X : ι → B.DCut) : ℝ :=
  liftPrice v t (Z ⊗ᵦ B) (Z.dmix B b X) + surcharge Z B b X / (t * (Z ⊗ᵦ B).rank)

variable {t} {X Y : ι → B.DCut}

theorem liftPrice_le_sectorPrice (ht : 0 ≤ t) (hn : B.Neutral)
    (hx : ∀ i, B.DGood (X i)) :
    liftPrice v t (Z ⊗ᵦ B) (Z.dmix B b X) ≤ sectorPrice v t Z B b X := by
  refine le_add_of_nonneg_right (div_nonneg (mul_nonneg (by norm_num)
    (Finset.sum_nonneg (fun i _ => mul_nonneg (DCut.len_nonneg _) (hn.fee_nonneg (hx i)))))
    (mul_nonneg ht (Z ⊗ᵦ B).rank_nonneg))

theorem sectorPrice_le (ht : 0 < t) (hz : 0 < Z.rank) (hb : 0 < B.rank)
    {K : ℝ} (h : ∀ i, B.fee (X i) ≤ K * B.rank) :
    sectorPrice v t Z B b X ≤ liftPrice v t (Z ⊗ᵦ B) (Z.dmix B b X) + 2 * K / t := by
  have e : ∑ i, len (b.block i) = Z.rank := b.mass.trans DCut.len_top
  have hs : ∑ i, len (b.block i) * B.fee (X i) ≤ Z.rank * (K * B.rank) := by
    rw [← e, Finset.sum_mul]
    exact Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (h i) (DCut.len_nonneg _)
  rw [sectorPrice, add_le_add_iff_left, AC.Bundle.rank_tens,
    div_mul_eq_div_div_swap, div_le_div_iff_of_pos_right ht]
  rw [div_le_iff₀ (mul_pos hz hb), surcharge]
  exact (mul_le_mul_of_nonneg_left hs (by norm_num : (0 : ℝ) ≤ 2)).trans_eq (by ring)

theorem sectorPrice_const_le [A.Conv] (hv : v.n = 1) (ht : 0 < t)
    (hz : 0 < Z.rank) (hb : 0 < B.rank) (hn : Z.Neutral)
    {U : B.DCut} (hU : B.DGood U) {K : ℝ} (h : B.fee U ≤ K * B.rank) :
    sectorPrice v t Z B b (fun _ => U) ≤ 4 * K / t := by
  refine (sectorPrice_le v Z B b ht hz hb (fun _ => h)).trans ?_
  rw [AC.Bundle.dmix_const, liftPrice_top_tens v hv ht.le hn hz]
  have h₁ : liftPrice v t B U ≤ 2 * K / t := by
    refine (liftPrice_le v ht.le hU).trans ?_
    rw [div_mul_eq_div_div_swap, div_le_div_iff_of_pos_right ht, div_le_iff₀ hb, mul_assoc]
    exact mul_le_mul_of_nonneg_left h (by norm_num)
  exact (add_le_add_left h₁ _).trans_eq (by ring)

private def crossDist (x y : ι → (v.RL t B).DCut) :=
  ∑ i, len (b.block i) * dist (x i) (y i)

variable (t)

private def tick (X : ι → B.DCut) (i : ι) := v.dspec t B (X i)

private theorem crosses (hv : v.n = 1) (hx : ∀ i, B.DGood (X i)) (hy : ∀ i, B.DGood (Y i)) :
    crossDist v Z B b (tick v t B (X ⊓ Y)) (tick v t B X ⊓ tick v t B Y) +
      crossDist v Z B b (tick v t B (X ⊔ Y)) (tick v t B X ⊔ tick v t B Y) ≤
    surcharge Z B b X + surcharge Z B b Y -
      (surcharge Z B b (X ⊓ Y) + surcharge Z B b (X ⊔ Y)) := by
  simp only [crossDist, surcharge, Finset.mul_sum, ← Finset.sum_add_distrib,
    ← Finset.sum_sub_distrib]
  apply Finset.sum_le_sum
  intro i _
  simp only [tick, Pi.inf_apply, Pi.sup_apply, ← mul_add, ← mul_sub]
  rw [mul_left_comm 2]
  exact mul_le_mul_of_nonneg_left (fee_pays_sort v t hv (hx i) (hy i)) (DCut.len_nonneg _)

private theorem price_sort (hv : v.n = 1) {t : ℝ} (ht : 0 ≤ t)
    (hx : ∀ i, B.DGood (X i)) (hy : ∀ i, B.DGood (Y i))
    (L : (ι → (v.RL t B).DCut) → ℝ)
    (comp : ∀ X', liftPrice v t (Z ⊗ᵦ B) (Z.dmix B b X') =
      L (tick v t B X') / (t * (Z ⊗ᵦ B).rank))
    (lip : ∀ x y, L x - L y ≤ crossDist v Z B b x y)
    (subm : ∀ x y, L (x ⊓ y) + L (x ⊔ y) ≤ L x + L y) :
    sectorPrice v t Z B b (X ⊓ Y) + sectorPrice v t Z B b (X ⊔ Y) ≤
      sectorPrice v t Z B b X + sectorPrice v t Z B b Y := by
  simp only [sectorPrice, comp, ← add_div]
  apply div_le_div_of_nonneg_right _ (mul_nonneg ht (Z ⊗ᵦ B).rank_nonneg)
  cash only [crosses v t Z B b hv hx hy,
    lip (tick v t B (X ⊓ Y)) (tick v t B X ⊓ tick v t B Y),
    lip (tick v t B (X ⊔ Y)) (tick v t B X ⊔ tick v t B Y),
    subm (tick v t B X) (tick v t B Y)]

variable [AC.BarePlace.EvalGap] [A.TorsionComplete] {t}

private theorem mi (hb : (⨆ i, v.dspec t Z (b.block i)) = ⊤)
    (x y : ι → (v.RL t B).DCut) :
    v.dmix t Z B b (x ⊓ y) = v.dmix t Z B b x ⊓ v.dmix t Z B b y :=
  v.dmix_inf t Z B b hb x y

private theorem ms (x y : ι → (v.RL t B).DCut) :
    v.dmix t Z B b (x ⊔ y) = v.dmix t Z B b x ⊔ v.dmix t Z B b y :=
  v.dmix_sup t Z B b x y

theorem sectorPrice_submod (hv : v.n = 1) (ht : 0 < t)
    (hb : (⨆ i, v.dspec t Z (b.block i)) = ⊤)
    (hx : ∀ i, B.DGood (X i)) (hy : ∀ i, B.DGood (Y i)) :
    sectorPrice v t Z B b (X ⊓ Y) + sectorPrice v t Z B b (X ⊔ Y) ≤
      sectorPrice v t Z B b X + sectorPrice v t Z B b Y := by
  apply price_sort v Z B b hv ht.le hx hy
    (fun x => liftQuote v t (Z ⊗ᵦ B) (v.dmix t Z B b x))
  · intro x
    rw [liftPrice, v.dspec_dmix t Z B b hb]; rfl
  · intro x y
    exact (liftQuote_sub_le ..).trans_eq (v.dist_dmix t Z B b hb x y)
  · intro x y
    rw [mi v Z B b hb, ms]
    exact liftQuote_submod _ _ hv ..

theorem liftPrice_dmix_submod (hv : v.n = 1) (ht : 0 < t)
    (hb : (⨆ i, v.dspec t Z (b.block i)) = ⊤)
    (h : ∀ i, Cost.ExactPair v t B (X i) (Y i)) :
    liftPrice v t (Z ⊗ᵦ B) (Z.dmix B b (X ⊓ Y)) +
      liftPrice v t (Z ⊗ᵦ B) (Z.dmix B b (X ⊔ Y)) ≤
    liftPrice v t (Z ⊗ᵦ B) (Z.dmix B b X) +
      liftPrice v t (Z ⊗ᵦ B) (Z.dmix B b Y) := by
  have ei : tick v t B (X ⊓ Y) = tick v t B X ⊓ tick v t B Y :=
    funext fun i => (h i).1
  have es : tick v t B (X ⊔ Y) = tick v t B X ⊔ tick v t B Y :=
    funext fun i => (h i).2
  have ed (x) : v.dspec t (Z ⊗ᵦ B) (Z.dmix B b x) =
      v.dmix t Z B b (tick v t B x) := v.dspec_dmix t Z B b hb x
  simp only [liftPrice, ed, ei, es, mi v Z B b hb, ms]
  exact liftCost_submod _ hv ht.le ..

end OAI.NumberTheory.BSD.C14
