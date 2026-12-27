module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Restrict.Body.Spec
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H2.Cut

/-!
# Charges measured by volumes
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Restrict.Body
open H2 CAT SharedCat P2

variable {X : Type} [CompleteLattice X] [MetricSpace X] [LengthLattice X]
variable {V : Type} {wt : V → ℝ}
variable (A : Body X wt)

variable (v : V) {t : ℝ}

theorem J_χ (ht : 0 ≤ t) {w : A.L v} (hw : 0 ≤ w) (hwt : w ≤ shift t 0) (x) :
    (A.R v).J (A.χ x) w = vol (A.red v t x ⊓ w) := by
  exact (A.R v).J_ind (A.χ_ind x) ht hw hwt

variable [CompleteSpace X] {z : Score X}

theorem charge₁_vol (ht : 0 ≤ t) (hz : 0 ≤ z) (hzt : z ≤ Score.const t) (x) :
    A.charge₁ v x z = vol (A.red v t x ⊓ A.spec v z) :=
  have h : z.L2 := Score.Bounded.l2 ⟨0,t,hz,hzt⟩
  A.J_χ v ht (A.spec_nonneg v h hz) (A.spec_le v h hzt) x

theorem charge₁_of_support (ht : 0 ≤ t) (hz : 0 ≤ z) (hzt : z ≤ Score.const t)
    {x} (hx : z.strict 0 ≤ x) : A.charge₁ v x z = z.trace := by
  have h : z.L2 := Score.Bounded.l2 ⟨0,t,hz,hzt⟩
  rw [A.charge₁_vol v ht hz hzt,
    inf_eq_right.mpr (A.spec_le_red v ht h hzt hx),A.vol_spec v h]

theorem charge₁_gap (ht : 0 ≤ t) (hz : 0 ≤ z) (hzt : z ≤ Score.const t) (x y) :
    A.charge₁ v x z - A.charge₁ v y z ≤ t * dirDist x y := by
  simp only [A.charge₁_vol v ht hz hzt]
  rw [← gap_sub_gap]
  exact (sub_le_self _ (gap_nonneg _ _)).trans
    ((gap_inf_le _ _ _).trans (A.gap_red v ht x y))

variable (S : Finset V)

theorem charge_of_support (ht : 0 ≤ t) (hz : 0 ≤ z) (hzt : z ≤ Score.const t)
    {x} (hx : z.strict 0 ≤ x) :
    A.charge S x z = (∑ v ∈ S, wt v) * z.trace := by
  simp only [charge,A.charge₁_of_support _ ht hz hzt hx, Finset.sum_mul]

theorem charge_gap (ht : 0 ≤ t) (hz : 0 ≤ z) (hzt : z ≤ Score.const t) (x y) :
    A.charge S x z - A.charge S y z ≤ (∑ v ∈ S, wt v) * t * dirDist x y := by
  unfold charge
  rw [← Finset.sum_sub_distrib, mul_assoc,Finset.sum_mul]
  exact Finset.sum_le_sum fun v _ => by
    rw [← mul_sub]
    exact mul_le_mul_of_nonneg_left (A.charge₁_gap v ht hz hzt x y) (A.ar.wt_pos v).le

theorem charge_mono (ht : 0 ≤ t) (hz : 0 ≤ z) (hzt : z ≤ Score.const t)
    {x y} (h : x ≤ y) : A.charge S x z ≤ A.charge S y z := by
  simpa [dirDist,h] using A.charge_gap S ht hz hzt x y

theorem charge_le (ht : 0 ≤ t) (hz : 0 ≤ z) (hzt : z ≤ Score.const t) (x) :
    A.charge S x z ≤ (∑ v ∈ S, wt v) * t * size x := by
  simpa [dirDist] using A.charge_gap S ht hz hzt x ⊥

theorem charge_lip (ht : 0 ≤ t) (hz : 0 ≤ z) (hzt : z ≤ Score.const t) (x y) :
    |A.charge S x z - A.charge S y z| ≤ (∑ v ∈ S, wt v) * t * dist x y := by
  have h := mul_nonneg (Finset.sum_nonneg (s := S) fun v _ => (A.ar.wt_pos v).le) ht
  rw [abs_sub_le_iff]
  constructor
  · exact (A.charge_gap S ht hz hzt x y).trans (mul_le_mul_of_nonneg_left (dirDist_le_dist ..) h)
  · rw [dist_comm]
    exact (A.charge_gap S ht hz hzt y x).trans (mul_le_mul_of_nonneg_left (dirDist_le_dist ..) h)

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Restrict.Body
