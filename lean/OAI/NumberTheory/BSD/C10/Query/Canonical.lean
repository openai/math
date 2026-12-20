module
public import OAI.NumberTheory.BSD.C10.Query.Fresh
public import OAI.NumberTheory.BSD.C10.Query.Matrix
import OAI.NumberTheory.BSD.C09.Quaternion.Schur

set_option autoImplicit false
open scoped Quaternion Matrix Matrix.Norms.Frobenius
open Filter Topology

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.C10.PConfig

variable {p : PConfig} {X : QHerm p.A}

theorem ok_grow_aug_iff (b : QCol p.A) (r : ℝ) :
    (p.grow .unit).OK (X.aug b r) ↔ p.OK X ∧ (X - p.floor)⁻¹.eval b < r - 1 := by
  have h : (p.grow .unit).floor = p.floor.aug 0 1 := by
    rw [floor_grow, QHerm.aug, QHerm.scalar_one]
  rw [OK, h, ← QHerm.aug_sub, sub_zero, QHerm.aug_pd_iff_left]
  rfl

def unitCov (p : PConfig) (X : QHerm p.A) (b : QCol p.A) : QHerm (p.A ⊕ Unit) :=
  X.aug b ((X - p.floor)⁻¹.eval b + 2)

theorem OK.unitCov (hX : p.OK X) (b : QCol p.A) :
    (p.grow .unit).OK (p.unitCov X b) := by
  rw [PConfig.unitCov, ok_grow_aug_iff]
  exact ⟨hX, by rw [add_sub_assoc, lt_add_iff_pos_right]; norm_num⟩


private theorem chartLip (A : Idx) (a d : ℝ) :
    ∃ K, LipschitzWith K fun z : QHerm A × QCol A × ℝ =>
      z.1.aug z.2.1 (d - z.2.2 / a) := by
  let L : QHerm A × QCol A × ℝ →ₗ[ℝ] QHerm (A ⊕ Unit) := {
    toFun z := z.1.aug z.2.1 (-(z.2.2 / a))
    map_add' z w := by
      dsimp
      rw [add_div, neg_add, QHerm.aug_add]
    map_smul' r z := by
      dsimp
      rw [mul_div_assoc, ← mul_neg, QHerm.aug_smul]
  }
  have eq (z : QHerm A × QCol A × ℝ) :
      z.1.aug z.2.1 (d - z.2.2 / a) = (0 : QHerm A).aug 0 d + L z := by
    change _ = _ + z.1.aug z.2.1 _
    rw [← QHerm.aug_add, zero_add, zero_add, sub_eq_add_neg]
  obtain ⟨K,hK⟩ : ∃ K, LipschitzWith K L := ⟨_, L.toContinuousLinearMap.lipschitzWith⟩
  refine ⟨K, LipschitzWith.of_dist_le_mul fun z w => ?_⟩
  rw [eq, eq, dist_add_left]
  exact hK.dist_le_mul z w

/-- Vary the test strike while keeping a shot diagonal fixed, by adjusting
variance at the fresh anchor. Any strike can be read on such a chart. -/
theorem locLip_of_charts
    (a : ℝ) (f : QHerm p.A × QCol p.A × ℝ → ℝ)
    (h : ∀ d : ℝ, 0 < d → ∃ g : QHerm (p.A ⊕ Unit) → ℝ,
      LocallyLipschitzOn {Y | (p.grow .unit).OK Y} g ∧
      ∀ (z : QHerm p.A × QCol p.A × ℝ),
        (p.grow .unit).OK (z.1.aug z.2.1 (d - z.2.2 / a)) →
        f z = g (z.1.aug z.2.1 (d - z.2.2 / a))) :
    LocallyLipschitzOn {z | p.OK z.1} f := by
  intro z hz
  obtain ⟨d, hd⟩ := exists_gt (max 0 (((z.1 - p.floor)⁻¹.eval z.2.1 + 1) + z.2.2 / a))
  obtain ⟨g,hg,hfg⟩ := h d ((le_max_left ..).trans_lt hd)
  let c (x : QHerm p.A × QCol p.A × ℝ) := x.1.aug x.2.1 (d - x.2.2 / a)
  have ok : (p.grow .unit).OK (c z) :=
    (ok_grow_aug_iff ..).mpr
      ⟨hz, lt_sub_iff_add_lt.mpr (lt_sub_iff_add_lt.mpr ((le_max_right ..).trans_lt hd))⟩
  obtain ⟨K,U,hU,hK⟩ := hg (x := c z) ok
  obtain ⟨L,hL⟩ : ∃ L, LipschitzWith L c := chartLip p.A a d
  have op : IsOpen {Y | (p.grow .unit).OK Y} :=
    QHerm.isOpen_pd.preimage (continuous_id.sub continuous_const)
  rw [op.nhdsWithin_eq ok] at hU
  have hv := (hL.continuous.tendsto z) (inter_mem hU (op.mem_nhds ok))
  refine ⟨K*L, _, mem_nhdsWithin_of_mem_nhds hv, LipschitzOnWith.of_dist_le_mul ?_⟩
  intro x hx y hy
  rw [hfg x hx.2, hfg y hy.2, NNReal.coe_mul, mul_assoc]
  exact (hK.dist_le_mul _ hx.1 _ hy.1).trans
    (mul_le_mul_of_nonneg_left (hL.dist_le_mul x y) K.coe_nonneg)

end OAI.NumberTheory.BSD.C10.PConfig
