module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Packet.Sector.Sector
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.SlopeLaw.SlopeLaw
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Frequency

@[expose] public section
noncomputable section

/-!
Mass of a slab sector.
-/

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Packet.Sector

open MeasureTheory Set
open scoped RealInnerProductSpace

local instance : SFinite (Lam : Measure ℝ) := by rw [Lam_real]; infer_instance

lemma share_slab {e z : Axis} (hz : ⟪e.val,z.val⟫ = 0) (l r : ℝ) :
    (slab e z l r).share = SlopeLaw.law.real (Icc l r) := by
  let I : Band := default
  apply mul_left_cancel₀ I.len_pos.ne'
  rw [← share_formula,axis_slab]
  let f (q) := (horizontal e q, horizontal z q / |horizontal e q|)
  have eq : (slab e z l r).region ∩ horizontal e ⁻¹' I.range =
      f ⁻¹' (I.range ×ˢ Icc l r) := by
    ext q
    simp only [mem_inter_iff, mem_slab, mem_preimage, mem_prod, f]
    rw [and_comm]
    apply and_congr_right
    intro h
    rw [and_iff_right (I.pos.trans h.1),abs_of_pos (I.pos.trans h.1)]
  have M := (SlopeLaw.horizontal_mp hz).restrict_preimage
    (show MeasurableSet (I.range ×ˢ Icc l r) from measurableSet_Ioo.prod measurableSet_Icc)
  rw [eq]
  change (∫ q in _, (f q).1 ∂Lam) = _
  rw [← integral_map M.measurable.aemeasurable measurable_fst.aestronglyMeasurable,
    M.map_eq, ← Measure.prod_restrict]
  rw [integral_fun_fst (fun x : ℝ => x),integral_lam_len]
  simp [mul_comm]

lemma share_slab_le {e z : Axis} (hz : ⟪e.val,z.val⟫ = 0) {l r : ℝ} (lr : l ≤ r) :
    (slab e z l r).share ≤ (r-l)/2 := by
  rw [share_slab hz]
  exact SlopeLaw.mass_le lr

lemma share_slab_ge {e z : Axis} (hz : ⟪e.val,z.val⟫ = 0)
    {l r : ℝ} (lr : l ≤ r) (hl : -1 ≤ l) (hr : r ≤ 1) :
    (r-l)/16 ≤ (slab e z l r).share := by
  rw [share_slab hz,SlopeLaw.mass measurableSet_Icc]
  calc
    _ = ∫ _ in Icc l r, (1 : ℝ)/16 := by
      rw [setIntegral_const,Real.volume_real_Icc_of_le lr,smul_eq_mul]
      ring
    _ ≤ _ := by
      apply setIntegral_mono_on (continuous_const.integrableOn_Icc)
        SlopeLaw.density_integrable.integrableOn measurableSet_Icc
      intro x hx
      have h := SlopeLaw.root_pos x
      unfold SlopeLaw.density
      apply one_div_le_one_div_of_le (by positivity)
      have : SlopeLaw.root x ≤ 2 := by
        nlinarith [hl.trans hx.1,hx.2.trans hr,SlopeLaw.root_sq x]
      refine le_trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ h.le this _) (by norm_num)) ?_
      norm_num

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Packet.Sector
