module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed.HighAPI
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed.Request.PoleAPI
public import OAI.ArithmeticGeometry.Langlands.BranchAPI
import OAI.ArithmeticGeometry.Langlands.MovingLetterUntilt
import OAI.NumberTheory.Langlands.Witt.Untilt.UntiltClosed
import OAI.NumberTheory.Langlands.Tilt.TiltClosed
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed.Request.HighBound
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed.Hit

/-!
# Untilting, poles and high sampling
-/

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed

open ArithmeticGeometry.Langlands

open Request _root_.OAI.NumberTheory.Langlands.Witt AinfOrder
section

variable {p : ℕ} [Fact p.Prime] {F : GField}

theorem root_cpTeich {w : Tilt p (Cp p)} (h : ‖w‖ < 1) : IsRoot (cpTeich w) := by
  obtain ⟨r,hr,hr'⟩ := exists_between h
  obtain ⟨d,rfl⟩ := exists_pRad_eq p ((norm_nonneg w).trans_lt hr)
  have hd : 0 < d := (pRad_lt_pRad (p := p)).mp (by simpa using hr')
  obtain ⟨q,hq,hq'⟩ := exists_rat_btwn hd
  have hpos : 0 < q := by exact_mod_cast hq
  exact (thick_cpTeich hpos.le (hr.trans (pRad_strictAnti p hq')).le).isRoot hpos

theorem eval_cpTeich {U : Type*} [NormedField U] [IsUltrametricDist U]
    (s : SharpChart p U) (v w : unitBall (Tilt p (Cp p))) :
    ‖s.eval (cpTeich w - cpTeich v)‖ = ‖s.sharp v - s.sharp w‖ := by
  rw [cpTeich_coe,cpTeich_coe,map_sub,norm_sub_rev]; rfl

variable [BoxBranchAPI] {r : Request F} {ι : F →+* Cp p} {e : ℕ}

theorem poles (hl : r.At ι e) (w : unitBall (Tilt p (Cp p)))
    (hne : w.val ≠ 0) (hz : ‖w.val‖ < 1) (L : ℝ) :
    Nonempty (r.Poles ι w e L) := by
  have hy := root_cpTeich hz
  have m := hl.motionInfo hy
  obtain ⟨δ,hd,h⟩ := hy
  have he := Uniform.pos hl

  have pw := m.wittPrimitive he hd h
  let s : SharpChart p (Untilt pw) := ⟨Untilt.eval pw, Untilt.norm_eval_teichmuller pw⟩
  refine poles_of_chart s ?_ w hne hz he ?_ ?_ L
  · intro y hy
    obtain ⟨z,hz⟩ := Untilt.exists_eval_teichmuller pw ⟨y,hy⟩
    exact ⟨z,congrArg Subtype.val hz⟩
  · rw [Untilt.norm_p]
    obtain ⟨u,-,eq⟩ := m.primitive
    rw [eq,← WittVector.constantCoeff_apply,map_add,map_pow,map_mul]
    rw [WittVector.constantCoeff_apply,WittVector.constantCoeff_apply,WittVector.coeff_p_zero,
      zero_mul,add_zero]
    rw [cpTeich_coe]
    simp
  · intro v hv q
    have loc : r.Local ι := ⟨_,hl⟩
    rw [Close,eq_comm,← Close]
    rw [loc.close_iff (root_cpTeich hz) (root_cpTeich (w := v.val) hv), ← eval_cpTeich]
    exact m.motion_mem_untilt pw _ _

theorem retract (hl : r.At ι e) {δ : ℚ} (pos : 0 < δ) : r.Retract ι δ := by
  intro y hy q hq
  obtain ⟨z,hz,-,ha⟩ := (BoxBranchAPI.sheet hl 0).assoc_teich pos hy
  have cl : r.Close ι y (cpTeich z) q := by
    rw [cpTeich_coe]; exact slice_assoc ha
  by_cases h : z.val ≠ 0
  · exact ⟨_,h,hz,cl⟩
  let d := max δ q
  let w := (boxTilt p d).val
  have hw : ‖w‖ = pRad p d := by
    rw [show w = _ from boxTilt_val _ (pos.le.trans (le_max_left ..)), Tilt.norm_scale]
  refine ⟨w,norm_pos_iff.mp (hw.symm ▸ pRad_pos p _),
    hw.trans_le ((pRad_strictAnti p).antitone (Rat.cast_le.mpr (le_max_left ..))),
    cl.trans (r.close_of_thick ι (thick_cpTeich hq.le ?_) (thick_cpTeich hq.le ?_))⟩
  · simpa [not_ne_iff.mp h] using (pRad_nonneg p q)
  · exact hw.trans_le ((pRad_strictAnti p).antitone (Rat.cast_le.mpr (le_max_right ..)))

end

public theorem poleAPI [BoxBranchAPI] : PoleAPI :=
  ⟨fun hl hne hz ↦ poles hl ⟨_,hz.le⟩ hne hz⟩

public theorem highAPI [BoxBranchAPI] : HighAPI where
  high := by
    intro p _ F r ι loc c δ h hc hδ hh
    have := poleAPI
    obtain ⟨e,hl⟩ := loc
    exact Request.high (retract hl hδ) (hl.targets _) hc hδ hh

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed
