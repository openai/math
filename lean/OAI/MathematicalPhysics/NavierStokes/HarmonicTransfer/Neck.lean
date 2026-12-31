module

public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Boundary
public import OAI.Analysis.AsymptoticField.SmoothSawtooth
public import OAI.Analysis.AsymptoticField.Offset
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.EmissionCurve.Surface
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.TFast
import OAI.Analysis.AsymptoticField.Param
import OAI.Analysis.AsymptoticField.JetScale
import OAI.Analysis.AsymptoticField.Ultrametric
import OAI.Analysis.AsymptoticField.ScalarLine

/-!
# The neck chart (Paper II A14)

Axial inversion: extend the correction to the identity, clipping its
input smoothly. This gives a global stretch, with symbolic error control
on steps of size `neck`. On ‖x‖ < neck it agrees with the axial
coordinate; thus its inverse furnishes the chart. Then we periodize,
using the stretch derivative in particular to extend the axial
Jacobian from the core (also `EmissionCurve.g` there; not to be confused
with the constant arclength metric factor `EmissionCurve.c`).
-/

open OAI.Analysis.AsymptoticField.SeparatedParameters
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

public noncomputable section

namespace HarmonicTransfer

open Analysis.AsymptoticField ThroughLayer Filter Set

/-! ## Global stretch and chart -/

namespace ThroughLayer.Neck

variable [Scale]

abbrev steps (a : ℝ) : Set 𝓡 := {d | ‖d‖ ≤ a}

theorem zero_mem_steps {a} (ha : 0 ≤ a) : (0 : 𝓡) ∈ steps a := norm_zero.trans_le ha

end ThroughLayer.Neck

namespace EmissionCurve

open ThroughLayer.Neck

private theorem minor : scalePowerNorm (-0.65) < 1 :=
  Real.exp_lt_one_iff.mpr (by norm_num [Ex.N])
private theorem one_le_neck : 1 ≤ neck := Real.one_le_exp (by norm_num [Ex.N])
private theorem neck_pos : 0 < neck := zero_lt_one.trans_le one_le_neck

variable [Scale]

private def clip : 𝓡 → 𝓡 := csaw (ns 0.16)
private theorem regular_clip : Regular clip := regular_csaw (cpowN_pos _)
private theorem jet_clip (x) : JetBound (steps neck) clip x neck := by
  simpa only [norm_cpowN, clip] using cjet_csaw (show 0 < ns 0.16 from cpowN_pos _) x

private theorem clip_eq {x} (h : ‖x‖ < neck) : clip x = x := by
  have hp : 0 < ns 0.16 := cpowN_pos _
  refine csaw_eq hp (col_abs_lt (by positivity) (h.trans_le ?_)).le
  tfast

variable [EmissionCurve]

private def d (x) := z (clip x) - clip x
private def stretch (x) := x + d x
private def rate := dirDerivWithin univ 1 stretch

/-- An extension of the local inverse of the axial coordinate. -/
def unz : 𝓡 → 𝓡 := Function.invFun stretch

private theorem stretch_eq {x} (hx : ‖x‖ < neck) : stretch x = z x := by
  rw [stretch, d, clip_eq hx, add_sub_cancel]

variable [Params] [Props]

private theorem jet_d (x) : JetBound (steps neck) d x (scalePowerNorm (-0.65)) :=
  (neck_z (jet_clip x).norm).comp (jet_clip x).map

private theorem jet_rate (x) :
    JetBound (steps neck) (fun y => rate y - 1) x (scalePowerNorm (-0.65)) :=
  ((jet_d x).cd (norm_one.trans_le one_le_neck)).congr
    (Eventually.of_forall fun y => by
      unfold rate stretch
      beta_reduce
      rw [RegularAt.id.cdr.dirDerivWithin_add (jet_d y).reg.cdr,
        dirDerivWithin_id uniqueDiffWithinAt_univ, add_sub_cancel_left])

private theorem close (x) : ‖rate x - 1‖ < 1 := (jet_rate x).norm.trans_lt minor

private theorem unit (x) : ‖rate x‖ = 1 := um_eq_one (close x)

private theorem stretched : ScalarLine.Road stretch rate := by
  have hr : Regular stretch := RegularOn.id.add ((regular_z.sub RegularOn.id).after regular_clip)
  refine ScalarLine.Line.road ⟨hr, fun x => hasDerivAt_dirDerivWithin hr.atPoint.diff⟩
    (fun x => col_pos zero_le_one ((close x).trans_eq norm_one.symm)) ?_
  intro x
  rw [stretch, add_sub_cancel_left]
  exact (jet_d x).norm.trans minor.le

theorem regular_unz : Regular unz := stretched.regular_inv

theorem unz_z {x} (hx : ‖x‖ < neck) : unz (z x) = x :=
  stretch_eq hx ▸ stretched.left x

private theorem map_unz (x) : PositiveOrderJetBound (steps neck) unz x (steps neck) :=
  stretched.jetNorm_inv_scale x neck_pos.le (by rw [unit, mul_one]) <|
    ((CJetOffset.id_box _ neck_pos.le).add_same
      ((jet_d _).mono (minor.le.trans one_le_neck)).toOffset).toMap

theorem unz_small (y) :
    JetBound (steps neck) (fun x => unz x - x) y (scalePowerNorm (-0.65)) :=
  ((jet_d _).comp (map_unz y)).neg.congr (Eventually.of_forall fun x =>
    sub_eq_iff_eq_add'.mpr (eq_sub_iff_add_eq.mpr (stretched.right x)))

theorem z_unz {y} (hy : ‖y‖ < neck) : z (unz y) = y := by
  have hx := um_pass_lt ((unz_small y).norm.trans_lt (minor.trans_le one_le_neck)) hy
  exact (stretch_eq hx).symm.trans (stretched.right y)

end EmissionCurve

/-! ## Periodic core -/

variable [Scale] [EmissionCurve]

theorem ThroughLayer.periodic_bar {E : Type} {E₀ : ℕ → Type} [Model E E₀]
    [NormedAddCommGroup E] [NormedSpace 𝓡 E] [ModelVectorSpace E E₀]
    {f : 𝓡 → E} (hf : NearlyInternal f) (hp : Function.Periodic f EmissionCurve.per) (x) :
    f (bar x) = f x := by
  obtain ⟨k, hk, e⟩ := cbar_eq_add EmissionCurve.per x
  rw [bar, e, periodic_cInt hf hp hk]

namespace EmissionCurve
variable [Params] [Props]

theorem r_bar (x) : r (bar x) = r x := periodic_bar regular_r.ni periodic_r _
theorem z_bar (x) : z (bar x) = z x := periodic_bar regular_z.ni periodic_z _
theorem nr_bar (x) : nr (bar x) = nr x := periodic_bar regular_nr.ni periodic_nr _
theorem nz_bar (x) : nz (bar x) = nz x := periodic_bar regular_nz.ni periodic_nz _

end EmissionCurve
namespace ThroughLayer.Core
variable {x : 𝓡}

theorem of_norm (h : ‖x‖ ≤ scalePowerNorm 0.105) : Core x := (norm_cbar_le ..).trans h

theorem neck (h : Core x) : ‖bar x‖ < EmissionCurve.neck := lt_of_le_of_lt h (by tfast)

omit [EmissionCurve] in
private theorem small : scalePowerNorm (-0.65) ≤ scalePowerNorm 0.105 := by tfast

variable [Params] [EmissionCurve.Props]

theorem of_unz (hy : ‖x‖ ≤ scalePowerNorm 0.105) : Core (EmissionCurve.unz x) :=
  of_norm (um_pass ((EmissionCurve.unz_small x).norm.trans small) hy)

theorem nr (h : Core x) : EmissionCurve.nr x = 1 :=
    (EmissionCurve.nr_bar _).symm.trans (EmissionCurve.neck_nr h.neck.le)
theorem nz (h : Core x) : EmissionCurve.nz x = 0 :=
    (EmissionCurve.nz_bar _).symm.trans (EmissionCurve.neck_nz h.neck.le)

theorem offset (h : Core x) : ‖1 - EmissionCurve.r x‖ ≤ scalePowerNorm (-0.65) := by
  rw [norm_sub_rev, ← EmissionCurve.r_bar]
  exact (EmissionCurve.neck_r h.neck.le).norm

theorem norm_r (h : Core x) : ‖EmissionCurve.r x‖ = 1 :=
  um_eq_one ((norm_sub_rev ..).trans_lt (h.offset.trans_lt EmissionCurve.minor))

theorem z_sub (h : Core x) : ‖EmissionCurve.z x - bar x‖ ≤ scalePowerNorm (-0.65) := by
  rw [← EmissionCurve.z_bar]
  exact (EmissionCurve.neck_z h.neck.le).norm

theorem z (h : Core x) : ‖EmissionCurve.z x‖ ≤ scalePowerNorm 0.105 :=
  um_pass (h.z_sub.trans small) h

theorem unz (h : Core x) : EmissionCurve.unz (EmissionCurve.z x) = bar x := by
  rw [← EmissionCurve.z_bar]
  exact EmissionCurve.unz_z h.neck

end ThroughLayer.Core

/-! ## Exporting metric coefficients

Pull stretch data along the periodic selector `unz ∘ z`, which sends the
core to its reference period.
-/

namespace ThroughLayer.Neck
open EmissionCurve

/-- Extension of the radial offset. -/
def shift (x) := r (clip (unz (z x))) - 1

/-- Extension of the axial derivative. -/
def jac (x) := rate (unz (z x))

variable [Params] [Props]

theorem periodic_shift (x) : shift (x + per) = shift x := by rw [shift, shift, periodic_z]
theorem periodic_jac (x) : jac (x + per) = jac x := by rw [jac, jac, periodic_z]

theorem shift_eq {x} (h : Core x) : shift x = r x - 1 := by
  rw [shift, h.unz, clip_eq h.neck, r_bar]

open Topology in
theorem jac_eq_dirDerivWithin {x} (h : Core x) : jac x = dirDerivWithin univ 1 z x := by
  have d : stretch =ᶠ[𝓝 (bar x)] z :=
    ((continuous_norm.continuousAt.eventually (gt_mem_nhds h.neck)).mono
      fun _ hy => stretch_eq hy)
  rw [jac, h.unz, rate, dirDerivWithin_congr_near d,
    periodic_bar symbol_z.dx.reg.ni symbol_z.dx.periodic]

theorem jac_eq {x} (h : Core x) : jac x = g x := by
  rw [g, h.nr, h.nz, zero_mul, one_mul, sub_zero, jac_eq_dirDerivWithin h]

theorem norm_jac (x) : ‖jac x‖ = 1 := unit _

theorem jac_ne (x) : jac x ≠ 0 := (stretched.pos _).ne'

theorem regular_shift : Regular shift :=
  (regular_r.after (regular_clip.after (regular_unz.after regular_z))).sub (.const 1)

theorem regular_jac : Regular jac :=
  stretched.regular_d.after (regular_unz.after regular_z)

theorem regular_recip : Regular fun x => (jac x)⁻¹ := regular_jac.inv fun x _ => jac_ne x

/-! ### Symbolic estimates -/

theorem unz_steps {a} (ha : 0 < a) (h : a ≤ neck) (x) :
    PositiveOrderJetBound (steps a) unz x (steps a) :=
  (map_unz x).narrow ha h (div_mul_cancel₀ _ neck_pos.ne').le

variable [FarApart]

theorem z_steps {a} (ha : 0 < a) (h : a ≤ neck) (x) :
    PositiveOrderJetBound (steps a) z x (steps a) :=
  (jet_z x).map.narrow ha (h.trans (by tfast))
    (div_mul_cancel₀ _ span_pos'.ne').le

private theorem selector (x) :
    PositiveOrderJetBound (steps neck) (fun y => unz (z y)) x (steps neck) :=
  (map_unz _).comp (z_steps neck_pos le_rfl x) (fun _ h _ k => um_add h k)

theorem shift_jet (x) : JetBound (steps neck) shift x (scalePowerNorm (-0.65)) :=
  ((neck_r (jet_clip _).norm).comp (jet_clip _).map).comp (selector x)

theorem jac_diff (x) : JetBound (steps neck) (fun y => jac y - 1) x (scalePowerNorm (-0.65)) :=
  (jet_rate _).comp (selector x)

theorem jac_jet (x) : JetBound (steps neck) jac x 1 :=
  (((jac_diff x).add (.const 1)).mono (max_le minor.le norm_one.le)).congr
    (Eventually.of_forall fun _ => (sub_add_cancel ..).symm)

theorem recip_jet (x) : JetBound (steps neck) (fun y => (jac y)⁻¹) x 1 := by
  simpa only [inv_one] using (jac_jet x).inv (jac_ne x) (norm_jac x).ge

theorem recip_diff (x) :
    JetBound (steps neck) (fun y => (jac y)⁻¹ - 1) x (scalePowerNorm (-0.65)) := by
  refine ((recip_jet x).mul_one_left (jac_diff x)).neg.congr ?_
  exact Eventually.of_forall fun y => by
    beta_reduce
    rw [mul_sub, inv_mul_cancel₀ (jac_ne y), mul_one, neg_sub]

end ThroughLayer.Neck

end HarmonicTransfer

end

end OAI.MathematicalPhysics.NavierStokes
