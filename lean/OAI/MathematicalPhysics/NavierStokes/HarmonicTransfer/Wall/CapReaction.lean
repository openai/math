module

public import OAI.MathematicalPhysics.NavierStokes.Singularities.Assembly.Notation
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.SpinPadding.ApplyingPaddingEstimates
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.AxisymmetricTransportDesign
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.LayoutElasticDrive
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Tactic
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.OpVert
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.PropagatingRegionalPairEstimates
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.ElasticDrive.PadEstimate


open OAI.Analysis.AsymptoticField.AnalyticDisc
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

noncomputable section

open Analysis.AsymptoticField HarmonicTransfer.Packet Set
open scoped HarmonicTransfer.FastPack Pointwise

/-!
## The geometry required for cap bending

For Paper II A12 release: showing that the cap load is well
approximated by a bending model. Here are the hypotheses we need on
the cap strip shape.
-/

namespace HarmonicTransfer.Wall.Cap

open ElasticDrive.Pad Sharp
open Real (exp)
open ContinuousLinearMap (comp_apply)
open ContinuousLinearMap renaming map_sub → cl_sub, map_smul_of_tower → cl_smul

section

/-- Main slope and curvature budgets. -/
abbrev grade := hrad (-2.04)
abbrev arc := hrad (-3.04)

/-- Mean height budget. -/
abbrev height := hrad (-1.04)

variable [Scale]

/-- On the plateau we budget errors at this scale: a floor plus an allowance
in the center (e.g. to cover the dry swirl). -/
def budget (z : 𝓡) := max (hrad (-4.07)) (exp 1 * hrad (-4) / span z)

abbrev plateau (z : 𝓡) := ‖z‖ ≤ prad 0.1

section
variable {X : Type} [NormedAddCommGroup X] [NormedSpace 𝓡 X] [Frame X] {z : 𝓡}

theorem near_patch (hz : ‖z‖ ≤ prad 0.1) : ZPatch z ⊆ (Farᶜ : Set X) := by
  intro x hr
  exact not_lt_of_ge ((mem_zPatch.mp hr).norm_le (by tfast) hz)

theorem far_patch (hz : prad 0.1 < ‖z‖) : ZPatch z ⊆ (Far : Set X) := by
  intro x hr
  change _ < ‖Frame.z x‖
  rw [(mem_zPatch.mp hr).norm (lt_trans (by tfast) hz)]
  exact hz
end

variable [Challenge]

/-- Duo bound (two prices) on the z patch. -/
abbrev DAt (z : 𝓡) (f : Duo Qpkt) (c d : ℝ) := DBnd (ZPatch z) f c d

/-- Duo bound (single price) on the z patch. -/
abbrev AtZ (z : 𝓡) (f : Duo Qpkt) (c : ℝ) := DAt z f c c

abbrev allowance (z : 𝓡) := shape (exp 1 * height) grade z

/-- Single price Duo bound. -/
abbrev Price (f : Duo Qpkt) (c : ℝ) := DBnd univ f c c

/-- Geometry of the surface: globally the axial slope has good Duo
control; on a patch the dry slopes have a price that captures both the
global bound and wake decay. -/
structure Paint (Y : Duo Qpkt) : Prop where
  axial : Price (fun w => dz (Y w)) grade
  z (z) : Local (dz (Y .dry)) z (allowance z)
  a (z) : Local (da (Y .dry)) z (allowance z)
  s (z) : Local (ds (Y .dry)) z (allowance z)

/-- Good curvature approximation on the plateau. -/
structure Coat (Y χ : Duo Qpkt) : Prop extends Paint Y where
  target (z) : AtZ z χ arc
  error {z} : plateau z → AtZ z (fun w => dz (dz (Y w)) - 2 * Y w * χ w) (budget z)

end

/-!
## Load against bending model

The Sharp estimates capture how much horizontal velocity and density
can change during a cap passage. Here we use the result to pick out the
leading part of the radial load. We only need this calculation on the
plateau (on Far even the *entire* load is tiny).
-/

section

variable [Scale] [Challenge]

structure Ride (Y χ : Duo Qpkt) (r : Duo Run) : Prop where
  coat : Coat Y χ
  ad : Admissible Y r
  edge : SpinPadding.Applied.CapEdge Y r

abbrev fare := exp 25 * grade
abbrev mass (z : 𝓡) := exp 40 * max (exp 1 * height) (grade * span z)

variable {Y χ : Duo Qpkt} {r : Duo Run} {z : 𝓡}

namespace Ride

variable (h : Ride Y χ r)
include h

theorem swirl (z) :
    Bnd .narrow (ZPatch z) (r .dry).v (exp 1 * hrad (-4) / span z) := by
  rcases le_or_gt ‖z‖ ‖B‖ with hz | hz
  · exact ⟨h.ad.dry.v.macro, (h.edge.v.restrict (subset_univ _)).mono (by cost_le [hz])⟩
  · exact (h.ad.dry.no_swirl hz).le (by cost_le)

theorem accurate : Accuracy Y r (exp 1 * height) grade := h.ad.accuracy fun z =>
  ⟨h.coat.z z, h.coat.a z, h.coat.s z, ((h.swirl z).le (by cost_le)).bound,
   (h.edge.forces z).le (by cost_le), by cost_le, by cost_le⟩

theorem grade_a (z) :
    DAt z (fun w => da (Y w)) grade (exp 5) :=
  let ha := h.ad.area.da.loc (ZPatch z)
  ha.sharpen ⟨ha.dry.macro, (h.coat.a z).mono (by cost_le)⟩ (by tfast)

theorem v (z) : DAt z (vr r) (budget z) fare :=
  (h.accurate.v.loc _).sharpen ((h.swirl z).le (le_max_right ..)) (by cost_le)

variable (he : plateau z)
include he

theorem u : AtZ z (fun w => ur r w - Q) fare := by
  have hu := (h.accurate.u.sub (.const free)).loc (ZPatch z)
  refine DBnd.of_diff ⟨hu.dry.macro, ?_⟩ (hu.diff.le (by tfast)) (by tfast)
  exact (h.edge.u.restrict (near_patch he)).mono (by cost_le)

theorem m : DAt z (fun w => mr r w - 1) (hrad (-4)) (mass z) := by
  have hm := (h.accurate.m z).sub .one
  exact DBnd.of_diff ⟨hm.dry.macro, h.edge.m.restrict (near_patch he)⟩
    (hm.diff.le (by cost_le)) (by cost_le)

omit h he in
/-- Error in replacing material derivative by free axial derivative. -/
theorem advect (r : Duo Run) (f : Duo Qpkt) :
    (fun w => path r f w - Q * dz (f w)) =
      (fun w => ds (f w) + (ur r w - Q) * dz (f w) + vr r w * da (f w)) := by
  apply funext
  intro w
  rw [sub_mul, ← add_sub_assoc, sub_add_eq_add_sub]
  rfl

theorem first_error :
    AtZ z (fun w => path r Y w - Q * dz (Y w)) (exp 5 * budget z) := by
  rw [advect]
  have hz := h.coat.axial.loc (ZPatch z)
  exact ((((h.ad.area.dt.smul P⁻¹).loc _).add ((h.u he).mul hz)).add
    ((h.v z).mul (h.grade_a z))).le (by cost_le) (by cost_le)

theorem first : AtZ z (path r Y) grade := by
  have hq := (DBnd.const (free.loc _)).mul (h.coat.axial.loc (ZPatch z))
  rw [← show _ = path r Y from funext fun w => sub_add_cancel (path r Y w) (Q * dz (Y w))]
  exact ((h.first_error he).add hq).le (by cost_le) (by cost_le)

theorem second_error :
    AtZ z (fun w => path r (path r Y) w - Q * dz (path r Y w)) (budget z) := by
  rw [advect]
  have hp := h.first he
  exact (((hp.dt.smul P⁻¹).add ((h.u he).mul hp.dz)).add ((h.v z).mul hp.da)).le
    (by cost_le) (by cost_le)

omit h [Challenge] he in
theorem radial_algebra {X : Type} {X₀ : ℕ → Type}
    [Model X X₀] [NormedAddCommGroup X] [NormedSpace 𝓡 X] [Frame X] {b : Tile X}
    (L F Y x q v : Packet b) (hq : dz q = 0) (i) (hi : 2 * Y * i = 1) :
    L * i - (F * i) ^ 2 - v ^ 2 - q * (q * x) =
      (L - q * dz F + q * (dz (F - q * dz Y) + q * (dz (dz Y) - 2 * Y * x))) * i -
      (F * i) ^ 2 - v ^ 2 := by
  rw [map_sub, dz, pd_mul, show pd Frame.ez q = 0 from hq]
  linear_combination q * q * x * hi

theorem radial_error :
    AtZ z (fun w => rr Y r w - Q * (Q * χ w)) (exp 20 * budget z) := by
  have hi := h.ad.recip.loc (ZPatch z)
  have hq := DBnd.const (free.loc (ZPatch z))
  have ht := (h.first_error he).dz.add (hq.mul (h.coat.error he))
  have hm := ((h.second_error he).add (hq.mul ht)).mul hi
  have heq w := radial_algebra (path r (path r Y) w) (path r Y w)
    (Y w) (χ w) Q (vr r w) profile_Q.dz _
    (Ring.mul_inverse_cancel _ (near_unit (h.ad.near w)))
  rw [show (fun w => rr Y r w - Q * (Q * χ w)) = _ from funext heq]
  exact ((hm.sub ((h.first he).mul hi).square).sub (h.v z).square).le
    (by cost_le) (by cost_le)

theorem radial : AtZ z (rr Y r) arc := by
  have hq := DBnd.const (free.loc (ZPatch z))
  rw [← show _ = rr Y r from funext fun w => sub_add_cancel (rr Y r w) (Q * (Q * χ w))]
  exact ((h.radial_error he).add (hq.mul (hq.mul (h.coat.target z)))).le
    (by cost_le) (by cost_le)

theorem estimate :
    AtZ z (fun w => load Y r w - Q * (Q * χ w)) (exp 20 * budget z) := by
  -- Use also the price with wake decay: mass mismatch may grow like span.
  have hh := (h.radial he).min (h.accurate.rr z)
  have hid (b c d : Qpkt) : b * c - d = (b - 1) * c + (c - d) := by
    rw [sub_mul, one_mul, ← add_sub_assoc, sub_add_cancel]
  rw [show (fun w => load Y r w - Q * (Q * χ w)) =
      _ from funext fun w => hid (mr r w) (rr Y r w) (Q * (Q * χ w))]
  exact (((h.m he).mul hh).add (h.radial_error he)).le
    (by cost_le (atoms := [span z]) [span_low z])
    (by cost_le (atoms := [span z]) [span_low z])

omit he in
theorem estimate_far (hz : prad 0.1 < ‖z‖) :
    AtZ z (load Y r) (prad (-0.09)) :=
  ((h.accurate.m z).mul (h.accurate.rr z)).le (by cost_le [hz]) (by cost_le [hz])

end Ride

end

/-!
## Curvature and area compensation

The wall pattern aims at a surface `Y` of the form

    m + p + s + p s / m

on the plateau, with background constant `m`, mean variation
`p` and pane variation `s`. This multiplicative compensation
cancels the curvature-pressure cross term involving p'' s.
Here we check this yields the cap shape requirements.
-/

section

variable [Scale] [Challenge] {f g : Duo Qpkt}

theorem Paint.add (hf : Paint f) (hg : Paint g) : Paint (fun w => f w + g w) where
  axial := by simpa only [map_add, max_self] using hf.axial.add hg.axial
  z z := by rw [map_add]; exact (hf.z z).add_same (hg.z z)
  a z := by rw [map_add]; exact (hf.a z).add_same (hg.a z)
  s z := by rw [ds, map_add, smul_add]; exact (hf.s z).add_same (hg.s z)

theorem Paint.of_dry (hf : Bnd .narrow univ (f .dry) height)
    (hz : Price (fun w => dz (f w)) grade)
    (ha : Bnd .narrow univ (da (f .dry)) grade) : Paint f where
  axial := hz
  z z := (((hf.loc _).dz_dry.min (hz.dry.loc _)).le (by cost_le)).bound
  a z := (((hf.loc _).da_dry.min (ha.loc _)).le (by cost_le)).bound
  s z := (((hf.loc _).ds_dry.min ((hf.loc _).dt.smul _)).le (by cost_le)).bound

theorem Paint.faint_a (hf : Paint f) : Bound (da (f .dry)) grade :=
  fun x hx _ => ((hf.a (Frame.z x)).mono (by cost_le)) x hx (mem_zPatch_self x)

theorem Paint.capSlope (hf : Paint f) (hg : Paint g) :
    SpinPadding.Applied.CapSlope (f .dry - g .dry) := by
  constructor
  · rw [map_sub]
    exact (hf.axial.dry.bound.sub_same hg.axial.dry.bound).mono (by cost_le)
  · rw [map_sub]
    exact (hf.faint_a.sub_same hg.faint_a).mono (by cost_le)

theorem Paint.tiny (hf : Price f (prad (-0.09))) : Paint f :=
  .of_dry (hf.dry.le (by tfast)) (hf.dz.le (by tfast) (by tfast)) (hf.dry.da.le (by tfast))

/-- Seam shape data (except the background part). -/
structure Contour (p s : Duo Qpkt) : Prop where
  mean : Price p height
  mean_a : da (p .dry) = 0
  mean_z : Price (fun w => dz (p w)) grade
  mean_zz : Price (fun w => dz (dz (p w))) arc
  pane : DBnd univ s (hrad (-3.97)) (hrad (-0.04))
  pane_z : Price (fun w => dz (s w)) grade
  pane_zz : Price (fun w => dz (dz (s w))) arc

/-- Tapered background. -/
structure Ground (m : 𝓡) (β : Duo Qpkt) : Prop where
  paint : Paint β
  plateau (z) : ‖z‖ ≤ prad 0.1 → AtZ z (fun w => β w - m • 1) (prad (-0.09))

def mix (m : 𝓡) (p s : Duo Qpkt) : Duo Qpkt :=
  fun w => m⁻¹ • (p w * s w)

def surface (m : 𝓡) (p s β : Duo Qpkt) : Duo Qpkt :=
  fun w => β w + (p w + (s w + mix m p s w))

def curve (m : 𝓡) (p s : Duo Qpkt) : Duo Qpkt :=
  fun w => (2 * m)⁻¹ • (dz (dz (p w)) + dz (dz (s w)))

variable {m : 𝓡} {p s β : Duo Qpkt}

theorem Ground.add (h : Ground m β) (hf : Price f (prad (-0.09))) :
    Ground m (fun w => β w + f w) where
  paint := h.paint.add (.tiny hf)
  plateau z hz := by
    simp only [← sub_add_eq_add_sub]
    simpa only [max_self] using (h.plateau z hz).add (hf.loc _)

theorem scale_inv (hm : ‖m‖ = 1)
    {R c d} (hf : DBnd R f c d) :
    DBnd R (fun w => m⁻¹ • f w) c d := by
  simpa only [norm_inv, hm, inv_one, one_mul] using hf.smul m⁻¹

namespace Contour

variable (h : Contour p s)
include h

theorem mean_paint : Paint p :=
  .of_dry h.mean.dry h.mean_z (by rw [h.mean_a]; exact Bnd.zero.le (by tfast))

theorem pane_paint : Paint s :=
  .of_dry (h.pane.dry.le (by tfast)) h.pane_z (h.pane.dry.da.le (by tfast))

-- Twice differentiate on the patch; this gives decay toward the exterior.
theorem self_cost (z) :
    AtZ z (fun w => s w * dz (dz (s w))) (budget z) :=
  let hp := h.pane.loc (ZPatch z)
  (hp.mul hp.dz.dz_patch).le (by cost_le) (by cost_le)

variable (hm : ‖m‖ = 1)
include hm

theorem mix_cost : DBnd univ (mix m p s) (hrad (-5)) height :=
  scale_inv hm ((h.mean.mul h.pane).le (by tfast) (by tfast))

theorem mix_z : Price (fun w => dz (mix m p s w)) grade := by
  have hid w : dz (mix m p s w) =
      m⁻¹ • (dz (p w) * s w + p w * dz (s w)) := by
    rw [mix, cl_smul, dz, pd_mul]
  rw [funext hid]
  exact scale_inv hm (((h.mean_z.mul h.pane).add
    (h.mean.mul h.pane_z)).le (by tfast) (by tfast))

theorem mix_paint : Paint (mix m p s) :=
  .of_dry ((h.mix_cost hm).dry.le (by tfast)) (h.mix_z hm)
    ((h.mix_cost hm).dry.da.le (by tfast))

theorem curve_cost : Price (curve m p s) arc := by
  refine scale_inv ?_ ((h.mean_zz.add h.pane_zz).le (by tfast) (by tfast))
  rw [norm_mul, hm, mul_one]
  tfast

end Contour

section
variable {X : Type} {X₀ : ℕ → Type} [Model X X₀] [NormedAddCommGroup X]
  [NormedSpace 𝓡 X] [Frame X] {b : Tile X}

omit [Challenge] in
/-- The area compensation cancels pressure curvature cross terms. -/
theorem cancellation (hm : ‖m‖ = 1) (β p s : Packet b) :
    let y := β + (p + (s + m⁻¹ • (p * s)))
    let d := β - m • 1
    let l := dz (dz p) + dz (dz s)
    dz (dz y) - 2 * y * ((2 * m)⁻¹ • l) =
      dz (dz d) + m⁻¹ • ((2 * (dz p * dz s) -
        (p * dz (dz p) + s * dz (dz s))) - (d + m⁻¹ • (p * s)) * l) := by
  intro y d l
  have h₂ : 2 * ((2 * m)⁻¹ • l) = m⁻¹ • l := by
    rw [two_mul, ← two_smul 𝓡, smul_smul, mul_inv, mul_inv_cancel_left₀ (by norm_num)]
  rw [mul_comm 2 y, mul_assoc, h₂]
  have hn : m ≠ 0 := norm_pos_iff.mp (by rw [hm]; exact one_pos)
  have hr : 1 = algebraMap 𝓡 (Packet b) m * algebraMap 𝓡 (Packet b) m⁻¹ := by
    rw [← map_mul, mul_inv_cancel₀ hn, map_one]
  dsimp only [y, d, l]
  simp only [map_add, map_sub, cl_smul, dz, pd_one, pd_mul, smul_zero, sub_zero]
  simp only [Algebra.smul_def]
  linear_combination (dz (dz p) + dz (dz s)) * hr

end

theorem Contour.coat (h : Contour p s) (hm : ‖m‖ = 1) (hg : Ground m β) :
    Coat (surface m p s β) (curve m p s) where
  toPaint := hg.paint.add (h.mean_paint.add (h.pane_paint.add (h.mix_paint hm)))
  target _ := (h.curve_cost hm).loc _
  error {z} he := by
    have hd := hg.plateau z he
    have h₁ := ((h.mean.mul h.mean_zz).loc _).add (h.self_cost z)
    have h₂ := ((h.mean_z.mul h.pane_z).loc _).twice.sub h₁
    have h₃ := (hd.add ((h.mix_cost hm).loc _)).mul ((h.mean_zz.add h.pane_zz).loc _)
    rw [show (fun w => dz (dz (surface m p s β w)) -
        2 * surface m p s β w * curve m p s w) =
      _ from funext fun w => cancellation hm (β w) (p w) (s w)]
    exact (hd.dz.dz.add (scale_inv hm (h₂.sub h₃))).le
      (by cost_le) (by cost_le)

end

/-!
## Mounting the wall pattern

Here we put the estimates for the compensated surface in the
actual cap strip of a release trial.
-/

section

variable [Scale]

-- Lift through both slab variables.
abbrev across : Skt →L[𝓒] Qpkt := liftQ.comp liftY

theorem vertical : Vert across := vert_liftQ.comp vert_liftY

variable [KPop] [DPop]

/-- Target curvature for the cap entering pressure. -/
def goal (x : Skt) : Skt := (2 * MW)⁻¹ • dz (dz (red x))

omit [KPop] [DPop] in
theorem split (x : Skt) : red x = w0 x + pane x := by
  rw [w0, ← pane_red x, mean_add_pane]

/-- Displacement for compensated potential: mean plus fractionally adjusted pane. -/
theorem red_compensated (x : Skt) :
    red (compensated x) = w0 x + (pane x + MW⁻¹ • (w0 x * pane x)) := by
  have h : red (w0 x * pane x) = w0 x * pane x := by
    obtain ⟨y, hy⟩ := exists_da x
    have d : da (w0 x * y) = w0 x * pane x := by
      rw [da_mul, hy, w0, da_mean, zero_mul, zero_add]
    rw [← d, red_da]
  rw [compensated, map_add, LinearMapClass.map_smul_of_tower, h, ← add_assoc,
    ← split]

variable [Challenge]

def beam (x : Duo Skt) : Duo Qpkt := fun w => across (w0 (x w))
def stripe (x : Duo Skt) : Duo Qpkt := fun w => across (pane (x w))

theorem goal_curve (x) :
    (fun w => across (goal (x w))) = curve MW (beam x) (stripe x) := by
  refine funext fun w => ?_
  rw [goal, split, map_add, map_add, cl_smul, vertical.map_add,
    vertical.dz, vertical.dz, vertical.dz, vertical.dz]
  rfl

variable {x : Duo Skt}

theorem contour (h : Predicted x) : Contour (beam x) (stripe x) where
  mean := (vertical.fits h.m0).dbnd
  mean_a := by rw [beam, ← vertical.da, w0, da_mean, vertical.map_zero]
  mean_z := by
    simpa only [beam, vertical.dz] using (vertical.fits h.m1).dbnd
  mean_zz := by
    simpa only [beam, vertical.dz] using (vertical.fits h.m2).dbnd
  pane := by
    have ht := (vertical.fits h.size.pane).dbnd
    exact ht.sharpen ⟨ht.dry.macro, vertical.wOver h.paneDry⟩ (by tfast)
  pane_z := by
    simpa only [stripe, vertical.dz] using (vertical.fits h.pane1).dbnd
  pane_zz := by
    simpa only [stripe, vertical.dz] using ((vertical.fits h.pane2).mono (by tfast)).dbnd

variable {s : Duo Scene}

theorem mount_area (h : Pattern s x) (w) :
    across ((s w).doY) = beam x w + (stripe x w + mix MW (beam x) (stripe x) w) := by
  rw [Scene.doY, h.wall w, red_compensated, vertical.map_add, vertical.map_add,
    cl_smul, across]
  simp only [comp_apply, liftY_mul]
  rw [liftQ_mul]
  rfl

variable [AxisymmetricTransport] [BedEst]

omit [KPop] [DPop] in
theorem bed_paint : Paint (fun _ => AxisymmetricTransport.Y .cap .pad) := by
  have hy := (BedEst.base_Y .cap .pad).toBase
  have hz := hy.dz.pale (w := .narrow) (BedEst.norm_dz_Y ..)
  have ht := hy.dt.pale (w := .narrow) (BedEst.norm_dt_Y ..)
  refine ⟨(DBnd.const hz.bnd).le (by tfast) (by tfast),
    fun z => ((hz.bnd.loc _).le (by cost_le)).bound, ?_,
    fun z => (((ht.bnd.smul _).loc _).le (by cost_le)).bound⟩
  intro z
  rw [hy.sole.da_eq]
  exact WOver.zero.mono (by cost_le)

variable [Layout] [PadPop] [BedProfile]

omit [BedEst] in
theorem bed_plain {x : HamiltonJacobi.StripPoint} (hx : x ∈ qSlab.dom) (hr : x ∈ Farᶜ) :
    ‖(AxisymmetricTransport.Y .cap .pad - MW • (1 : Qpkt)) 0 x‖ ≤ prad (-0.09) := by
  have he := BedProfile.Y_approx .cap .pad hx
  have hz : ‖Frame.z x‖ ≤ prad 0.1 := not_lt.mp hr
  rw [AxisymmetricTransport.level, sail_eq_one (hz.trans_lt (by tfast)), mul_one] at he
  rw [Pack.sub_apply, Pack.smul_apply, Pack.one_apply, ite_eq_left rfl,
    TrigonometricField.sub_apply, TrigonometricField.smul_apply,
      TrigonometricField.one_apply, Algebra.smul_def, mul_one]
  exact he.trans (by tfast)

theorem bed_ground : Ground MW (fun _ => AxisymmetricTransport.Y .cap .pad) where
  paint := bed_paint
  plateau z hz := by
    have hb := (BedEst.base_Y .cap .pad).toBase.sub (Base.one.smul MW)
    exact (DBnd.const ⟨hb.macro _, fun _ hx hr =>
      hb.sole.wAt (bed_plain hx (near_patch hz hr))⟩).le le_rfl (by tfast)

variable [BankPopBounds]

theorem coat (h : Pattern s x) (hr : Running s)
    {Y : Duo Qpkt} (he : Fits (fun w => Y w - (s w).Ybase .cap .pad) (exp (-1e31))) :
    Coat Y (fun w => across (goal (x w))) := by
  have hb := (vert_liftQ.fits ((vert_uppY .cap).fits hr.cap_n)).dbnd.neg.add he.dbnd
  have hg := bed_ground.add (hb.le (by tfast) (by tfast))
  have hc := (contour h.toPredicted).coat BankPopBounds.norm_MW hg
  rw [goal_curve]
  refine (congrArg (Coat · _) ?_).mp hc
  refine funext fun w => ?_
  rw [surface, ← mount_area h, Scene.Ybase, Scene.dY, cl_sub]
  simp only [across, comp_apply]
  abel

end

/-!
## Collecting the cap pressure reaction

The pad load in normalized units is integrated against the pad
population times P², then reduced. With the bending model for the
load, this matches the bending term in column inversion thanks to
the speed second moment. This reasoning applies locally (patch
estimates survive reduction and vertical integrations), giving
the needed two levels of accuracy. We also handle the far zone
using decay.
-/

section

variable [Scale]

section
variable [Challenge] {X : Type} {X₀ : ℕ → Type}
  [Model X X₀] [NormedAddCommGroup X] [NormedSpace 𝓡 X] [Frame X] {b : Tile X}
  {f : Duo (Packet b)}

abbrev CapProfile (f : Duo (Packet b)) :=
  Profile f (hrad 0.015) (hrad (-0.055)) (prad (-0.025))

theorem cap_profile (hg : ∀ w : World, Good w.width (f w))
    (near : ∀ {z}, plateau z → DO f (ZPatch z) (‖S‖ * (exp 20 * budget z)))
    (far : ∀ {z}, prad 0.1 < ‖z‖ → DO f (ZPatch z) (prad (-0.025))) :
    CapProfile f where
  fits := by
    refine ⟨DWOver.gather (fun x _ => ?_), hg⟩
    rcases lt_or_ge (prad 0.1) ‖Frame.z x‖ with hz | hz
    · exact (far hz).le (by tfast)
    · exact (near hz).le (by cost_le)
  mid := by
    refine DWOver.gather fun x hx => ?_
    rcases lt_or_ge (prad 0.1) ‖Frame.z x‖ with hz | hz
    · exact (far hz).le (by tfast)
    · have hm : hrad 0.25 < ‖Frame.z x‖ := hx
      exact (near hz).le (by cost_le [hm])
  far := DWOver.gather fun _ hx => far hx

end

theorem red_at [Challenge] {z c} {f : Duo Qpkt} (hf : AtZ z f c) :
    DO (fun w => red (f w)) (ZPatch z) c where
  all w := (hf.all w).bound.red (hf.all w).macro.z
  diff := by rw [duoDiff_mapC]; exact hf.diff.bound.red hf.diff.macro.z

variable [LayoutPkt]

def energy : Qpkt := (P ^ 2) • popQ .cap .pad

def collect (f : Qpkt) : Ypk := red (intQ (energy * f))

theorem collect_sub (f g) : collect (f - g) = collect f - collect g := by
  unfold collect
  rw [mul_sub, cl_sub, cl_sub]

variable [Layout] [KPop] [DPop] [PadPop] [LayoutPktLaw]

theorem energy_cost : Bnd .narrow univ energy ‖S‖ :=
  (((LayoutPktLaw.pop_base _ _).toBase.pale
    (LayoutPktLaw.pop_pad_norm _)).bnd.smul _).le (by tfast)

theorem collect_at [Challenge] {f z c} (hf : AtZ z f c) :
    DO (fun w => collect (f w)) (ZPatch z) (‖S‖ * c) := by
  have he := energy_cost.loc (ZPatch z)
  have he' : AtZ z (fun _ => energy) ‖S‖ :=
    (DBnd.const he).le le_rfl (norm_nonneg _)
  simp only [collect, ← vert_intQ.red]
  refine vert_intQ.dWOver_local (red_at ((he'.mul hf).le le_rfl (max_self _).le)) ?_
  intro x y _ hz hy
  rw [mem_zPatch, hz]
  exact hy

theorem energy_eq : energy = S • wt := by
  have h : energyPkt .cap = S • (1 : Ypk) := by
    classical
    apply (LayoutPktLaw.energy_base _).sole.ext (Sole.one.smul _)
    ext x hx
    rw [LayoutPktLaw.energy_apply _ hx, padEnergy, Pack.smul_apply, Pack.one_apply,
      ite_eq_left rfl, TrigonometricField.smul_apply,
        TrigonometricField.one_apply, Algebra.smul_def, mul_one]
  rw [energy, LayoutPktLaw.pop_pad, smul_inv_smul₀ (by tfast), h, cl_smul,
      liftQ_one, smul_mul_assoc, one_mul]

variable [PadPopBounds]

theorem bend_eq (x) :
    liftY (bend x) = collect (Q * (Q * across (goal x))) := by
  rw [collect, across, comp_apply, energy_eq, smul_mul_assoc, cl_smul, wt_int, cl_smul,
    ← vert_liftY.red, goal, cl_smul, cl_smul, smul_smul, ← div_eq_mul_inv,
    bend, cl_smul]

variable [Challenge] {Y : Duo Qpkt} {r : Duo Run}
  {g : Duo Ypk} {x : Duo Skt}

theorem profile
    (h : Ride Y (fun w => across (goal (x w))) r)
    (hp : Predicted x)
    (hg : ∀ w : World, Good w.width (g w))
    (hr : DO (fun w => g w + collect (load Y r w)) univ (prad (-0.5))) :
    CapProfile (fun w => g w + liftY (bend (x w))) := by
  refine cap_profile (fun w => (hg w).add (vert_liftY.good (hp.bend.good w))) ?_ ?_
  · intro z he
    have ha w : g w + liftY (bend (x w)) =
        g w + collect (load Y r w) -
        collect (load Y r w - Q * (Q * across (goal (x w)))) := by
      rw [collect_sub, sub_sub_eq_add_sub, add_right_comm (g w), add_sub_cancel_right, bend_eq]
    rw [funext ha]
    exact ((hr.restrict (subset_univ _)).le (by cost_le)).sub_same
      (collect_at (h.estimate he))
  · intro z hz
    have ha w := add_sub_cancel_right (g w) (collect (load Y r w))
    rw [← funext ha]
    have hb : DO (fun w => liftY (bend (x w))) (ZPatch z) (prad (-0.05)) :=
      vert_liftY.dWOver_local hp.bend_far fun _ _ _ he hy =>
        far_patch hz (by rw [mem_zPatch, he]; exact hy)
    exact (((hr.restrict (subset_univ _)).csub (collect_at (h.estimate_far hz))).cadd hb).le
      (by tfast)

end

end HarmonicTransfer.Wall.Cap

/-!
## Bending accuracy of cap pad
-/

namespace HarmonicTransfer.Wall

open SpinPadding.Applied

public theorem capStep :
    WStep (InputLaw ReturnLaw LayoutPktLaw
      Spool.ReturnGood
      WallLaw ThinLaw BankPopBounds PadPopBounds BedEst BedProfile) (: CapLaw) := by
  filter_upwards
  intros
  refine ⟨fun p hp => ⟨ThinLaw.cap p hp, ?_⟩⟩
  intro x hx
  have hs := WallLaw.running (Post.Okay.scene hp)
  have ht := ReturnLaw.cap p hp
  have coat := Cap.coat (Y := SpinPadding.Applied.area .cap p) hx hs ht.noiseFits
  have slope := coat.capSlope Cap.bed_paint
  have edge := InputLaw.sharper p hp slope
  exact Cap.profile
    ⟨coat, InputLaw.cap p hp, edge⟩
    hx.toPredicted (fun w => (Spool.ReturnGood.good _ _ hp w).g) ht.g

end HarmonicTransfer.Wall

end

end OAI.MathematicalPhysics.NavierStokes
