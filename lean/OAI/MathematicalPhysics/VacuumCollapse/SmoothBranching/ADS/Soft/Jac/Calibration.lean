module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Soft.Jac.Lie
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Soft.Jac.Curvature
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.CommonEmptyGeoRealAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Action.APIAlgebraSymmetry
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.CommonEmptyDNorm
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ward.MetricAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Soft.Geo.Column
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Soft.Geo.API
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Soft.CapsJacWitness
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.EE.Spot.PastSoftJacWeyl
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.EE.Spot.Man

/-!
# Calibration

Identify the curvature of a free mode by linearized metric Weyl.
Assemble the curvature claims for free fields, including compact
generator covariance and launch identity.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Soft.Jac

set_option autoImplicit false

noncomputable section
section
open scoped VacuumCollapse.Extensions.Matrix

open Geo CEFE Ultra Action ADS.Wave Wave.WStable Matrix Filter ADS.Cal Wave.WStable.Cal Ext.EE
open scoped Topology ContDiff Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise FastInstances.Normed FastInstances.Euclidean
sb_fix_matrix

/-! ## Disk conversion -/

lemma chart [Atlas] (x) : Skin.disk.ChartAt x (Skin.disk.showP x) := Atlas.at_showP .disk (x := x) (Set.mem_univ _)

lemma lower_jac [Atlas] [Hyp.RealAPI] (x : V 4) (E B : Mat 3 3) :
    lower (Skin.disk.jac x) (packEye E B) = WCart.disk x (WCart.pack E B) := by
  have e : Skin.disk.jac x = Hyp.coframe x :=
    (chart x).jac_eq.trans (Hyp.coframe_unstereo x)
  rw [e, lower_disk]

lemma z_inj [Atlas] {x} (hx : 0 < defZ x) :
    Function.Injective (fun F => defZ x • lower (Skin.disk.jac x) F) := by
  have d : (Skin.disk.jac x).det ≠ 0 := by
    rw [(chart x).jac_eq_inv, Matrix.det_nonsing_inv, Ring.inverse_eq_inv]
    exact inv_ne_zero (chart x).coord_det
  exact (smul_right_injective _ hx.ne').comp (lower_injective d)

public theorem witness [Atlas] [Hyp.RealAPI] [Geo.Theory] : Witness where
  disk hp hz hr hr' _ _ hw := by
    refine z_inj hz ?_
    dsimp only
    rw [lower_jac, ← hw]
    exact (hp.derives_weyl hz.le hr hr').unique (Spot.line_weyl_real
      (hp.smooth.of_le (by decide)) (hp.var.of_le (by decide)) (metric_bg _).det_ne)

/-! ## Real part of linearized Weyl -/

lemma nice_cast {x : V 4} {h : Pert} (hh : niceM h x) (c : ℂ) :
    niceM (castHue c h) x := by
  intro i j
  change SmoothNear (fun y => (c * h y i j).re) x
  have d : SmoothNear (fun y => h y i j) x := hh i j
  filter_upwards [d] with y dy
  exact Complex.reCLM.contDiff.contDiffAt.comp y (contDiffAt_const.mul dy)

lemma linWeyl_cast {x : V 4} {h : Pert} (hh : niceM h x) (c : ℂ) (i j k l) :
    Spot.linWeyl bg (castHue c h) x i j k l =
    (c * Spot.linWeyl (FG.base ℂ) h x i j k l).re := by
  let up (a : V 4 → Mat 4 4) : Pert := fun y => (a y).map (algebraMap ℝ ℂ)
  have e : (fun y => c • h y) = fun y => up (castHue c h) y +
      Complex.I • up (castHue (-Complex.I*c) h) y := by
    funext y
    exact Matrix.ext fun i j => Complex.ext (by simp [up, castHue]) (by simp [up, castHue])
  have m := Spot.scalarMap_algebraMap ℝ ℂ
  have n d : niceM (up (castHue d h)) x := m.niceM_map (nice_cast hh _)
  have u d : Spot.linWeyl (up bg) (up (castHue d h)) x i j k l =
      Complex.ofReal (Spot.linWeyl bg (castHue d h) x i j k l) :=
    m.linWeyl_map (metric_bg x).nice (nice_cast hh _) ..
  have L := Spot.linWeyl_linear (up bg)
  have ni d : niceM (fun y => Complex.I • up (castHue d h) y) x :=
    fun i j => (nice_const _).mul (n d i j)
  change _ = ((c • Spot.linWeyl (up bg) h x) i j k l).re
  rw [← L.smul c hh, e, L.add (n _) (ni _), L.smul _ (n _)]
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, u]
  simp

section
variable [SecMetric] [References]

lemma nice_light (i : Tone) {x} (hx : 0 ≤ defZ x) : niceM i.light x :=
  niceM_real.mpr (References.smooth i x hx)

omit [SecMetric] [References] in
lemma weyl_line {x} {h : V 4 → Mat 4 4} (hn : niceM h x) :
    HasDerivAt (fun t : ℝ => Coord.weyl (bg + t • h) x) (Spot.linWeyl bg h x) 0 :=
  Spot.line_weyl_real
    ((niceM_real.mp (metric_bg x).nice).contDiffAt.of_le (by decide))
    ((niceM_real.mp hn).contDiffAt.of_le (by decide)) (metric_bg _).det_ne

variable [SecNorm] [Ward.MetricTheory] [Ext.EE.Theory] [TT.Theory] [OscAPI]
  [Atlas] [Hyp.RealAPI]

lemma single_weyl (i : Tone) (c : ℂ) {x} (hx : 0 ≤ defZ x) :
    Spot.linWeyl bg (castHue c i.light) x =
      defZ x • lower (Skin.disk.jac x) (eyeOne i c (Skin.disk.showP x)) := by
  have s := data_state i
  have m := Ward.MetricTheory.exact1 s
  have w := light_weyl_of_med i (fun _ =>
    ⟨niceM_real.mpr (.of_contDiff m.smooth), .of_forall m.symm⟩)
    (Ward.MetricTheory.weyl1 s) hx
  rw [eyeOne, lower_jac]
  let g : ℂ →ₗ[ℝ] ℝ := Complex.reCLM.toLinearMap.comp (LinearMap.mul ℝ ℂ c)
  funext j k l n
  rw [linWeyl_cast (nice_light i hx), w]
  simp only [Pi.smul_apply]
  exact (map_smul g (defZ x) _).trans (congrArg (_ • ·) (disk_map g x _ _ j k l n))

lemma launch [Request] [Design] [Moment] (q : Tune) {x} (hx : 0 ≤ defZ x) :
    WGeo.launchFig q x = defZ x • lower (Skin.disk.jac x) (eyeMix q (Skin.disk.showP x)) := by
  have e : castHue 1 (xray q) =
      fun y => ∑ i, castHue (q i) i.tone.light y := by
    ext y j k
    simp [castHue, xray_eq, Matrix.sum_apply, canon]
  have n (i : Cal) := nice_cast (nice_light i.tone hx) (q i)
  rw [WGeo.launchFig, e, (weyl_line (Spot.nice_sumM (fun i _ => n i))).deriv,
    (Spot.linWeyl_linear bg).sum (fun i _ => n i)]
  simp only [single_weyl _ _ hx, eyeMix, lower_sum, Finset.smul_sum]

variable [FreeLift]

lemma free_open (i : Tone) (c : ℂ) {p} (hp : 0 < ESU.z p) :
    (free i c p).F = eyeOne i c p := by
  have a := Skin.disk.at_back (p := p) (by linarith)
  have hz : 0 < defZ (Skin.disk.back p) := (a.z.trans_gt hp)
  rw [← a.showP]
  refine z_inj hz ?_
  dsimp only
  rw [← single_weyl i c hz.le]
  exact (FreeLift.weyl i c _ hz.le).unique (weyl_line (nice_cast (nice_light i hz.le) _))

variable [RM.JointAPI] [RM.BaseAPI] [RM.WaveTTAPI]

/-- Calibration of individual free columns in Weyl data. -/
public class FreeEye : Prop where
  half (i : Tone) (c : ℂ) {p} (hp : p ∈ ESU.half) : (free i c p).F = eyeOne i c p

public theorem freeEye : FreeEye where
  half i c p hp := by
    have e : Set.EqOn (fun p => (free i c p).F) (eyeOne i c) ESU.phys :=
      fun _ hp => free_open i c hp
    have h := (FreeLift.smooth i c p hp).self_of_nhds.continuousAt.snd.snd.snd
    rw [← SlabLaw.closure_phys] at hp
    have : (𝓝[ESU.phys] p).NeBot := mem_closure_iff_nhdsWithin_neBot.mp hp
    exact tendsto_nhds_unique_of_eventuallyEq (l := 𝓝[ESU.phys] p) h.continuousWithinAt
      (eyeOne_cm i c p).continuousAt.continuousWithinAt
      (by filter_upwards [self_mem_nhdsWithin] with q h; exact e h)

end

variable [Request] [Design] [SecMetric]
section
variable [Moment]

@[expose] public def song (x : Tune) : ESU → Phase := ∑ i, free i.tone (x i)

public lemma plain_song [FreeLift] [Symphony] (x : Tune) : Plain Set.univ (song x) := by
  unfold song
  apply Finset.sum_induction _ _ (fun _ _ => Symphony.plain_add) (Symphony.zero _)
  intro i _
  obtain ⟨w,h⟩ := FreeLift.variation i.tone (x i)
  exact Symphony.plain_of_variation fun p hp => ⟨w, h p hp.2⟩

public lemma F_song [FreeEye] (x : Tune) (p) (hp : p ∈ ESU.half) :
    (song x p).F = eyeMix x p := by
  let g : Phase →+ Two LorAlg := ⟨⟨Phase.F, rfl⟩, fun _ _ => rfl⟩
  change g (song x p) = _
  rw [song, Finset.sum_apply, map_sum]
  exact Finset.sum_congr rfl fun i _ => FreeEye.half _ _ hp

lemma parity_song [ReflectionAPI] [FreeLift] (x : Tune) (p) (hp : p ∈ ESU.half) :
    pullPhase .inversion (song x) p = song (Tune.inv x) p := by
  let g := IsLinearMap.mk' _ ((ReflectionAPI.viaPhase_unit .inversion).lin p.2)
  change g _ = _
  rw [song, Finset.sum_apply, map_sum, song, Finset.sum_apply]
  refine Finset.sum_congr rfl fun i _ => (FreeLift.parity _ _ p hp).trans ?_
  rw [Tune.inv_apply, ← Complex.real_smul]
  exact ((FreeLift.linear _ p hp).map_smul _ _).symm
end

variable [Symphony] [FreeEye] [FreeLift]
  [GeoExterior] [KV.TractorAPI] [RM.JointAPI] [RM.BaseAPI] [TT.Theory] [RM.WaveTTAPI]

lemma lie_eye [Moment] (x : Tune) (a : ℝ) (b : V 3) {p} (hp : 0 < ESU.z p) :
    compactLie a b (eyeP x) p = eyeP (Tune.cardLie a b x) p ∧
    compactLie a b (eyeB x) p = eyeB (Tune.cardLie a b x) p :=
  lie_of_wind _ _ (plain_song x) (F_song x) hp ((cm_eyeMix x p).of_le (by simp)) a b
    (turn_eyeMix a b x p)

public theorem compass [Scene] [ReflectionAPI] [RM.TimeAPI] [References] [SecNorm]
    [Ward.MetricTheory] [Ext.EE.Theory] [OscAPI] [Atlas] [Hyp.RealAPI] : Compass where
  eye_price := eye_price
  realize x := ⟨song x, plain_song x, F_song x, fun e p hp => by rw [parity_song x p hp, e]⟩
  lie_P x a b _ hp := (lie_eye x a b hp).1
  lie_B x a b _ hp := (lie_eye x a b hp).2
  launch x _ hy := launch x hy

end

public section
scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Soft.Jac.witness
scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Soft.Jac.freeEye
scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Soft.Jac.compass

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Soft.Jac
