module

public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Ha.StabPBDraft
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Ha.StabPBPrep
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Cal.World
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Geometry.Sheet.GentleFixed
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.StabGearKeeper
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Gear.Zephyr
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.UPar
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManCoordsTX
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Cyl.IVPairMetric
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Lor.LorPathAPI
import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Cal.PrismWard
import Mathlib.MeasureTheory.Function.Jacobian
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManJac
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManCd
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.LorBilinear
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Ha

set_option autoImplicit false
noncomputable section

/-!
# Preparation at a heart (Ha3, Xg)

At a vacuum geometry with chamber metrics in reduced variables
and all the geometry requirements, we now build settings in both chambers.
This is the feedback construction in its geometric context. We

* verify the causal and Killing-field hypotheses on the shrinking
  and expanding apertures;
* use the damping, frequency control and bare gauge preparation;
* prepare in each chamber, keeping compatibility.

The shell may also have a filled-hole comparison metric.
We use that the actual metric has the interior geometry we need (outward
finite propagation applies strictly outside the sheet). Neither aperture
is empty and the pin-crossing alternative of `Aperture.geometry` is not used.
For expansion we work on the full chamber from the start (the nominal
stage cap and all extensions to larger radii give the same domain),
using reversal both to locate witnesses and to deduce `Rise` from the same
sheet basin properties as used for `Exit` in the shrinking aperture.
-/

/-!
Reversal helper lemmas for preparing the expanding aperture. In expanding
coordinates the metric of a Shell is the pullback on reversing the shrinking
coordinates of the reversed Shell.
-/

section
namespace PB
open SmoothBranching SmoothBranching.Ha
open Branching.Cyl SmoothBranching.Cyl Set MeasureTheory
open scoped Matrix ContDiff

def mirror : V 4 ≃ₜ V 4 where
  toFun := revT
  invFun := revT
  left_inv := revT_revT
  right_inv := revT_revT
  continuous_toFun := contDiff_revT.continuous
  continuous_invFun := contDiff_revT.continuous

lemma causal_rev [Lor.PathCalc] {g : V 4 → Mat 4 4} {U V' : Set (V 4)} {x y : V 4}
    (h : (Lor.ofSlice (revMet g)).Causal U x y) (hm : MapsTo revT U V') :
    (Lor.ofSlice g).Causal V' (revT y) (revT x) := by
  refine h.reverse.map hm
    (fun _ _ => cdAt_flat_iff.mpr (contDiff_revT.contDiffAt.of_le (by decide))) ?_
  intro z _ v hv
  rw [jac_flat_mulVec, fderiv_revT]
  have e (v w : V 4) : bil (revMet g z) v w = bil (g (revT z)) (revT v) (revT w) := by
    rw [revMet, bil_pull, mulVec_revM, mulVec_revM]
  refine ⟨(e v v).symm.le.trans hv.1, fun w hw => ?_⟩
  change bil (g (revT z)) w (revT v) ≤ 0
  rw [← revT_revT w, ← e]
  exact hv.2 _ (show bil (revMet g z) (-(revT w)) (-(revT w)) < 0 ∧ 0 < (-(revT w)) 0 from
    ⟨by rw [bil_neg_neg, e, revT_revT]; exact hw.1, by simpa using hw.2⟩)

lemma null_rev {S : Set (V 4)} (h : volume (frontier S) = 0) :
    volume (frontier (revT ⁻¹' S)) = 0 := by
  change volume (frontier (mirror ⁻¹' S)) = 0
  rw [← mirror.preimage_frontier, ← mirror.image_symm]
  exact addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero _
    (contDiff_revT.differentiable (by decide)).differentiableOn h

end PB
end

open scoped Extensions.Matrix
open SmoothBranching SmoothBranching.Ha

open Set Filter Branching.Ground SmoothBranching.Ground Branching.Ultra SmoothBranching.Ultra Branching.EAlg SmoothBranching.EAlg
open scoped ContDiff Topology

open scoped Matrix Matrix.Norms.Elementwise SmoothBranching.FastInstances SmoothBranching.FastInstances.Elementwise

sb_fix_matrix

namespace PB

open Shapes House Cal SmoothBranching.Geometry

variable {s : Shell} {c : Shop} {Ω : Set (V 4)}
  {φ : Farm} {r : ℝ}

def level : ℝ := 0.099

structure Sky (s : Shell) (ch : Cyl.Ch) (c : Shop) (Ω : Set (V 4)) : Prop
    extends Aperture (Cyl.back ch s.g) c s.P Ω where
  conn (a b) : IsPreconnected (sector Ω (Ioo a b))
  band : ∀ z, |rad (sp z) - level| < 0.0001 → z ∈ Ω

def inside (s : Shell) (R : Set (V 3)) :=
  inner s.sheet.radGraph \ tube R

def insideRev (s : Shell) :=
  Cyl.revT ⁻¹' Shapes.inner s.rev.sheet.radGraph

lemma gap_periodic {d : Geometry.Sheet} {g P} (h : d.Periodic g P) (z) :
    d.radGraph.gap (z + tx P 0) = d.gap z := by
  simp only [Sheet.gap, RadGraph.gap, Sheet.radGraph, RadGraph.base,
    sp_add, sp_tx, add_zero, Pi.add_apply]
  change _ - (d.shift P).r (z 0) (angle (sp z)) = _
  rw [h.sheet]

/-! ## Shrinking aperture -/

section

variable [SiteCore] [HeaderFace] {R : Set (V 3)} (h : Header φ r s)
include h

lemma band_i (z : V 4) :
    s.sheet.radGraph.r (RadGraph.base z) ∈ Ioo 0.0995 0.104 :=
  h.front.band _ _

lemma below {z} (hz : 0 ≤ s.sheet.gap z) : φ.rho < rad (sp z) :=
  h.farm.rho_lt.trans ((lt_trans (by norm_num) (band_i h z).1).trans_le (sub_nonneg.mp hz))

lemma only_i :
    s.sheet.Only s.i (shell 0 Sector.R ∩ s.sheet.exterior (-1)) := by
  refine h.only.mono fun z hz => ⟨hz.1, h.notMem_dirty (below h ?_).le⟩
  simpa only [Sheet.exterior, mem_ofPred, neg_neg, one_mul] using hz.2

lemma graph_i : Graph s.sheet.radGraph :=
  h.setting.valid.radGraph_reg

lemma room_i : inside s R ⊆ roomI :=
  fun z hz => (sub_neg.mp hz.1).trans ((band_i h z).2.trans (by norm_num))

variable [Sheet.BasinAPI] (hr : R.Finite)
include hr

theorem exit_i : Exit s.i ki (inside s R) := by
  intro L hc hs
  have g := graph_i h
  rw [inside, rail_dense g.open_inner hr, g.closure_inner] at hs
  have hp (z) (hz : z ∈ L) : 0 < s.sheet.gap z := not_le.mp (hs hz).2
  rcases L.eq_empty_or_nonempty with he|hne
  · exact ⟨0, fun _ hz => (he ▸ hz).elim⟩
  have cg : ContinuousOn s.sheet.gap L := fun z hz =>
    (g.cd_gap trivial
      (rad_pos_iff.mp (h.farm.rho_pos.trans (below h (hp z hz).le)))).continuousAt.continuousWithinAt
  obtain ⟨x, hx, hm⟩ := hc.exists_isMinOn hne cg
  obtain ⟨D, hd⟩ := h.setting.lifetime (.inl rfl) h.gentle.gentle_strict (only_i h) _ (hp x hx)
  refine ⟨D, fun y hy z e => hd _ _ (Lor.Causal.mono e ?_) (fun _ => hm hy) (by norm_num)⟩
  exact fun u hu => ⟨rad_nonneg _, (show rad (sp u) ≤ 0.133 from hu).trans (by norm_num [Sector.R])⟩

theorem sky_i [PanelAPI] (hb : ∀ x ∈ R, rad x < φ.rho) : Sky s .i shopI (inside s R) where
  isOpen := (graph_i h).open_inner.sdiff (hr.isClosed.preimage continuous_sp)
  period z := by
    change (_ ∧ _) ↔ (_ ∧ _)
    simp only [Shapes.inner, tube, mem_ofPred,
      gap_periodic h.setting.periodic, mem_preimage, sp_add, sp_tx, add_zero]
  null := (graph_i h).rail_null_inner hr
  sub := by
    rw [pitchI]
    exact fun z hz => (show rad (sp z) < 0.120 from room_i h hz).le.trans (by norm_num)
  geometry := .inl ⟨rfl, by rw [pitchI]; exact exit_i h hr⟩
  conn _ _ := (graph_i h).rail_conn_inner isOpen_Ioo isPreconnected_Ioo hr
  band := by
    intro z hz
    rw [level, abs_lt] at hz
    exact ⟨sub_neg.mpr (lt_trans (by linarith only [hz.2]) (band_i h z).1),
      fun he => ((hb _ he).trans h.farm.rho_lt).not_ge (by linarith only [hz.1])⟩

end

/-! ## Expanding aperture -/

section

variable [PanelAPI]

lemma pitch_ke (hr : cap ≤ r) : pitch (shopE cap) ⊆ ke r := by
  intro x hx
  obtain ⟨ha, hb⟩ := (pitchE allowed_cap).mp hx
  exact ⟨le_trans (by norm_num) ha, hb.trans hr⟩

open Branching.Cyl SmoothBranching.Cyl
variable [SiteCore] [HeaderWorld] [HeaderFace] (h : Header φ r s)
include h

omit [PanelAPI] in
theorem room_e : insideRev s ⊆ roomE := by
  intro z hz
  have r1 : rad (sp z) < 0.104 :=
    sp_revT z ▸ (sub_neg.mp hz).trans (band_i h.rev (revT z)).2
  exact ⟨(lt_radF_iff (by norm_num) (by norm_num)).mpr (r1.trans (by norm_num [rflip])),
    (radF_lt _).trans (by norm_num [cap])⟩

variable [Sheet.BasinAPI] [Lor.PathCalc]

omit [PanelAPI] [Sheet.BasinAPI] [Lor.PathCalc] in
lemma closure_insideRev :
    closure (insideRev s) = {z | s.rev.sheet.gap (revT z) ≤ 0} := by
  change closure (mirror ⁻¹' Shapes.inner s.rev.sheet.radGraph) = _
  rw [← mirror.preimage_closure, (graph_i h.rev).closure_inner]
  rfl

/-- Outside the closed sheet-inside there is no influence even
from the *closed* inside (used for preserving the expanding group). -/
lemma crown_e :
    IsClosed {z | s.rev.sheet.gap (revT z) ≤ 0} ∧
    Rise (geP s.g) (pitch (shopE cap)) {z | s.rev.sheet.gap (revT z) ≤ 0} := by
  refine ⟨by rw [← closure_insideRev h]; exact isClosed_closure, fun z hz => ?_⟩
  have hz' : 0 < s.rev.sheet.gap (revT z) := not_le.mp fun h => hz.2 (subset_closure h)
  obtain ⟨D, hd⟩ := h.rev.setting.lifetime (.inl rfl) h.rev.gentle.gentle_strict
    (only_i h.rev) _ hz'
  refine ⟨D, fun y hy => ?_⟩
  have map : MapsTo revT (tube (pitch (shopE cap))) (shell 0 Sector.R) := by
    intro u hu
    rw [shell, mem_ofPred, sp_revT]
    have hu' := (le_radF_iff (by norm_num) (by norm_num)).mp ((pitchE allowed_cap).mp hu).1
    exact ⟨rad_nonneg _, hu'.trans (by norm_num [rflip, Sector.R])⟩
  have hc : (Lor.ofSlice s.rev.i).Causal _ (revT z) (revT y) :=
    causal_rev (by rw [geP_mirror] at hy; exact hy) map
  constructor
  · exact fun e =>
      (h.rev.setting.valid.gap_causal h.rev.setting.facing hc).2 e |>.not_gt hz'
  · simpa only [revT_zero, neg_sub_neg] using hd _ _ hc (fun _ => le_rfl) (by norm_num)

lemma rise_e : Rise (geP s.g) (pitch (shopE cap)) (insideRev s) := by
  have hr := (crown_e h).2
  rw [← closure_insideRev h] at hr
  intro z hz
  obtain ⟨D, hd⟩ := hr z (by rwa [closure_closure])
  exact ⟨D, fun y hy => ⟨fun h => (hd y hy).1 (subset_closure h), (hd y hy).2⟩⟩

theorem sky_e : Sky s .f (shopE cap) (insideRev s) where
  isOpen := (graph_i h.rev).open_inner.preimage mirror.continuous
  period z := by
    have e : revT (z + tx s.P 0) + tx s.rev.P 0 = revT z := by
      rw [revT_add, revT_tx, add_assoc, Shell.rev_P, ← tx_add]
      simp
    have hg := gap_periodic h.rev.setting.periodic (revT (z + tx s.P 0))
    rw [e] at hg
    simp only [insideRev, mem_preimage, Shapes.inner, mem_ofPred, hg]
  null := null_rev (graph_i h.rev).null_inner
  sub z hz :=
    let hl := room_e h hz
    (pitchE allowed_cap).mpr ⟨le_trans (by norm_num) hl.1.le, hl.2.le⟩
  geometry := .inr (.inl (rise_e h))
  conn a b := by
    have e : sector (insideRev s) (Ioo a b) = mirror ⁻¹'
        sector (Shapes.inner s.rev.sheet.radGraph) (Ioo (-b) (-a)) :=
      Set.ext fun z => and_congr Iff.rfl (by
        change z 0 ∈ Ioo a b ↔ revT z 0 ∈ Ioo _ _
        simp [and_comm])
    rw [e]
    exact mirror.isPreconnected_preimage.mpr ((graph_i h.rev).conn_inner isPreconnected_Ioo)
  band := by
    intro z hz
    rw [level, abs_lt] at hz
    exact sub_neg.mpr (lt_trans (by rw [sp_revT]; linarith only [hz.2])
      (band_i h.rev (revT z)).1)

end

/-! ## Transfer to chamber variables -/

/-- From a house's sign label to our selected geometric chart. -/
def chartFor : Cyl.Ch → Cyl.Ch
  | .i => .i
  | _ => .f

lemma chartFor_cases (c : Cyl.Ch) : chartFor c = .i ∨ chartFor c = .f := by
  cases c <;> simp [chartFor]

structure Patch (p : House) (s : Shell) (c : Shop) : Prop extends Ok p where
  span : p.P = s.P
  eqn : EqOn (met p.u) (Cyl.back (chartFor p.ch) s.g) (tube p.K)
  sky : Sky s (chartFor p.ch) c p.Ω
  covers : pitch c ⊆ p.K

namespace Patch

open SmoothBranching.Coord
variable {p : House} (h : Patch p s c) {z : V 4}
include h

lemma aperture : Aperture (met p.u) c p.P p.Ω := by
  rw [h.span]
  exact h.sky.toAperture.congr
    (fun _ hz => ⟨1, one_pos, by rw [one_smul]; exact h.eqn (h.covers hz)⟩)

lemma phys (hz : z ∈ tube p.K) :
    pullback (Cyl.place (chartFor p.ch)) (Cyl.met s.g) z = physical p.ch p.u z := by
  rw [physical, mat_gland, ← Cyl.exp_back, ← h.eqn hz]
  cases p.ch <;> rfl

lemma cd (z) : ContDiffAt ℝ 2 p.u.uncurry z :=
  (h.regular.of_le (le_trans (by decide) h.hi)).cd.contDiffAt

lemma regular_met (hz : z ∈ tube p.K) : Bichar.Regular (met p.u) z :=
  ⟨Reduced.decode_cd (h.cd z),
    ((h.cd z).continuousAt.eventually (Reduced.isOpen_good.mem_nhds (h.good z hz))).mono
      (fun _ hy => (Reduced.sliced_decode _).mpr hy)⟩

lemma zephyr [Gear.ZephyrAPI] {ν} (hz : Gear.Zephyr s.P ν (Cyl.back (chartFor p.ch) s.g) p.K) :
    Gear.Zephyr p.P ν (met p.u) p.K := by
  rw [← h.span] at hz
  exact hz.eqOn (fun z => congrArg Reduced.decode (Mantle.uncurry_shift h.period z))
    (fun _ => h.regular_met) (fun _ hx => h.eqn hx)

lemma metric (hz : z ∈ tube p.K) : IsMetricAt 2 (physical p.ch p.u) z :=
  ⟨mat.contDiff.contDiffAt.comp z (gland_cd _ (h.cd z)),
    Eventually.of_forall (fun _ => isSymm_mat _),
    gland_det _ (h.good _ hz)⟩

variable (hw : PrismWard s.g)
include hw

variable [KillingAPI]

theorem no_symmetry {a b : ℝ} (ht : a + 0.1 ≤ b) :
    NoHomothety (physical p.ch p.u) (sector p.Ω (Ioo a b)) :=
  PrismWard.no_symmetry hw (chartFor_cases p.ch)
    (h.sky.isOpen.inter (isOpen_Ioo.preimage (continuous_apply _)))
    (h.sky.conn _ _) (fun _ hz => h.metric (h.sub hz.1)) (fun _ hz => h.phys (h.sub hz.1)) ht
    (fun z hz zi => ⟨h.sky.band z hz, zi⟩)

theorem eyes : Eyes p.ch p.u p.P p.Ω :=
  ⟨h.sky.conn _ _, h.no_symmetry hw (by linarith only [h.long]),
    (h.no_symmetry hw (by linarith only [h.long])).noKilling⟩

end Patch

theorem Patch.draft [SiteCore] [HeaderWorld] [Coord.KillingAPI] [Gear.ZephyrAPI]
    {p : House} (h : Patch p s c) (hh : Header φ r s)
    {ν σ : ℝ} (hz : Gear.Zephyr s.P ν (Cyl.back (chartFor p.ch) s.g) p.K)
    (hlt : ν < σ / (φ.θ.S : ℝ)) :
    Draft p φ.θ c σ :=
  ⟨h.toOk, ⟨hh.farm.turf, _, hlt, h.zephyr hz⟩, h.aperture, h.eyes hh.prism⟩

end PB

/-! ## Preparation -/

open PB PB.House Cal SmoothBranching.Geometry

section
open scoped SmoothBranching.Ultra.UPar

variable [SiteCore] [HeaderWorld] [HeaderFace]
  [Gear.BreezeAPI] [Gear.ZephyrAPI] [Coord.KillingAPI]
  [Sheet.BasinAPI]
  [BareAPI]
  [ClipAPI] [RegAPI] [LabelAPI] [Gear.TurnAPI] [ThermostatAPI] [Gear.ThermalLaw]
  [ThermAPI] [He.RenewalAPI] [FeedbackAPI]
  [BenchLAS] [StabilityAPI] [Green.Dichotomy]
  [RunAPI] [PDE.FinitePropagation] [Lor.LimitAPI] [Lor.PathCalc] [StateAPI]
  [WardAPI] [Coord.CK_API] [GeometryAPI] [Weak.API]
  [PanelAPI] [Reduced.ReducedAPI]

public theorem prepApi : PrepAPI where
  prepare {φ r s} rails {u v} k hk h hl hr hu hv pu pv ma vac := by
    have hh := h.header
    have hb := hh.base
    have r1 : 0.133 ≤ r := le_trans (by norm_num) hh.r_lo
    have r2 : PB.cap ≤ r := le_trans (by norm_num [PB.cap]) hh.r_lo
    have r3 : r ≤ 0.203 := hh.r_hi.trans (by norm_num)
    have oi := ma.out_i hb
    have oe := ma.rim_e hb (le_trans (by norm_num) hh.r_lo)
    -- Local gauges first.
    have bu := ma.goodI hb
    have bv := ma.goodE hb
    obtain ⟨wi, we, hc, di, de, gi, ge⟩ := BareAPI.pair k
      (hu.of_le (by gcongr; norm_num)) (hv.of_le (by gcongr; norm_num)) pu pv bu bv
      hh.P_pos ⟨le_trans (by norm_num [PB.cap]) r2, r3⟩
      (fun _ hz => oi _ ⟨le_trans (by norm_num) hz.1, hz.2⟩)
      (fun _ hz => oe _ ⟨hz.1, hz.2.trans (by norm_num)⟩)
      (fun _ hz => by simpa [gland, seam, Cyl.scaleLog] using ma.cuff r1 hz)
    have high : (10000000 : ℕ∞) ≤ k := by exact_mod_cast hk
    have ks : (k : ℕ∞) ≤ k + 10000 := by simp
    -- Shrinking chamber.
    have si := sky_i hh rails.finite_toSet hr
    let p : House := ⟨.i, s.P, k, u, ki, wi, inside s rails⟩
    have pi' : Patch p s shopI :=
      ⟨⟨high, hl, hu.of_le ks, pu,
        hc.west.smooth.localS, hc.west.periodic.localS, isCompact_ki, fun _ => closure_sp_ki,
        fun _ hz => pitchI.subset (si.sub hz), fun _ => bu _ _, vac.i, fun _ => gi _ _, di⟩,
        rfl, fun _ hz => ma.met_i hz, si, pitchI.subset⟩
    have w : West p φ.θ :=
      ⟨pi'.draft hh hh.breeze_i (by upar at hh.farm.turf.tower),
        rfl, rfl, room_i hh, oi⟩
    -- Expanding chamber.
    have se := sky_e hh
    have re := room_e hh
    let q : House := ⟨.e, s.P, k, v, ke r, we, insideRev s⟩
    have pe : Patch q s (shopE PB.cap) :=
      ⟨⟨high, hl, hv.of_le ks, pv,
        hc.east.smooth.localS, hc.east.periodic.localS, isCompact_ke r,
        fun _ => closure_sp_ke (le_trans (by norm_num [PB.cap]) r2),
        fun _ hz => pitch_ke r2 (se.sub hz), fun _ => bv _ _, vac.e, fun _ => ge _ _, de⟩,
        rfl, fun _ hz => ma.met_e hz, se, pitch_ke r2⟩
    have hz := hh.breeze_e (a := rflip 0.123) (by constructor <;> norm_num [rflip])
    have hk' : Gear.shell 0 (rflip 0.123) = ke r := by
      rw [ke_eq (le_trans (by norm_num [PB.cap]) r2)]
      ext x
      exact and_iff_right (rad_nonneg _)
    rw [hk'] at hz
    have e : East q φ.θ r :=
      ⟨pe.draft hh hz (by upar at hh.farm.turf.tower), rfl, rfl, re,
        ⟨hh.r_lo, hh.r_hi⟩, oe, ma.edge_e hb r3⟩
    -- Install.
    obtain ⟨⟨i, e', ξ, hf, li, le, _⟩, hf'⟩ := fort w e rfl rfl hb ma hc.compatible
    exact ⟨⟨i, e', ξ, hf, fun _ hz => li hz, fun _ hz => le hz⟩, hf'⟩

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] Stabilization.Branching.Ha.prepApi

end

end

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Ha
