module

public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.ChamberPersistence.SmallGaugeEstimate
public import OAI.Analysis.IncompressibleFlow.Vorticity.Chamber.SpeedJetTheory
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.Gust
import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.ChamberPackets.Config

/-!
# Comparison estimates for actual vs model

In the BRC calculation.

* `panel`: furnish credentials on the nominal field.
* Estimates to the boundary of the workspace.
* Prices on movies and their rates of change.
* Base and linearized velocity comparisons.
* **Flux comparison**: deriving the low moment estimate
  (Lipschitz in time with a small constant),
  via one generic argument covering each term in the RHSs.
* `captures`: all base comparisons and rough bounds.
* `overlay`: all unit linearization comparisons.
  Uses the gauge-change estimate, starting from
  momentum comparison in nudged coordinates.
-/

open OAI.Analysis.Calculus.JetBounds OAI.Analysis.Calculus.RightDerivative
open OAI.Analysis.Fourier.RectangularTorus OAI.Analysis.IncompressibleFlow.Vorticity
open OAI.Analysis.PotentialTheory.BiotSavart OAI.Analysis.VectorCalculus
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

noncomputable section
namespace PressureFeedback.ChamberPersistence

open ChamberPackets Set _root_.MeasureTheory Chamber Function Metric
open ChamberPackets.VX (Schedule Movie Loadout)
open ChamberPackets.RN (Wind)
open scoped ContDiff FastVector FastPacket

variable {p : CostBounds} {s : Schedule} {c : Camera p} {f : Staff} (scene : RN.Model s c f)

open RN.Audit hiding Cost

section
open Filter

/-- Kernel constants affordable. -/
public class KernelFees (p : CostBounds) : Prop where
  biot : chamberBSC ≤ p.S
  tail : TailBS.C ≤ p.S

public lemma kernel_fees : Provided KernelFees := by
  filter_upwards with e scale
  filter_upwards [(Note.tendsto_cost (m := .a 700) (by decide)).eventually
    (eventually_ge_atTop (max chamberBSC TailBS.C))] with i h
  exact ⟨(le_max_left ..).trans h, (le_max_right ..).trans h⟩

/-- Ordinary C^k bill (also requires BRC). -/
abbrev Fee (s : Schedule) (k : ℕ) (u : Wind) (B : ℝ) :=
  RN.Audit.Cost s.L s.I k u B

variable [p.Ready]

include scene

lemma omega_fee : Fee s 6 s.w (p.a 880) :=
  ⟨scene.pos, (omega_cx scene).cxRPer scene.pos isCompact_Icc,
    fun _ _ => (omega_jet scene _).order (by decide)⟩

/-- Interpolation through the boundary: shift inside a little. -/
lemma work_interp {g} (j : JetBoundOn 2 1 1 g c.work (p.a 950))
    (h : ∀ x ∈ c.work, ‖g x‖ ≤ (p.big 5000)⁻¹) :
    JetBoundOn 1 1 1 (g : R3 → R3) c.work (p.big 4999.2)⁻¹ := by
  intro x hx
  let δ := (p.big 4999.5)⁻¹
  have hp : 0 < δ := by spend []
  obtain ⟨y, hxy, hy⟩ := exists_dist_le_le hp.le
    (sub_nonneg.mpr (show δ ≤ 1.8 * c.radius by spend [scene.ok.radius.1]))
    (by rw [sub_add_cancel]; exact mem_closedBall.mp hx)
  have sub : closedBall y δ ⊆ c.work := closedBall_subset_closedBall' (by linarith only [hy])
  have atY := (((j.subset sub).shrink (show δ ≤ 1 by spend [])).interp_half
    (k := 1) hp (fun z hz => h z (sub hz))).scale (show 1 ≤ δ⁻¹ by spend [])
  rw [inv_mul_cancel₀ hp.ne'] at atY
  have shift := (j.subset ((convex_closedBall _ _).segment_subset
    (sub (mem_closedBall_self hp.le)) hx)).djet_mean (k := 1) one_pos
  refine ⟨((j x hx).order (by decide : 1 ≤ 2)).smooth,
    jetNorm_le_add.trans ((add_le_add shift atY.le).trans ?_)⟩
  rw [max_self, Real.rpow_one]; push_cast
  spend [hxy, interpCost_pos 1, interpCost_pow p (by decide : 2 * 1 ≤ 1000)]

section
variable [KernelTheory] [KernelFees p]

lemma self_fee : Fee s 6 (selfField s.L s.w) (p.a 890) :=
  (omega_fee scene).selfField.weaken
    (by spend [KernelFees.biot (p := p), chamberBSC_pos, scene.period])

lemma nominal_fee : Fee s 6 (nominal s) (p.a 940) :=
  ((scene.sky_cost.order (by decide)).add (self_fee scene)).weaken (by spend [])

omit scene in
public lemma panel (st : RN.Stage s c f) (hc : Cargo.Coerces c f)
    (hd : ∀ t ∈ s.I, coordDivergence (s.H t) = 0) : Panel s c f := by
  have sc := st.toModel
  have fee := nominal_fee sc
  refine ⟨st, hd, ?_, hc⟩
  intro t ht
  have hi : JetBoundOn 1 1 1 ((nominal s t ∘ f.Y₀ t) - f.Yt₀ t) c.work (p.big 4999.2)⁻¹ := by
    refine work_interp sc (((((fee.order (show 2 ≤ _ by decide)).jet t ht).comp_unit
      ((Y_jet sc t).order (by decide)) (mapsTo_univ _ _)).sub
      ((Yt_jet sc t).order (by decide))).weaken ?_) ?_
    · rw [max_eq_right (by spend [])]; spend []
    · intro x hx
      rw [Pi.sub_apply, comp_apply, nominal, induced,
        omega_bs sc ((sc.room t hx).trans (by linarith only [sc.pos]))]
      exact st.residual ht hx
  rw [show nominal s t - transport f t =
    ((nominal s t ∘ f.Y₀ t) - f.Yt₀ t) ∘ invFun (f.Y₀ t) by
      funext y; simp [transport, sc.moves.apply_inv]]
  exact (hi.comp_unit ((Y_inv_jet sc t).order (by decide))
    (fun _ hy => (mem_workspace sc t).mp hy)).weaken
      (by rw [max_eq_right (by spend [])]; spend [])

end

/-! ## Loads in the BRC calculation -/

variable {a b : Chamber.Load} {l : Loadout} {g h : Wind}

/-- Small on the workspace, with an ordinary cost globally. For velocity errors. -/
structure Decay (s : Schedule) (c : Camera p) (f : Staff)
    (k : ℕ) (u : Wind) (D : ℝ) : Prop where
  away : Fee s k u (16 * p.S)
  here : ∀ t ∈ s.I, JetBoundOn k 1 1 (u t) (workspace c f t) D

omit scene
lemma decay {k j : ℕ} {u : Wind} {D e}
    (hk : k ≤ j) (hj : j ≤ 96)
    (h : VX.SpaceCost s c f j g (VX.small (W p))) (hg : CxRPer ∞ s.L g s.I)
    (hu : Fee s k u e)
    (he : p.a 701 * VX.small (W p) + e ≤ D)
    (hd : D ≤ 1) :
    Decay s c f k (g + u) D where
  away := (((space hj hu.pos h hg).order hk).add hu).weaken
    (by rw [add_right_comm]; spend [he, hd])
  here t ht x hx := (((near h t ht x hx).order (hk.trans hj)).add
    (hu.jet t ht x trivial)).weaken he

lemma weather_heat
    (ha : VX.Climate s c f (W p) a) (t) (ht : t ∈ s.I) : |a.ν t * p.V ^ 2| ≤ p.a 859 := by
  have he : VX.small (W p) ≤ 1 := by unfold VX.small; spend []
  have : |a.ν t * p.V ^ 2| ≤ 2 := by
    rw [abs_le]; constructor <;> linarith [(abs_le.mp ((ha.visc t ht).trans he))]
  spend [this]

lemma weather_change (ha : VX.Climate s c f (W p) a) :
    Rate s.I (a.σ - 1) (W p)⁻¹ :=
  ⟨ha.reg.speed.sub (.const 1), fun t ht => (ha.speed t ht).trans (by unfold VX.small; spend [])⟩

include scene

/-! ## Range -/

variable {v w : Wind} {n : Movie}

omit scene [p.Ready] in
lemma rate {k : ℕ} {D} (htime : HasDtR w g s.I) (hw : CxPer ∞ s.L w s.I) (hg : Fee s k g D)
    (t) (ht : t ∈ s.I) (u) (hu : u ∈ s.I) :
    bcNorm k (w t - w u) ≤ D * |t - u| := by
  have c := hw.of_le (nat_le_infty k)
  have d := hg.cx.of_le (nat_le_infty k)
  rw [← c.coe_toBUC hg.pos t ht, ← c.coe_toBUC hg.pos u hu]
  exact HasDerivR.norm_sub (HasDtR.hasDerivR_toBUC htime c d hg.pos)
    (fun r hr => by
      have h := Ico_subset_Icc_self hr
      exact ((d.slice r h).norm_toBUC hg.pos).le.trans (hg.bc r h)) ht hu

lemma stock (hs : VX.Stock p s w) (hw : CxPer ∞ s.L w s.I) :
    Fee s 6 w (p.big 929) :=
  ⟨scene.pos, hw.cxRPer scene.pos isCompact_Icc, fun t ht =>
    ((((hw.slice t ht).of_le (nat_le_infty 20)).jetOn scene.pos).order
      (by decide)).weaken ((hs.cost t ht).trans (by spend []))⟩

omit scene in
lemma fee_rhs (ha : Tested s.L s.I 6 a (p.big 929))
    (hv : Fee s 6 v (p.big 929.2)) (hw : Fee s 6 w (p.big 929)) :
    Fee s 4 (rhs a v w) (p.big 929.5) :=
  (hv.rhs (k := 4) hw ha).weaken (by push_cast; spend [])

omit scene in
lemma range (dt : HasDtR w g s.I) (cx : CxPer ∞ s.L w s.I)
    (hw : Fee s 6 w (p.big 929)) (hv : Fee s 6 v (p.big 929.2))
    (hg : Fee s 4 g (p.big 930)) : Range p s w v :=
  ⟨(hw.weaken (by spend [])).bc, (hv.weaken (by spend [])).bc, rate dt cx hg⟩

variable [KernelTheory] [KernelFees p]

lemma ranges (hl : VX.Eligible s c f (W p) l) (hn : VX.Revealed p s (W p) l n) :
    Range p s n.w (Chamber.vel s.L l.A n.w) ∧
    Range p s n.w₁ (first s l n) ∧ Range p s n.w₂ (second s l n) := by
  have a : Tested s.L s.I 6 l.A (p.big 929) :=
    ((config scene hl.voucher hl.climate).reg.order (by decide)).weaken (by spend [])
  have b : Tested s.L s.I 6 l.A₁ (p.big 929) :=
    ((rider scene.pos hl.first).order (by decide)).weaken (by spend [])
  have d : Tested s.L s.I 6 l.A₂ (p.big 929) :=
    ((rider scene.pos hl.second).order (by decide)).weaken (by spend [])
  have q := hn.quadratic
  have w := stock scene hn.stock q.cx
  have x := stock scene hn.first q.cx₁
  have y := stock scene hn.second q.cx₂
  have hv : Fee s 6 (Chamber.vel s.L l.A n.w) (p.big 929.2) :=
    (a.ambient.add (w.selfField.smul a.speed)).weaken
      (by spend [KernelFees.biot (p := p), chamberBSC_pos, scene.period])
  have hf : Fee s 6 (first s l n) (p.big 929.2) :=
    ((b.ambient.add (w.selfField.smul b.speed)).add (x.selfField.smul a.speed)).weaken
      (by spend [KernelFees.biot (p := p), chamberBSC_pos, scene.period])
  have hg : Fee s 6 (second s l n) (p.big 929.2) :=
    (((d.ambient.add (w.selfField.smul d.speed)).add (y.selfField.smul a.speed)).add
      (x.selfField.smul b.speed)).weaken
      (by spend [KernelFees.biot (p := p), chamberBSC_pos, scene.period])

  refine ⟨range (dt₀ q.toSol) q.cx w hv ((fee_rhs a hv w).weaken (by spend [])),
    range (dt₁ q.toLinearized) q.cx₁ x hf (((fee_rhs a hv x).add
      (fee_rhs b hf w)).weaken (by spend [])),
    range (dt₂ q) q.cx₂ y hg (((fee_rhs a hv y).add ((fee_rhs b hf x).add
      (fee_rhs d hg w))).weaken (by spend []))⟩

/-! ## Base comparison -/

lemma self_diff (hn : VX.Revealed p s (W p) l n) :
    Fee s 1 (selfField s.L n.w - selfField s.L s.w) (W p)⁻¹ := by
  have cx := ((stock scene hn.stock hn.quadratic.cx).selfField.sub (self_fee scene)).cx
  exact ⟨scene.pos, cx, fun t ht =>
    (((cx.slice t ht).of_le (nat_le_infty 1)).jetOn scene.pos).weaken (hn.velocity t ht)⟩

lemma self_base (hn : VX.Revealed p s (W p) l n) :
    Fee s 1 (selfField s.L n.w) (p.a 900) := by
  rw [← sub_add_cancel (selfField s.L n.w) (selfField s.L s.w)]
  exact ((self_diff scene hn).add ((self_fee scene).order (by decide))).weaken (by spend [])

lemma vel_base (ha : VX.Climate s c f (W p) l.A) (hn : VX.Revealed p s (W p) l n) :
    Decay s c f 1 (Chamber.vel s.L l.A n.w - nominal s) (p.small 970)⁻¹ := by
  change Decay _ _ _ _ (l.A.H + l.A.σ • selfField _ n.w - (s.H + selfField _ s.w)) _
  rw [add_sub_add_comm, ← sub_add_sub_cancel (_ • _) (selfField s.L n.w)]
  have fee := (self_base scene hn).smul (weather_change ha)
  rw [sub_smul, one_smul] at fee
  exact decay (by decide) le_rfl ha.ambient (ha.reg.ambient.sub scene.ambient scene.pos)
    (fee.add (self_diff scene hn)) (by unfold VX.small; spend []) (by spend [])

/-! ## Unit comparison -/

variable {π : R3 → R3} {m z : Wind}

omit scene [KernelTheory] [p.Ready] [KernelFees p] in
lemma fee_zero {D} (hl : 0 < s.L) (hw : CxRPer ∞ s.L w s.I)
    (h : ∀ t ∈ s.I, ∀ x, ‖w t x‖ ≤ D) : Fee s 0 w D :=
  ⟨hl, hw, fun t ht x _ => ⟨((hw.slice t ht).smooth.of_le
    (nat_le_infty 0)).contDiffAt, by simpa using h t ht x⟩⟩

omit [KernelTheory] [KernelFees p] in
lemma TestWindR.fee (hh : TestWindR p s h) : Fee s 0 h (p.a 859) :=
  fee_zero scene.pos hh.regular (fun _ ht _ => (hh.gevrey _ ht 0 _ trivial).norm_le)

omit [KernelTheory] [KernelFees p] in
lemma wave_fee (hm : Played c f π h m) (hc : Controlled c f π m) :
    Fee s 0 (wave s f m) (p.a 940) :=
  fee_zero scene.pos ((hm.wave_cx scene).cxRPer scene.pos isCompact_Icc)
    (fun t _ => hm.strip.wave_norm scene (fun _ => (hc.zeta t).norm_le trivial))

lemma wave_self (hm : Played c f π h m) (hc : Controlled c f π m) :
    Fee s 0 (selfField s.L (wave s f m)) (p.a 941) :=
  (wave_fee scene hm hc).selfField.weaken
    (by spend [KernelFees.biot (p := p), chamberBSC_pos, scene.period])

lemma incoming_fee (hm : Played c f π h m) (hc : Controlled c f π m)
    (hh : TestWindR p s h) : Fee s 0 (incoming s f h m) (p.a 942) :=
  ((hh.fee scene).add (wave_self scene hm hc)).weaken (by spend [])

lemma vel_unit (ha : VX.Climate s c f (W p) l.A) (hn : VX.Revealed p s (W p) l n)
    (tan : Chamber.Linearized s.L l.A n.w b z s.I) (hh : TargetR s c f b h)
    (hm : Played c f π h m) (hc : Controlled c f π m)
    (close : ∀ t ∈ s.I, ∀ x,
      ‖biotSavart s.L (z t) x - biotSavart s.L (wave s f m t) x‖ ≤ (p.small 972)⁻¹) :
    Decay s c f 0 (Chamber.vel₁ s.L l.A n.w b z - incoming s f h m) (p.small 975)⁻¹ := by
  have sz := (tan.cx₁.cxRPer scene.pos isCompact_Icc).biotSavart scene.pos
  have wave := wave_self scene hm hc
  have diff : Fee s 0 (selfField s.L z - selfField s.L (ChamberPersistence.wave s f m))
    (p.small 972)⁻¹ :=
    fee_zero scene.pos (sz.sub wave.cx scene.pos) close
  have drag := ((self_base scene hn).smul
    ⟨tan.reg₁.speed, hh.speed⟩).order (Nat.zero_le _)
  have shift := (diff.add wave).smul (weather_change ha)
  rw [sub_add_cancel, sub_smul, one_smul] at shift
  have fee := decay le_rfl (by decide) hh.ambient
    (tan.reg₁.ambient.sub hh.model.regular scene.pos) (drag.add (shift.add diff))
    (D := (p.small 975)⁻¹) (by unfold VX.small; spend []) (by spend [])
  rw [sub_add_sub_cancel, ← add_assoc, sub_add_eq_add_sub, ← add_sub_add_comm] at fee
  exact fee

end

/-! ## Flux comparison

Take `Pair` of vorticities, `Term` of velocities. For this one component
of the RHS, compare its weak action in evolution. Add across components
(e.g. transport and forcing), then integrate to compare vorticity
moments through the Lipschitz seminorm.

On the tangent vorticity difference we may only test weakly (after
gauging); this spends a full derivative of the test and thus needs
first derivative prices on the transporting velocity. In the forcing
term, though, there is no such faintness cost since the difference
there is between *base* vorticities; we couldn't afford to pay derivatives
of the forcing velocity this way.
-/

section
variable [p.Ready] {a b : Chamber.Load} {w z : Wind}

namespace Flux

local notation "Vec" => R3 → R3

variable {φ : Vec}

/-! ### Moment against one RHS component: identity and estimates for the new test -/

/-- Moment test after inviscid evolution. -/
def test (u φ : Vec) : Vec :=
  fun x => cross (curl φ x) (u x)

section
variable {L : ℝ} {u v : Vec} (hl : 0 < L)

lemma wedge_eq (L) (u v φ : Vec) :
    samplePair L (fun x => cross (u x) (v x)) φ =
      samplePair L v (fun x => cross (φ x) (u x)) := by
  unfold samplePair
  exact setIntegral_congr_fun (measurableSet_perBox _) (fun x _ =>
    (dot_comm ..).trans (dot_cross _ _ _).symm)

lemma cross_per (hu : SpatiallyPeriodic ∞ L u) (hv : SpatiallyPeriodic ∞ L v) :
    SpatiallyPeriodic ∞ L (fun x => cross (u x) (v x)) :=
  ⟨contDiff_cross hu.smooth hv.smooth, fun i x => congrArg₂ _ (hu.per i x) (hv.per i x)⟩

include hl

lemma curl_per (hu : SpatiallyPeriodic ∞ L u) :
    SpatiallyPeriodic ∞ L (curl u) := hu.lin hl .curl (by decide)

lemma test_per (hu : SpatiallyPeriodic ∞ L u) (hφ : SpatiallyPeriodic ∞ L φ) :
    SpatiallyPeriodic ∞ L (test u φ) :=
  cross_per (curl_per hl hφ) hu

end

lemma rhs_test {t} {u : Wind} (hl : 0 < s.L)
    (hu : SpatiallyPeriodic ∞ s.L (u t))
      (hv : SpatiallyPeriodic ∞ s.L (w t)) (hd : coordDivergence (w t) = 0)
    (hφ : SpatiallyPeriodic ∞ s.L φ) :
    samplePair s.L (rhs a u w t) φ =
      samplePair s.L (w t) (test (u t) φ) - a.ν t * samplePair s.L (w t) (curl (curl φ)) := by
  have ha := cross_per hu hv
  have hb := curl_per hl hv
  have hc := curl_per hl hφ
  have hν : SpatiallyPeriodic ∞ s.L (a.ν t • curl (w t)) := hb.smul (a.ν t)
  have flux : SpatiallyPeriodic ∞ s.L (RHS.flux (a.ν t) (u t) (w t)) := ha.sub hν
  change samplePair _ (a.ν t • coordLaplacian (w t) - lieTwo (u t) (w t)) _ = _
  rw [← RHS.curl_flux (hu.smooth.differentiable (by decide)) (hv.smooth.of_le (by decide)) hd,
    moment_switch hl flux hφ, RHS.flux, samplePair.sub _ ha.continuous hν.continuous hc.continuous,
    samplePair.smul, wedge_eq, moment_switch hl hv hc]
  rfl

lemma test_cost {u : Vec} {k} (hk : k ≤ 1)
    (hu : JetBoundOn k 1 1 u univ (p.a 950)) (hφ : JetBoundOn 2 1 1 φ univ 1) :
    bcNorm k (test u φ) ≤ p.a 955 := by
  have j := hφ.curl (k := 1) one_pos
  exact (((j.order hk).cross hu).sup_le univ_nonempty).trans
    (by simp only [pdCost, max_self, Real.rpow_one]; push_cast; spend [])

lemma test_diff {u v : Vec} (hφ : JetBoundOn 2 1 1 φ univ 1)
    {x} (hd : ‖u x - v x‖ ≤ (p.small 975)⁻¹) :
    ‖test u φ x - test v φ x‖ ≤ (p.small 976)⁻¹ := by
  rw [test, test, ← cross_sub_right]
  have h := (hφ.curl (k := 1) one_pos x trivial).norm_le
  simp only [pdCost, max_self, Real.rpow_one] at h; push_cast at h
  exact (norm_cross_le ..).trans (by spend [h, hd])

/-! ### Comparing one component -/

/-- Vorticities being compared. At cost 0 for the base equation,
and cost 1 when spending the faintness obtained by gauge change. -/
structure Pair (s : Schedule) (c : Camera p) (f : Staff) (k : ℕ) (w z : Wind) : Prop where
  real : CxPer ∞ s.L w s.I
  model : CxPer ∞ s.L z s.I
  muted : Muted p s k (w - z)
  order : k ≤ 1
  div : ∀ t ∈ s.I, coordDivergence (w t) = 0
  support : ∀ t ∈ s.I, ∀ x ∈ perBox s.L, z t x ≠ 0 → x ∈ workspace c f t
  peak : ∀ t ∈ s.I, ∀ x, ‖w t x‖ ≤ p.V * p.a 940
  bound : ∀ t ∈ s.I, ∀ x, ‖z t x‖ ≤ p.a 940

/-- One component of the RHS, to be applied to a pair as above.
This is used both for transport (small velocity error on workspace,
control on one derivative globally) and for forcing (global estimates
again with workspace accuracy; here only through values). -/
structure Term (s : Schedule) (c : Camera p) (f : Staff) (k : ℕ)
    (a : Chamber.Load) (u v : Wind) : Prop where
  reg : a.Reg s.L s.I
  heat : ∀ t ∈ s.I, |a.ν t * p.V ^ 2| ≤ p.a 859
  real : Fee s k u (p.a 950)
  cont : ∀ t ∈ s.I, Continuous (v t)
  diff : ∀ t ∈ s.I, ∀ x ∈ workspace c f t, ‖u t x - v t x‖ ≤ (p.small 975)⁻¹

variable {k : ℕ}

lemma cross_cont {u v : Vec} (hu : Continuous u) (hv : Continuous v) :
    Continuous (fun x => cross (u x) (v x)) :=
  ((crossCLM ℝ).continuous.comp hu).clm_apply hv

/-- Weak error comparing a vorticity RHS to a current. Add differences
(of components) to get the difference of the complete RHSs. -/
structure Error (s : Schedule) (g j : Wind) (B : ℝ) : Prop where
  cx : CxRPer ∞ s.L g s.I
  cont : ∀ t ∈ s.I, Continuous (j t)
  bound : ∀ {φ}, SpatiallyPeriodic ∞ s.L φ → JetBoundOn 2 1 1 φ univ 1 →
    ∀ t ∈ s.I, |samplePair s.L (g t) φ - samplePair s.L (j t) (curl φ)| ≤ B

variable {u v g j : Wind} {A B : ℝ}

lemma Error.add (hl : 0 < s.L) (h : Error s g j A) (d : Error s u v B) :
    Error s (g + u) (j + v) (A + B) := by
  refine ⟨h.cx.add d.cx hl, fun t ht => (h.cont t ht).add (d.cont t ht), ?_⟩
  intro φ hφ fee t ht
  rw [Pi.add_apply, Pi.add_apply, samplePair.add _ (h.cx.slice t ht).continuous
      (d.cx.slice t ht).continuous hφ.continuous,
    samplePair.add _ (h.cont t ht) (d.cont t ht) (curl_per hl hφ).continuous, add_sub_add_comm]
  exact (abs_add_le ..).trans (add_le_add (h.bound hφ fee t ht) (d.bound hφ fee t ht))

include scene

/-- Diffusion is cheap separately; thus no need to pay C^3 on the
test when using C^1 faintness against the transport test. -/
lemma Term.diffusion (tang : Term s c f k a u v) (pair : Pair s c f k w z)
    (fee : JetBoundOn 2 1 1 φ univ 1) (t) (ht : t ∈ s.I) :
    |a.ν t * samplePair s.L (w t) (curl (curl φ))| ≤ (p.small 975)⁻¹ := by
  have j := (fee.curl one_pos).curl (k := 0) one_pos
  have b := samplePair.bound scene.pos (fun x _ => pair.peak t ht x)
    (fun x _ => (j x trivial).norm_le)
  simp only [pdCost, max_self, Real.rpow_one] at b
  push_cast at b
  spend [b, tang.heat t ht, scene.period]

/-- Transport: weak control on the real side, then change
velocity on the support of model vorticity. -/
lemma Term.drift (tang : Term s c f k a u v) (pair : Pair s c f k w z)
    (hφ : SpatiallyPeriodic ∞ s.L φ) (fee : JetBoundOn 2 1 1 φ univ 1) (t) (ht : t ∈ s.I) :
    |samplePair s.L (w t) (test (u t) φ) - samplePair s.L (z t) (test (v t) φ)| ≤
      (p.small 976.5)⁻¹ := by
  have hl := scene.pos
  have pu := tang.real.cx.slice t ht
  have rw' := pair.real.slice t ht
  have cz := (pair.model.slice t ht).continuous
  have real := test_per hl pu hφ
  have mod : Continuous (test (v t) φ) := cross_cont (curl_per hl hφ).continuous (tang.cont t ht)
  rw [← sub_add_sub_cancel _ (samplePair s.L (z t) (test (u t) φ)),
    ← samplePair.sub_right _ cz real.continuous
      mod, ← samplePair.sub _ rw'.continuous cz real.continuous]
  refine (abs_add_le ..).trans ((add_le_add (pair.muted t ht _ real)
    (samplePair.bound_of hl (A := p.a 940 * (p.small 976)⁻¹) ?_)).trans ?_)
  · intro x hx
    by_cases h : z t x = 0
    · rw [h, norm_zero, zero_mul]; spend []
    exact mul_le_mul (pair.bound t ht x) (test_diff fee
      (tang.diff t ht x (pair.support t ht x hx h))) (norm_nonneg _) (by spend [])
  · spend [scene.period, test_cost pair.order (tang.real.jet t ht) fee,
      ((real.of_le (nat_le_infty k)).jetOn hl).nonneg univ_nonempty]

lemma Term.error (tang : Term s c f k a u v) (pair : Pair s c f k w z) :
    Error s (rhs a u w) (RN.wedge v z) (p.small 977)⁻¹ := by
  have hl := scene.pos
  refine ⟨tang.reg.rhs tang.real.cx (pair.real.cxRPer hl isCompact_Icc) hl,
    fun t ht => cross_cont (tang.cont t ht) (pair.model.slice t ht).continuous, ?_⟩
  intro φ hφ fee t ht
  have pu := tang.real.cx.slice t ht
  have rw' := pair.real.slice t ht
  rw [rhs_test hl pu rw' (pair.div t ht) hφ]
  unfold RN.wedge
  rw [wedge_eq, sub_right_comm]
  apply (abs_sub ..).trans
  exact (add_le_add (tang.drift scene pair hφ fee t ht)
    (tang.diffusion scene pair fee t ht)).trans (by spend [])

/-! ### Integrating the comparison -/

lemma Pair.fixed (pair : Pair s c f k w z)
    (dt : HasDtR w g s.I) (cur : Current s z j) (err : Error s g j B)
    (hφ : SpatiallyPeriodic ∞ s.L φ) (fee : JetBoundOn 2 1 1 φ univ 1)
    {t u} (ht : t ∈ s.I) (hu : u ∈ s.I) :
    |samplePair s.L ((w - z) t) φ - samplePair s.L ((w - z) u) φ| ≤ B * |t - u| := by
  have e := HasDerivR.norm_sub ((derivative_moment scene.pos pair.real err.cx dt hφ).sub
    (cur.derivative scene.pos pair.model hφ))
    (fun _ hr => err.bound hφ fee _ (Ico_subset_Icc_self hr)) ht hu
  have eq x hx := samplePair.sub s.L
    (pair.real.slice x hx).continuous (pair.model.slice x hx).continuous hφ.continuous
  rw [Pi.sub_apply, Pi.sub_apply, eq t ht, eq u hu]
  exact e

lemma Pair.tracks (pair : Pair s c f k w z)
    (dt : HasDtR w g s.I) (cur : Current s z j) (err : Error s g j B)
    (cost : B ≤ (p.small 978)⁻¹) (hb : 0 ≤ B) :
    Tracks s (w - z) (p.small 980)⁻¹ := by
  refine Tracks.of_fixed scene.pos
    (fun t ht => (pair.real.slice t ht).continuous.sub (pair.model.slice t ht).continuous)
    (fun t ht _ hφ => (pair.muted t ht _ hφ).trans (mul_le_mul_of_nonneg_left
       ((hφ.of_le (nat_le_infty 1)).bcNorm_mono scene.pos pair.order) (by spend [])))
    (fun _ hφ h _ ht _ hu => pair.fixed scene dt cur err hφ
      (((hφ.of_le (nat_le_infty 2)).jetOn scene.pos).weaken h) ht hu)
    (by spend []) hb (by spend [cost])

end Flux

/-! ### Instantiating the comparison -/

/-- Base comparison credentials. -/
structure View (s : Schedule) (c : Camera p) (f : Staff) (a : Chamber.Load) (w : Wind) : Prop
    extends Chamber.Sol s.L a w s.I where
  div : ∀ t ∈ s.I, coordDivergence (w t) = 0
  heat : ∀ t ∈ s.I, |a.ν t * p.V ^ 2| ≤ p.a 859
  vorticity : ∀ t ∈ s.I, ∀ x, ‖w t x - s.w t x‖ ≤ (W p)⁻¹
  velocity : Decay s c f 1 (Chamber.vel s.L a w - nominal s) (p.small 970)⁻¹

variable (st : Panel s c f) (hw : View s c f a w)

namespace Flux

include scene
include hw in
lemma Pair.base : Pair s c f 0 w s.w := by
  refine ⟨hw.cx, omega_cx scene, fun t ht _ hφ => ?_, Nat.zero_le _, hw.div,
    fun t _ x hx => ?_, ?_, fun t _ x => ((omega_norm scene t x).trans (by spend []))⟩
  · exact moment_size scene.pos (fun x _ => hw.vorticity t ht x) hφ (by spend [scene.period])
  · rw [omega_box scene hx]
    exact fun hx => castle_support scene t hx
  · intro t ht x
    exact (norm_le_norm_sub_add _ (s.w t x)).trans
      ((add_le_add (hw.vorticity t ht x) (omega_norm scene t x)).trans (by spend []))

lemma Pair.tangent (tan : Chamber.Linearized s.L a w b z s.I)
    (hz : ∀ t ∈ s.I, coordDivergence (z t) = 0)
    (peak : ∀ t ∈ s.I, ∀ x, ‖z t x‖ ≤ p.V * p.a 940)
    {π h m} (hm : Played c f π h m) (hc : Controlled c f π m)
    (hf : Muted p s 1 (z - wave s f m)) :
    Pair s c f 1 z (wave s f m) :=
  ⟨tan.cx₁, hm.wave_cx scene, hf, le_rfl, hz, fun t _ _ hx => by
    rw [hm.strip.wave_box scene hx]
    exact fun hn => hm.strip.zeta_support scene t hn,
    peak, (wave_fee scene hm hc).le⟩

omit scene

variable {k : ℕ} [KernelTheory] [KernelFees p]
include st hw

lemma Term.transport (hk : k ≤ 1) :
    Term s c f k a (Chamber.vel s.L a w) (ChamberPersistence.transport f) := by
  have sc := st.toModel
  refine ⟨hw.reg, hw.heat, ?_, fun t ht => ?_, fun t ht x hx => ?_⟩
  · rw [← sub_add_cancel (Chamber.vel s.L a w) (nominal s)]
    exact ((hw.velocity.away.add ((nominal_fee sc).order (by decide))).order hk).weaken (by spend [])
  · exact (sc.good_t.smooth t).continuous.comp (sc.moves.good_inv.smooth t).continuous
  · exact (norm_sub_le_norm_sub_add_norm_sub ..).trans
      ((add_le_add (hw.velocity.here t ht x hx).norm_le (st.approximate t ht x hx).norm_le).trans
        (by spend []))

omit hw

lemma Term.force (tan : Chamber.Linearized s.L a w b z s.I)
    {π h m} (hh : TargetR s c f b h) (hm : Played c f π h m) (hc : Controlled c f π m)
    (fee : Decay s c f 0 (Chamber.vel₁ s.L a w b z - incoming s f h m) (p.small 975)⁻¹) :
    Term s c f 0 b (Chamber.vel₁ s.L a w b z) (incoming s f h m) := by
  have hi := incoming_fee st.toModel hm hc hh.model
  refine ⟨tan.reg₁, hh.visc, ?_, fun t ht => (hi.cx.slice t ht).smooth.continuous,
    fun t ht x hx => (fee.here t ht x hx).norm_le⟩
  rw [← sub_add_cancel (Chamber.vel₁ s.L a w b z) (incoming s f h m)]
  exact (fee.away.add hi).weaken (by spend [])

end Flux

open Flux
variable [KernelTheory] [KernelFees p]
include st hw

lemma track_base : Tracks s (w - s.w) (p.small 980)⁻¹ := by
  have sc := st.toModel
  have pair := Pair.base sc hw
  exact pair.tracks sc (dt₀ hw.toSol) (base_current sc)
    ((Term.transport st hw (Nat.zero_le _)).error sc pair) (by spend []) (by spend [])

lemma track_unit (tan : Chamber.Linearized s.L a w b z s.I)
    (hz : ∀ t ∈ s.I, coordDivergence (z t) = 0)
    (peak : ∀ t ∈ s.I, ∀ x, ‖z t x‖ ≤ p.V * p.a 940)
    {π h m} (hh : TargetR s c f b h) (hm : Played c f π h m) (hc : Controlled c f π m)
    (faint : Muted p s 1 (z - wave s f m))
    (fee : Decay s c f 0 (Chamber.vel₁ s.L a w b z - incoming s f h m) (p.small 975)⁻¹) :
    Tracks s (z - wave s f m) (p.small 980)⁻¹ := by
  have sc := st.toModel
  have pair := Pair.tangent sc tan hz peak hm hc faint
  exact pair.tracks sc (dt₁ tan) (hm.current sc hh.model.regular)
    (Error.add sc.pos ((Term.transport st hw le_rfl).error sc pair)
      ((Term.force st tan hh hm hc fee).error sc (Pair.base sc hw)))
    (by spend []) (by spend [])

end

/-! ## Comparison summary -/

variable [p.Ready]

variable [KernelTheory] [KernelFees p] (st : Panel s c f)
  {l : Loadout} {n : Movie} (hl : VX.Eligible s c f (W p) l)
  (hn : VX.Revealed p s (W p) l n)
include st hl hn

lemma view : View s c f l.A n.w :=
  ⟨hn.quadratic.toSol, hn.stock.div, weather_heat hl.climate,
    hn.close, vel_base st.toModel hl.climate hn⟩

public theorem captures (tails : RN.Tails s c f n) : Captures s c f l n := by
  obtain ⟨b, fst, snd⟩ := ranges st.toModel hl hn
  have v := view st hl hn
  exact ⟨b, fst, snd, tails, hn.close, hn.velocity, v.velocity.here, track_base st v⟩

public theorem overlay
    {π h m q} {r : ℝ} (hh : TargetR s c f (r • l.A₁) h)
    (hm : Played c f π h m) (hc : Controlled c f π m)
    (hq : VX.Filed p s (W p) (r • n.w₁) q) (hrel : Relates p s f q m) :
    Overlay s c f (r • n.w₁) (r • first s l n) h m := by
  have sc := st.toModel
  have v := view st hl hn
  have tan := Chamber.linearized_smul hn.quadratic.toLinearized r
  obtain ⟨faint, close⟩ := Gauge.compare sc KernelFees.tail tan.cx₁ hq hm.strip hc hrel
  have fee := vel_unit sc hl.climate hn tan hh hm hc close
  rw [first, ← Chamber.vel₁_smul]
  refine ⟨fun t ht x => (close t ht x).trans (by spend []),
    fun t ht x hx => (fee.here t ht x hx).norm_le.trans (by spend []),
    track_unit st v tan ?_ hq.peak hh hm hc faint fee⟩
  intro t ht
  rw [Pi.smul_apply, coordDivergence_op.const_smul_pi, hn.first.div t ht, smul_zero]

end PressureFeedback.ChamberPersistence

end

end OAI.MathematicalPhysics.NavierStokes
