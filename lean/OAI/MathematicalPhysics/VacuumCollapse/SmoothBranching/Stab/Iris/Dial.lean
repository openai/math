module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Iris.API
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Take.TakeAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Frame.ComoveAPI
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Frame.Slot
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Param.CalTurfArith
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Iris.Clear
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRSBlocksSeamFan
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.Budget.BudgetOps
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.JetPair
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.VPrice
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.PolyBudget
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PDE.Periodize
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManCoordsTX
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.BumpFunction.Normed
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Iris

open Stabilization

/-!
# A smooth sensor for the past integral

The comoving tail estimates allow truncation at time `-log K`, and
the measurement on a fixed tube estimates the macro incoming phase
throughout this segment. This is for one ray; a sensor for a mixed
aperture derivative comes later.
-/

set_option autoImplicit false

noncomputable section
open SmoothBranching.Extensions Ultra.Extensions
open scoped Ultra.Grow Ultra.VPrice.Fall

/-!
## Triple estimate on the incoming tail

For Hp1.2. Use a phase integral on the whole incoming ray, compared in
three layers. We will also need to build **fixed** sensors; for this we
record low (first order) wave estimates in the macro model and
approximation by the true wave, on comoving tubes. Alignment in these
estimates uses full comoving phase space right up to the vertex, even
though we only need the position part.
-/

@[expose] public section

open Stabilization.Branching Stabilization.Branching.Stab

open Bichar Ultra SmoothBranching.EAlg Stabilization.Branching.EAlg SmoothBranching.Stab.Port Stabilization.Branching.Stab.Port SmoothBranching.Stab.Port.Control Stabilization.Branching.Stab.Port.Control SmoothBranching.Stab.Laser Stabilization.Branching.Stab.Laser SmoothBranching.Stab.Laser.Ray Stabilization.Branching.Stab.Laser.Ray SmoothBranching.Stab.Pole Stabilization.Branching.Stab.Pole Pigment
open scoped Topology FastInstances Weyl.Fast

local notation "T" => ℝ × Bichar.Phase

def echoPoint {θ : Turf} (τ : Take θ) (p : T) : V 4 :=
  tx p.1 (Frame.ofComoving τ.rates τ.frame p.1 p.2).1

def echoWave {θ : Turf} (τ : Take θ) (s : Song θ) : T → Ten ℝ :=
  s.u.uncurry ∘ echoPoint τ

variable [Base] [Layout] [Plan] (e : Cal.Env)

local notation "b" => Base.show0 e

/-- Comoving phase of the base ray. -/
def echoRay (z : Sky) (t : ℝ) : Bichar.Phase :=
  Frame.comoving (b).rates (b).frame t (z.atTime (b).site.i t).phase

variable (i : Passive e.n)

local notation "z₀" => Layout.spot e i

/-- Halo of the compactified incoming ray (using comoving variables). -/
def OnArc (p : Hy T) : Prop :=
  (∃ u ≤ (z₀).t, Near (𝓝 (u, echoRay e z₀ u)) p) ∨
    (Near Filter.atBot p.1 ∧ Near (𝓝 (Layout.seatLabel e i)) p.2)

structure IncomingArc : Prop where
  lives {z : Hy Sky} (hz : Near (𝓝 z₀) z) :
    Ev (∀ t ≤ z.t, Lives (b).site.i z.t z.phase t)
  arc {z : Hy Sky} (hz : Near (𝓝 z₀) z) {t : Hy ℝ} (ht : Ev (t ≤ z.t)) :
    OnArc e i (t, echoRay e z t)

/-- Past integral in the macro model (using the site metric). -/
def refrain (e : Cal.Env) (s : Song e.θ) : Sky → ℝ :=
  past (Base.show0 e).site.i (Base.show0 e).u.uncurry s.u.uncurry

structure Tail (δ : Hy ℝ) (τ : Hy (Take e.θ))
    (s₀ s : Hy (Song e.θ)) : Prop where
  base_ok {z : Hy Sky} (hz : Near (𝓝 z₀) z) :
    Ev (PastOK (b).site.i (b).u.uncurry s₀.u.uncurry z)
  past_ok {z : Hy Sky} (hz : Near (𝓝 z₀) z) :
    Ev (PastOK (metric τ) τ.u.uncurry s.u.uncurry z)
  phase : ∃ Z' : Hy (Sky → ℝ), Tri.Halo pulse δ (level e.θ)
    (Tri.trio (refrain e s₀) Z' (incoming τ s)) z₀
  jet {p : Hy T} (hp : OnArc e i p) :
    JetAt pulse.sub 1 (Real.exp (p.1 / 2)) (echoWave (b).toTake s₀) p
  error {p : Hy T} (hp : OnArc e i p) :
    ‖echoWave τ s p - echoWave (b).toTake s₀ p‖ ≺[pulse.sub] Real.exp (p.1 / 2)

end

/-!
## Basic costs on entering a comoving chart

With fixed standard valid rates, and time bounded above, the largest possible
loss is the inverse longitudinal dilation. This controls momentum and also
the conversion of small positioning errors into label errors.
-/

section
open scoped VacuumCollapse.Extensions.Matrix
open Stabilization.Branching Stabilization.Branching.Stab

open Ultra SmoothBranching.Frame Ultra.Frame Bichar
open scoped Topology FastInstances _root_.Matrix Matrix.Norms.Elementwise FastInstances.Elementwise
sb_fix_matrix

variable {a : ℕ} {r : Rates} {t t' : Hy ℝ}

namespace Early

lemma exp_compare (ht : Early t) {u v : ℝ} (hu : u ≤ v) :
    Real.exp (t*v) ≲ Real.exp (t*u) :=
  Budget.bound_base.mp (ht.exp hu)

lemma exp_bound (ht : Early t) {u : ℝ} (hu : 0 ≤ u) : Real.exp (t*u) ≲ 1 := by
  simpa only [mul_zero, Real.exp_zero] using ht.exp_compare hu

lemma pi_size {x : Hy (V 3)} {d : Hy ℝ} (h : ∀ i, x i ≲ d) : ‖x‖ ≲ d := by
  refine Bound.transV (Bound.sum (s := Finset.univ) (fun i _ => (h i).rV)) ?_
  exact .of_forall ((pi_norm_le_iff_of_nonneg (by positivity)).mpr fun i =>
    Finset.single_le_sum (fun j _ => norm_nonneg _) (Finset.mem_univ i))

lemma dil (ht : Early t) (hr : r.Valid a) : ‖r.dil t‖ ≲ 1 :=
  pi_size fun i => ht.exp_bound (hr.speed_pos i).le

lemma dil_neg (ht : Early t) (hr : r.Valid a) : ‖r.dil (-t)‖ ≲ Real.exp (-(t*r.κ)) := by
  refine pi_size fun i => ?_
  have le : r.speed i ≤ r.κ := by
    rw [← hr.κ_mul_weight i]
    exact mul_le_of_le_one_right hr.κ_pos.le (hr.weight_le_one i)
  simpa only [Rates.dil, mul_neg, neg_mul] using ht.exp_compare (neg_le_neg le)

end Early

def Snug (s : Hy (Slot a)) : Prop := ∃ v, Near (𝓝 v) s ∧ v.OK

namespace Snug

variable {s : Hy (Slot a)} {x : Hy (V 3)}

lemma ok (hs : Snug s) : Ev s.OK := by
  obtain ⟨_, hv, h⟩ := hs
  exact hv.ev h.eventually

lemma X (hs : Snug s) (hx : ‖x‖ ≲ 1) : ‖s.X x‖ ≲ 1 := by
  obtain ⟨_, hv, _⟩ := hs
  obtain ⟨_, hy⟩ := hx.nearV
  exact ((hv.prodMk hy).map_nhds
    (Slot.cd_X (k := 0) contDiffAt_fst contDiffAt_snd).continuousAt).bV

lemma DX (hs : Snug s) (hx : ‖x‖ ≲ 1) : ‖(s.DX x)⁻¹ᵀ‖ ≲ 1 := by
  obtain ⟨v, hv, h⟩ := hs
  obtain ⟨y, hy⟩ := hx.nearV
  exact ((hv.prodMk hy).map_nhds
    ((Slot.cd_DX (z := (v, y)) (k := 0) contDiffAt_fst contDiffAt_snd).matrix_inv
      (h.det_DX_pos _).ne').matrix_transpose.continuousAt).bV

end Snug

lemma Early.dil_mul (ht : Early t) (hr : r.Valid a)
    {x : Hy (V 3)} (hx : ‖x‖ ≲ 1) :
    ‖r.dil t * x‖ ≲ 1 := by
  vgrow [ht.dil hr, hx]

lemma Early.momentum (ht : Early t) (hr : r.Valid a)
    {s : Hy (ℝ → Slot a)} (hs : Snug (s t)) {l : Hy Phase} (hl : ‖l‖ ≲ 1) :
    ‖(ofComoving r s t l).2‖ ≲ Real.exp (-(t*r.κ)) := by
  change ‖((s t).DX (r.dil t * l.1))⁻¹ᵀ *ᵥ ((r.dil t)⁻¹ * l.2)‖ ≲ _
  simp only [← r.dil_neg]
  mvbound [hs.DX (ht.dil_mul hr hl.fstV), ht.dil_neg hr, hl.sndV]

variable {B : Budget} {δ : Hy ℝ}

section
variable {E F : Type} [NormedAddCommGroup E] [NormedAddCommGroup F]
  {x y : Hy E} {p : E}

lemma budge (hx : Near (𝓝 p) x) (hδ : δ ≺[B] 1) (h : ‖y - x‖ ≲[B] δ) :
    Near (𝓝 p) y :=
  hx.of_diffV (near0V.mpr (by ugrow [hδ, h]))

lemma tip [NormedSpace ℝ E] [NormedSpace ℝ F]
    (hx : Near (𝓝 p) x) (hδ : δ ≺[B] 1) (h : ‖y - x‖ ≲[B] δ)
    {f : E → F} (hf : ContDiffAt ℝ 1 f p) :
    ‖f y - f x‖ ≲[B] δ :=
  (PairAt.of_near (k := 0) (by simpa using hf) (budge hx hδ h) hx h).val

end

lemma round_trip {s s' : Hy (Slot a)} {x x' : Hy (V 3)}
    (r : Rates) (hs : Snug s) (hx : ‖x‖ ≲ 1)
    (hδ : δ ≺[B] 1) (hd : t'-t ≲[B] δ)
    (hs' : ‖s' - s‖ ≲[B] δ) (hx' : ‖x' - x‖ ≲[B] δ) :
    ‖r.dil (-(t'-t)) * s'.inv x' - s.inv x‖ ≲[B] δ := by
  obtain ⟨v, hv, ho⟩ := hs
  obtain ⟨X, hX⟩ := hx.nearV
  have h : ‖(t'-t, s', x') - ((0:ℝ), s, x)‖ ≲[B] δ := by
    change ‖(t'-t-0, s'-s, x'-x)‖ ≲[B] δ
    simp only [sub_zero]
    vgrow [hd, hs', hx']
  have hf : ContDiffAt ℝ 1
      (fun p => r.dil (-p.1) * p.2.1.inv p.2.2) ((0:ℝ), v, X) :=
    ((cd_dilation r).contDiffAt.comp _ contDiffAt_fst.neg).mul
      (Slot.cd_inv contDiffAt_snd.fst contDiffAt_snd.snd ho)
  simpa only [neg_zero, Rates.dil_zero, one_mul] using
    tip ((Near.const _).prodMk (hv.prodMk hX)) hδ h hf

/-- Slight perturbation to time, slot and target position. Loss at most
the inverse longitudinal dilation, to achieve the new position. -/
lemma Early.place {s s' : Hy (Slot a)} {y x' : Hy (V 3)}
    (ht : Early t) (hr : r.Valid a) (hs : Snug s) (hy : ‖y‖ ≲ 1)
    (hδ : δ ≺[B] 1) (hd : t'-t ≲[B] δ) (hs' : ‖s' - s‖ ≲[B] δ)
    (hx' : ‖x' - s.X (r.dil t * y)‖ ≲[B] δ) :
    ∃ y' : Hy (V 3),
      ‖y' - y‖ ≲[B] Real.exp (-(t*r.κ)) * δ ∧ Ev (s'.X (r.dil t' * y') = x') := by
  let d : Hy (V 3) :=
    r.dil (-(t'-t)) * s'.inv x' - s.inv (s.X (r.dil t * y))
  have dd : ‖d‖ ≲[B] δ :=
    round_trip r hs (hs.X (ht.dil_mul hr hy)) hδ hd hs' hx'
  have ho : Snug s' := by
    obtain ⟨v, hv, ok⟩ := hs
    exact ⟨v, budge hv hδ hs', ok⟩
  refine ⟨r.dil (-t) * d + y, ?_, ?_⟩
  · simp only [add_sub_cancel_right]
    mvbound [ht.dil_neg hr, dd]
  · filter_upwards [hs.ok, ho.ok] with n h h'
    dsimp only [d]
    simp only [h.inv_X, mul_sub, ← mul_assoc, ← r.dil_add,
      show -t + -(t'-t) = -t' by ring, neg_add_cancel, Rates.dil_zero,
      one_mul, sub_add_cancel, add_neg_cancel, h'.X_inv]

end

/-!
## Compactness estimates for the macro base

These use just the periodic trial conditions. We separate out low-order
inputs to keep the sensor argument independent of renewal details.
-/

section
open Stabilization.Branching Stabilization.Branching.Stab

open Ultra SmoothBranching.Frame Ultra.Frame _root_.Set SmoothBranching.EAlg Stabilization.Branching.EAlg
open scoped ENat Topology FastInstances Weyl.Fast

variable {θ : Turf}

public structure Tripod (τ : Take θ) : Prop where
  aligned : Aligned τ.P τ.I τ.rates τ.frame
  speed : τ.rates.κ < 0.1
  frame : ContDiff ℝ 1 τ.frame
  cont : Continuous τ.u.uncurry
  per : Function.Periodic τ.u τ.P
  good (t x) : x ∈ Ha.ki → Reduced.Good (τ.u t x)

variable {τ : Take θ}

namespace Tripod
open scoped Ultra.UPar

public lemma ofLive [Cusp.Engine] {k : ℕ∞} (h : τ.Live k) : Tripod τ := by
  refine ⟨h.aligned, ?_, ?_, ?_, h.period, h.studio.good⟩
  · have hb : Cusp.Bright θ τ.rates := h.reg.bright
    have hn := (abs_lt.mp hb.near).1
    unfold Rates.s at hn
    rw [← inv_inv τ.rates.κ, inv_lt_comm₀ (inv_pos.mpr h.aligned.valid.κ_pos) (by norm_num)]
    upar at h.valid.tower [hn]
  · refine contDiff_iff_contDiffAt.mpr fun t => (h.slots t trivial).fst.of_le ?_
    have : 1 ≤ θ.xt / 20 := by
      unfold Turf.xt
      upar at h.valid.tower
    exact_mod_cast this
  · exact continuous_iff_continuousAt.mpr fun x => (h.smooth.at trivial).continuousAt

lemma wind (h : Tripod τ) (t : Hy ℝ) :
    ∃ (n : Hy ℤ) (u : ℝ), Near (𝓝 u) (t + n • τ.P) := by
  let n : Hy ℤ := (existsUnique_add_zsmul_mem_Ico h.aligned.pos t 0).exists.choose
  have hx : Ev (t + n • τ.P ∈ Icc 0 (0 + τ.P)) :=
    .of_forall (Ico_subset_Icc_self
      (existsUnique_add_zsmul_mem_Ico h.aligned.pos t 0).exists.choose_spec)
  obtain ⟨u, -, hu⟩ := isCompact_Icc.exists_near hx
  exact ⟨n, u, hu⟩

variable {t t' : Hy ℝ} {x : Hy (V 3)}

/-- Periodic limits with common limiting time modulo period. -/
public lemma settle (h : Tripod τ) (t : Hy ℝ) :
    ∃ u, Near (𝓝 (τ.frame u)) (τ.frame t) ∧
      Near (𝓝 (deriv τ.frame u)) (deriv τ.frame t) ∧
      ∀ {y} (x : Hy (V 3)), Near (𝓝 y) x → Near (𝓝 (τ.u u y)) (τ.u t x) := by
  obtain ⟨n, u, hu⟩ := h.wind t
  have per := h.aligned.periodic
  refine ⟨u, (hu.map_nhds h.frame.continuous.continuousAt).congr
    (.of_forall (per.zsmul n t)), ?_, ?_⟩
  · exact (hu.map_nhds (h.frame.continuous_deriv le_rfl).continuousAt).congr
      (.of_forall (by intro; rw [← deriv_comp_add_const, funext (per.zsmul n)]))
  · intro y x hx
    simpa only [Ground.uncurry_tx, h.per.zsmul _ _] using
      (((hu.prodMk hx).map_nhds (continuousAt_fst.tx continuousAt_snd)).map_nhds
        h.cont.continuousAt)

lemma snug (h : Tripod τ) (t : Hy ℝ) : Snug (τ.frame t) := by
  obtain ⟨u, hu, _⟩ := h.settle t
  exact ⟨_, hu, (h.aligned.good u).ok⟩

lemma lip {B : Budget} {δ : Hy ℝ}
    (h : Tripod τ) (hδ : δ ≺[B] 1) (ht : t'-t ≲[B] δ) :
    ‖τ.frame t' - τ.frame t‖ ≲[B] δ := by
  obtain ⟨n, u, hu⟩ := h.wind t
  have hd : ‖(t' + n • τ.P) - (t + n • τ.P)‖ ≲[B] δ := by
    simp only [add_sub_add_right_eq_sub, Real.norm_eq_abs]
    ugrow [ht]
  simpa only [h.aligned.periodic.zsmul _ _] using tip hu hδ hd h.frame.contDiffAt

lemma shade (h : Tripod τ) (hx : Ev (x ∈ Ha.ki)) (t : Hy ℝ) :
    ∃ q, Near (𝓝 q) (τ.u t x) ∧ Sliced (Reduced.decode q) := by
  obtain ⟨u, _, _, field⟩ := h.settle t
  obtain ⟨X, hX, hy⟩ := (isCompact_rad_le _).exists_near hx
  exact ⟨_, field _ hy, (Reduced.sliced_decode _).mpr (h.good u X hX)⟩

end Tripod
end

/-!
## Macro geometry along a passive strip

A strip consists of the ray from the passive port together with rays
to nearby ports, at all past times. Its compactification in comoving
variables is encoded here by `OnArc`: also allows positioning errors.
Combine the past estimates' geometric inputs (`IncomingArc`) with
layout clearance to control actual ray points.
-/

section
open Stabilization.Branching Stabilization.Branching.Stab

open Bichar Ultra SmoothBranching.Frame Ultra.Frame SmoothBranching.EAlg Stabilization.Branching.EAlg SmoothBranching.Stab.Port Stabilization.Branching.Stab.Port SmoothBranching.Stab.Port.Control Stabilization.Branching.Stab.Port.Control SmoothBranching.Stab.Laser Stabilization.Branching.Stab.Laser SmoothBranching.Stab.Laser.Ray Stabilization.Branching.Stab.Laser.Ray SmoothBranching.Stab.Pole Stabilization.Branching.Stab.Pole
open scoped Topology FastInstances Weyl.Fast

variable [Base] [Layout] [Plan] [Fill.Rim] (e : Cal.Env) (i : Passive e.n)

local notation "b" => Base.show0 e
set_option quotPrecheck false in
local notation "g" => (b).site.i
local notation "z₀" => Layout.spot e i
local notation "PhaseT" => ℝ × Bichar.Phase

/-- Geometric inputs for the passive strip. -/
public structure Strip : Prop extends Tripod (b).toTake, IncomingArc e i where
  clear : Layout.Clearance e i (Layout.duration e i)
  left (t : ℝ) : Function.LeftInverse
    (ofComoving (b).rates (b).frame t) (comoving (b).rates (b).frame t)

/-- Same data with a stop on the strip. -/
structure Stop (z : Hy Sky) (t : Hy ℝ) : Prop extends Strip e i where
  near : Near (𝓝 z₀) z
  le : Ev (t ≤ z.t)

variable {e i}

namespace OnArc

variable {p q : Hy PhaseT}
omit [Plan] [Fill.Rim]

lemma early (h : OnArc e i p) : Early p.1 := by
  rcases h with (⟨_, _, h⟩ | ⟨h, _⟩)
  · exact .inl ⟨_, h.fst⟩
  · exact .inr h

lemma center (h : OnArc e i p) : ‖p.2‖ ≲ 1 := by
  rcases h with (⟨_, _, h⟩ | ⟨_, h⟩)
  · exact h.snd.bV
  · exact h.bV

lemma widen (h : OnArc e i p) (hq : ‖q-p‖ ≺ 1) : OnArc e i q := by
  have hd := near0V.mpr hq
  rcases h with (⟨u, hu, h⟩ | ⟨h, h'⟩)
  · exact .inl ⟨u, hu, h.of_diffV hd⟩
  · refine .inr ⟨?_, h'.of_diffV hd.snd⟩
    have ha : Near Filter.atBot (p.1 + (q.1-p.1)) :=
      h.tendsto.atBot_add hd.fst.tendsto
    simpa only [add_sub_cancel] using ha

end OnArc

namespace Strip

public lemma make [ComoveAPI] (ht : Tripod (b).toTake) (ha : IncomingArc e i)
    (hc : Layout.Clearance e i (Layout.duration e i)) : Strip e i :=
  ⟨ht, ha, hc, (ComoveAPI.motion ht.aligned).left⟩

lemma restore (h : Strip e i) (z : Sky) (t : ℝ) :
    ofComoving (b).rates (b).frame t (echoRay e z t) = (z.atTime g t).phase :=
  h.left t _

lemma point (h : Strip e i) (z : Sky) (t : ℝ) :
    echoPoint (b).toTake (t, echoRay e z t) = (z.atTime g t).1 := by
  simp only [echoPoint, h.restore, Sky.atTime, Sky.ofPhase, Sky.phase, sp_tx]

lemma cont_point (h : Strip e i) : Continuous (echoPoint (b).toTake) := by
  refine continuous_iff_continuousAt.mpr fun p => ?_
  have cd : ContDiffAt ℝ 1 (echoPoint (b).toTake) p :=
    contDiffAt_fst.tx (Slot.cd_X
      (h.frame.contDiffAt.comp p contDiffAt_fst)
      (((cd_dilation _).contDiffAt.comp p contDiffAt_fst).mul contDiffAt_snd.fst))
  exact cd.continuousAt

lemma seat (h : Strip e i) {p : Hy PhaseT} (hp : OnArc e i p) :
    Ev (Layout.OpenSeat e (echoPoint (b).toTake p)) := by
  rcases hp with (⟨u, hu, hp⟩ | ⟨ht, hl⟩)
  · have hn := hp.map_nhds h.cont_point.continuousAt
    rw [h.point] at hn
    exact hn.ev (h.clear.seat u (hu.trans (le_add_of_nonneg_right h.clear.pos.le)))
  · exact h.clear.deep _ _ ht hl

end Strip

namespace Stop

variable {z : Hy Sky} {t : Hy ℝ}

lemma along (h : Stop e i z t) : OnArc e i (t, echoRay e z t) :=
  h.arc h.near h.le

lemma lives_at (h : Stop e i z t) : Ev (Lives g z.t z.phase t) := by
  filter_upwards [h.lives h.near, h.le] with n ha ht using ha _ ht

lemma seat_at (h : Stop e i z t) : Ev (Layout.OpenSeat e (z.atTime g t).1) := by
  simpa only [h.point] using h.seat h.along

lemma early (h : Stop e i z t) : Early t := h.along.early

lemma momentum (h : Stop e i z t) :
    ‖(z.atTime g t).2‖ ≲ Real.exp (-(t*(b).rates.κ)) := by
  simpa only [h.restore, Sky.phase] using
    h.early.momentum h.aligned.valid (s := (b).frame) (h.snug t) h.along.center

end Stop
end

/-!
## Vanishing corner term

Macro port readings use a limiting prescription with a corner
correction, whereas the passive experiments on exact solutions just
use the improper integral. Identify the two on the macro model.
We only apply this for twists sufficiently far out; a subsequence
of times suffices thanks to the two convergence assertions at hand.
-/

section
open Stabilization.Branching Stabilization.Branching.Stab

open Bichar Ultra SmoothBranching.Frame Ultra.Frame SmoothBranching.EAlg Stabilization.Branching.EAlg SmoothBranching.Stab.Port Stabilization.Branching.Stab.Port SmoothBranching.Stab.Port.Control Stabilization.Branching.Stab.Port.Control SmoothBranching.Stab.Laser Stabilization.Branching.Stab.Laser SmoothBranching.Stab.Laser.Ray Stabilization.Branching.Stab.Laser.Ray SmoothBranching.Stab.Pole Stabilization.Branching.Stab.Pole
open Real (exp)
open MeasureTheory _root_.Filter
open scoped Topology FastInstances Weyl.Fast Cx

section
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {P κ : ℝ} {m : ℂ}

lemma via_periods
    {x : Cx (ℝ → E)} (ht : Cx.Twist P m x)
    (hp : 0 < P) (hm : exp (P*κ) < ‖m‖)
    {c f : ℝ → ℝ} {y L C T : ℝ}
    (bound : ∀ t ≤ T, |c t| ≤ C * (exp (-(t*κ)) * ‖x.at t‖))
    (hf : Tendsto f atBot (𝓝 L))
    (hy : Tendsto (fun t => -c t + f t) atBot (𝓝 y)) :
    y = L := by
  let a (n : ℕ) := n • -P

  have ha : Tendsto a atTop atBot :=
    tendsto_id.atTop_nsmul_neg_const (neg_neg_of_pos hp)
  have hlt : exp (P*κ) / ‖m‖ < 1 :=
    (div_lt_one ((Real.exp_pos _).trans hm)).mpr hm
  have hd : Tendsto (fun n => C*((exp (P*κ) / ‖m‖)^n * ‖x.at 0‖)) atTop (𝓝 0) := by
    simpa only [zero_mul, mul_zero] using
      ((tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) hlt).mul_const
        ‖x.at 0‖).const_mul C
  have hc : Tendsto (c ∘ a) atTop (𝓝 0) := by
    refine squeeze_zero_norm' ?_ hd
    filter_upwards [ha.eventually (eventually_le_atBot T)] with n hn
    have hx : x.at (a n) = m⁻¹^n • x.at 0 := by
      simpa only [zero_add] using (ht.inv.nsmul n).at_add 0
    rw [Real.norm_eq_abs]
    apply (bound _ hn).trans
    rw [hx, norm_smul, norm_pow, norm_inv,
      show -(a n * κ) = n * (P * κ) by unfold a; rw [nsmul_eq_mul]; ring,
      Real.exp_nat_mul, div_eq_mul_inv, mul_pow, mul_assoc (exp _ ^ n)]
  refine tendsto_nhds_unique (hy.comp ha) ?_
  simpa only [Function.comp_def, neg_zero, zero_add] using hc.neg.add (hf.comp ha)

end

lemma size_X {a : ℕ} (s : Hy (Slot a)) {x : Hy (V 3)} (hx : ‖x‖ ≲ 1) :
    ‖s.X x‖ ≲ ‖s‖ := by
  let r : Hy (Slot a) := ‖s‖⁻¹ • s
  have hr : ‖r‖ ≲ 1 := Bound.zoomV (.refl _)
  obtain ⟨_, h₁⟩ := hr.nearV
  obtain ⟨_, h₂⟩ := hx.nearV
  have h : ‖r.X x‖ ≲ 1 := ((h₁.prodMk h₂).map_nhds
    (Slot.cd_X (k := 0) contDiffAt_fst contDiffAt_snd).continuousAt).bV
  have he : Ev (s.X x = ‖s‖ • r.X x) := by
    filter_upwards with n
    have eq : ‖s‖ • r = s := by
      by_cases hs : s = 0
      · simp [hs]
      exact smul_inv_smul₀ (norm_ne_zero_iff.mpr hs) s
    exact (congrArg (fun v : Slot a => v.X x) eq.symm).trans
      ((Slot.lin_X x).map_smul _ _)
  vgrow [he, h]

variable [Base] [Layout] [Plan] [Fill.Rim] {e : Cal.Env} {i : Passive e.n}

set_option quotPrecheck false
local notation "b" => Base.show0 e
local notation "g" => (b).site.i
local notation "Var" => (ℝ → Slot e.θ.a)

lemma inner {z : Hy Sky} {t : Hy ℝ} (h : Stop e i z t) :
    ‖((b).frame t).inv (sp (z.atTime g t).1)‖ ≲ 1 := by
  have ha := h.early.dil_mul h.aligned.valid h.along.center.fstV
  refine Bound.trans (.of_ev_eq ?_) ha
  filter_upwards with n
  have eq := congrArg Prod.fst (h.restore z t)
  change ((b).frame t).X _ = sp (z.atTime g t).1 at eq
  rw [←eq, (h.aligned.good t).ok.inv_X]
  rfl

lemma corner_size {z : Hy Sky} {t : Hy ℝ} (h : Stop e i z t)
    (x : Hy (Cx Var)) (w : ℂ) :
    Sky.corner (b).frame (x w) (z.atTime g t) ≲
      exp (-(t*(b).rates.κ)) * ‖x.at t‖ := by
  have hx : ‖x w t‖ ≲ ‖x.at t‖ :=
    Bound.trans (.of_le (.of_forall (norm_nonneg _))
      (.of_forall ((x.at t).norm_probe_le w))) (by ugrow [])
  have ty (y : Sky) (s : ℝ) : (y.atTime g s).t = s := by
    simp [Sky.atTime, Sky.ofPhase, Sky.t]
  simp only [Sky.corner, ty]
  apply Bound.rS
  mvbound [h.momentum, (size_X (x w t) (inner h)).trans hx]

/-- The macro prescription is the improper integral: the corner
correction vanishes along the sequence of negative periods. -/
public lemma Strip.portRead_eq (h : Strip e i) {z : Hy Sky}
    (hz : Near (𝓝 (Layout.spot e i)) z)
    {s : Hy (Cx (Song e.θ))} (hs : Probe.Listens e i s)
    {m : Hy ℂ} (ht : Ev (Cx.map (Song.shift (b).P 1) s = m • s))
    (hm : Ev (exp ((b).P*(b).rates.κ) < ‖m‖))
    (w : ℂ) (ok : Ev (PastOK g (b).u.uncurry (s w).u.uncurry z)) :
    Ev ((b).portRead (s w) z = refrain e (s w) z) := by
  let x : Hy (Cx Var) := Cx.map ((LinearMap.snd ..).comp (b).portVary) s
  obtain ⟨C, -, bd⟩ := uniformizeBound
    (fun t => t ≤ z.t)
    (fun t => Sky.corner (b).frame (x w) (z.atTime g t))
    (fun t => exp (-(t*(b).rates.κ)) * ‖x.at t‖)
    (fun _ ht' => corner_size ⟨h, hz, ht'⟩ x w)
  filter_upwards [hs.reads z hz, ht, hm, ok, bd] with n hread ht hm hok hb
  have tw : Cx.Twist (b).P m x := by
    intro v t
    have eq := congrArg (fun a => (a.slots t).frame) (DFunLike.congr_fun ht v)
    rw [Cx.map_apply, Cx.smul_apply, Song.slots, Song.body_shift, Body.slots_shift,
      Int.cast_one, one_mul] at eq
    exact eq

  simp only [abs_mul, Real.abs_exp, abs_norm] at hb
  exact via_periods tw h.aligned.pos hm hb
    (intervalIntegral_tendsto_integral_Iic _ hok.int tendsto_id)
    (hread w).tendsto

end

/-!
## Sensor tube pointwise estimate

Down to the cutoff time `-log K` we can use a fixed tube of thickness
`a = K^(-1/4)` around the **base** ray as a sensor for the **exact**
field. Indeed, this tube is inside the domain where the comoving
comparison of fields applies. Even accounting for the dilation, the
positioning errors remain well below the subpower threshold.
-/

section
open Stabilization.Branching Stabilization.Branching.Stab

open Bichar Ultra SmoothBranching.Frame Ultra.Frame SmoothBranching.EAlg Stabilization.Branching.EAlg SmoothBranching.Stab.Port Stabilization.Branching.Stab.Port SmoothBranching.Stab.Port.Control Stabilization.Branching.Stab.Port.Control SmoothBranching.Stab.Laser Stabilization.Branching.Stab.Laser SmoothBranching.Stab.Laser.Ray Stabilization.Branching.Stab.Laser.Ray SmoothBranching.Stab.Pole Stabilization.Branching.Stab.Pole
open Real (exp log)
open scoped Topology FastInstances Weyl.Fast

variable [Base] [Layout] (e : Cal.Env) (i : Passive e.n)

set_option quotPrecheck false
local notation "b" => Base.show0 e
local notation "B" => pulse.sub
local notation "a" => pulse.a
local notation "K" => pulse.K
local notation "PhaseT" => ℝ × Bichar.Phase

/-- A compared song pair suitable for measurement. -/
public structure Echo (δ : Hy ℝ) (τ : Hy (Take e.θ))
    (s₀ s : Hy (Song e.θ)) : Prop extends Tail e i δ τ s₀ s where
  rates : Ev (τ.rates = (b).rates)
  slots (t : Hy ℝ) : ‖τ.frame t - (b).frame t‖ ≲[B] a
  cont : Ev (Continuous s.u.uncurry)

variable {e i}

omit [Base] [Layout] in
lemma rise {p q : Hy PhaseT} (h : ‖q-p‖ ≺ 1) :
    exp (q.1/2) ≲[B] exp (p.1/2) := by
  have hb : (q-p).1 ≺ 1 := by vgrow [h]
  have hd : (q.1-p.1) / 2 ≺ 1 := by
    change (q-p).1 / 2 ≺ 1
    ugrow [hb]
  have he : Ev (exp (q.1/2) = exp ((q.1-p.1)/2) * exp (p.1/2)) :=
    .of_forall (by intro; rw [← Real.exp_add]; ring_nf)
  ugrow [he, (near_zero_iff.mpr hd).expS.bS]

namespace Echo
open scoped Ultra.VPrice

variable {δ : Hy ℝ} {τ : Hy (Take e.θ)} {s₀ s : Hy (Song e.θ)}
    (h : Echo e i δ τ s₀ s)
include h

lemma nearby {p q : Hy PhaseT} (hp : OnArc e i p) (hd : ‖q-p‖ ≺[B] 1) :
    ‖echoWave τ s q - echoWave (b).toTake s₀ p‖ ≺[B] exp (p.1/2) := by
  have lip : ‖echoWave (b).toTake s₀ q - echoWave (b).toTake s₀ p‖
      ≲[B] exp (p.1/2) * ‖q-p‖ := by
    refine PB.lip fun x hx => ?_
    have seg : ‖x-p‖ ≲[B] ‖q-p‖ :=
      PB.seg_sub (.refl _) .norm_gap_self hx
    have seg' : ‖x-p‖ ≺ 1 := (seg.trans_strict hd).strict
    exact (h.jet (hp.widen seg')).mono (rise seg')
  refine ((h.error (hp.widen hd.strict)).trans_bound (rise hd.strict)).norm_gap_trans
    (lip.trans_strict ?_)
  have hpos : Ev (0 < exp (p.1/2)) := .of_forall (Real.exp_pos _)
  ugrow [hpos, hd]

omit h [Base] [Layout] in
lemma thickness {t : Hy ℝ} {κ : ℝ} (hk : 0 < κ) (hk' : κ < 0.1)
    (ht : Ev (-log K ≤ t)) : exp (-(t*κ)) * a ≺[B] 1 := by
  have bound : exp (-(t*κ)) ≲[B] K^(0.1 : ℝ) := by
    apply Budget.Bound.of_le (.of_forall (Real.exp_pos _).le)
    filter_upwards [pulse.K_pos, pulse.log_pos, ht] with n hK hL ht
    rw [Real.rpow_def_of_pos hK, Real.exp_le_exp, ← neg_mul]
    exact mul_le_mul (neg_le.mp ht) hk'.le hk.le hL.le
  ugrow [bound, pulse.K_pos, pulse.K_sub, pulse.a_eq]

lemma tube (lo : Tripod (b).toTake) {p : Hy PhaseT} (hp : OnArc e i p)
    (ht : Ev (-log K ≤ p.1)) {y : Hy (V 4)}
    (hy : ‖y - echoPoint (b).toTake p‖ ≲[B] a) :
    ‖s.u.uncurry y - echoWave (b).toTake s₀ p‖ ≺[B] exp (p.1/2) := by
  have hd : y 0 - p.1 ≲[B] a := by
    change (y - echoPoint (b).toTake p) 0 ≲[B] a
    mvgrow [hy]
  have hx : ‖sp y - sp (echoPoint (b).toTake p)‖ ≲[B] a := by
    simp only [← sp_sub]
    exact Budget.Bound.norm_of_le (.of_forall (norm_sp_le _)) hy
  simp only [echoPoint, sp_tx] at hx
  obtain ⟨v, hv, eq⟩ := hp.early.place lo.aligned.valid (lo.snug _) hp.center.fstV pulse.a_sub hd
    ((h.slots _).norm_gap_trans (lo.lip pulse.a_sub hd)) hx
  let q : Hy PhaseT := (y 0, v, p.2.2)
  have gap : ‖q-p‖ ≺[B] 1 := by
    change ‖(y 0 - p.1, v - p.2.1, p.2.2 - p.2.2)‖ ≺[B] 1
    simp only [sub_self]
    vgrow [hd.trans_strict pulse.a_sub,
      hv.trans_strict (thickness lo.aligned.valid.κ_pos lo.speed ht)]
  refine Budget.Bound.trans_strict (.norm_ev_eq ?_) (h.nearby hp gap)
  filter_upwards [eq, h.rates] with n hq hr
  have : echoPoint τ q = y := by
    change tx (y 0) ((τ.frame _).X (τ.rates.dil (y 0) * v)) = y
    rw [hr, hq, tx_sp]
  simp only [echoWave, Function.comp_apply, this]

end Echo
end

/-!
## A smooth sensor tube

Approximate the observation along **one fixed** compact segment of a ray by a
smooth sensor. It applies if, on a narrow spacetime tube about the ray, one
has pointwise approximations of the desired trace.

The construction just uses finitely many weighted smooth bumps. The
measurement therefore pairs against the continuous field, not derivatives,
and needn't involve moving charts.
-/

section
open Stabilization.Branching Stabilization.Branching.Stab

open _root_.Set SmoothBranching.EAlg Stabilization.Branching.EAlg SmoothBranching.Ha Stabilization.Branching.Ha SmoothBranching.Stab.Pole Stabilization.Branching.Stab.Pole MeasureTheory
open scoped Topology FastInstances

local notation "G" => Ten ℝ
local notation "Fields" => Ground (Ten ℝ)
local notation "Pt" => ℝ × V 3

public structure Photocell (h : Fields) : Prop where
  profile : Profile ⊤ h
  duration : ∃ R : ℝ, ∀ t, R < |t| → h t = 0

namespace Photocell

@[expose] public def value (h u : Fields) : ℝ :=
  ∫ t, ∫ x in cube, h t x ⬝ᵥ u t x

variable {h k u : Fields}

lemma zero : Photocell 0 :=
  ⟨⟨contDiff_const, fun _ _ _ => rfl⟩, 0, fun _ _ => rfl⟩

public lemma add (hh : Photocell h) (hk : Photocell k) : Photocell (h + k) := by
  obtain ⟨a, ha⟩ := hh.2
  obtain ⟨b, hb⟩ := hk.2
  refine ⟨⟨hh.1.cd.add hk.1.cd, fun t x z => congrArg₂ (· + ·) (hh.1.per ..) (hk.1.per ..)⟩,
    max a b, fun t ht => ?_⟩
  rw [Pi.add_apply, ha _ (max_lt_iff.mp ht |>.1), hb _ (max_lt_iff.mp ht |>.2), add_zero]

public lemma smul (hh : Photocell h) (r : ℝ) : Photocell (r • h) := by
  obtain ⟨a, ha⟩ := hh.2
  refine ⟨⟨hh.1.cd.const_smul r, fun _ _ _ => congrArg (r • ·) (hh.1.per ..)⟩,
    a, fun t ht => ?_⟩
  rw [Pi.smul_apply, ha _ ht, smul_zero]

public lemma good {d : ℕ} {r : Receiver d} (hr : ∀ i, Photocell (r.recv i)) :
    r.Good := by
  refine ⟨fun i => (hr i).1, ?_⟩
  choose R hR using fun i => (hr i).2
  obtain ⟨R', hR'⟩ := (finite_range R).bddAbove
  exact ⟨R', fun i t ht => hR i t (lt_of_le_of_lt (hR' (mem_range_self i)) ht)⟩

lemma singleton_good (hh : Photocell h) :
    (⟨fun _ => h⟩ : Receiver 1).Good := good fun _ => hh

lemma value_zero (u : Fields) : value 0 u = 0 := by simp [value]

public lemma value_add (hh : Photocell h) (hk : Photocell k) (hu : Continuous u.uncurry) :
    value (h + k) u = value h u + value k u := by
  obtain ⟨ax, at'⟩ := hh.singleton_good.reads hu 0
  obtain ⟨bx, bt⟩ := hk.singleton_good.reads hu 0
  dsimp only at ax at' bx bt
  unfold value
  rw [← integral_add at' bt]
  refine integral_congr_ae (.of_forall fun t => ?_)
  simp only [Pi.add_apply, add_dotProduct, integral_add (ax t) (bx t)]

public lemma value_smul (r : ℝ) (h u : Fields) :
    value (r • h) u = r * value h u := by
  simp only [value, Pi.smul_apply, smul_dotProduct, smul_eq_mul, integral_const_mul]

public lemma read {d : ℕ} {r : Receiver d} (hr : r.Good) (hu : Continuous u.uncurry)
    (i : Fin d) : r.read u i = value (r.recv i) u :=
  congrFun (hr.read_eq hu) i

open Metric
open scoped _root_.ContDiff

local notation "Row" => (G →L[ℝ] ℝ)

lemma row_as_dot (L : Row) : ∃ d, ∀ w : G, d ⬝ᵥ w = L w := by
  classical
  refine ⟨(fun i => L (Pi.single i 1)), fun w => ?_⟩
  have e : ∑ i, w i • (Pi.single i 1 : G) = w := by
    funext i
    simp [Finset.sum_apply, Pi.single_apply]
  have := congrArg L e
  rw [map_sum] at this
  rw [← this]
  exact Finset.sum_congr rfl fun i _ => by rw [map_smul, smul_eq_mul, mul_comm]

lemma realize {ψ : Pt → ℝ} {r : ℝ} (hr : r < 1/2)
    (hψ : ContDiff ℝ ∞ ψ) (hc : HasCompactSupport ψ)
    (hs : ∀ p : Pt, ψ p ≠ 0 → ‖p.2‖ ≤ r)
    (L : Row) :
    ∃ h, Photocell h ∧ ∀ (u : Fields), Continuous u.uncurry →
      value h u = ∫ p : Pt, ψ p * L (u p.1 p.2) := by
  obtain ⟨d, hd⟩ := row_as_dot L
  let f (y : V 4) := ψ (y 0, sp y) • d
  have ff : ContDiff ℝ ∞ f :=
    (hψ.comp ((contDiff_apply ℝ ℝ (0 : Fin 4)).prodMk (spCLM 3).contDiff)).smul contDiff_const
  have z (p : Pt) (hp : r < ‖p.2‖) : ψ p = 0 :=
    of_not_not fun hz => hp.not_ge (hs p hz)
  have ee : ContDiff ℝ ∞ (PDE.periodize4 f) :=
    PDE.contDiff_periodize4 ff hr (a := 0) fun p hp => by
      dsimp [f]
      rw [z (p 0, sp p) hp, zero_smul]
  have aux (t : ℝ) : EqOn (fun x => PDE.periodize4 f (tx t x)) (fun x => f (tx t x)) cube := by
    rw [cube, ← closure_ball _ (by norm_num : (1:ℝ)/2 ≠ 0)]
    have ct : Continuous (tx t : V 3 → _) := continuous_const.tx continuous_id
    refine EqOn.closure (fun x hx => PDE.periodize4_eq f ?_) (ee.continuous.comp ct)
      (ff.continuous.comp ct)
    simpa [mem_ball] using hx
  refine ⟨Ground.curry (PDE.periodize4 f), ⟨⟨by rwa [Ground.uncurry_curry],
    fun t => PDE.perOn_periodize4 (I := univ) f t trivial⟩, ?_⟩, ?_⟩
  · obtain ⟨R, hR⟩ := (hc.image continuous_fst.abs).bddAbove
    refine ⟨R, fun t ht => funext fun x => ?_⟩
    have h (y : V 3) : ψ (t, y) = 0 :=
      of_not_not fun hn => ht.not_ge (hR (mem_image_of_mem _ (subset_tsupport _ hn)))
    rw [Ground.curry_apply, PDE.periodize4]
    dsimp [f]
    rw [PDE.reduce4_time, show tx t x 0 = t from rfl, h, zero_smul]
  intro u hu
  have uv : Continuous (fun p : Pt => L (u p.1 p.2)) := by
    simpa [Function.comp_def] using L.continuous.comp
      (hu.comp (continuous_fst.tx continuous_snd))
  let F (p : Pt) := ψ p * L (u p.1 p.2)
  have hf : Integrable F :=
    (hψ.continuous.mul uv).integrable_of_hasCompactSupport hc.mul_right
  refine Eq.trans ?_ (integral_prod F hf).symm
  refine integral_congr_ae (.of_forall fun t => ?_)
  trans ∫ x in cube, F (t, x)
  · refine setIntegral_congr_fun measurableSet_closedBall (fun x hx => ?_)
    rw [Ground.curry_apply, show PDE.periodize4 f (tx t x) = f (tx t x) from aux t hx]
    simp [f, smul_dotProduct, hd, F]
  · refine setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => ?_
    have := z (t, x) (hr.trans (by simpa [cube] using hx))
    simp [F, this]

lemma atom (L : Row) {y : V 4} (hy : ‖sp y‖ < 1/2) {δ : ℝ} (hδ : 0 < δ) :
    ∃ h, Photocell h ∧
      ∀ (u : Fields), Continuous u.uncurry →
      ∀ B e : ℝ, (∀ z ∈ ball y δ, |L (u.uncurry z) - B| ≤ e) →
      |value h u - B| ≤ e := by
  obtain ⟨r, hyr, hr⟩ := exists_between hy
  let x := (y 0, sp y)
  have ct := (continuous_fst.tx continuous_snd :
    Continuous (fun p : Pt => tx p.1 p.2)).continuousAt (x := x)
  obtain ⟨R, hR, hR'⟩ := Metric.mem_nhds_iff.mp (show
      {p : Pt | ‖p.2‖ < r} ∩ {p | tx p.1 p.2 ∈ ball y δ} ∈ 𝓝 x from
    Filter.inter_mem (continuous_snd.norm.continuousAt.eventually (gt_mem_nhds hyr))
      (ct (by simpa [x] using ball_mem_nhds y hδ)))
  let b : ContDiffBump x := ⟨R/2, R, half_pos hR, half_lt_self hR⟩
  let ψ := b.normed MeasureTheory.volume
  have near {p} (hp : ψ p ≠ 0) : p ∈ ball x R :=
    b.support_normed_eq.subset hp
  obtain ⟨h, hh, H⟩ := realize (ψ := ψ) hr b.contDiff_normed b.hasCompactSupport_normed
    (fun _ hp => (hR' (near hp)).1.le) L
  refine ⟨h, hh, fun u hu B e he => ?_⟩
  have g (s : ℝ) : ∫ p, ψ p * s = s := by
    rw [integral_mul_const, show ∫ p, ψ p = 1 from b.integral_normed, one_mul]
  have fu : Continuous (fun p : Pt => L (u p.1 p.2)) := by
    simpa [Function.comp_def] using L.continuous.comp
      (hu.comp (continuous_fst.tx continuous_snd))
  have cp : Continuous ψ := b.continuous_normed
  have int : Integrable (fun p => ψ p * L (u p.1 p.2)) :=
    (cp.mul fu).integrable_of_hasCompactSupport b.hasCompactSupport_normed.mul_right
  have bp : Integrable ψ := b.integrable_normed
  rw [H u hu, ← g B, ← g e, ← integral_sub int (bp.mul_const _)]
  rw [← Real.norm_eq_abs]
  refine norm_integral_le_of_norm_le (bp.mul_const _) (.of_forall fun p => ?_)
  have p0 : 0 ≤ ψ p := b.nonneg_normed p
  rw [← mul_sub, Real.norm_eq_abs, abs_mul, abs_of_nonneg p0]
  by_cases hp : ψ p = 0
  · simp [hp]
  apply mul_le_mul_of_nonneg_left _ p0
  simpa using he _ (hR' (near hp)).2

lemma compact_measure_induction {K : Set ℝ} (k : IsCompact K) (p : Set ℝ → Prop)
    (zero : p ∅)
    (plus : ∀ a b, a ⊆ K → b ⊆ K → Disjoint a b → MeasurableSet b →
      p a → p b → p (a ∪ b))
    (small : ∀ x ∈ K, ∃ U ∈ 𝓝[K] x, ∀ a, a ⊆ K → a ⊆ U → p a) :
    p K := by
  let q s := ∃ U, s ⊆ U ∧ MeasurableSet U ∧
    ∀ a, MeasurableSet a → a ⊆ K → a ⊆ U → p a
  suffices q K from
    let ⟨_, h, _, hp⟩ := this
    hp K k.measurableSet Subset.rfl h
  refine k.induction_on ?_ ?_ ?_ ?_
  · exact ⟨∅, Subset.rfl, .empty, fun _ _ _ h => (subset_empty_iff.mp h).symm ▸ zero⟩
  · rintro _ _ h ⟨U, s, r⟩
    exact ⟨U, h.trans s, r⟩
  · rintro _ _ ⟨U, s, m, c⟩ ⟨V, t, n, d⟩
    refine ⟨U ∪ V, union_subset_union s t, m.union n, fun a ma ha sub => ?_⟩
    rw [← inter_union_sdiff a U]
    have a₁ := inter_subset_left (t := U) |>.trans ha
    have a₂ := sdiff_subset (t := U) |>.trans ha
    exact plus _ _ a₁ a₂ (disjoint_left.mpr fun _ h g => g.2 h.2) (ma.diff m)
      (c _ (ma.inter m) a₁ inter_subset_right)
      (d _ (ma.diff m) a₂ (sdiff_subset_iff.mpr sub))
  · intro x hx
    obtain ⟨U, n, c⟩ := small x hx
    obtain ⟨V, op, hx', s⟩ := mem_nhdsWithin.mp n
    exact ⟨V, mem_nhdsWithin_of_mem_nhds (op.mem_nhds hx'), V,
      Subset.rfl, op.measurableSet, fun _ _ a b => c _ a ((subset_inter b a).trans s)⟩

/-- Approximate the integral on a fixed arc, using finitely many smooth
bump probes (their tubes may be arbitrarily narrow). -/
theorem segment {K : Set ℝ} (k : IsCompact K) {x : ℝ → V 4} {q : ℝ → Row}
    (hx : ContinuousOn x K) (hs : ∀ t ∈ K, ‖sp (x t)‖ < 1/2)
    (hq : IntegrableOn q K) {δ : ℝ} (hδ : 0 < δ) :
    ∃ h, Photocell h ∧ ∀ (u : Fields), Continuous u.uncurry →
      ∀ (f : ℝ → ℝ), IntegrableOn f K → ∀ ε : ℝ,
      (∀ t ∈ K, ∀ z ∈ ball (x t) δ, |q t (u.uncurry z) - f t| ≤ ε) →
      |value h u - ∫ t in K, f t| ≤ ε * MeasureTheory.volume.real K := by
  let P (a : Set ℝ) := ∃ h, Photocell h ∧ ∀ (u : Fields), Continuous u.uncurry →
    ∀ (f : ℝ → ℝ), IntegrableOn f K → ∀ ε : ℝ,
    (∀ t ∈ K, ∀ z ∈ ball (x t) δ, |q t (u.uncurry z) - f t| ≤ ε) →
    |value h u - ∫ t in a, f t| ≤ ε * MeasureTheory.volume.real a
  have finite {a} (s : a ⊆ K) : MeasureTheory.volume a < ⊤ :=
    (measure_mono s).trans_lt k.measure_lt_top
  refine compact_measure_induction k P ?_ ?_ ?_
  · exact ⟨0, zero, fun u _ _ _ _ _ => by simp [value_zero]⟩
  · rintro a b ha hb hd m ⟨g, hg, bg⟩ ⟨h, hh, bh⟩
    refine ⟨_, hg.add hh, fun u hu f hf ε he => ?_⟩
    rw [setIntegral_union hd m (hf.mono_set ha) (hf.mono_set hb),
      value_add hg hh hu, measureReal_union hd m (finite ha).ne (finite hb).ne, mul_add,
      add_sub_add_comm]
    exact (abs_add_le ..).trans (add_le_add (bg _ hu _ hf ε he) (bh _ hu _ hf ε he))
  · intro t ht
    have d := half_pos hδ
    refine ⟨_, hx t ht (ball_mem_nhds _ d), fun a ha hs' => ?_⟩
    obtain ⟨h, hh, H⟩ := atom (∫ s in a, q s) (hs t ht) d
    refine ⟨_, hh, fun u hu f hf ε he => H _ hu _ _ fun z hz => ?_⟩
    have qi := hq.mono_set ha
    have ea : IntegrableOn (fun s => q s (u.uncurry z)) a :=
      (ContinuousLinearMap.apply ℝ ℝ (u.uncurry z)).integrable_comp qi
    rw [ContinuousLinearMap.integral_apply qi, ← integral_sub ea (hf.mono_set ha),
      ← Real.norm_eq_abs]
    refine norm_setIntegral_le_of_norm_le_const (finite ha) fun s hs => he _ (ha hs) z ?_
    have hs'' : dist (x s) (x t) < δ/2 := hs' hs
    exact lt_of_le_of_lt (dist_triangle z (x t) (x s))
      ((add_lt_add hz ((dist_comm _ _).trans_lt hs'')).trans_eq (add_halves δ))

end Photocell

end

/-! ## Single ray sensor -/

open Stabilization.Branching Stabilization.Branching.Stab

open Bichar Ultra SmoothBranching.EAlg Stabilization.Branching.EAlg SmoothBranching.Stab.Port Stabilization.Branching.Stab.Port SmoothBranching.Stab.Port.Control Stabilization.Branching.Stab.Port.Control SmoothBranching.Stab.Laser Stabilization.Branching.Stab.Laser SmoothBranching.Stab.Laser.Ray Stabilization.Branching.Stab.Laser.Ray SmoothBranching.Stab.Pole Stabilization.Branching.Stab.Pole
open _root_.Set MeasureTheory
open Real (exp log)
open scoped Topology FastInstances Weyl.Fast

set_option quotPrecheck false
local notation "G" => Ten ℝ
local notation "Row" => G →L[ℝ] ℝ
local notation "Fields" => Ground G
local notation "B" => pulse.sub
local notation "K" => pulse.K

lemma tap_bound {q : Hy G} {u : G} (hq : Near (𝓝 u) q)
    (hs : Sliced (Reduced.decode u)) {p : Hy (V 3)} (hp : Ev (p ≠ 0)) :
    ‖tap (q, p)‖ ≲ ‖p‖ := by
  let n : Hy (V 3) := ‖p‖⁻¹ • p
  have hn : Ev (n ∈ Metric.sphere 0 1) := by
    filter_upwards [hp] with j hj
    rw [Metric.mem_sphere, dist_zero_right, norm_smul,
      Real.norm_of_nonneg (by positivity), inv_mul_cancel₀ (norm_ne_zero_iff.mpr hj)]
  obtain ⟨v, hv, hn'⟩ := (isCompact_sphere ..).exists_near hn

  have hne : v ≠ 0 := fun he => by simp [he] at hv
  have H : ‖tap (q, n)‖ ≲ 1 :=
    ((hq.prodMk hn').map_nhds (tap_cd (n := 0) (p := (u, v)) hs hne).continuousAt).bV
  apply Bound.unzoomV _ (hp.mono norm_ne_zero_iff.mpr)
  refine Bound.trans (.of_ev_eq ?_) H
  filter_upwards [hp] with j hj
  dsimp only [n]
  rw [tap_smul _ _ (by positivity)]

variable [Base] [Layout] [Plan] [Fill.Rim] (e : Cal.Env)

local notation "b" => Base.show0 e
local notation "g" => (b).site.i
local notation "u₀" => (b).u.uncurry
local notation "κ" => (b).rates.κ

def row (z : Sky) (t : ℝ) : Row :=
  tap (u₀ (z.atTime g t).1, (z.atTime g t).2)

def reading (s₀ : Song e.θ) (z : Sky) (t : ℝ) : ℝ :=
  Sky.rhs g (Sky.variation u₀ s₀.u.uncurry) (z.atTime g t)

variable {e} {i : Passive e.n} {z : Hy Sky} {t : Hy ℝ}

namespace Stop

variable (h : Stop e i z t)
include h

lemma row_bound :
    ‖row e z t‖ ≲ exp (-(t*κ)) := by
  have hx : Ev (sp (z.atTime g t).1 ∈ Ha.ki) :=
    h.seat_at.mono fun h => h.radius.le.trans (by norm_num)
  obtain ⟨u, hu, hs⟩ := h.shade hx ((z.atTime g t).1 0)
  exact (tap_bound hu hs (h.lives_at.mono fun h => h.finish.2)).trans h.momentum

lemma reads (s₀ : Hy (Song e.θ)) :
    Ev (reading e s₀ z t =
      row e z t (echoWave (b).toTake s₀ (t, echoRay e z t))) := by
  filter_upwards [h.seat_at] with j hj
  simp only [echoWave, Function.comp_apply, h.point]
  exact rhs_tap _ hj.decode

lemma regular :
    Ev (ContinuousAt (fun t => (z.atTime g t).1) t ∧
      ContinuousAt (row e z) t ∧
      ‖sp (z.atTime g t).1‖ < 1/2) := by
  filter_upwards [h.seat_at, h.lives_at] with j hj hl
  have cr := hl.deriv.continuousAt
  have cx : ContinuousAt (fun t => (z.atTime g t).1) t :=
    continuousAt_id.tx cr.fst
  refine ⟨cx, ?_, ((norm_le_rad _).trans_lt hj.radius).trans (by norm_num)⟩
  have hs := (Reduced.sliced_decode _).mpr hj.good
  exact (tap_cd (n := 0) (p := (_, (z.atTime g t).2)) hs
    hl.finish.2).continuousAt.comp
      (f := fun t => (u₀ (z.atTime g t).1, (z.atTime g t).2))
      ((h.cont.continuousAt.comp cx).prodMk cr.snd)

variable {δ : Hy ℝ} {τ : Hy (Take e.θ)} {s₀ s : Hy (Song e.θ)}
  (w : Echo e i δ τ s₀ s)

lemma decay : exp (-(t*κ)) * exp (t/2) ≲ exp (t*(1/4)) := by
  simp only [← Real.exp_add, div_eq_mul_inv, ← mul_neg, ← mul_add]
  apply h.early.exp_compare
  linarith [h.speed]

include w

lemma cost : reading e s₀ z t ≲[B] exp (t*(1/4)) := by
  refine Budget.Bound.trans (.of_ev_eq (h.reads s₀)) ?_
  have hv : ‖echoWave (b).toTake s₀ (t, echoRay e z t)‖ ≲[B] exp (t/2) :=
    (w.jet h.along).val
  vgrow [hv, h.row_bound, h.decay]

lemma tube (ht : Ev (-log K ≤ t))
    {y : Hy (V 4)} (hy : Ev (y ∈ Metric.ball (z.atTime g t).1 pulse.a)) :
    row e z t (s.u.uncurry y) - reading e s₀ z t ≺[B] 1 := by
  have gap := w.tube h.toTripod h.along ht (y := y)
    (.of_le (.of_forall (norm_nonneg _)) (by
      simpa only [h.point, dist_eq_norm] using hy.mono (fun hj => (Metric.mem_ball.mp hj).le)
    ))
  let v : Hy G := s.u.uncurry y - echoWave (b).toTake s₀ (t, echoRay e z t)
  have eq : Ev (row e z t (s.u.uncurry y) - reading e s₀ z t = row e z t v) := by
    filter_upwards [h.reads s₀] with j hj
    rw [hj, ← map_sub]
  refine Budget.Bound.trans_strict (.of_ev_eq eq) ?_
  have hv : ‖v‖ ≺[B] exp (t/2) := gap
  have hb := h.decay.trans (h.early.exp_bound (by norm_num))
  vgrow [hv, h.row_bound, hb]

end Stop

section

omit [Base] [Layout] [Plan] [Fill.Rim]
lemma combine {T U C ε v : ℝ} {f : ℝ → ℝ} (h : T ≤ U)
    (hi : IntegrableOn f (Iic U))
    (hc : ∀ s ≤ U, |f s| ≤ C * |exp (s*(1/4))|)
    (ha : |v - ∫ s in Icc T U, f s| ≤ ε * MeasureTheory.volume.real (Icc T U)) :
    |v - ∫ s in Iic U, f s| ≤ ε*(U-T) + C*(exp ((1/4)*T) / (1/4)) := by
  have pos : (0:ℝ) < 1/4 := by norm_num
  rw [integral_Icc_eq_integral_Ioc, Real.volume_real_Icc,
    max_eq_left (sub_nonneg.mpr h)] at ha
  rw [← Iic_union_Ioc_eq_Iic h, setIntegral_union (Iic_disjoint_Ioc le_rfl)
    measurableSet_Ioc (hi.mono_set (Iic_subset_Iic.mpr h)) (hi.mono_set Ioc_subset_Iic_self),
    add_comm, ← sub_sub]
  refine (abs_sub _ _).trans (add_le_add ha ?_)
  rw [← integral_exp_mul_Iic pos T, ← integral_const_mul, ← Real.norm_eq_abs]
  apply norm_integral_le_of_norm_le ((integrableOn_exp_mul_Iic pos T).const_mul C)
  filter_upwards [ae_restrict_mem measurableSet_Iic] with s hs
  simpa only [Real.norm_eq_abs, Real.abs_exp, mul_comm s] using hc s (le_trans hs h)

end

def Measures (T d : ℝ) (z : Sky) (h : Fields) : Prop :=
  Photocell h ∧ ∀ u : Fields, Continuous u.uncurry →
    ∀ f : ℝ → ℝ, IntegrableOn f (Icc T z.t) → ∀ ε : ℝ,
    (∀ t ∈ Icc T z.t, ∀ y ∈ Metric.ball (z.atTime g t).1 d,
      |row e z t (u.uncurry y) - f t| ≤ ε) →
    |Photocell.value h u - ∫ t in Icc T z.t, f t| ≤ ε * MeasureTheory.volume.real (Icc T z.t)

local notation "T" => -log K

lemma exists_measures (h : Strip e i) (hz : Near (𝓝 (Layout.spot e i)) z) :
    ∃ v : Hy Fields, Ev (Measures (e := e) (T) pulse.a z v) := by
  have r : Ev (∀ t ≤ z.t,
      ContinuousAt (fun t => (z.atTime g t).1) t ∧
      ContinuousAt (row e z) t ∧
      ‖sp (z.atTime g t).1‖ < 1/2) :=
    ev_forall.mpr fun _ => ev_imp.mpr fun ht => Stop.regular ⟨h, hz, ht⟩
  apply ev_exists.mp
  filter_upwards [r, pulse.a_pos] with j hr hd
  have cd : ContinuousOn (row e z) (Icc (T) z.t) :=
    fun _ ht => (hr _ ht.2).2.1.continuousWithinAt
  exact Photocell.segment isCompact_Icc
    (fun _ ht => (hr _ ht.2).1.continuousWithinAt)
    (fun _ ht => (hr _ ht.2).2.2)
    (cd.integrableOn_compact isCompact_Icc) hd

/-- One-ray sensor, with error smaller than the reciprocal of every
subpower loss. Importantly the sensor does not depend on the exact
background, twist, or the pair of songs being compared. -/
public lemma Strip.dial (h : Strip e i) (hz : Near (𝓝 (Layout.spot e i)) z) :
    ∃ v : Hy Fields, Ev (Photocell v) ∧
      ∀ {δ : Hy ℝ} {τ : Hy (Take e.θ)} {s₀ s : Hy (Song e.θ)}, Echo e i δ τ s₀ s →
      Photocell.value v s.u - refrain e s₀ z ≺[B] 1 := by
  obtain ⟨v, hv⟩ := exists_measures h hz
  refine ⟨v, hv.mono (fun h => h.1), ?_⟩
  intro δ τ s₀ s w
  obtain ⟨C, c, -, cost⟩ := (B).uniform (fun t => t ≤ z.t) (reading e s₀ z)
    (fun t => exp (t*(1/4))) (fun _ ht => Stop.cost ⟨h, hz, ht⟩ w)
  obtain ⟨ε, d, -, error⟩ := (B).uniform_little
    (fun p : ℝ × V 4 => p.1 ∈ Icc (T) z.t ∧ p.2 ∈ Metric.ball (z.atTime g p.1).1 pulse.a)
    (fun p => row e z p.1 (s.u.uncurry p.2) - reading e s₀ z p.1)
    (fun _ => 1)
    (fun _ hp => (Stop.tube ⟨h, hz, hp.left.right⟩ w hp.left.left hp.right).little)
  have t₀ : z.t ≲ 1 := (hz.fst.apply 0).bS
  have le : Ev ((T) ≤ z.t) := by ugrow [t₀, pulse.log_pos, pulse.huge.log.one_strict]

  have bound : Ev (|Photocell.value v s.u - refrain e s₀ z| ≤
      ε*(z.t - (T)) + C*(pulse.a / (1/4))) := by
    filter_upwards [hv, cost, error, le, w.base_ok hz, w.cont, pulse.K_pos]
      with j hv cost error le ok cont k
    have hi : IntegrableOn (reading e s₀ z) (Iic z.t) := ok.int
    rw [show pulse.a = exp ((1/4)*(T)) by
      rw [Scale.a, Real.rpow_def_of_pos k]; congr 1; ring]
    apply combine le hi cost
    refine hv.2 s.u cont _ (hi.mono_set Icc_subset_Iic_self) _ (fun t ht y hy => ?_)
    simpa only [abs_one, mul_one] using error (t, y) ⟨ht, hy⟩
  have hlog : log K ≲[B] 1 := pulse.log_slim.1.mono pulse.slim_le
  ugrow [bound, t₀, hlog, c, d, pulse.a_sub]

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Iris
