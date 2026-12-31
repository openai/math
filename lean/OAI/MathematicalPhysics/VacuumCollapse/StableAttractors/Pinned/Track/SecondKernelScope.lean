module

public import Mathlib.Analysis.Calculus.Deriv.Prod
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Pinned.Track.Tracks
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ray.Flows
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ray.Algebra
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ray.Infinitesimal
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcXLemmas
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoLorentzTopology
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcDot
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ray.Hamilton
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcParamInv
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ray.Change
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcAxes
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.WaveTransportMetric
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoTensorBaseCalc
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcFastAdditive

/-!
# Backward shooting and local chart budgets

Actual and regular-extension shots, on a common compact chart budget
for both; phase gradient from the contact identity; choice of open tubes;
geometric setup of the last short segment in the wedge; comparison of ray
labels before/after that segment. `Width` proves the conormal estimates.
"Backward" means from endpoint toward launch, regardless of time order.

Implementation file for `Track`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Pinned.Track

open scoped Accelerate FastAdditive

set_option autoImplicit false

@[expose] public section
noncomputable section

open Set Filter Topology

abbrev Metric := X 4 → Mat 4

/-- Endpoint space: `((launch time, event), spatial momentum)`. -/
abbrev W := Base × X 3

abbrev Ph := Ray.Phase 3

/-- The event time, as distinct from launch time (`y.1`). -/
def tm (y : Base) : ℝ := y.2 0

namespace W
def z (w : W) : Ph := (X.tail w.1.2, w.2)
def of (s t : ℝ) (z : Ph) : W := ((s, Ray.event t z), z.2)
def args (w : W) := (tm w.1, w.1.1, w.z)

@[simp] lemma ev (w : W) : Ray.event (tm w.1) w.z = w.1.2 :=
  X.cons_tail _
@[simp] lemma z_of (s t : ℝ) (z : Ph) : (of s t z).z = z :=
  Prod.ext (X.tail_cons t z.1) rfl
@[simp] lemma tm_of (s t : ℝ) (z : Ph) : tm (of s t z).1 = t :=
  X.cons_zero t z.1
@[simp] lemma s_of (s t : ℝ) (z : Ph) : (of s t z).1.1 = s := rfl
@[simp] lemma q_of (s t : ℝ) (z : Ph) : (of s t z).2 = z.2 := rfl
@[simp] lemma of_z (w : W) : of w.1.1 (tm w.1) w.z = w :=
  Prod.ext (Prod.ext rfl w.ev) rfl

def argsL : W →L[ℝ] ℝ × ℝ × Ph := LinearMap.toContinuousLinearMap
  { toFun := args
    map_add' := by intros; rfl
    map_smul' := by intros; rfl }

lemma ca (k : ℕ∞) (w : W) : CAt k args w := argsL.contDiff.contDiffAt
end W

/-- Full phase label of an endpoint. -/
def label (g : Metric) (w : W) : Ph := Ray.flow g 0 (tm w.1) w.1.1 w.z

abbrev Flies (g : Metric) (w : W) := Ray.Flows g 0 (tm w.1) w.1.1 w.z

/-- Replace endpoint momentum by launch momentum (keeping spacetime event). -/
def turn (g : Metric) (w : W) : W := (w.1, (label g w).2)

variable {g : Metric} {w : W} {k : ℕ∞}

lemma label_reg (h : Flies g w) : CAt 1 (label g) w := h.reg.comp w (W.ca _ _)
lemma turn_reg (h : CAt k (label g) w) : CAt k (turn g) w :=
  contDiffAt_fst.prodMk h.snd

lemma flies_near (h : Flies g w) : ∀ᶠ v in 𝓝 w, Flies g v :=
  (W.ca 1 w).continuousAt.eventually h.eventually

lemma turn_self (hs : tm w.1 = w.1.1) : turn g w = w := by
  simp only [turn, label, hs, Ray.flow_self]; rfl

/-- At endpoint w, local shooting chart: regular `turn`, with inverse recording
the endpoint momentum `q`. We will also need the higher regularity version
when the whole backward segment is in a smooth region; see `Hit.reg_of`. -/
structure Hit (g : Metric) (q : W → X 3) (w : W) : Prop where
  flies : Flies g w
  inj : Function.Injective (fderiv ℝ (turn g) w)
  left : ∀ᶠ v in 𝓝 w, q (turn g v) = v.2

variable {q : W → X 3}

lemma Hit.reg_of (h : Hit g q w) (hk : 1 ≤ k) (r : CAt k (label g) w) :
    CAt k q (turn g w) :=
  ((CAt.inverse_facts (turn_reg r) hk h.inj).2.1 (fun u => (u.1, q u))
    (h.left.mono fun _ hv => Prod.ext rfl hv)).snd

/-- Shooting chart for endpoint events close to launch. At zero time span,
the momentum-to-momentum map is the identity; use inverse function theorem. -/
lemma exists_shoot (h : Flies g w) (hs : tm w.1 = w.1.1) :
    ∃ q, ∀ᶠ v in 𝓝 w, Hit g q v := by
  let p := fun v : W => (label g v).2
  have r : ∀ᶠ v in 𝓝 w, CAt 1 p v := (flies_near h).mono fun _ k => (label_reg k).snd
  have i : Function.Injective (fderiv ℝ (fun z => p (w.1, z)) w.2) := by
    have e : (fun z => p (w.1, z)) = id := by
      funext z
      have t := congrArg Prod.snd (turn_self (w := (w.1, z)) (g := g) hs)
      exact t
    rw [e, fderiv_id]; exact fun _ _ e => e
  have inj := triangular_injective (r.self_of_nhds.differentiableAt (by simp)) i
  have inj' := (CAt.inverse_facts (turn_reg (label_reg h)) le_rfl inj).2.2.2
  refine ⟨paramInv p w.2, ?_⟩
  filter_upwards [flies_near h, inj', (paramInv_spec r le_rfl i).1.eventually_nhds] with _ k i l
  exact ⟨k, i, l⟩

/-- Plane data: scale σ (to accommodate signed frequencies) and spacetime
covector for the linear phase on the initial slice; `p` is spatial part divided by σ. -/
abbrev Plane := ℝ × X 4

def Plane.p (a : Plane) : X 3 := a.1⁻¹ • X.tail a.2

def here (g : Metric) (σ : ℝ) (w : W) : Plane := (σ, σ • Ray.cov (g w.1.2) 0 w.2)

lemma here_p {σ : ℝ} (h : σ ≠ 0) : (here g σ w).p = w.2 := by
  simp [Plane.p, here, Ray.cov, h]

/-- Shooting prescription throughout a tube: metric, shooting inverse,
and common plane data (thus fixed launch momentum). -/
structure Shot where
  g : Metric
  q : W → X 3
  a : Plane

def eventL : ℝ × Ph →L[ℝ] X 4 := LinearMap.toContinuousLinearMap
  { toFun := fun x => Ray.event x.1 x.2
    map_add' := by intros; apply X.cons_add
    map_smul' := by intros; apply X.cons_smul }

@[fun_prop] lemma tm_cont : Continuous tm := (continuous_apply _).comp continuous_snd

namespace Shot
variable (S : Shot)

/-- Lift to the shooting graph `w.2 = q (w.1, launch momentum)`. -/
def endpt (y : Base) : W := (y, S.q (y, S.a.p))

/-- Launch event. -/
def launch (y : Base) := Ray.event y.1 (label S.g (S.endpt y))

/-- Phase: lift, then evaluate ⟨plane covector, launch event⟩. -/
def phase (y : Base) := S.a.2 ⬝ᵥ S.launch y

/-- Phase gradient via the full ray covector at the endpoint. -/
def stamp (y : Base) := (here S.g S.a.1 (S.endpt y)).2

structure At (y : Base) : Prop where
  nz : S.a.1 ≠ 0
  hit : Hit S.g S.q (S.endpt y)
  turn : turn S.g (S.endpt y) = (y, S.a.p)

variable {S} {y : Base}
namespace At

lemma label_p (h : S.At y) : (label S.g (S.endpt y)).2 = S.a.p := by
  have := congrArg Prod.snd h.turn; exact this
lemma flies (h : S.At y) : Flies S.g (S.endpt y) := h.hit.flies

lemma qreg (h : S.At y) : CAt 1 S.q (y, S.a.p) :=
  h.turn ▸ h.hit.reg_of le_rfl (label_reg h.flies)

lemma reg (h : S.At y) : CAt 1 S.endpt y :=
  contDiffAt_id.prodMk (h.qreg.comp y (contDiffAt_id.prodMk contDiffAt_const))

lemma launch_reg (h : S.At y) : CAt 1 S.launch y :=
  eventL.contDiff.contDiffAt.comp y
    (contDiffAt_fst.prodMk ((label_reg h.flies).comp _ h.reg))

/-- Extended Hamilton contact relation along the ray gives the gradient:
the momentum variation (derivative of `q`) drops out. -/
lemma phase_dot (h : S.At y) (x : X 4) :
    fderiv ℝ S.phase y (0, x) = S.stamp y ⬝ᵥ x := by
  let w := S.endpt y
  let r := fun y : Base => S.q (y, S.a.p)
  have hr : DifferentiableAt ℝ r y :=
    (h.qreg.differentiableAt (by simp)).comp y (differentiableAt_id.prodMk (differentiableAt_const _))
  have ha := W.argsL.hasFDerivAt.comp y ((hasFDerivAt_id _).prodMk hr.hasFDerivAt)
  let M := fderiv ℝ (fun u : ℝ × ℝ × Ph => Ray.flow S.g 0 u.1 u.2.1 u.2.2) w.args
  have hf := (h.flies.reg.differentiableAt (by simp)).hasFDerivAt.comp y ha
  have d := (dotCLM _ S.a.2).hasFDerivAt.comp y
    (eventL.hasFDerivAt.comp y (hasFDerivAt_fst.prodMk hf))
  let dz : Ph := (X.tail x, fderiv ℝ r y (0, x))
  let b := M (x 0, 0, dz)
  have c : S.a.p ⬝ᵥ b.1 = w.2 ⬝ᵥ X.tail x - Ray.ham (S.g w.1.2) 0 w.2 * x 0 := by
    rw [← h.label_p, ← w.ev]
    have e := h.flies.ext_contact (x 0) 0 dz
    simp only [Ray.theta, mul_zero, sub_zero] at e
    exact e
  calc
    _ = S.a.2 ⬝ᵥ X.cons 0 b.1 :=
      DFunLike.congr_fun d.fderiv (0, x)
    _ = S.a.1 * (S.a.p ⬝ᵥ b.1) := by
      rw [X.dot_tail]
      simp [Plane.p, smul_dotProduct, h.nz]
    _ = _ := by
      change _ = (S.a.1 • Ray.cov (S.g w.1.2) 0 w.2) ⬝ᵥ x
      rw [c, smul_dotProduct, X.dot_tail (Ray.cov _ _ _)]
      simp [Ray.cov, sub_eq_neg_add]

lemma phase_pd (h : S.At y) (j : Fin 4) :
    pd (.inr j) S.phase y = S.stamp y j := by
  rw [pd, axis_inr, h.phase_dot, axis_pi]
  simp

end At
end Shot

abbrev Rad (m : Mat 4) (q : X 3) := 0 < Ray.radicand m 0 q

lemma flies_temp (h : Flies g w) : TemporalAt 2 g w.1.2 :=
  w.ev ▸ h.start.metric

lemma flies_rad (h : Flies g w) : Rad (g w.1.2) w.2 := by
  rw [← w.ev]; exact h.start.rad

/-- Algebraic principal bend. -/
def rod (x : ℝ × Mat 4 × X 3) : X 4 :=
  ((2 : ℝ) * (x.2.1.inv 0 0)⁻¹ * x.1) • Ray.vel x.2.1 0 x.2.2

lemma rod_reg {σ : ℝ} {m : Mat 4} {q : X 3} (h : Temporal m) (r : Rad m q) :
    CAt ⊤ rod (σ, m, q) := by
  have hi : CAt ⊤ (fun g : Mat 4 => g.inv 0 0) m :=
    ((contDiffAt_pi.mp ((contDiffAt_pi.mp (Mat.smoothAt_inv h.1.det)) 0)) 0)
  refine ((contDiffAt_const.mul ?_).mul contDiffAt_fst).smul ?_
  · exact (hi.inv h.inv_zero_neg.ne).comp (σ, m, q) (f := fun x => x.2.1) contDiffAt_snd.fst
  · exact (Ray.vel_reg h r).comp (σ, m, q) (f := fun x => (x.2.1, 0, x.2.2))
       (contDiffAt_snd.fst.prodMk (contDiffAt_const.prodMk contDiffAt_snd.snd))

/-- Transport vector (`Ride.bend`): twice the principal metric applied
to the full scaled covector. -/
def bat (g : Metric) (a : Plane) (w : W) := rod (a.1, g w.1.2, w.2)

variable {a : Plane}

lemma bat_ne (h : Flies g w) (hn : a.1 ≠ 0) : bat g a w 0 ≠ 0 := by
  have t := (flies_temp h).temporal
  simp only [bat, rod, Pi.smul_apply, smul_eq_mul]
  exact mul_ne_zero (mul_ne_zero
    (mul_ne_zero (by norm_num) (inv_ne_zero t.inv_zero_neg.ne)) hn)
    (Ray.vel_pos t (flies_rad h)).ne'

lemma bat_eq (h : Flies g w) :
    bat g a w = (2 : ℝ) • (Wave.wpOf (g w.1.2)).ell.mv (here g a.1 w).2 := by
  simp only [here, (flies_temp h).temporal.ell_wpOf, Mat.smul_mv, Mat.mv_smul, bat, rod, mul_smul]
  rw [smul_comm _ a.1]
  rfl

lemma null (h : Flies g w) (σ : ℝ) :
    (Wave.wpOf (g w.1.2)).ell.bil (here g σ w).2 (here g σ w).2 = 0 := by
  have t := (flies_temp h).temporal
  simp [here, t.ell_wpOf, Ray.inv_bil_cov t (flies_rad h).le]

def ofL : ℝ × ℝ × Ph →L[ℝ] W :=
  let fst := ContinuousLinearMap.fst ℝ ℝ (ℝ × Ph)
  let snd := ContinuousLinearMap.snd ℝ ℝ (ℝ × Ph)
  let z := (ContinuousLinearMap.snd ℝ ℝ Ph).comp snd
  (fst.prod (eventL.comp snd)).prod ((ContinuousLinearMap.snd ℝ _ _).comp z)

/-- Hamiltonian ODE in endpoint space at fixed launch time. -/
def field (g : Metric) (w : W) := W.of 0 1 (Ray.rhs g 0 (tm w.1) w.z)

lemma field_reg (h : Flies g w) : CAt 1 (field g) w := by
  have c := W.ca 1 w
  have b := h.start.reg_rhs.comp w (f := fun w => (tm w.1, w.z))
    (c.fst.prodMk c.snd.snd)
  exact ofL.contDiff.contDiffAt.comp w
    (contDiffAt_const.prodMk (contDiffAt_const.prodMk b))

/-- Spacetime component of `field`: velocity normalized by time.
Also `bat` divided by its time component (`pace_eq`). -/
def pace (g : Metric) (w : W) := Ray.event 1 (Ray.rhs g 0 (tm w.1) w.z)

lemma pace_eq (h : Flies g w) : bat g a w 0 • pace g w = bat g a w := by
  unfold pace bat rod
  rw [h.start.base, h.start.tick_eq, ← w.ev]
  rw [Pi.smul_apply, smul_eq_mul, mul_smul]
  exact congrArg (_ • ·) (smul_inv_smul₀ h.start.velocity_pos.ne' _)

def Shot.b (S : Shot) (y : Base) := bat S.g S.a (S.endpt y)

/-! ## Common patch for rough and regular rays -/

/-- Common geometry on `D`: upper and lower cuts (`u`, `l`), actual
and regular-extension metrics (`g`, `h`), spatial weights, and tail
power `m`. Launch in `low` (strictly under the lower cut), rays used in
`wet` (strictly under the upper cut). -/
structure Patch where
  g : Metric
  h : Metric
  D : Set (X 4)
  u : X 4 → ℝ
  l : X 4 → ℝ
  wt : Fin 4 → ℝ
  m : ℝ

namespace Patch
variable (P : Patch)

def low := {x | x ∈ P.D ∧ P.l x < 0}
def wet := {x | x ∈ P.D ∧ P.u x < 0}
def tail := P.wet \ P.low
def rad (x : X 4) := P.l x - P.u x
def cost (d : ℝ) (i : Fin 4) := d ^ (- P.wt i)

/-- The actual metric is temporal, C² throughout and smooth in `wet`.
It agrees with the smooth extension up through a conormal tail of
size (`rad` = barrier separation) ^ m. -/
structure Sound : Prop where
  openD : IsOpen P.D
  metric (x) : x ∈ P.D → TemporalAt 2 P.g x
  smooth (x) : x ∈ P.wet → CAt ⊤ P.g x
  reg (x) : x ∈ P.D → TemporalAt ⊤ P.h x
  eq : EqOn P.g P.h P.low
  upper (x) : x ∈ P.D → CAt 1 P.u x
  lower (x) : x ∈ P.D → CAt 1 P.l x
  rad (x : X 4) : x ∈ P.D → P.rad x ∈ Icc 0 1
  wt (i) : P.wt i ∈ Icc 0 1
  clock : P.wt 0 = 0
  depth : 1 ≤ P.m
  gap (x : ℋ (X 4)) : Ev (x ∈ P.tail) →
    ordinary.Sym ⊤ (P.g - P.h) x (P.cost (P.rad x)) (P.rad x ^ P.m)

namespace Sound
variable {P} (h : P.Sound)
include h

lemma sub : P.low ⊆ P.wet := by
  rintro x ⟨hx, hn⟩
  exact ⟨hx, lt_of_le_of_lt (sub_nonneg.mp (h.rad x hx).1) hn⟩

lemma open_low : IsOpen P.low := by
  refine isOpen_iff_mem_nhds.mpr ?_
  rintro x ⟨hx, hn⟩
  exact (h.openD.eventually_mem hx).and ((h.lower _ hx).continuousAt.eventually (gt_mem_nhds hn))

lemma open_wet : IsOpen P.wet := by
  refine isOpen_iff_mem_nhds.mpr ?_
  rintro x ⟨hx, hn⟩
  exact (h.openD.eventually_mem hx).and ((h.upper _ hx).continuousAt.eventually (gt_mem_nhds hn))

lemma pos {x : X 4} (hx : x ∈ P.tail) : P.rad x ∈ Ioc 0 1 :=
  ⟨sub_pos.mpr (hx.1.2.trans_le (not_lt.mp fun hn => hx.2 ⟨hx.1.1, hn⟩)),
    (h.rad _ hx.1.1).2⟩

end Sound
end Patch

def slope (g : Metric) (f : X 4 → ℝ) (w : W) := fderiv ℝ f w.1.2 (pace g w)

lemma pace_cont (h : Flies g w) : ContinuousAt (pace g) w :=
  (field_reg h).fst.snd.continuousAt

lemma slope_cont (h : Flies g w) {f : X 4 → ℝ} (hf : CAt 1 f w.1.2) :
    ContinuousAt (slope g f) w :=
  ((hf.continuousAt_fderiv (by simp)).comp (x := w) (f := fun w : W => w.1.2)
    continuousAt_fst.snd).clm_apply (pace_cont h)

/-- Expression at the door (evaluated on diagonal in `Ride.door`). -/
def hatch (g : Metric) (v : Plane × W) :=
  v.1.2 0 - (here g v.1.1 v.2).2 0 + bat g v.1 v.2 0

def touch (g : Metric) (v : Plane × W) : Finger :=
  (v.2.1.2, (here g v.1.1 v.2).2)

lemma here_cont {α : Type} {F : Filter α} {σ : ℝ} {τ : α → ℝ} {v : α → W}
    (h : Flies g w) (ht : Tendsto τ F (𝓝 σ)) (hw : Tendsto v F (𝓝 w)) :
    Tendsto (fun i => here g (τ i) (v i)) F (𝓝 (here g σ w)) := by
  have c := (flies_temp h).smooth.continuousAt.tendsto.comp hw.fst_nhds.snd_nhds
  have d := c.prodMk_nhds ((tendsto_const_nhds (x := (0 : ℝ))).prodMk_nhds hw.snd_nhds)
  have e := (Ray.cov_reg (flies_temp h).temporal (flies_rad h)).continuousAt.tendsto.comp d
  have r := ht.prodMk_nhds (ht.smul e)
  exact r

variable {v : Plane × W}

lemma touch_cont (h : Flies g v.2) : ContinuousAt (touch g) v :=
  let i := tendsto_id (x := 𝓝 v)
  i.snd_nhds.fst_nhds.snd_nhds.prodMk_nhds
    (here_cont h i.fst_nhds.fst_nhds i.snd_nhds).snd_nhds

lemma bat_reg (h : Flies g v.2) : CAt 0 (fun v : Plane × W => bat g v.1 v.2) v := by
  have c : CAt 0 (fun v : Plane × W => g v.2.1.2) v :=
    ((flies_temp h).smooth.of_le (by simp)).comp v contDiffAt_snd.fst.snd
  exact ((rod_reg (flies_temp h).temporal (flies_rad h)).of_le (by simp)).comp v
    (contDiffAt_fst.fst.prodMk (c.prodMk contDiffAt_snd.snd))

lemma hatch_cont (h : Flies g v.2) : ContinuousAt (hatch g) v :=
  ((continuousAt_pi.mp continuousAt_fst.snd 0).sub
    (continuousAt_pi.mp (touch_cont h).snd 0)).add (continuousAt_pi.mp (bat_reg h).continuousAt 0)

abbrev Seg (g : Metric) (D : Set (X 4)) (w : W) :=
  Ray.Segment g (tm w.1) w.1.1 w.z D

lemma seg_near {D : Set (X 4)} (h : Seg g D w) (hD : IsOpen D) :
    ∀ᶠ v in 𝓝 w, Seg g D v :=
  (W.ca 1 w).continuousAt.eventually (h.eventually hD)

lemma seg_self {D : Set (X 4)} (hs : tm w.1 = w.1.1)
    (hd : w.1.2 ∈ D) (ht : TemporalAt 2 g w.1.2) (hn : w.2 ≠ 0) :
    Seg g D w := by
  unfold Seg; rw [← hs]
  refine Ray.Segment.self (Ray.good_null.mpr ⟨w.ev.symm ▸ ht, hn⟩) ?_
  rwa [w.ev]

lemma label_smooth {D : Set (X 4)} (h : Seg g D w) (r : COn ⊤ g D) :
    CAt ⊤ (label g) w := by
  have c := h.reg_of (k := ⊤) (by simpa using r)
  exact c.comp w (W.ca _ _)

/-- Chart budget: compact set of tuples (plane data, endpoint),
valid for both metrics. -/
structure Scope (P : Patch) where
  sound : P.Sound
  K : Set (Plane × W)
  compact : IsCompact K
  q : W → X 3
  r : W → X 3
  c : ℝ
  C : ℝ
  pos : 0 < c
  le : c ≤ C
  actual {v : Plane × W} : v ∈ K → Hit P.g q v.2
  regular {v : Plane × W} : v ∈ K → Hit P.h r v.2
  segment {v : Plane × W} : v ∈ K → Seg P.h P.D v.2
  nonzero {v : Plane × W} : v ∈ K → v.1.1 ≠ 0
  hatch {v : Plane × W} : v ∈ K → c ≤ |hatch P.g v|
  upper {v : Plane × W} : v ∈ K → slope P.g P.u v.2 ∈ Icc c C
  lower {v : Plane × W} : v ∈ K → slope P.g P.l v.2 ∈ Icc c C

variable {P : Patch}

namespace Scope
variable (S : Scope P)
lemma mem (h : v ∈ S.K) : v.2.1.2 ∈ P.D := v.2.ev ▸ (S.segment h).start

lemma smooth (h : v ∈ S.K) : CAt ⊤ (label P.h) v.2 :=
  label_smooth (S.segment h) fun x hx => (S.sound.reg x hx).smooth

def act (a : Plane) : Shot := ⟨P.g, S.q, a⟩
def reg (a : Plane) : Shot := ⟨P.h, S.r, a⟩

end Scope

/-- Base of a chart: zero time span, transverse momentum. -/
structure Anchor (P : Patch) (w : W) : Prop where
  sound : P.Sound
  zero : tm w.1 = w.1.1
  mem : w.1.2 ∈ P.D
  mom : w.2 ≠ 0
  up : 0 < slope P.g P.u w
  lo : 0 < slope P.g P.l w

/-- Choose a fixed compact budget around the anchor. Also ensure every
phase-space finger (`touch`: event with scaled covector) falls in the
desired neighborhood. -/
lemma Anchor.scope {σ : ℝ} {U : Set Finger}
    (h : Anchor P w) (hn : σ ≠ 0)
    (hu : U ∈ 𝓝 (touch P.g (here P.g σ w, w))) :
    ∃ S : Scope P, S.K ∈ 𝓝 (here P.g σ w, w) ∧ MapsTo (touch P.g) S.K U := by
  let v := (here P.g σ w, w)
  have fg := (seg_self h.zero h.mem (h.sound.metric _ h.mem) h.mom).flows
  have fh := seg_self h.zero h.mem ((h.sound.reg _ h.mem).of_le le_top) h.mom
  obtain ⟨q, hq⟩ := exists_shoot fg h.zero
  obtain ⟨r, hr⟩ := exists_shoot fh.flows h.zero
  have hn' : v.1.1 ≠ 0 := hn
  have nz : 0 < |hatch P.g v| := by
    rw [hatch, show (here P.g v.1.1 v.2).2 = v.1.2 from rfl, sub_self, zero_add]
    exact abs_pos.mpr (bat_ne fg hn')
  obtain ⟨c, hc, hc'⟩ := exists_between (lt_min nz (lt_min h.up h.lo))
  rw [lt_min_iff, lt_min_iff] at hc'
  obtain ⟨C, hC⟩ := exists_gt (max (slope P.g P.u w) (slope P.g P.l w))
  rw [max_lt_iff] at hC
  have pr : Tendsto Prod.snd (𝓝 v) (𝓝 w) := continuousAt_snd
  have b := (hq.and hr).and (seg_near fh h.sound.openD)
  have bu := (slope_cont fg (h.sound.upper _ h.mem)).eventually
    (Icc_mem_nhds hc'.2.1 hC.1)
  have bl := (slope_cont fg (h.sound.lower _ h.mem)).eventually
    (Icc_mem_nhds hc'.2.2 hC.2)
  have e := (pr.eventually (b.and (bu.and bl))).and
    (((touch_cont (v := v) fg).eventually hu).and
      ((continuousAt_fst.fst.eventually_ne hn').and
        ((hatch_cont (v := v) fg).abs.eventually (le_mem_nhds hc'.1))))
  obtain ⟨K, km, s, hk⟩ := local_compact_nhds e
  exact ⟨⟨h.sound, K, hk, q, r, c, C, hc, (hc'.2.1.trans hC.1).le,
    fun x => (s x).1.1.1.1, fun x => (s x).1.1.1.2, fun x => (s x).1.1.2,
    fun x => (s x).2.2.1, fun x => (s x).2.2.2,
    fun x => (s x).1.2.1, fun x => (s x).1.2.2⟩, km, fun _ x => (s x).2.1⟩

/-! ## Paths and launch tubes -/

/-- Another endpoint along this ray, keeping launch time. -/
def step (g : Metric) (w : W) (t : ℝ) :=
  W.of w.1.1 t (Ray.flow g 0 (tm w.1) t w.z)

/-- Interval between endpoint and launch. -/
def span (y : Base) := uIcc (tm y) y.1

variable {t r : ℝ} {y : Base}

@[simp] lemma step_self : step g w (tm w.1) = w := by simp [step]
@[simp] lemma step_tm : tm (step g w t).1 = t := W.tm_of ..
@[simp] lemma step_s : (step g w t).1.1 = w.1.1 := rfl

abbrev Moves (g : Metric) (w : W) (t : ℝ) := Ray.Flows g 0 (tm w.1) t w.z

lemma step_step (h : Moves g w t) (k : Moves g w r) :
    step g (step g w t) r = step g w r := by
  simp only [step, W.s_of, W.tm_of, W.z_of, h.flow_change k]

lemma step_der (h : Moves g w t) :
    HasDerivAt (step g w) (field g (step g w t)) t := by
  rw [field, step_tm]
  simp only [step, W.z_of]
  exact ofL.hasFDerivAt.comp_hasDerivAt t
    ((hasDerivAt_const _ _).prodMk ((hasDerivAt_id t).prodMk h.hasDerivAt))

lemma step_label (h : Flies g w) (k : Moves g w t) :
    label g (step g w t) = label g w := by
  simp only [label, step, W.s_of, W.tm_of, W.z_of, k.flow_change h]

lemma step_reg_of (r : CAt k (fun v : ℝ × ℝ × Ph => Ray.flow g 0 v.1 v.2.1 v.2.2)
    (tm w.1, t, w.z)) :
    CAt k (Function.uncurry (step g)) (w, t) := by
  have a := (W.ca k w).comp (w, t) contDiffAt_fst
  have b := r.comp (w, t) (f := fun v : W × ℝ => (tm v.1.1, v.2, v.1.z))
    (a.fst.prodMk (contDiffAt_snd.prodMk a.snd.snd))
  exact ofL.contDiff.contDiffAt.comp (w, t) (a.snd.fst.prodMk (contDiffAt_snd.prodMk b))

lemma step_cont (h : Moves g w t) : ContinuousAt (Function.uncurry (step g)) (w, t) :=
  (step_reg_of h.reg).continuousAt

lemma step_smooth {D : Set (X 4)} (h : Seg g D w) (r : COn ⊤ g D) (ht : t ∈ span w.1) :
    CAt ⊤ (Function.uncurry (step g)) (w, t) :=
  step_reg_of ((h.mono ht).reg_of (by simpa using r))

def seed (a : Plane) (x : X 4) : W := (start x, a.p)

/-- Forward shooting from launch event `x` with plane spatial momentum. -/
def go (g : Metric) (a : Plane) (x : X 4) := step g (seed a x)

lemma turn_back (h : Flies g w) (hp : a.p = (label g w).2) (m : Moves g w t) :
    go g a (Ray.event w.1.1 (label g w)) t = step g w t := by
  have e : seed a (Ray.event w.1.1 (label g w)) = step g w w.1.1 :=
    Prod.ext (Prod.ext (X.cons_zero w.1.1 (label g w).1) rfl) hp
  rw [go, e, step_step h m]

/-- For nearby endpoints and launch momenta one can shoot forward
from a nearby launch to the prescribed endpoint event. -/
lemma Hit.cover (h : Hit g q w) {O : Set (X 4)} (hx : O ∈ 𝓝 (Ray.event w.1.1 (label g w))) :
    ∀ᶠ u in 𝓝 (turn g w), ∀ a : Plane, a.p = u.2 → ∃ x ∈ O, (go g a x (tm u.1)).1 = u.1 := by
  have c : ContinuousAt (fun w => eventL (w.1.1, label g w)) w :=
    eventL.continuous.continuousAt.comp (continuousAt_fst.fst.prodMk (label_reg h.flies).continuousAt)
  rw [← (CAt.inverse_facts (turn_reg (label_reg h.flies)) le_rfl h.inj).1, eventually_map]
  filter_upwards [flies_near h.flies, c.eventually hx] with v f hx
  intro a ha
  have e := congrArg Prod.fst ((turn_back f ha f.start.flows).trans step_self)
  exact ⟨_, hx, e⟩

namespace Shot

variable (B : Shot)

/-- Event along the ray by endpoint shot, keeping launch time. -/
def arc (y : Base) (t : ℝ) := (step B.g (B.endpt y) t).1

/-- Event along the ray by forward shooting from launch event. -/
def line (x : X 4) (t : ℝ) := (go B.g B.a x t).1

@[simp] lemma arc_tm : tm (B.arc y t) = t := step_tm
@[simp] lemma arc_s : (B.arc y t).1 = y.1 := rfl
@[simp] lemma arc_now : B.arc y (tm y) = y := congrArg Prod.fst (step_self (w := B.endpt y))

@[simp] lemma launch_time : B.launch y 0 = y.1 := by simp [launch, Ray.event]

lemma arc_start : B.arc y y.1 = start (B.launch y) := Prod.ext B.launch_time.symm rfl

@[simp] lemma launch_start (x : X 4) : B.launch (start x) = x := by
  have e := B.arc_start (y := start x)
  rw [show (start x).1 = tm (start x) from rfl, arc_now] at e
  have := congrArg Prod.snd e; exact this.symm

/-- All subray endpoints to launch are valid. -/
structure Paths (D : Set Base) : Prop where
  op : IsOpen D
  atPt {y : Base} : y ∈ D → B.At y
  sub {y : Base} {t : ℝ} : y ∈ D → t ∈ span y → B.arc y t ∈ D
  same {y : Base} {t : ℝ} : y ∈ D → t ∈ span y → ∀ᶠ r in 𝓝 t, B.launch (B.arc y r) = B.launch y

variable {B} {x : X 4}

lemma go_self : go g a x (x 0) = seed a x := step_self

@[simp] lemma line_tm : tm (B.line x t) = t := step_tm

@[simp] lemma line_self : B.line x (x 0) = start x := by rw [line, go_self]; rfl

lemma At.run (h : B.At y) (m : Moves B.g (B.endpt y) t) :
    go B.g B.a (B.launch y) t = step B.g (B.endpt y) t :=
  turn_back h.flies h.label_p.symm m

lemma At.arc_line (h : B.At y) (m : Moves B.g (B.endpt y) t) :
    B.arc y t = B.line (B.launch y) t :=
  congrArg Prod.fst (h.run m).symm

lemma At.go_eq (h : B.At y) : go B.g B.a (B.launch y) (tm y) = B.endpt y :=
  (h.run h.flies.start.flows).trans step_self

lemma At.line_eq (h : B.At y) : B.line (B.launch y) (tm y) = y :=
  congrArg Prod.fst h.go_eq

lemma Paths.launch {D : Set Base} (h : B.Paths D) (hy : y ∈ D) (ht : t ∈ span y) :
    B.launch (B.arc y t) = B.launch y := (h.same hy ht).self_of_nhds

lemma Paths.step {D : Set Base} (h : B.Paths D) (hy : y ∈ D) (ht : t ∈ span y) :
    B.endpt (B.arc y t) = step B.g (B.endpt y) t := by
  rw [← (h.atPt (h.sub hy ht)).go_eq, h.launch hy ht, arc_tm]
  exact (h.atPt hy).run ((h.atPt hy).flies.mono ht)

variable (B)

/-- Tube by forward shooting. -/
def tube (O : Set (X 4)) (I : Set ℝ) :=
  {y : Base | ∃ x ∈ O, ∃ t ∈ I, B.line x t = y}

/-- Validity throughout `O × I`. Implies `Paths` for the image tube:
`arc` and `line` agree on `span`, labels there are preserved, and the
tube is open (`Hit.cover`). -/
structure OpenTube (O : Set (X 4)) (I : Set ℝ) : Prop where
  op : IsOpen O
  time {x : X 4} : x ∈ O → x 0 ∈ I
  session : IsOpen I
  interval : OrdConnected I
  valid {x : X 4} {t : ℝ} : x ∈ O → t ∈ I →
    B.a.1 ≠ 0 ∧ Moves B.g (seed B.a x) t ∧ Hit B.g B.q (go B.g B.a x t)

namespace OpenTube
variable {B} {O : Set (X 4)} {I : Set ℝ}
variable (h : B.OpenTube O I)
include h

lemma label (hx : x ∈ O) (ht : t ∈ I) :
    Track.label B.g (go B.g B.a x t) = (seed B.a x).z := by
  simp only [Track.label, go, step, W.tm_of, W.s_of, W.z_of]
  exact (h.valid hx ht).2.1.flow_symm

lemma turn (hx : x ∈ O) (ht : t ∈ I) :
    turn B.g (go B.g B.a x t) = (B.line x t, B.a.p) := by
  rw [Track.turn, h.label hx ht]; rfl

lemma endpt (hx : x ∈ O) (ht : t ∈ I) :
    B.endpt (B.line x t) = go B.g B.a x t := by
  have e := (h.valid hx ht).2.2.left.self_of_nhds
  rw [h.turn hx ht] at e
  exact Prod.ext rfl e

lemma launch (hx : x ∈ O) (ht : t ∈ I) : B.launch (B.line x t) = x := by
  rw [Shot.launch, h.endpt hx ht, h.label hx ht]; exact X.cons_tail x

lemma launch_mem (hy : y ∈ B.tube O I) : B.launch y ∈ O := by
  obtain ⟨_, hx, _, ht, rfl⟩ := hy; rwa [h.launch hx ht]

omit h in
lemma tm_mem (hy : y ∈ B.tube O I) : tm y ∈ I := by
  obtain ⟨_, hx, _, ht, rfl⟩ := hy; rwa [line_tm]

lemma start_iff : start x ∈ B.tube O I ↔ x ∈ O := by
  refine ⟨fun hy => ?_, fun hx => ⟨x, hx, x 0, h.time hx, line_self⟩⟩
  simpa only [launch_start] using h.launch_mem hy

lemma atPt (hy : y ∈ B.tube O I) : B.At y := by
  obtain ⟨_, hx, _, ht, rfl⟩ := hy
  obtain ⟨nz, _, hit⟩ := h.valid hx ht
  refine ⟨nz, ?_, ?_⟩
  · rwa [h.endpt hx ht]
  · rw [h.endpt hx ht, h.turn hx ht]

lemma range (hy : y ∈ B.tube O I) : span y ⊆ I := by
  obtain ⟨_, hx, _, ht, rfl⟩ := hy
  rw [span, line_tm]
  exact h.interval.uIcc_subset ht (h.time hx)

lemma paths : B.Paths (B.tube O I) := by
  refine ⟨isOpen_iff_mem_nhds.mpr ?_, h.atPt, ?_, ?_⟩
  · intro y hy
    have a := h.atPt hy
    have e := a.hit.cover (h.op.eventually_mem (h.launch_mem hy))
    rw [a.turn] at e
    filter_upwards [(continuousAt_id.prodMk continuousAt_const).eventually e,
      tm_cont.continuousAt.eventually (h.session.eventually_mem (tm_mem hy))] with v hv ht
    obtain ⟨x, hx, eq⟩ := hv B.a rfl
    exact ⟨_, hx, _, ht, eq⟩
  · intro y t hy ht
    have a := h.atPt hy
    exact ⟨_, h.launch_mem hy, _, h.range hy ht, (a.arc_line (a.flies.mono ht)).symm⟩
  · intro y t hy ht
    have a := h.atPt hy
    have m := a.flies.mono ht
    filter_upwards [Ray.isOpen_flows.eventually_mem m,
      h.session.eventually_mem (h.range hy ht)] with r hr ir
    rw [a.arc_line hr, h.launch (h.launch_mem hy) ir]

end OpenTube

end Shot

/-- Trip data; in a fixed scope but launch restrictions allowed to vary. -/
structure Trip (S : Scope P) where
  a : Plane
  O : Set (X 4)
  V : Set (X 4)
  J : Set (X 4)
  I : Set ℝ

variable {S : Scope P}

namespace Trip

variable (T : Trip S)

def A := S.act T.a
def B := S.reg T.a

def full := T.A.tube T.O T.I
def core := T.full ∩ (Prod.snd ⁻¹' P.wet)
def wide := T.B.tube T.V T.I
def dark := T.core ∩ T.A.launch ⁻¹' T.Jᶜ
def bright := T.core \ T.dark

/-- Actual shot on `full` (transport on `core` where the endpoint is wet),
regular shot on `wide`. Both valid, within fixed compact chart budget.
`core` lies in `wide` (no requirement that labels agree!). Launch data
will die off `J`, compactly inside the actual launch region. -/
structure Safe : Prop where
  tube : T.A.OpenTube T.O T.I
  ext : T.B.OpenTube T.V T.I
  act {y : Base} : y ∈ T.full → (T.a, T.A.endpt y) ∈ S.K
  reg {y : Base} : y ∈ T.wide → (T.a, T.B.endpt y) ∈ S.K
  sub : T.core ⊆ T.wide
  low : T.O ⊆ P.low
  compact : IsCompact T.J
  live : T.J ⊆ T.O

def band (T : ℋ (Trip S)) : Band where
  core := T.core
  ext := T.wide
  low := Prod.snd ⁻¹' P.low
  rad := fun y => P.rad y.2
  wt := P.wt

namespace Safe
variable {T : Trip S} {x : X 4} (h : T.Safe)
include h

lemma diag : start x ∈ T.core ↔ x ∈ T.O :=
  ⟨fun hx => h.tube.start_iff.mp hx.1,
    fun hx => ⟨h.tube.start_iff.mpr hx, S.sound.sub (h.low hx)⟩⟩

lemma mem (hy : y ∈ T.full) : y.2 ∈ P.D := S.mem (h.act hy)
lemma mem_wide (hy : y ∈ T.wide) : y.2 ∈ P.D := S.mem (h.reg hy)

lemma op : IsOpen T.core :=
  h.tube.paths.op.inter (S.sound.open_wet.preimage continuous_snd)

lemma dark_open : IsOpen T.dark := by
  refine isOpen_iff_mem_nhds.mpr ?_
  rintro y ⟨hy, hd⟩
  exact (h.op.eventually_mem hy).and
    ((h.tube.atPt hy.1).launch_reg.continuousAt.eventually (h.compact.isClosed.isOpen_compl.eventually_mem hd))

omit h in
lemma lit (hy : y ∈ T.bright) : T.A.launch y ∈ T.J :=
  by_contra fun he => hy.2 ⟨hy.1, he⟩

lemma fit (hx : x ∈ T.J) : start x ∈ T.bright :=
  ⟨h.diag.mpr (h.live hx), fun he => he.2 (by simpa using hx)⟩

end Safe
end Trip

/-! Joint continuity for launch perturbations. -/

section
variable {α : Type} {F : Filter α} {v : α → W} {s : α → ℝ}
variable {x : X 4} {b : α → Plane} {f : α → X 4}

lemma moves_near (h : Moves g w t) (hw : Tendsto v F (𝓝 w)) (ht : Tendsto s F (𝓝 t)) :
    ∀ᶠ i in F, Moves g (v i) (s i) :=
  let c := (W.ca 1 w).continuousAt.tendsto.comp hw
  (c.fst_nhds.prodMk_nhds (ht.prodMk_nhds c.snd_nhds.snd_nhds)).eventually h.eventually

lemma Plane.cont (h : a.1 ≠ 0) : ContinuousAt Plane.p a :=
  (continuousAt_fst.inv₀ h).smul ((X.continuous_tail.comp continuous_snd).continuousAt)

@[fun_prop] lemma start_cont : Continuous start :=
  (continuous_apply _).prodMk continuous_id

lemma seed_cont (hn : a.1 ≠ 0) (ha : Tendsto b F (𝓝 a)) (hx : Tendsto f F (𝓝 x)) :
    Tendsto (fun i => seed (b i) (f i)) F (𝓝 (seed a x)) :=
  ((start_cont.tendsto x).comp hx).prodMk_nhds ((Plane.cont hn).tendsto.comp ha)

lemma go_cont (h : Moves g (seed a x) t) (hn : a.1 ≠ 0)
    (ha : Tendsto b F (𝓝 a)) (hx : Tendsto f F (𝓝 x)) (ht : Tendsto s F (𝓝 t)) :
    Tendsto (fun i => go g (b i) (f i) (s i)) F (𝓝 (go g a x t)) := by
  have e := (step_cont h).tendsto.comp ((seed_cont hn ha hx).prodMk_nhds ht)
  exact e
end

lemma Trip.Safe.closure {T : Trip S} (h : T.Safe)
    (hy : y ∈ closure T.bright) (ht : tm y ∈ T.I) : y ∈ T.full := by
  obtain ⟨L, hL, hl, hsub⟩ := exists_compact_subset h.tube.session ht
  let f : X 4 × ℝ → Base := Function.uncurry T.A.line
  have c : ContinuousOn f (T.J ×ˢ L) := by
    rintro ⟨x, t⟩ ⟨hx, ht'⟩
    obtain ⟨hn, m, _⟩ := h.tube.valid (h.live hx) (hsub ht')
    have i := tendsto_id (x := 𝓝 (x, t))
    exact ContinuousAt.continuousWithinAt
      (go_cont m hn tendsto_const_nhds i.fst_nhds i.snd_nhds).fst_nhds
  have hc := ((h.compact.prod hL).image_of_continuousOn c).isClosed
  have mem : y ∈ f '' (T.J ×ˢ L) := by
    by_contra he
    have n := (hc.isOpen_compl.eventually_mem he).and
      (tm_cont.continuousAt.eventually (mem_interior_iff_mem_nhds.mp hl))
    obtain ⟨z, ⟨hz, hzt⟩, hb⟩ := mem_closure_iff_nhds.mp hy _ n
    exact hz ⟨(T.A.launch z, tm z), ⟨Trip.Safe.lit hb, hzt⟩,
      (h.tube.atPt hb.1.1).line_eq⟩
  obtain ⟨_, ⟨hx, ht'⟩, e⟩ := mem
  exact ⟨_, h.live hx, _, hsub ht', e⟩

/-! ## Choosing windows and tubes -/

def Fits (S : Scope P) (g : Metric) (a : Plane) (x : X 4) (t : ℝ) :=
  Moves g (seed a x) t ∧ (a, go g a x t) ∈ S.K

/-- For a given scope about the anchor, a short session that allows
nearby planes and launches. Two launch regions: big for regular shots,
small for actual; ensure small actual tube lies in big regular one. -/
structure Window (S : Scope P) where
  planes : Set Plane
  small : Set (X 4)
  big : Set (X 4)
  I : Set ℝ
  op : IsOpen planes
  narrow : IsOpen small
  wide : IsOpen big
  session : IsOpen I
  interval : OrdConnected I
  sub : small ⊆ big
  time {x : X 4} : x ∈ big → x 0 ∈ I
  fits {a : Plane} {x : X 4} {t : ℝ} : a ∈ planes → x ∈ big → t ∈ I →
    Fits S P.g a x t ∧ Fits S P.h a x t
  over {a : Plane} : a ∈ planes → (S.act a).tube small I ⊆ (S.reg a).tube big I

variable {x : X 4}

private lemma fits_near (h : S.K ∈ 𝓝 (a, seed a x))
    (f : Flies g (seed a x)) :
    ∀ᶠ v : Plane × X 4 × ℝ in 𝓝 (a, x, x 0), Fits S g v.1 v.2.1 v.2.2 := by
  have i := tendsto_id (x := 𝓝 (a, x, x 0))
  have hn := S.nonzero (mem_of_mem_nhds h)
  refine (moves_near f (seed_cont hn i.fst_nhds i.snd_nhds.fst_nhds) i.snd_nhds.snd_nhds).and ?_
  apply (i.fst_nhds.prodMk_nhds (go_cont f hn i.fst_nhds i.snd_nhds.fst_nhds i.snd_nhds.snd_nhds)).eventually
  rw [show (seed a x).1.1 = x 0 from rfl, Shot.go_self]
  exact h

/-- Get the needed tube overlap by `Hit.cover` on the regular side
and continuity of actual forward shooting. -/
private lemma over_near (h : (a, seed a x) ∈ S.K) {V : Set (X 4)} (hv : V ∈ 𝓝 x) :
    ∀ᶠ v : Plane × X 4 × ℝ in 𝓝 (a, x, x 0),
      ∃ b ∈ V, (S.reg v.1).line b v.2.2 = (S.act v.1).line v.2.1 v.2.2 := by
  let F := 𝓝 (a, x, x 0)
  let y := fun v : Plane × X 4 × ℝ => (S.act v.1).line v.2.1 v.2.2
  have i := tendsto_id (x := F)
  have hn : a.1 ≠ 0 := S.nonzero h
  have fg : Moves P.g (seed a x) (x 0) := (S.actual h).flies
  have cy : Tendsto y F (𝓝 (start x)) := by
    have c := go_cont fg hn i.fst_nhds i.snd_nhds.fst_nhds i.snd_nhds.snd_nhds
    rw [Shot.go_self] at c; exact c.fst_nhds
  let w := seed a x
  have r : Hit P.h S.r w := S.regular h
  have e : turn P.h w = w := turn_self rfl
  have c : Tendsto (fun v => (y v, v.1.p)) F (𝓝 (turn P.h w)) :=
    e.symm ▸ cy.prodMk_nhds ((Plane.cont hn).tendsto.comp i.fst_nhds)
  have n : V ∈ 𝓝 (Ray.event w.1.1 (label P.h w)) := by
    rw [show label P.h w = w.z from Ray.flow_self,
      show Ray.event w.1.1 w.z = x from X.cons_tail x]
    exact hv
  filter_upwards [c.eventually (r.cover n)] with v j
  obtain ⟨b, hb, eq⟩ := j v.1 rfl
  exact ⟨_, hb, (show tm (y v) = v.2.2 from Shot.line_tm) ▸ eq⟩

open Metric in
lemma exists_window (h : S.K ∈ 𝓝 (a, seed a x)) :
    ∃ W : Window S, a ∈ W.planes ∧ x ∈ W.small := by
  have m := mem_of_mem_nhds h
  obtain ⟨r, hr, k⟩ := eventually_nhds_iff_ball.mp
    ((fits_near h (S.actual m).flies).and (fits_near h (S.regular m).flies))
  obtain ⟨s, hs, n⟩ := eventually_nhds_iff_ball.mp (over_near m (ball_mem_nhds x hr))
  let d := min r s
  have hd : 0 < d := lt_min hr hs
  let I := ball (x 0) d
  let O := (fun y : X 4 => y 0) ⁻¹' I
  have op : IsOpen O := (show IsOpen I from isOpen_ball).preimage (continuous_apply 0)
  refine ⟨⟨ball a d, ball x d ∩ O, ball x r ∩ O, I, isOpen_ball, isOpen_ball.inter op,
    isOpen_ball.inter op, isOpen_ball, ?_, inter_subset_inter_left _
      (ball_subset_ball (min_le_left _ _)), fun hx => hx.2, ?_, ?_⟩,
    mem_ball_self hd, mem_ball_self hd, mem_ball_self hd⟩
  · rw [show I = _ from Real.ball_eq_Ioo _ _]; exact ordConnected_Ioo
  · intro b y t hb hy ht
    apply k (b, y, t)
    change max (dist b a) (max (dist y x) (dist t (x 0))) < _
    simp only [max_lt_iff]
    exact ⟨lt_of_lt_of_le hb (min_le_left ..), hy.1, lt_of_lt_of_le ht (min_le_left ..)⟩
  · rintro b hb _ ⟨y, hy, t, ht, rfl⟩
    have hy' : (b, y, t) ∈ ball (a, x, x 0) d := by
      change max (dist b a) (max (dist y x) (dist t (x 0))) < _
      simp only [max_lt_iff]
      exact ⟨hb, hy.1, ht⟩
    obtain ⟨z, hz, e⟩ := n (b, y, t) (ball_subset_ball (min_le_right ..) hy')
    have es : z 0 = y 0 := by have := congrArg Prod.fst e; exact this
    have : z 0 ∈ I := es.symm ▸ hy.2
    exact ⟨z, ⟨hz, this⟩, t, ht, e⟩

/-- Dry variant (no axis): no tail at all. -/
structure Patch.Dry (P : Patch) : Prop where
  reg : P.h = P.g
  low : P.D ⊆ P.low
  rad (x : X 4) : x ∈ P.D → P.rad x = 1

namespace Window
variable (W : Window S)
variable {J O : Set (X 4)}

def trip (cross : Bool) (a : Plane) (O J : Set (X 4)) : Trip S :=
  ⟨a, O, if cross then W.big else O, J, W.I⟩

private lemma dry_wide (h : P.Dry) :
    (W.trip false a O J).wide = (W.trip false a O J).full := by
  change (S.reg a).tube O W.I = (S.act a).tube O W.I
  simp only [Shot.tube, Shot.line, Scope.reg, Scope.act, h.reg]

lemma dry_core (h : P.Dry) (hs : (W.trip false a O J).Safe) :
    (W.trip false a O J).wide = (W.trip false a O J).core := by
  rw [W.dry_wide h]
  exact Subset.antisymm (fun _ hy => ⟨hy, S.sound.sub (h.low (hs.mem hy))⟩) inter_subset_left

lemma safe {cross : Bool} (hd : cross = false → P.Dry) (ha : a ∈ W.planes)
    (ho : IsOpen O) (hs : O ⊆ W.small) (hl : O ⊆ P.low)
    (hj : IsCompact J) (hj' : J ⊆ O) :
    (W.trip cross a O J).Safe := by
  let T := W.trip cross a O J
  have ob := hs.trans W.sub
  have vb : IsOpen T.V ∧ T.V ⊆ W.big := by
    cases cross
    exact ⟨ho, ob⟩
    exact ⟨W.wide, Subset.rfl⟩
  have ha' : T.A.OpenTube T.O T.I :=
    ⟨ho, fun hx => W.time (ob hx), W.session, W.interval,
      fun hx ht =>
        let k := (W.fits ha (ob hx) ht).1
        ⟨S.nonzero k.2, k.1, S.actual k.2⟩⟩
  have hb' : T.B.OpenTube T.V T.I :=
    ⟨vb.1, fun hx => W.time (vb.2 hx), W.session, W.interval,
      fun hx ht =>
        let k := (W.fits ha (vb.2 hx) ht).2
        ⟨S.nonzero k.2, k.1, S.regular k.2⟩⟩
  change T.Safe
  refine ⟨ha', hb', ?_, ?_, ?_, hl, hj, hj'⟩
  · rintro _ ⟨_, hx, _, ht, rfl⟩
    rw [ha'.endpt hx ht]; exact (W.fits ha (ob hx) ht).1.2
  · rintro _ ⟨_, hx, _, ht, rfl⟩
    rw [hb'.endpt hx ht]; exact (W.fits ha (vb.2 hx) ht).2.2
  · cases cross
    · unfold T; rw [W.dry_wide (hd rfl)]; exact inter_subset_left
    · rintro _ ⟨⟨_, hx, _, ht, e⟩, _⟩
      exact W.over ha ⟨_, hs hx, _, ht, e⟩

end Window

/-! ## Crossing geometry -/

variable {B : Shot}

lemma Shot.arc_der (h : Moves B.g (B.endpt y) t) :
    HasDerivAt (B.arc y) (0, pace B.g (step B.g (B.endpt y) t)) t := by
  have d := (ContinuousLinearMap.fst ℝ Base (X 3)).hasFDerivAt.comp_hasDerivAt t (step_der h)
  exact d

lemma slope_der (h : Moves g w t) {f : X 4 → ℝ}
    (r : CAt 1 f (step g w t).1.2) :
    HasDerivAt (fun s => f (step g w s).1.2) (slope g f (step g w t)) t := by
  let l := (ContinuousLinearMap.snd ℝ ℝ (X 4)).comp (ContinuousLinearMap.fst ℝ _ (X 3))
  have d := l.hasFDerivAt.comp_hasDerivAt t (step_der h)
  exact (r.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt t d

/-- Positive bounded slopes along a ray. -/
def Rise (S : Scope P) (I : Set ℝ) (f : ℝ → ℝ) : Prop :=
  ContinuousOn f I ∧
  ∀ ⦃a b⦄, a ∈ I → b ∈ I → a ≤ b →
    f b - f a ∈ Icc (S.c * (b-a)) (S.C * (b-a))

variable {I : Set ℝ}

lemma rise_step (hI : OrdConnected I) (m : ∀ t ∈ I, Moves P.g w t)
    (k : ∀ t ∈ I, (a, step P.g w t) ∈ S.K)
    {f : X 4 → ℝ} (r : ∀ x ∈ P.D, CAt 1 f x)
    (b : ∀ {v}, v ∈ S.K → slope P.g f v.2 ∈ Icc S.c S.C) :
    Rise S I (fun t => f (step P.g w t).1.2) := by
  have d t ht := slope_der (m t ht) (r _ (S.mem (k t ht)))
  refine ⟨fun t ht => (d t ht).continuousAt.continuousWithinAt, ?_⟩
  intro s t hs ht h
  obtain ⟨z, hz, e⟩ := domain_mvt
    (fun t ht => (d t ht).hasFDerivAt.hasFDerivWithinAt) hI.convex hs ht
  have j := b (k z (hI.convex.segment_subset hs ht hz))
  have pos := sub_nonneg.mpr h
  rw [e.trans (mul_comm ..)]
  exact ⟨mul_le_mul_of_nonneg_right j.1 pos, mul_le_mul_of_nonneg_right j.2 pos⟩

namespace Rise
variable {f : ℝ → ℝ}

lemma strict (h : Rise S I f) : StrictMonoOn f I := fun _ ha _ hb hab =>
  sub_pos.mp ((mul_pos S.pos (sub_pos.mpr hab)).trans_le (h.2 ha hb hab.le).1)

lemma mono (h : Rise S I f) : MonotoneOn f I := h.strict.monotoneOn

lemma neg (h : Rise S (span y) f) (ha : f (tm y) < 0) (hb : f y.1 < 0)
    (ht : t ∈ span y) : f t < 0 := by
  rcases mem_uIcc.mp ht with hl|hl
  · exact (h.mono ht right_mem_uIcc hl.2).trans_lt hb
  · exact (h.mono ht left_mem_uIcc hl.2).trans_lt ha

end Rise

namespace Trip

def U (T : Trip S) (y : Base) (t : ℝ) := P.u (T.A.arc y t).2
def L (T : Trip S) (y : Base) (t : ℝ) := P.l (T.A.arc y t).2
def tail (T : Trip S) := T.core \ Prod.snd ⁻¹' P.low

variable {T : Trip S}
namespace Safe

variable (h : T.Safe)
include h

lemma along (hy : y ∈ T.full) (ht : t ∈ span y) :
    (T.a, step P.g (T.A.endpt y) t) ∈ S.K := by
  have p := h.tube.paths
  have d := h.act (p.sub hy ht)
  rw [p.step hy ht] at d
  exact d

lemma flies (hy : y ∈ T.core) : Flies P.g (T.A.endpt y) := (h.tube.atPt hy.1).flies

lemma upper (hy : y ∈ T.core) : Rise S (span y) (T.U y) :=
  rise_step ordConnected_uIcc (fun _ => (h.flies hy).mono) (fun _ => h.along hy.1)
    S.sound.upper S.upper

lemma lower (hy : y ∈ T.core) : Rise S (span y) (T.L y) :=
  rise_step ordConnected_uIcc (fun _ => (h.flies hy).mono) (fun _ => h.along hy.1)
    S.sound.lower S.lower

lemma launch_low (hy : y ∈ T.core) : (T.A.arc y y.1).2 ∈ P.low := by
  rw [Shot.arc_start]
  exact h.low (h.tube.launch_mem hy.1)

lemma paths : T.A.Paths T.core := by
  have p := h.tube.paths
  refine ⟨h.op, fun hy => p.atPt hy.1, ?_, fun hy => p.same hy.1⟩
  intro y t hy ht
  have hf := p.sub hy.1 ht
  exact ⟨hf, h.mem hf, (h.upper hy).neg (by rw [U, Shot.arc_now]; exact hy.2.2)
    (S.sound.sub (h.launch_low hy)).2 ht⟩

lemma arc_low (hy : y ∈ T.core) (hl : y.2 ∈ P.low) (ht : t ∈ span y) :
    (T.A.arc y t).2 ∈ P.low :=
  ⟨(h.paths.sub hy ht).2.1, (h.lower hy).neg (by rw [L, Shot.arc_now]; exact hl.2)
    (h.launch_low hy).2 ht⟩

lemma seg (hy : y ∈ T.core) : Seg P.g P.wet (T.A.endpt y) :=
  ⟨h.flies hy, fun _ ht => (h.paths.sub hy ht).2⟩

lemma seg_low (hy : y ∈ T.core) (hl : y.2 ∈ P.low) :
    Seg P.g P.low (T.A.endpt y) :=
  ⟨h.flies hy, fun _ ht => h.arc_low hy hl ht⟩

end Safe

lemma tail_mem (hy : y ∈ T.tail) : y.2 ∈ P.tail := ⟨hy.1.2, hy.2⟩

lemma tail_nonneg (hy : y ∈ T.tail) : 0 ≤ P.l y.2 :=
  not_lt.mp fun hn => hy.2 ⟨hy.1.2.1, hn⟩

/-- Length of a last backward segment ending in the low zone. -/
structure Cut (T : Trip S) (y : Base) (d : ℝ) : Prop where
  pos : 0 < d
  short : d ≤ P.rad y.2 / S.c
  span : y.1 < tm y - d
  low : (T.A.arc y (tm y - d)).2 ∈ P.low

namespace Safe
variable (h : T.Safe)
include h

lemma earlier (hy : y ∈ T.tail) : y.1 < tm y := by
  by_contra! he
  have neg : T.L y (tm y) < 0 :=
    ((h.lower hy.1).mono left_mem_uIcc right_mem_uIcc he).trans_lt (h.launch_low hy.1).2
  rw [L, Shot.arc_now] at neg
  exact (tail_nonneg hy).not_gt neg

/-- For every tail endpoint there's a cutoff time strictly after
launch and strictly low, at distance O(radius). -/
lemma cut (hy : y ∈ T.tail) : ∃ d, T.Cut y d := by
  let D := P.rad y.2 / S.c
  have pd : 0 < D := div_pos (S.sound.pos (tail_mem hy)).1 S.pos
  have er := h.earlier hy
  have l := h.lower hy.1
  have sp : span y = Icc y.1 (tm y) := uIcc_of_ge er.le
  by_cases e : y.1 < tm y - D
  · have s := sub_lt_self (tm y) pd
    have r : tm y - D ∈ span y := sp.symm ▸ ⟨e.le, s.le⟩
    refine ⟨D, pd, le_rfl, e, (h.paths.sub hy.1 r).2.1, ?_⟩
    have b := (l.2 r left_mem_uIcc s.le).1
    have cd : S.c * D = P.rad y.2 := mul_div_cancel₀ _ S.pos.ne'
    rw [sub_sub_cancel, cd, Patch.rad] at b
    simp only [L, Shot.arc_now] at b
    exact (sub_le_sub_iff_left _ |>.mp b).trans_lt hy.1.2.2
  · have c : Tendsto (T.L y) (𝓝[>] y.1) (𝓝 (T.L y y.1)) :=
      (l.1 _ right_mem_uIcc).mono_of_mem_nhdsWithin (by rw [sp]; exact Icc_mem_nhdsGT er)
    have n : T.L y y.1 < 0 := (h.launch_low hy.1).2
    obtain ⟨t, ht, hn⟩ := ((show ∀ᶠ t in 𝓝[>] y.1, t ∈ Ioo y.1 (tm y)
      from Ioo_mem_nhdsGT er).and (c.eventually (gt_mem_nhds n))).exists
    have r : t ∈ span y := sp.symm ▸ ⟨ht.1.le, ht.2.le⟩
    refine ⟨_, sub_pos.mpr ht.2, (show tm y - t ≤ D by linarith only [not_lt.mp e, ht.1]), ?_, ?_⟩
    · rw [sub_sub_cancel]; exact ht.1
    · rw [sub_sub_cancel]; exact ⟨(h.paths.sub hy.1 r).2.1, hn⟩

omit h in
private lemma compare_aux {x X y Y c C s : ℝ}
    (cp : 0 < c) (le : c ≤ C) (hs : 0 ≤ s) (hx : 0 ≤ x) (hY : Y ≤ 0)
    (xl : X - x ∈ Icc (c*s) (C*s)) (yl : Y - y ∈ Icc (c*s) (C*s)) :
    X-Y ≤ (1+C/c)*(x-y) ∧ x-y ≤ (1+C/c)*(X-Y) := by
  have p := div_nonneg (cp.le.trans le) cp.le
  have b : ∀ z, c*s ≤ z → C*s ≤ C/c*z := by
    intro z hz
    simpa only [← mul_assoc, div_mul_cancel₀ _ cp.ne'] using mul_le_mul_of_nonneg_left hz p
  rw [add_mul, add_mul, one_mul, one_mul]
  have cs := mul_nonneg cp.le hs
  constructor
  · have h := b (x-y) (yl.1.trans (sub_le_sub_right (hY.trans hx) _))
    linarith only [xl.2.trans h, cs.trans yl.1]
  · have h := b (X-Y) (xl.1.trans (sub_le_sub_left (hY.trans hx) _))
    linarith only [yl.2.trans h, cs.trans xl.1]

/-- Radii comparable along the tail. -/
lemma compare (hy : y ∈ T.tail) (ht : t ∈ span y) (hb : T.A.arc y t ∈ T.tail) :
    P.rad y.2 ≤ (1+S.C/S.c)*P.rad (T.A.arc y t).2 ∧
      P.rad (T.A.arc y t).2 ≤ (1+S.C/S.c)*P.rad y.2 := by
  have e : t ≤ tm y := (show t ∈ Icc y.1 (tm y) from (uIcc_of_ge (h.earlier hy).le) ▸ ht).2
  have l := (h.lower hy.1).2 ht left_mem_uIcc e
  have u := (h.upper hy.1).2 ht left_mem_uIcc e
  simp only [L, U, Shot.arc_now] at l u
  exact compare_aux S.pos S.le (sub_nonneg.mpr e) (tail_nonneg hb) hy.1.2.2.le l u

end Safe
end Trip

/-! ## Agreement at low endpoints -/

lemma Patch.Sound.label_eq (h : P.Sound) (s : Seg P.g P.low w) :
    label P.h w = label P.g w :=
  (s.congr h.open_low.uniqueDiffOn (fun _ hx => (h.reg _ hx.1).of_le le_top) h.eq).2.1.symm

namespace Trip.Safe

variable {T : Trip S} (h : T.Safe) (hy : y ∈ T.core) (hl : y.2 ∈ P.low)
include h hy hl

lemma endpt_eq : T.B.endpt y = T.A.endpt y := by
  have e := (S.regular (h.act hy.1)).left.self_of_nhds
  have r : turn P.h (T.A.endpt y) = turn P.g (T.A.endpt y) := by
    simp only [turn, S.sound.label_eq (h.seg_low hy hl)]
  change S.r (turn P.h (T.A.endpt y)) = _ at e
  have m : turn P.g (T.A.endpt y) = _ := (h.paths.atPt hy).turn
  rw [r, m] at e
  exact Prod.ext rfl e

lemma launch_eq : T.B.launch y = T.A.launch y := by
  unfold Shot.launch
  rw [h.endpt_eq hy hl]
  exact congrArg (Ray.event _) (S.sound.label_eq (h.seg_low hy hl))

lemma phase_eq : T.A.phase y = T.B.phase y := by
  unfold Shot.phase; rw [h.launch_eq hy hl]; rfl

lemma b_eq : T.A.b y = T.B.b y := by
  unfold Shot.b; rw [h.endpt_eq hy hl]
  exact congrArg (fun m => rod (T.a.1, m, (T.A.endpt y).2)) (S.sound.eq hl)

end Trip.Safe

/-! ## Last segments

The variable-length rough ending `slide` gets an ordinary smooth length-as-
parameter representation. We will only differentiate it with **fixed**
length, varying the endpoint `w` independently of shooting constraints.
-/

def unitI : Set ℝ := Icc 0 1

def clock (d : ℝ) (y : Base) (r : ℝ) := tm y + (r-1)*d

variable {d : ℝ}

@[simp] lemma clock_one : clock d y 1 = tm y := by simp [clock]

@[simp] lemma clock_zero : clock d y 0 = tm y - d := by simp [clock, sub_eq_add_neg]

lemma clock_der : HasDerivAt (clock d y) d r := by
  simpa only [one_mul] using! (((hasDerivAt_id r).sub_const 1).mul_const d).const_add (tm y)

lemma clock_mem (hd : 0 ≤ d) (hs : y.1 ≤ tm y - d) (hr : r ∈ unitI) :
    clock d y r ∈ span y := by
  have e : clock d y r = tm y - d + r*d := by unfold clock; ring
  rw [span, uIcc_of_ge (hs.trans (sub_le_self _ hd)), e]
  exact ⟨hs.trans (le_add_of_nonneg_right (mul_nonneg hr.1 hd)),
    (add_le_add_right (mul_le_of_le_one_left hd hr.2) _).trans (sub_add_cancel ..).le⟩

/-- Consistent shot or not: the last segment on the unit interval,
ending at `r = 1`. -/
def slide (g : Metric) (d : ℝ) (p : W × ℝ) :=
  step g p.1 (clock d p.1.1 p.2)

@[simp] lemma slide_one : slide g d (w, 1) = w := by simp [slide]

lemma label_field (h : Flies g w) :
    fderiv ℝ (label g) w (field g w) = 0 := by
  have dw := ((label_reg h).differentiableAt (by simp)).hasFDerivAt
  conv at dw => rhs; rw [← step_self (g := g) (w := w)]
  have dt := dw.comp_hasDerivAt _ (step_der h.start.flows)
  rw [step_self] at dt
  refine HasDerivAt.unique (dt.congr_of_eventuallyEq ?_) (hasDerivAt_const _ (label g w))
  exact (Ray.isOpen_flows.eventually_mem h.start.flows).mono fun _ ht => (step_label h ht).symm

variable {p : W × ℝ}

abbrev Runs (g : Metric) (d : ℝ) (p : W × ℝ) :=
  Moves g p.1 (clock d p.1.1 p.2)

lemma index_reg : CAt ⊤ (fun p : W × ℝ => (p.1, clock d p.1.1 p.2)) p :=
  contDiffAt_fst.prodMk
    (((W.ca _ _).comp _ contDiffAt_fst).fst.add
      ((contDiffAt_snd.sub contDiffAt_const).mul contDiffAt_const))

lemma runs_near (h : Runs g d p) : ∀ᶠ v in 𝓝 p, Runs g d v :=
  moves_near h continuousAt_fst (index_reg (d := d) (p := p)).continuousAt.snd

lemma slide_cont (h : Runs g d p) : ContinuousAt (slide g d) p := by
  have e := (step_cont h).tendsto.comp (index_reg (d := d) (p := p)).continuousAt
  exact e

lemma slide_der (h : Runs g d p) :
    HasDerivAt (fun r => slide g d (p.1, r)) (d • field g (slide g d p)) p.2 :=
  (step_der h).scomp _ clock_der

namespace Patch

/-- Compare the two label maps along a short actual segment. -/
def mismatch (P : Patch) (d : ℝ) (p : W × ℝ) :=
  label P.g p.1 - label P.h (slide P.g d p)

/-- Derivative of mismatch along slide: regular label map annihilates
its own field; only the metric defect enters. Note short length factor `d`. -/
def damage (P : Patch) (d : ℝ) (p : W × ℝ) :=
  let w := slide P.g d p
  (-d) • fderiv ℝ (label P.h) w (field P.g w - field P.h w)

lemma mismatch_der (h : Runs P.g d p) (k : Flies P.h (slide P.g d p)) :
    HasDerivAt (fun r => P.mismatch d (p.1, r)) (P.damage d p) p.2 := by
  have hd := (((label_reg k).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt p.2
    (slide_der h)).const_sub (label P.g p.1)
  rw [map_smul] at hd
  simp only [damage, map_sub, label_field k, sub_zero, neg_smul]
  exact hd
end Patch

variable {T : Trip S}

lemma Trip.Cut.time (c : T.Cut y d) (hr : r ∈ unitI) :
    clock d y r ∈ Track.span y := clock_mem c.pos.le c.span.le hr

lemma Trip.Cut.initial (c : T.Cut y d) :
    (T.A.arc y (clock d y 0)).2 ∈ P.low := by simpa using c.low

namespace Trip.Safe
variable (h : T.Safe) (hy : y ∈ T.core) (c : T.Cut y d)
include h hy c

lemma slide_eq (hr : r ∈ unitI) :
    slide P.g d (T.A.endpt y, r) = T.A.endpt (T.A.arc y (clock d y r)) :=
  (h.paths.step hy (c.time hr)).symm

lemma runs (hr : r ∈ unitI) : Runs P.g d (T.A.endpt y, r) :=
  (h.flies hy).mono (c.time hr)

lemma slide_mem (hr : r ∈ unitI) : (T.a, slide P.g d (T.A.endpt y, r)) ∈ S.K :=
  h.along hy.1 (c.time hr)

lemma slide_smooth (hr : r ∈ unitI) :
    CAt ⊤ (slide P.g d) (T.A.endpt y, r) := by
  have f := step_smooth (h.seg hy) (S.sound.smooth) (c.time hr)
  exact f.comp (T.A.endpt y, r)
    (f := fun v => (v.1, clock d v.1.1 v.2)) index_reg

lemma mismatch_der (hr : r ∈ unitI) :
    ∀ᶠ p in 𝓝 (T.A.endpt y, r),
      HasDerivAt (fun v => P.mismatch d (p.1, v)) (P.damage d p) p.2 := by
  have f := h.runs hy c hr
  have k := (S.regular (h.slide_mem hy c hr)).flies
  filter_upwards [runs_near f, (slide_cont f).eventually (flies_near k)] with _ hv hk
  exact Patch.mismatch_der hv hk

/-- At the cutoff the two labels agree even as germs, allowing
independent endpoint momentum variations. -/
lemma mismatch_zero :
    (fun w => P.mismatch d (w, 0)) =ᶠ[𝓝 (T.A.endpt y)] 0 := by
  have hz : (0 : ℝ) ∈ unitI := left_mem_Icc.mpr zero_le_one
  have f := h.runs hy c hz
  have sl : Seg P.g P.low (slide P.g d (T.A.endpt y, 0)) := by
    rw [h.slide_eq hy c hz]
    exact h.seg_low (h.paths.sub hy (c.time hz)) c.initial
  have a : ContinuousAt (fun w => (w, (0:ℝ))) (T.A.endpt y) :=
    continuousAt_id.prodMk continuousAt_const
  filter_upwards [flies_near (h.flies hy), a.eventually (runs_near f),
    a.eventually ((slide_cont f).eventually (seg_near sl S.sound.open_low))] with w hw hf hl
  rw [Patch.mismatch, S.sound.label_eq hl, slide, step_label hw hf, sub_self]
  rfl

/-- Nearby core endpoints can use the same interval length. -/
lemma near :
    ∀ᶠ y' in 𝓝 y, y' ∈ T.core ∧ y'.1 < tm y' - d ∧
      (T.A.arc y' (clock d y' 0)).2 ∈ P.low := by
  have hz : (0 : ℝ) ∈ unitI := left_mem_Icc.mpr zero_le_one
  have b := slide_cont (h.runs hy c hz)
  have e := (h.paths.atPt hy).reg.continuousAt
  have l : ContinuousAt (fun y' => (T.A.arc y' (clock d y' 0)).2) y :=
    (b.tendsto.comp (e.prodMk continuousAt_const)).fst_nhds.snd_nhds
  exact (h.op.eventually_mem hy).and ((continuousAt_fst.eventually_lt
    (tm_cont.continuousAt.sub continuousAt_const) c.span).and
      (l.eventually (S.sound.open_low.eventually_mem c.initial)))

end Trip.Safe

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Pinned.Track
