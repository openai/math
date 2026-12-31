module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Iris.Dial
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Pole.Rough
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Pole.Projector
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.StabDeskStory
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Port.Control.RenderBase
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser.Spot
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser.Fill.API
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser.Solar.High
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Frame.ZoomAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Frame.InstantAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Frame.ComoveAPI
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Port.Sky.Flight
import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Story
import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.StabPlayWedgeRegularity
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Iris.Stage
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Param.CalTurfArith
import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Ultra.GBound
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Iris

open scoped Stabilization.Names

open_stabilization_methods

open Stabilization

/-!
# Passive convergence for the laser

Cf. IV Hp1.2 (smooth approximation of the integral Z on passive
windows). Work in shrinking time, near the pole group with multiplier
about exp(2P). We prove the three-layer *incoming* estimates used in
`Iris.Proof` for its passive experiments. The fields and waves going
into them come from:

* low: base chamber, with macroscopic-controller response;
* mid: slow passive part of the focused approximation;
* high: corrected chamber, exact response.

As in the manuscript we read the **Eulerian** variation, not the
material variation in moving coordinates. For a window port (event
and spatial covector), take its whole past ray, and integrate
−h(l,l)/(2 l⁰) along it with chamber clock, with h the induced metric
variation and l the ray's `nullVec` in chamber metric (`Sky.rhs`).

We get the following in laser-frequency budgets (a = K^(-1/4)):

* The low Z costs subpower in all fixed jets. It changes to an
  auxiliary smooth middle function with a power gain discrepancy
  (O(K^(-c+o(1))), all fixed jets). This then changes to the high Z
  with negligible discrepancy (better than any inverse power),
  through a specified high order (`level`). On each node's halo.
* A simpler comparison for the background fields on the compact
  outgoing segments (`Glass`). And direct comoving wave/slot bounds
  on the past arcs for making fixed sensors.

Thus one can test high Z against the macro prescriptions without
asking here for the low Z themselves to converge to fixed functions.
The estimates operate on projected-response chains, *before*
normalizing at sensors; see `Backdrop.tail`.

## Going to comoving fields

We work on the **whole compactified base arc's halo** (comoving
phase space; past label at −∞), not just on the exact rays.
`Aim`, `Scene`, `Rig` organize the geometry, fields and initial bounds.

* Thanks to layout clearance these samples belong to passive territory.
  The spacetime alignment map Y of the focused approximation takes
  them inside the rough comparison wedge (`admissible`). Its action
  on deep chart coordinates is exact; physical smallness alone would
  not ensure inclusion.
* Here, `Rig` gives the hard bounds by combining the
  passive estimates of the focused approximation (`Screening`,
  `Flash`) with rough reflection for its exact correction; we extend
  bounds to past times by periodicity or twist. High fields have
  crude polynomial jet bounds globally through our reserve orders;
  for waves, also multiply by the twist price (decays like exp(t) or
  faster to the past). At these Y samples, mid and high are negligibly
  close **in values**.
* In `Iris.Peep`, from the exterior grading on the slow fields we
  get subpower low/mid aligned jets, with an extra factor a for the
  difference. Indeed, in the deep sector we can read all derivatives
  in comoving boxes because the passive label has nonzero lateral
  position and the grade pays scaled jets. On waves also multiply by
  twist price; here undoing the chart variation from the film we can
  afford an extra exp(−κt) loss coming from one ambient derivative,
  thus still affording exp(t/2) as wave price.
* `Iris.Stage` combines into comparisons in **each layer's own**
  comoving coordinates. At finite times we can also work in the
  ambient halo. Deep, mid samples are positioned by Y and high
  samples have in addition a negligible physical positioning
  difference; harmless since high fields have polynomial ambient
  derivative bounds. Thus we have
  the field and frame estimates of `Stack`.

## To Hamiltonians and phase sources

The feeds are (i) comoving Hamiltonian and (ii) phase source as
above in comoving coordinates (`Iris.Clear`). After paying exp(−κt)
for frequency growth, (i) and the linear factor feeding on the wave
in (ii) use only smooth operations with regular standard part.
Use two estimates (`Iris.Clear`).

* One-layer jet decay, exponential to the past. Subpower losses for
  low/mid at every fixed order; polynomial losses for high through
  the orders needed. Easy for (ii) since exp(t/2) absorbs exp(−κt).
  For (i), use a surrogate ambient field, namely the slow understudy
  in each of low/mid and the field itself in high. It has controlled
  ambient derivatives near the marked line; its slot evolves coherently;
  its discrepancy from the actual field is suppressed at least by
  exp(2κt) in comoving jets. So one uses the frame squeezing formula
  for its Hamiltonian (`Coherent.squeeze`, Taylor division near the
  marked line, costing some reserve derivatives), with the effect of
  the discrepancy crudely estimated.
* Raw comparison of feed *values*, allowing exp(−κt) loss relative
  to the input comparisons. No delicate comparison of Taylor terms.

## Comparing past readings

`Iris.Fuse`: fold time to b = 1/(T−t) with T fixed above the arc;
feeds get a Jacobian multiplier. By jet decay they extend by zero
with controlled jets. For mid actually first cut off sufficiently
deep, at negligible cost, to ensure smoothness across b = 0 (all
standard order estimates needn't hold simultaneously). Combine
decay and raw comparison in a weighted geometric mean: we keep
power gain low-mid and negligible error mid-high for the values.
Hence by jet interpolation we have jet comparisons in compactified
coordinates (can lose half the power gain and one high derivative).

`Iris.Study`: propagate the three-layer comparison through the compact
ray ODE. The low vector field is **fixed**, regular through b = 0,
with solution to the label there. So for the mid and high fields
close to it we get controlled flow jets by ordinary ODE dependence.
To keep the pairwise jet comparisons use nonlinear variation of
constants. Integrate the phase source along the
flows. The resulting functions have the required three-layer comparison.
Finally identify low/high with the physical integrals and get ray
existence: a folded solution satisfying the pointwise domain tests
corresponds to a physical ray by local uniqueness.
-/

set_option autoImplicit false

noncomputable section
open scoped VacuumCollapse.Extensions.Matrix Ultra.Grow

/-!
## Incoming estimate for a projected response

A response built from macroscopic broadcast to focused solution
to exact response. This interface records the comparison whenever
there is such an approximation chain (`Flash`, `Reflected`).
Applying this to the actual solutions and reading and normalizing
them with fixed sensors will come later.
-/

@[expose] public section

open Stabilization.Branching Stabilization.Branching.Stab

open SmoothBranching.Ultra Stabilization.Branching.Ultra SmoothBranching.Stab.Port.Control Stabilization.Branching.Stab.Port.Control SmoothBranching.Stab.Laser Stabilization.Branching.Stab.Laser SmoothBranching.Stab.Laser.Ray Stabilization.Branching.Stab.Laser.Ray SmoothBranching.Stab.Laser.GlobalK Stabilization.Branching.Stab.Laser.GlobalK SmoothBranching.Stab.Laser.Exterior Stabilization.Branching.Stab.Laser.Exterior SmoothBranching.Stab.Pole Stabilization.Branching.Stab.Pole
open scoped FastInstances Weyl.Fast Cx

variable [Keys] [Base] [Album.Base] [Plan] [Aperture.Data] [Fill.Rim]
    [CutD] [FixM] [Layout] [Mount] [Wrap.Data]

variable (e : Cal.Env) (δ : Hy ℝ) (p : Hy (Cue e))

set_option quotPrecheck false
local notation "b" => Base.show0 e
local notation "τ" => FixM.now e p
local notation "p₁" => (CutD.tilt e).fn p
local notation "wedge" => (Fill.rim e).D (Aperture.view e p₁) (-1) 0

structure Backdrop (l₀ : Lilt e.θ) (l : Hy (Lilt e.θ)) : Prop where
  glass : Glass e δ τ
  frame (t : Hy ℝ) : ‖(τ).frame t - (b).frame t‖ ≲[pulse.sub] pulse.a
  tail {z : Hy ℂ} (hz : Ev (Pole.Window (b).P z))
      {s₀ s : Hy (Cx (Song e.θ))} {d : Hy (Cx (Laser.Band e.θ))} {dl₀ dl}
      (hf : Flash e l₀ l z s₀ d dl₀ dl)
      (hd : Ev (Laser.Band.Twist (b).P z d))
      (hs : Ev (Cx.map (Song.shift (b).P 1) s = z • s))
      (hr : ∀ w : Hy ℂ, ‖w‖ ≲ 1 →
        Reflected wedge (pulse.a ^ 4) (s w).u (s w).slots (d w))
      (i : Passive e.n) (j : Bool) :
    Tail e i δ τ (s₀ (probe j)) (s (probe j))

end

/-!
## Calibrating at passive settings

Here we build the scene of `Iris.Stage` from the screening, projected
response and rough reflection hypotheses. The admissible samples are
in passive territory and must land in the smaller reflection wedge
after the change of coordinates. We'll check that geometry later.
-/

section
open Stabilization.Branching Stabilization.Branching.Stab

open SmoothBranching.Ultra Stabilization.Branching.Ultra Filter Set
open scoped Topology ContDiff Matrix Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise FastInstances.Normed
sb_fix_matrix

open SmoothBranching.Stab.Laser Stabilization.Branching.Stab.Laser SmoothBranching.Stab.Laser.Next Stabilization.Branching.Stab.Laser.Next SmoothBranching.Stab.Laser.Exterior Stabilization.Branching.Stab.Laser.Exterior SmoothBranching.EAlg Stabilization.Branching.EAlg

local notation "poly" => pulse.poly
local notation "a₀" => pulse.a
variable {θ : Turf}

/-!
## Broadcasting into the past

Rough comparison on finite slabs automatically induces estimates
everywhere, by periodicity or twist. This will provide the hard bounds
for our passive study.
-/

namespace Broadcast

open SmoothBranching.Stab.Pole Stabilization.Branching.Stab.Pole Function

variable {P : ℝ} {z : Hy ℂ} {k : ℕ}

section

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- The two bounds in rough reflection, on a price scale `w`. -/
def Signal (k : ℕ) (W : Hy (Set E)) (a w : Hy ℝ) (f h : Hy (E → F)) (x : Hy E) : Prop :=
  JetAt poly k w f x ∧
  (Ev (x ∈ W) → ‖a • f x - h x‖ ≺[poly] w)

variable {W : Hy (Set E)} {a : Hy ℝ} {x : Hy E} {u v f h : Hy (E → F)}

lemma transmit (q : E) (n : Hy ℤ) {w : Hy ℝ} (hw : Ev (w ≠ 0))
    (hwedge : Ev (Periodic (· ∈ W) q))
    (signal : Signal k W a 1 u v (- (n • q) + x))
    (hu : Ev (∀ y, f y = w • u (- (n • q) + y)))
    (hv : Ev (∀ y, h y = w • v (- (n • q) + y))) :
    Signal k W a w f h x := by
  constructor
  · have b := (signal.1.comp_add_left _).const_smul (c := w) (B := w) (.refl _)
    exact ((b.mono (by simpa using Budget.Bound.refl (b := poly) (x := w))).congr
      (hu.mono fun e => .of_forall e))
  intro hx
  have small := signal.2 ((hx.and hwedge).mono fun ⟨hx, p⟩ => by
    change -(n • q) + x ∈ W
    rw [add_comm, ← neg_smul]
    exact (p.zsmul (-n) x).mpr hx)
  have eq : Ev (‖a • f x - h x‖ = ‖w‖ *
      ‖a • u (-(n • q) + x) - v (-(n • q) + x)‖) := by
    filter_upwards [hu, hv] with i hu hv
    rw [hu, hv, smul_comm, ← smul_sub, norm_smul]
  ugrow [hw, small, eq]

lemma repeat_signal (q : E) (n : Hy ℤ)
    (hwedge : Ev (Periodic (· ∈ W) q))
    (signal : Signal k W a 1 f h (- (n • q) + x))
    (pf : Ev (Periodic f q)) (ph : Ev (Periodic h q)) :
    Signal k W a 1 f h x := by
  apply transmit q n (.of_forall one_ne_zero) hwedge signal
  · filter_upwards [pf] with i pf y
    rw [one_smul, add_comm, ← neg_smul, pf.zsmul]
  · filter_upwards [ph] with i ph y
    rw [one_smul, add_comm, ← neg_smul, ph.zsmul]

lemma local_signal [CompleteSpace F] {j : ℕ} (hk : k < j)
    (T : E → ℝ) (hc : Continuous T) (hx : Ev (T x ∈ Ico 0 P))
    (cube : f ≲g[poly, Gauge.ofNorm.cube j (T ⁻¹' Icc (-P) P)] 1)
    (approx : Ev (x ∈ W) → T x ≲ 1 → ‖a • f x - h x‖ ≺₀[poly] 1) :
    Signal k W a 1 f h x := by
  constructor
  · obtain ⟨r, g, b⟩ := cube
    apply GBound.cube_jet _ (.of_forall (isOpen_Ioo.preimage hc) : Ev (IsOpen (T ⁻¹' Ioo (-P) P)))
    · filter_upwards [hx] with i hx
      exact ⟨(neg_lt_zero.mpr (hx.1.trans_lt hx.2)).trans_le hx.1, hx.2⟩
    · exact ⟨r, g.mono (fun g => Gauge.cube_mono (Gauge.cube_of_le g hk)
        (preimage_mono Ioo_subset_Icc_self)), b⟩
  intro h
  have t : T x ≲ 1 := bound_one_iff.mpr ⟨P, by
    filter_upwards [hx] with i hx
    simpa [abs_of_nonneg hx.1] using hx.2.le⟩
  ugrow [approx h t]

end

variable {W : Hy (Set Sp)} {a : Hy ℝ}
    {u : Hy (Ground (Ten ℝ))} {f : Hy (ℝ → Cusp.Slots θ)} {b : Hy (Laser.Band θ)}

lemma clock (hP : 0 < P) (t : Hy ℝ) : ∃ n : Hy ℤ, Ev (-(n • P) + t ∈ Ico 0 P) := by
  choose n hn using fun t => (existsUnique_sub_zsmul_mem_Ico hP t 0).exists
  exact ⟨n t, .of_forall (by intro i; rw [add_comm]; simpa [sub_eq_add_neg] using hn t)⟩

lemma field {x : Hy Sp} (hx : Ev (x 0 ∈ Ico 0 P)) (hk : k < θ.sound)
    (r : Reflected W a u f b) : Signal k W a 1 u.uncurry b.u.uncurry x :=
  local_signal hk (· 0) (continuous_apply _) hx (r.field _) (r.value _)

lemma fixed (hP : 0 < P) (hw : Ev (Periodic (· ∈ W) (tx P 0)))
    (r : Reflected W a u f b) (hk : k < θ.sound)
    (pu : Ev (Periodic u.uncurry (tx P 0))) (pb : Ev (Periodic b.u.uncurry (tx P 0)))
    (x : Hy Sp) : Signal k W a 1 u.uncurry b.u.uncurry x := by
  obtain ⟨n, hn⟩ := clock hP (x 0)
  exact repeat_signal _ n hw (field (P := P) hn hk r) pu pb

lemma slots (hP : 0 < P) (r : Reflected W a u f b) (hk : k < θ.pitch)
    (pf : Ev (Periodic f P)) (pb : Ev (Periodic b.slots P))
    (t : Hy ℝ) : Signal k univ a 1 f b.slots t := by
  obtain ⟨n, hn⟩ := clock hP t
  exact repeat_signal _ n (.of_forall fun _ => rfl)
    (local_signal hk id continuous_id hn (r.slots _) (fun _ => r.slot _)) pf pb

lemma step {z : ℂ} {g : Cx (Ground (Ten ℝ))} (hg : Cx.Twist P z g)
    {w : ℝ} (hw : w ≠ 0) (n : ℤ) (x : ℂ) (y : Sp) :
    (g x).uncurry y = w • (g (w⁻¹ • (x * z ^ n))).uncurry (-(n • tx P 0) + y) := by
  rw [map_smul, Ground.uncurry_apply, Ground.uncurry_apply]
  change _ = w • w⁻¹ • g _ (-(n • P) + y 0) _
  have e : sp (-(n • tx P 0)) = (0 : V 3) := by
    change -(n • sp (tx P (0 : V 3))) = _
    simp
  rw [smul_inv_smul₀ hw, sp_add, e, zero_add, ← hg.zsmul, add_comm _ (y 0), neg_add_cancel_right]

lemma song {z : ℂ} {s : Cx (Song θ)}
    (t : Cx.map (Song.shift P 1) s = z • s) :
    Cx.Twist P z (Cx.map (Body.u.comp Song.body) s) := by
  intro w r
  have h := congrArg (fun a : Cx (Song θ) => (a w).u r) t
  simpa using h

/-- Price around our pole. -/
structure Lit (P : ℝ) (z : Hy ℂ) : Prop where
  pos : 1 ≤ P
  window : Ev (Pole.Window P z)

namespace Lit

variable (l : Lit P z)
include l

lemma high : Ev (1 ≤ Exterior.rate P z) := by
  have p := l.pos
  filter_upwards [l.window] with i hz
  apply (le_div_iff₀ (show 0 < P by linarith)).mpr
  exact (show 1*P ≤ 1.5*P by linarith).trans
    ((Real.le_log_iff_exp_le ((Real.exp_pos _).trans (hz.norm_higher p))).2 (hz.norm_higher p).le)

lemma big : Ev (1 < ‖z‖) := l.window.mono (·.norm_big l.pos)

lemma unit : ‖z‖ ≐ 1 := by
  constructor
  · exact bound_one_iff.mpr ⟨_, l.window.mono fun hz => by simpa using hz.norm_le_double⟩
  · exact .of_le (.of_forall zero_le_one) (l.big.mono (·.le))

lemma price {t : Hy ℝ} (ht : Early t) {c : ℝ} (hc : c ≤ 1) :
    fare P z t ≲ Real.exp (t*c) := by
  rcases ht with ⟨x, hx⟩ | deep
  · have bt : t ≲ 1 := .of_big (hx.tendsto.isBigO_one _)
    have b : Exterior.rate P z * t - t*c ≲ 1 := by ugrow [rate_bound P l.unit, bt]
    obtain ⟨C, hC⟩ := bound_one_iff.mp b
    refine ⟨Real.exp C, Real.exp_pos _, ?_⟩
    filter_upwards [hC] with i h
    rw [abs_of_pos (fare_pos ..), abs_of_pos (Real.exp_pos _), ← Real.exp_add]
    exact Real.exp_le_exp.mpr (sub_le_iff_le_add.mp (le_of_abs_le h))
  · apply Bound.of_le (.of_forall (fare_pos ..).le)
    filter_upwards [deep.eventually (eventually_le_atBot 0), l.high] with i ht h
    apply Real.exp_le_exp.mpr
    rw [mul_comm]
    exact mul_le_mul_of_nonpos_left (hc.trans h) ht

lemma probeBound (t : Hy ℝ) (n : Hy ℤ) (ht : Ev (0 ≤ -(n • P) + t)) (w : ℂ) :
    ‖(fare P z t)⁻¹ • (w * z ^ n)‖ ≲ 1 := by
  refine bound_one_iff.mpr ⟨‖w‖, ?_⟩
  have p := zero_lt_one.trans_le l.pos
  filter_upwards [ht, l.high, l.big] with i ht h b
  rw [abs_norm, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (fare_pos ..)),
    inv_mul_le_iff₀ (fare_pos ..), norm_mul, mul_comm _ ‖w‖]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  have step' := fare_step p.ne' (norm_pos_iff.mp (zero_lt_one.trans b)) n (-(n • P)+t)
  rw [← zsmul_eq_mul, add_comm _ t, neg_add_cancel_right] at step'
  rw [step']
  rw [add_comm t]
  exact le_mul_of_one_le_left (norm_nonneg _) (Real.one_le_exp_iff.mpr
    (mul_nonneg (zero_le_one.trans h) ht))

lemma mode (hw : Ev (Periodic (· ∈ W) (tx P 0))) (hk : k < θ.sound)
    {s : Hy (Cx (Song θ))} {d : Hy (Cx (Laser.Band θ))}
    (r : ∀ w : Hy ℂ, ‖w‖ ≲ 1 → Reflected W a (s w).u (s w).slots (d w))
    (hs : Ev (Cx.map (Song.shift P 1) s = z • s))
    (hd : Ev (Laser.Band.Twist P z d))
    (w : ℂ) (x : Hy Sp) :
    Signal k W a (fare P z (x 0)) (s w).u.uncurry (d w).u.uncurry x := by
  obtain ⟨n, hn⟩ := clock (zero_lt_one.trans_le l.pos) (x 0)
  refine transmit _ n (.of_forall (fare_pos ..).ne') hw
    (field (P := P) hn hk (r _ (l.probeBound _ _ (hn.mono (·.1)) w))) ?_ ?_
  · exact hs.mono fun h y => step (song h) (fare_pos ..).ne' n w y
  · exact hd.mono fun h y => step (g := Cx.map Laser.Band.u d)
      h.u (fare_pos ..).ne' n w y

end Lit
end Broadcast

/-! ## The calibrated scene -/

open Bichar SmoothBranching.Frame Ultra.Frame
open SmoothBranching.Stab.Port.Control Stabilization.Branching.Stab.Port.Control SmoothBranching.Stab.Laser.Ray Stabilization.Branching.Stab.Laser.Ray SmoothBranching.Stab.Laser.GlobalK Stabilization.Branching.Stab.Laser.GlobalK SmoothBranching.Stab.Pole Stabilization.Branching.Stab.Pole
open scoped Weyl.Fast Cx

lemma uncurry_per {P : ℝ} {f : Ground (Ten ℝ)} (h : Function.Periodic f P) :
    Function.Periodic f.uncurry (tx P 0) := by
  intro x
  change f (x 0 + P) _ = f _ _
  rw [h, sp_add, sp_tx, add_zero]

section

variable [Keys] [Base] [Album.Base] [Plan] [Aperture.Data] [Fill.Rim]
    [CutD] [FixM] [Layout] [Mount] [Wrap.Data]

variable (e : Cal.Env) (p : Hy (Cue e))

set_option quotPrecheck false
local notation "B" => Exterior.board e
local notation "b" => Base.show0 e
local notation "τ" => FixM.now e p
local notation "p₁" => (CutD.tilt e).fn p
local notation "ap" => (Aperture.band e).fn p₁
local notation "wedge" => (Fill.rim e).D (Aperture.view e p₁) (-1) 0
local notation "k" => level e.θ

variable (l₀ : Lilt e.θ) (l : Hy (Lilt e.θ))

def scene : Scene e.θ where
  «B» := B
  g := (b).site.i
  l₀ := l₀
  l := l
  s := (τ).frame
  q := (τ).u.uncurry
  admitted y := Ev (y ∈ passive e) ∧ Ev (l.Y y ∈ wedge)

variable [Cusp.Engine]

structure Rig : Prop where
  live : (b).toTake.On
  axle : (B).Axle
  slow : Iris.Slow (b).rates e.θ.a
  reg : Wrap.Registration e B (b).ref p₁
  wedge_periodic : Ev (Function.Periodic (· ∈ wedge) (tx (b).P 0))
  screen : Screening e p₁ l₀ l
  aperture : Ev (Laser.Band.Time (b).P ap)
  on : Ev (τ).On
  background : Reflected wedge 1 (τ).u (τ).slots ap

namespace Rig
open scoped Ultra.UPar

open Broadcast

variable {e p l₀ l}

local notation "S" => scene e p l₀ l
local notation "K" => depthOrder e.θ k
variable (r : Rig e p l₀ l)
include r

lemma reserve : K < e.θ.pitch := by
  unfold Turf.pitch Turf.cash Turf.sound depthOrder level
  upar at r.live.valid.tower

lemma pos : 0 < k := by
  unfold level
  upar at r.live.valid.tower

lemma preview : Preview B l₀ l :=
  let h := r.screen
  ⟨r.axle, h.origin, h.proper, h.root.slots, h.root.field, h.root.ξ, h.root.ζ,
    ⟨_, h.rate⟩, ⟨_, h.change⟩⟩

lemma sound : K < e.θ.sound := r.reserve.trans_le (Nat.sub_le ..)

/-- Both hard bounds are obtained from rough reflection and the
passive value test of the slow fields. -/
lemma hard {a : Hy ℝ} (ha : 1 ≲[poly] a)
    {c : ℝ} {q u g h : Hy TenField} {F : Hy (ℝ → ℝ)}
    (scale : Ev (a • g = h))
    (price : ∀ t : Hy ℝ, Early t → F t ≲ Real.exp (t*c))
    (signal : ∀ x : Hy Sp, Signal K wedge a (F (x 0)) q u x)
    (test : ∀ y : Hy Sp, Ev (y ∈ passive e) →
      ‖u (l.Y y) - h (l.Y y)‖ ≺₀[poly] F (y 0)) :
    (S).Hard k c g q where
  jet y ht := (signal y).1.mono ((poly).of_bound (price _ ht))
  compare y ht hy := by
    change ‖q (l.Y y) - g (l.Y y)‖ ≺[poly] _
    have eq : Ev (F (l.Y y 0) = F (y 0)) := by
      filter_upwards [r.screen.alignment, r.reg.time y] with i a t
      rw [← a, t]
    have diff : Ev (|a| * ‖q (l.Y y) - g (l.Y y)‖ ≤
        ‖a • q (l.Y y) - u (l.Y y)‖ + ‖u (l.Y y) - h (l.Y y)‖) := by
      filter_upwards [scale] with i e
      rw [← Real.norm_eq_abs, ← norm_smul, smul_sub, ← e]
      exact norm_sub_le_norm_sub_add_norm_sub _ _ _
    ugrow [ha, eq, diff, (signal _).2 hy.2, test y hy.1, (poly).of_bound (price _ ht)]

lemma metric : (S).Hard k 0 l.g (τ).u.uncurry :=
  r.hard (a := 1) (.refl _) (F := fun _ => 1) (.of_forall (one_smul ..))
    (fun _ _ => by simp; exact .refl _) (fixed r.live.aligned.pos r.wedge_periodic
      r.background r.sound (r.on.mono fun h => uncurry_per h.period)
      (r.aperture.mono fun h => uncurry_per h.u))
    (fun y hy => r.screen.passive_eval y hy)

lemma frame (t : Hy ℝ) :
    JetAt poly K 1 (τ).frame t ∧ ‖(τ).frame t - l.frame t‖ ≺[poly] 1 := by
  obtain ⟨j, h⟩ := slots r.live.aligned.pos r.background r.reserve
    (r.on.mono fun g => g.period_slots) (r.aperture.mono fun g => g.slots) t
  refine ⟨j.fst, ?_⟩
  have sm : ‖(τ).slots t - Wrap.slots e p₁ t‖ ≺[poly] 1 := by
    simpa only [one_smul, Wrap.slots] using h (.of_forall trivial)
  have le : Ev (‖(τ).frame t - l.frame t‖ ≤ ‖(τ).slots t - Wrap.slots e p₁ t‖) := by
    filter_upwards [r.screen.slots] with i hi
    rw [hi]
    exact le_max_left _ _
  ugrow [sm, le]

lemma calibrated : (S).Calibrated k where
  toPreview := r.preview
  slow := r.slow
  drop := by unfold Board.baseDrop; upar at r.live.valid.tower
  metric := r.metric
  frame t := (r.frame t).1
  fast t := (r.frame t).2
  tune_base := by
    change Tuned _ (B).frame l₀.under
    unfold Board.frame
    rw [← r.preview.slots]
    exact r.screen.coherent₀
  tune_mid := r.screen.coherent
  tune_hi := r.on.mono fun g t => (g.aligned.hasDerivAt t).deriv

lemma wave {z : Hy ℂ} (hz : Ev (Pole.Window (b).P z))
    {s₀ s : Hy (Cx (Song e.θ))} {d : Hy (Cx (Laser.Band e.θ))} {dl₀ dl}
    (hf : Flash e l₀ l z s₀ d dl₀ dl)
    (hd : Ev (Laser.Band.Twist (b).P z d))
    (hs : Ev (Cx.map (Song.shift (b).P 1) s = z • s))
    (hr : ∀ w : Hy ℂ, ‖w‖ ≲ 1 →
      Reflected wedge (a₀^4) (s w).u (s w).slots (d w))
    (j : Bool) :
    ∃ m, (S).Record k (1/2) (s₀ (probe j)).u.uncurry m (s (probe j)).u.uncurry := by
  have lit : Broadcast.Lit (b).P z := ⟨r.live.one, hz⟩
  have bright : Scene.Bright (S).B z := by
    intro t ht
    simp only [← Real.exp_add, ← mul_add]
    apply lit.price ht
    change (b).rates.κ + 1/2 ≤ 1
    linarith [r.slow.slow]
  have v : Variant B l₀ l z (dl₀ j) (dl j) :=
    ⟨hf.origin.mono fun g => ⟨g.lit j, g.fit j⟩,
      hf.proper.mono fun g => ⟨g.lit j, g.fit j⟩, ⟨_, hf.rate j⟩, ⟨_, hf.change j⟩⟩
  refine ⟨_, Scene.wave bright r.calibrated v ((hf.reads j).mono fun g => g.field) ?_⟩

  exact r.hard (a := a₀^4) (by ugrow [pulse.a_poly])
    (pulse.a_pos.mono fun h => smul_inv_smul₀ (pow_ne_zero _ h.ne') _)
    (F := fare (b).P z) (fun _ ht => lit.price ht (by norm_num))
    (lit.mode r.wedge_periodic r.sound hr hs hd (probe j))
    (fun y hy => hf.passive_eval j y hy)

end Rig

end

end

open SmoothBranching.Extensions Ultra.Extensions
open Stabilization.Branching Stabilization.Branching.Stab

/-!
## Aiming at the passive samples

Work over a base story, which supplies geometric context at the site
(in particular a good frame). The arc condition follows there from
ordinary stability for labeled rays.

Then suppose `Aim`: the calibrated setup, with passive clearances
implying admissible samples, and closeness at hard level on good
terrain. This lets us run the full study of passive convergence and
obtain all tail estimates.
-/

section Aim

open SmoothBranching.Ultra Stabilization.Branching.Ultra _root_.Filter _root_.Set
open scoped Topology _root_.ContDiff _root_.Matrix Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise FastInstances.Normed
sb_fix_matrix

open SmoothBranching.Stab.Laser Stabilization.Branching.Stab.Laser SmoothBranching.Stab.Laser.Next Stabilization.Branching.Stab.Laser.Next SmoothBranching.Stab.Laser.Exterior Stabilization.Branching.Stab.Laser.Exterior SmoothBranching.EAlg Stabilization.Branching.EAlg

local notation "β" => pulse.sub
local notation "a₀" => pulse.a

open Bichar SmoothBranching.Frame Ultra.Frame

local notation "T" => ℝ × Phase

open SmoothBranching.Stab.Port Stabilization.Branching.Stab.Port SmoothBranching.Stab.Port.Control Stabilization.Branching.Stab.Port.Control
open SmoothBranching.Stab.Laser.Ray Stabilization.Branching.Stab.Laser.Ray SmoothBranching.Stab.Laser.GlobalK Stabilization.Branching.Stab.Laser.GlobalK SmoothBranching.Stab.Pole Stabilization.Branching.Stab.Pole
open scoped Weyl.Fast Cx

variable [Base] {e : Cal.Env}

set_option quotPrecheck false
local notation "b" => Base.show0 e
local notation "g" => (b).site.i
local notation "r" => (b).rates
local notation "s" => (b).frame

/-- Inputs from the base story to mount at the site metric. -/
structure Prelude (e : Cal.Env) : Prop where
  framed : (Base.show0 e).Framed
  west (y : Sp) : sp y ∈ Ha.ki →
    (Base.show0 e).site.i y = Reduced.decode ((Base.show0 e).u.uncurry y)

section Arc

lemma mounted (h : Prelude e) : Aligned (b).P g r s := h.framed.aligned

variable [Layout] [ReadingAPI] [ZoomAPI]
    {i : Passive e.n}

local notation "z₀" => Layout.spot e i
local notation "L" => Layout.seatLabel e i

/-- Nearby rays are defined into the past and stay on the arc. -/
lemma incomingArc (h : Prelude e) (lab : Frame.Label g r s (z₀).t (z₀).phase L) :
    IncomingArc e i := by
  have al := mounted h
  have plot := al.zoomPlot_const («L» := uf) (x := (0:ℝ)) (k := 1) le_rfl (by
    intro t ht
    rw [← al.facts.pt]
    exact (h.framed.high t).of_le (Nat.cast_le.mpr (by omega)))
  have route := (plot.facts le_rfl).labeled lab fun t ht => by
    have reg := (lab.lives _ ht).finish.1
    exact plotAt_dummy reg.cd.tendsCAt reg
      (tendsto_snd.eventually reg.eventually) _
  have phase : ∀ z : Hy Sky, Near (𝓝 z₀) z →
      Near (𝓝 ((z₀).t, (z₀).phase)) (z.t, z.phase) := fun z hz =>
    hz.map_nhds (Sky.continuous_t.prodMk Sky.continuous_phase).continuousAt
  constructor
  · intro z hz
    exact (((Near.const (0:ℝ)).prodMk (phase _ hz)).ev route.hasLabel).mono
      fun ⟨_, l⟩ t ht => l.lives _ ht
  intro z hz t ht
  by_cases deep : Near atBot t
  · refine .inr ⟨deep, ?_⟩
    simp only [echoRay, Sky.phase_atTime]
    have deep' := route.tends_comoving («T» := @t) deep.tendsto
    unfold Layout.seatLabel
    exact deep'.tendsto_apply (y := fun i => ((@z i).t, (@z i).phase)) (phase z hz).tendsto
  have nt := (phase _ hz).fst
  obtain ⟨a, ha⟩ : ∃ a, ¬ Ev (t ≤ a) := not_forall.mp fun h => deep (tendsto_atBot.mpr h)
  have bd : Ev (t ∈ Icc a ((z₀).t + 1)) := by
    filter_upwards [ev_not.mpr ha, ht, nt.ev (eventually_le_nhds (lt_add_one (z₀).t))]
      with i h₁ h₂ h₃ using ⟨le_of_not_ge h₁, h₂.trans h₃⟩
  obtain ⟨u, -, hu⟩ := isCompact_Icc.exists_near bd
  have le := hu.le nt ht
  refine .inl ⟨u, le, hu.prodMk ?_⟩
  have zs := (hz.prodMk hu).map_nhds
    (Sky.LivesTo.continuousAt (z := z₀) (lab.lives u le))
  have fs := hu.map_nhds (al.hasDerivAt u).continuousAt
  exact (fs.prodMk zs).map_nhds
    (Study.kick_cd («r» := r) (al.good u).ok).continuousAt

end Arc

variable [Keys] [Album.Base] [Plan] [Aperture.Data] [Fill.Rim]
    [CutD] [FixM] [Layout] [Mount] [Wrap.Data]
    [Cusp.Engine]

variable {p : Hy (Cue e)} {l₀ : Lilt e.θ} {l : Hy (Lilt e.θ)}

local notation "S" => scene e p l₀ l
local notation "B" => Exterior.board e
local notation "τ" => FixM.now e p
local notation "U" => (b).u.uncurry
local notation "pt" => point r s
local notation "k" => level e.θ
local notation "gain'" => gain pulse e.θ.a r

open Stabilization.Branching.Stab.Laser.Ray.Layout SmoothBranching.Stab.Laser.Ray.Layout

variable (e p l₀ l) in
structure Aim : Prop extends Prelude e, Rig e p l₀ l where
  clearance (i : Passive e.n) : Clearance e i (duration e i)
  access (y : Hy Sp) (hy : Ev (OpenSeat e y)) :
    Ev (y ∈ (B).E) ∧ (S).admitted y
  close (y : Hy Sp) (hy : Ev (sp y ∈ Ha.ki)) :
    ‖(τ).u.uncurry y - U y‖ ≺ 1

namespace Aim

variable (h : Aim e p l₀ l)
variable {i : Passive e.n}

local notation "z₀" => spot e i
local notation "L" => seatLabel e i

include h

lemma seat {x : Sp} (hx : ∀ᶠ y in 𝓝 x, OpenSeat e y) : (S).Seat x :=
  ⟨ev_const.mp (h.access x (.of_forall hx.self_of_nhds)).1,
    fun _ hy => (h.access _ (hy.ev hx)).2⟩

lemma aligned : Aligned (b).P g r s := mounted h.toPrelude

lemma window [ComoveAPI] {y : Hy T}
    (hy : Along (S).base r z₀ L y) :
    Ev (OpenSeat e (pt y)) ∧ (S).Exposed y := by
  have c := h.clearance i
  rcases hy with ⟨u, le, ny⟩ | ⟨past, phase⟩
  · have win : ∀ᶠ x in 𝓝 (pt (u, (S).base.path r z₀ u)), OpenSeat e x := by
      change ∀ᶠ x in 𝓝 (tx u (ofComoving r s u
        (comoving r s u (Bichar.ray g (z₀).t (z₀).phase u))).1), _
      rw [(ComoveAPI.motion h.aligned).left]
      exact c.seat _ (le.trans (le_add_of_nonneg_right c.pos.le))
    exact ⟨(ny.map_nhds h.calibrated.point_cd.continuous.continuousAt).ev win,
      .inl ⟨_, ny, h.seat win⟩⟩
  · have win : Ev (OpenSeat e (pt y)) := c.deep _ _ past phase
    obtain ⟨mem, adm⟩ := h.access _ win
    exact ⟨win, .inr ⟨⟨past, ⟨_, phase, c.angle⟩, mem.mono (·.1)⟩, adm⟩⟩

lemma agreement {x : Sp} (w : OpenSeat e x) :
    (g =ᶠ[𝓝 x] Reduced.decode ∘ U) ∧ Regular g x := by
  have ki : ∀ᶠ y in 𝓝 x, sp y ∈ Ha.ki :=
    (continuous_rad.comp continuous_sp).continuousAt.eventually
      (eventually_le_nhds (w.radius.trans (by norm_num)))
  refine ⟨ki.mono (fun y hy => h.west y hy), w.metric.of_le (WithTop.coe_le_coe.mpr le_top), ?_⟩
  filter_upwards [ki] with y hy
  rw [h.west y hy]
  exact (Reduced.sliced_decode _).mpr (h.live.studio.good _ _ hy)

lemma focus [ComoveAPI] (y : Hy T) (hy : Along (S).base r z₀ L y) :
    ∃ D, (S).Focus y D := by
  obtain ⟨w, ex⟩ := h.window hy
  have tr := Tripod.ofLive h.live.toLive
  obtain ⟨t, fs, vel, nf⟩ := tr.settle y.1
  obtain ⟨x, rad, ny⟩ := (isCompact_rad_le 0.11).exists_near (x := sp (pt y))
    (w.mono fun a => a.radius.le)
  have lt : SmoothBranching.rad x < 0.133 := lt_of_le_of_lt rad (by norm_num)
  have nq (u : Hy (V 3)) (nu : Near (𝓝 x) u) : Near (𝓝 ((b).u t x)) (U (tx y.1 u)) := by
    simp only [Ground.uncurry_tx]; exact nf _ nu
  have field : Near (𝓝 ((b).u t x)) (U (pt y)) :=
    (nq _ ny).congr (.of_forall (congrArg _ (tx_sp (pt y))))

  refine ⟨⟨s t, _, _, (tr.aligned.good t).ok, (Reduced.sliced_decode _).mpr (tr.good t x lt.le)⟩,
    ex, fs, vel, field, w.mono (fun a => (h.agreement a).1),
    w.mono (fun a => (h.agreement a).2), ?_⟩
  intro past u nu
  have near : Near (𝓝 x) u := by
    have tail := (hy.resolve_left (fun ⟨_, _, hn⟩ =>
      not_tendsto_nhds_of_tendsto_atBot past _ hn.fst)).2
    have d := (deep_lift («b» := .base) («k» := 0) h.aligned.valid past tail).near.fst
    have origin : Near (𝓝 ((s t).X 0)) (sp (pt y)) := by
      simp only [point, sp_tx]
      exact (fs.prodMk d).map_nhds
        ((Slot.cd_X («k» := ∞) contDiffAt_fst contDiffAt_snd).continuousAt)
    rwa [ny.unique origin]
  refine (nq _ near).trans_dist (near_zero_iff.mpr ?_)
  simp only [dist_eq_norm']
  apply h.close
  simpa only [sp_tx] using!
    (near.map_nhds continuous_rad.continuousAt).ev (eventually_le_nhds lt)

lemma glass : Glass e gain' τ where
  small := h.slow.gain_small _
  lower := h.slow.gain_lower _
  track i := by
    refine ⟨l.g, ?_⟩
    rintro _ ⟨u, hu, rfl⟩
    exact h.calibrated.ambient (h.seat ((h.clearance i).seat _ (by gcongr; exact hu.2)))

lemma offset (t : Hy ℝ) : ‖(τ).frame t - s t‖ ≲[β] a₀ :=
  h.calibrated.offset _

lemma tail [ComoveAPI] [InstantAPI]
    {u v : Hy (Song e.θ)} {m}
    (wave : (S).Record k (1/2) u.u.uncurry m v.u.uncurry) :
    Tail e i gain' τ u v := by
  have a := h.calibrated.study (z := z₀) (l := L) h.pos ⟨_, h.aligned⟩
    (h.on.mono fun z => ⟨_, z.aligned⟩) (h.clearance i).label h.focus wave
  have along {y : Hy T} (hy : OnArc e i y) : Along (S).base r z₀ L y := by
    simpa only [OnArc, echoRay, Sky.phase_atTime] using! hy
  refine ⟨fun hz => a.ok .lo (by nofun) hz, fun hz => a.ok .hi (by nofun) hz,
    a.phase, ?_, ?_⟩
  · intro y hy
    obtain ⟨_, z⟩ := a.stack (along hy)
    simpa only [Paid, mul_one_div] using! (z.lower 1).paid
  · intro y hy
    obtain ⟨_, z⟩ := a.stack (along hy)
    simpa only [mul_one_div] using! z.error

end Aim

end Aim

open SmoothBranching.Ultra Stabilization.Branching.Ultra _root_.Filter _root_.Set SmoothBranching.Wedge Stabilization.Branching.Wedge
open SmoothBranching.Stab.Laser Stabilization.Branching.Stab.Laser SmoothBranching.Stab.Port.Control Stabilization.Branching.Stab.Port.Control SmoothBranching.Stab.Laser.Ray Stabilization.Branching.Stab.Laser.Ray SmoothBranching.Stab.Laser.GlobalK Stabilization.Branching.Stab.Laser.GlobalK SmoothBranching.Stab.Laser.Exterior Stabilization.Branching.Stab.Laser.Exterior SmoothBranching.Stab.Pole Stabilization.Branching.Stab.Pole SmoothBranching.Frame Ultra.Frame SmoothBranching.Stab.Laser.Next Stabilization.Branching.Stab.Laser.Next SmoothBranching.EAlg Stabilization.Branching.EAlg
open scoped Topology FastInstances Weyl.Fast Cx

/-! ## Bringing admissible observations into the rough wedge -/

lemma outer_cap {a : ℕ} {R : Ref a} {M : Mold}
    (m : M.Built R) {x y : Hy Sp}
    (hx : Ev (M.f x < -2)) (hy : ‖y - x‖ ≺ 1) :
    Ev (M.f y < -1) := by
  choose n hn using fun t => (existsUnique_add_zsmul_mem_Ico m.ok.aligned.pos t 0).exists
  let w : Hy Sp := n (x 0) • tx R.P 0
  obtain ⟨t, -, ht⟩ := isCompact_Icc.exists_near (x := (x+w) 0)
    (.of_forall (Ico_subset_Icc_self (hn (x 0))))
  obtain ⟨z, -, hz⟩ := (isCompact_rad_le R.R).exists_near (x := sp (x+w)) (hx.mono fun g => by
    have hw : sp w = 0 := by
      change n (x 0) • sp (tx R.P (0 : V 3)) = (0 : V 3)
      simp
    change rad (sp (x+w)) ≤ _
    rw [sp_add, hw, add_zero]
    exact (m.inside x (g.le.trans (by norm_num))).le)
  have near : Near (𝓝 (tx t z)) (x+w) :=
    ((ht.prodMk hz).map_nhds (continuousAt_fst.tx continuousAt_snd)).congr
      (.of_forall (tx_sp (x+w)))
  have f := m.smooth.continuous.continuousAt (x := tx t z)
  have bound := (near.map_nhds f).le (Near.const (-2))
    (hx.mono fun g => ((m.periodic.zsmul _ x).trans_lt g).le)
  have ny := near.trans_dist (y := y+w) (near_zero_iff.mpr (by
    simpa [dist_eq_norm'] using hy))
  filter_upwards [(ny.map_nhds f).ev_lt (Near.const (-1)) (bound.trans_lt (by norm_num))]
    with i h
  exact (m.periodic.zsmul _ y).symm.trans_lt h

variable [Keys] [Base] [Album.Base] [Plan] [Aperture.Data] [Fill.Rim]
    [CutD] [FixM] [Layout] [Mount] [Wrap.Data]
    {e : Cal.Env} {p : Hy (Cue e)}

set_option quotPrecheck false
local notation "b" => Base.show0 e
local notation "p₁" => (CutD.tilt e).fn p
local notation "B" => Exterior.board e
local notation "M" => Fill.rim e
local notation "V₁" => Aperture.view e p₁
local notation "wedge" => (M).D V₁ (-1) 0

omit [FixM] in
lemma periodic (m : (M).Built (b).ref)
    (r : Wrap.Registration e B (b).ref p₁) :
    Ev (Function.Periodic (· ∈ wedge) (tx (b).P 0)) := by
  have per : Function.Periodic (M).f (tx (b).P 0) := m.periodic
  have q : Ev (Function.Periodic (V₁).coord (tx (b).P 0)) := r.coord_periodic
  filter_upwards [q] with i q x
  simp only [Mold.mem_D, Mold.cap, mem_ofPred_eq, per _, View.v, View.ρ, q _]

variable [Cusp.Engine]

lemma admissible {l₀ l} (z : Rig e p l₀ l) (m : (M).Built (b).ref)
    (y : Hy Sp) (hy : Ev (Layout.OpenSeat e y)) :
    Ev (y ∈ (B).E) ∧ (scene e p l₀ l).admitted y := by
  have w : (B).tag.r.Weights := z.live.aligned.valid.weights
  have local' : (B).fleet.LocalOK := z.axle.core.geometry.toLocalOK
  have passive' : Ev (y ∈ passive e) := by
    filter_upwards [hy] with i o
    have clear : y ∈ (B).fleet.clear := fun j n h =>
      o.collision (subset_closure ⟨j, n,
        local'.diamond_closure _ local'.six_lt_maxT le_rfl h⟩)
    exact ⟨⟨⟨(B).M.D_subset w (by norm_num) (by norm_num) o.zone,
      local'.clear_subset clear⟩, clear⟩, fun h => o.lanes (subset_closure h)⟩
  refine ⟨passive'.mono (·.1.1), passive', ?_⟩
  -- Transport coordinates exactly; keep the cap by continuity.
  have inner : Ev (y ∈ (M).D (B).tag (-2) (-2)) := hy.mono fun o => o.inner m
  have lt : ‖Wrap.Y e p₁ y - y‖ ≺ 1 := by
    have le := Budget.bound_base.mp (z.reg.forward y 0).val
    refine le.trans_strict ?_
    ugrow [pulse.σ_sub, pulse.a_sub]
  have cap := outer_cap m (inner.mono (·.1)) lt
  filter_upwards [cap, inner, z.reg.coord, z.reg.left, z.reg.rates, z.screen.alignment]
    with i cap inn coord left rates eq
  have later := (M).D_subset (u' := -1) (w' := 0) w (by norm_num) (by norm_num) inn
  rw [← eq]
  rw [Mold.mem_D] at later ⊢
  refine ⟨cap, ?_⟩
  simp only [View.v, View.ρ, rates, coord, Function.comp_apply, left y]
  exact later.2

/-! ## Putting the scene together -/

variable [Cal.SiteCore] [Cal.SiteData] [Stab.Stage] [Requested]
    [Fill.Data] [Fill.Aux] [Tracks] [Lamp] [Layout.Suit]
    [RenderBaseAPI] [StoryAPI] [Spot] [Plan.API] [Mount.API] [Layout.ClearanceAPI]
    [Aperture.API] [Fill.API] [Wrap.API] [Solar.Evening]
    [ComoveAPI] [InstantAPI] [ReadingAPI] [ZoomAPI]

public theorem passive_tails (he : Requested.valid e) :
    (∀ i, IncomingArc e i) ∧
      ∃ δ : Hy ℝ, ∀ p : Hy (Cue e), Ev (‖p‖ < 4.5) → Rough e p →
        ∀ {l₀ l}, Screening e ((CutD.tilt e).fn p) l₀ l → Backdrop e δ p l₀ l := by
  have prelude : Prelude e :=
    let h := (RenderBaseAPI.rendered he).bare.story
    ⟨h.framed, h.mantle.i⟩
  constructor
  · intro i
    exact incomingArc prelude (Layout.ClearanceAPI.clearance he i).label
  refine ⟨gain pulse e.θ.a (b).rates, ?_⟩
  intro p hp rough l₀ l hl
  have live := Spot.on he
  have rim := (Fill.grown he).built
  have reg := ((Wrap.API.metadata he).pose _ rough.lt).reg
  have aim : Aim e p l₀ l := by
    have z : Rig e p l₀ l :=
      ⟨live, Mount.API.axle he, ⟨live.aligned.valid,
        (Tripod.ofLive live.toLive).speed.le.trans (by norm_num)⟩,
       reg, periodic rim reg, hl,
       (Aperture.good he).round.time _ rough.lt,
       rough.on, rough.background⟩
    exact ⟨prelude, z, Layout.ClearanceAPI.clearance he,
      admissible z rim,
      fun y hy => by
        have c := (Solar.Evening.fixed he p hp).close y hy
        exact fun le => c (pulse.sub.of_bound le)⟩
  refine ⟨aim.glass, aim.offset, ?_⟩
  intro z hz _ _ _ _ _ hf hd hs hr i j
  obtain ⟨_, wave⟩ := aim.wave hz hf hd hs hr j
  exact aim.tail wave

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Iris
