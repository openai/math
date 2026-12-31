module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Iris.API
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Iris.TailProof
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Pole.Mint
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Laser.GlobalK.IVPoleFeed
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.SeamLaw
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser.Spot
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.StabSeamVenue
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Frame.ComoveAPI
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.StatCNice
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.Budget.BudgetOps
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.VPrice
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRSBlocksSeamFan
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Iris

open scoped Stabilization.Names

open_stabilization_methods

open Stabilization

/-!
# Running the passive trials

This proves `Iris.API`. Compare IV Hm4, **Hm5** (through the start of
the proof of Hm5.1) and Hp1 (incoming reading convergence;
solvability and actuator response for passive packets).

## What we need

Work in shrinking time. The interesting case here is the second
shrinking station, i.e. E in *reverse*. We are testing a group of
poles, say d of them, near the unstable multiplier z* = exp(2P),
where P is the period. Ultimately that group should go right at z*
and give *neutral* modes for E in expanding time.

* This argument is uniform through the twist window and parameter
  family queried by `API.trial`, at the corrected station `FixM.now`.
  No continuous choice of solutions at this stage.
* We want d previously chosen columns (accelerations from
  `Lamp.source`, the actuator columns) and d fixed sensors for
  a bordered test. We need to demonstrate exact responses of the
  twisted linearized equation, not just images in a seam low-mode
  space. The rough ability to solve up to actuator columns is a
  separate result; so are spectral arguments exploiting the border.
* First experiment (`Trial.sensor`): acceleration only in the d
  columns, with prescribed sensor readings. The actuator coefficients
  must approximate a known matrix-pencil response (`Pole.ideal`).
* Besides the pole test, we need aperture readings for mode
  illumination. The first experiment must also give **incoming**
  phase on the passive windows with prescribed readings (scaled mixed
  derivatives on a cap of momenta) to high accuracy. And with strong
  control (`WindowRead`): negligible (smaller than every inverse power
  of laser frequency K) jet error through high finite order from
  a smooth comparison layer, which in turn is close (power gain) to
  a low function through every fixed order. This is on the halo of
  each window point, and low jets are bounded (no subpower loss).
  The low function is what we test against the prescription.
* Second experiment (`Trial.packet`): send a test packet on an
  outgoing window segment (plus actuator columns); need high
  accuracy of actuator response. The packet comes in three layers
  again (`Gift`); it's the hi, i.e. actual, layer we must send in
  the exact equation. These tests will let us probe **outgoing**
  phase readings of the transpose partners without bounding them
  pointwise: we can test even against densities involving incoming
  readings.

## Transfer and normalization

`Probe.API` does the experiments with the macroscopic controller
(with the *aperture readings themselves* as sensors; with the lo
packet layer in the second experiment).

In `Stage.animate` we upgrade these responses. `Projector.flash`
goes from macroscopic to focused approximation; `Rough.decode`
corrects it to an exact solution. Here we rely on the support,
regularity and subpower cost encoded in `Emitter.Fueled` for
the forces. Both upgrades cost infinitesimal in actuator columns.
For packet testing, `MintAPI` covers the hi-lo correction (here
we take a lower regularity response, `Kite`).

`Iris.TailProof` compares the layers of the phase along the **whole
incoming tail**, between macro and exact responses, at the passive
nodes; see that interface for the solution chains it applies to.
In particular it provides the smooth layer between low and exact
window readings in the first experiment. Here we still have to
normalize the solutions against fixed sensors.

Like Hm5 we get an identity-plus-infinitesimal matrix of readings
**after** the rough correction, and normalize exactly then
(`normalize`). The window comparison survives the resulting
infinitesimal remixing of songs (`Scope`). Unlike the paper, we
normalize with fixed smooth sensors in spacetime; and for actuator
and aperture prescriptions we can accept small fixed tolerances
and need no parameter derivatives. No sensor size bound sought.
Neither finite duration of sensors in `Receiver.Good` nor
smoothness should be interpreted as uniform estimates as K grows.

## Why fixed sensors work

For the songs provided by `Stage.animate`, we can pair the
**exact field** with a smooth sensor to approximate a prescribed
macro aperture reading to infinitesimal error, by the following
steps. Crucially the sensor may depend on K, but not on twist,
parameters or song.

1. Identify the macro port reading function with the incoming
   integral (`Strip.portRead_eq`), on the halo of the aperture
   node. As in Hm5, the past corner term disappears by exponential
   margin (we can do this along a subsequence of periods).
2. Truncate the integral at time -log K. The ray row on fields grows
   at worst like exp(-κt) (momentum factor), κ < 0.1; we use macro
   wave decay exp(t/2) up to subpower losses. Hence tail cost small
   with power gain.
3. Throughout that segment, field samples of the *exact* song in a
   K^(-1/4) spacetime tube about the *macro* ray can replace macro
   samples under the row. This costs small with power gain (`Stop`,
   `Echo.tube`): express a sample point through the exact comoving
   chart; its coordinates differ little even after paying exp(-κt)
   times frame error (order K^(-1/4) up to subpower losses).
   Use `Backdrop`'s comparison in these coordinates (thus passive,
   away from active-ray effects) and first derivative bound on the
   macro field.
4. Hence a finite sum of bump measurements on that tube suffices
   (`Photocell.segment`, `Strip.dial`; for each short piece of the
   segment, integrate the row and pair with one field average).
5. Combine for a finite difference of the phase on the cap.
   We can take steps from powers of 1/log K since we have power
   gains and bounded macro phase derivatives. This gives a sensor
   as desired (`Strip.sensor`).
-/

set_option autoImplicit false

noncomputable section
open scoped Ultra.Grow

/-!
## Aperture tests on the low song

These are the mixed second derivatives on the momentum sky,
at one fixed event, with a fixed read scale.
-/

section
open SmoothBranching.Extensions
open Stabilization.Branching Stabilization.Branching.Stab

open SmoothBranching.Ultra SmoothBranching.Stab.Port Stabilization.Branching.Stab.Port SmoothBranching.Stab.Port.Control Stabilization.Branching.Stab.Port.Control SmoothBranching.Stab.Laser Stabilization.Branching.Stab.Laser SmoothBranching.Stab.Laser.Ray Stabilization.Branching.Stab.Laser.Ray SmoothBranching.Stab.Pole Stabilization.Branching.Stab.Pole
open scoped _root_.ContDiff Topology FastInstances Weyl.Fast

variable [Base] [Layout] (e : Cal.Env) (i : Passive e.n)

local notation "b" => Base.show0 e
local notation "C" => Base.readScale e i

def cap (w : V 2) : Sky :=
  (Layout.extra e i).spot (b).site.i (0, w)

def sample (Z : Sky → ℝ) : ℝ :=
  C * mixed (Z ∘ cap e i)

open scoped Matrix.Norms.Elementwise in
lemma cap_cd : ∀ᶠ w in 𝓝 0, ContDiffAt ℝ ∞ (cap e i) w := by
  filter_upwards [continuous_rad.continuousAt (gt_mem_nhds (show rad (0 : V 2) < 1 by simp))] with w hw
  unfold cap Node.spot Node.momentum
  dsimp only
  apply contDiffAt_const.prodMk
  apply ContDiffAt.neg
  apply ContDiffAt.matrix_mulVec
  · exact contDiffAt_const
  · exact cd_skyDir hw

local notation "z₀" => Layout.spot e i

def Low (Z : Hy (Sky → ℝ)) : Prop :=
  ∀ z : Hy Sky, Near (𝓝 z₀) z → SmoothJetAt .base 1 Z z

lemma cap_near {w : Hy (V 2)} (hw : Near (𝓝 0) w) :
    Near (𝓝 z₀) (cap e i w) :=
  hw.map_nhds (cap_cd e i).self_of_nhds.continuousAt

namespace Low

variable {e} {i} {Z Z' : Hy (Sky → ℝ)}

lemma cap_jet (h : Low e i Z) {w : Hy (V 2)} (hw : Near (𝓝 0) w) :
    SmoothJetAt .base 1 (Z ∘ cap e i) w :=
  (JAt.of_near (cap_cd e i) hw).comp_left (h _ (cap_near e i hw))

lemma cap_cd2 (h : Low e i Z) :
    Ev (ContDiffAt ℝ (↑(2:ℕ)) (Z ∘ cap e i) 0) :=
  ((h.cap_jet (.const _)).jet 2).cd

lemma sample_eq (h : Low e i Z) :
    Ev (sample e i Z = C * pds (List.ofFn (@id (Fin 2))) (Z ∘ cap e i) 0) := by
  filter_upwards [h.cap_cd2] with j hj
  rw [pds_ofFn hj]
  rfl

lemma bound (h : Low e i Z) : sample e i Z ≲ 1 := by
  have j := (h.cap_jet (.const _)).pds (List.ofFn (@id (Fin 2)))
  ugrow [h.sample_eq, Budget.bound_base.mp j.val]

lemma add (h : Low e i Z) (h' : Low e i Z') : Low e i (Z + Z') :=
  fun _ hw => (h _ hw).add (h' _ hw)

lemma sample_add (h : Low e i Z) (h' : Low e i Z') :
    Ev (sample e i (Z + Z') = sample e i Z + sample e i Z') := by
  filter_upwards [h.cap_cd2, h'.cap_cd2] with j hj hj'
  unfold sample mixed
  rw [show (Z + Z') ∘ cap e i = Z ∘ cap e i + Z' ∘ cap e i from rfl,
    iteratedFDeriv_add_apply hj hj', add_apply, mul_add]

lemma smul (h : Low e i Z) {r : Hy ℝ} (hr : r ≲ 1) : Low e i (r • Z) := by
  intro z hz
  have br : ‖r‖ ≲[Budget.base] 1 := by ugrow [hr]
  exact ((JAt.const br).smul (h z hz)).mono (by ugrow [])

lemma sample_smul (h : Low e i Z) (r : Hy ℝ) :
    Ev (sample e i (r • Z) = r * sample e i Z) := by
  filter_upwards [h.cap_cd2] with j hj
  unfold sample mixed
  rw [show (r • Z) ∘ cap e i = r • (Z ∘ cap e i) from rfl,
    iteratedFDeriv_const_smul_apply hj, smul_apply,
    smul_eq_mul, mul_left_comm]

end Low

end

/-!
## Sensors for the passive probes

For each passive sensor node, a fixed spacetime sensor reads the
exact song with error infinitesimal from the macro prescription.
This holds whenever the incoming tail and low jet estimates are
available. To measure an aperture derivative simply take a finite
difference on a small (reciprocal subpower) step.
-/

section
open Stabilization.Branching Stabilization.Branching.Stab

open SmoothBranching.Ultra SmoothBranching.EAlg Stabilization.Branching.EAlg SmoothBranching.Stab.Port Stabilization.Branching.Stab.Port SmoothBranching.Stab.Port.Control Stabilization.Branching.Stab.Port.Control SmoothBranching.Stab.Laser Stabilization.Branching.Stab.Laser SmoothBranching.Stab.Laser.Ray Stabilization.Branching.Stab.Laser.Ray SmoothBranching.Stab.Pole Stabilization.Branching.Stab.Pole
open scoped Topology FastInstances Weyl.Fast Cx

section

variable {x : Hy (V 2)} {r : Hy ℝ} (j : Fin 2)

def step (x : V 2) (r : ℝ) : V 2 :=
  x + r • Pi.single j 1

lemma displacement : ‖step j x r - x‖ ≲ r := by
  simp only [step, add_sub_cancel_left]
  vgrow []

lemma step_near (hx : Near (𝓝 0) x) (hr : r ≺ 1) :
    Near (𝓝 0) (step j x r) := by
  exact hx.of_diffV <| near0V.mpr ((displacement j).trans_strict hr)

lemma diff {f : Hy (V 2 → ℝ)}
    (hf : ∀ z : Hy (V 2), Near (𝓝 0) z → SmoothJetAt .base 1 f z)
    (hx : Near (𝓝 0) x) (hr : r ≺ 1) :
    f (step j x r) - f x - r * pd j f x ≲ r ^ 2 := by
  have t := taylor_of_halo (b := .base) (x := x) (y := step j x r)
    (fun z hz => (hf z (hx.of_diffV <| near0V.mpr (Budget.strict_base.mp hz))).jet 2)
    (Budget.strict_base.mpr ((displacement j).trans_strict hr))
  have eq : Ev (fderiv ℝ f x (step j x r - x) = r * pd j f x) := .of_forall (by
    intro
    rw [step, add_sub_cancel_left, map_smul]
    rfl)
  apply Bound.trans (.of_ev_eq (eq.mono (fun h => congrArg (_ - ·) h.symm)))
  ugrow [Budget.bound_base.mp t, displacement j (x := x) (r := r)]

end

local notation "Fields" => Ground (Ten ℝ)

section

lemma propagate {r a a' u u' d : Hy ℝ} (ha : a - u ≲ r^2)
    (ha' : a' - u' ≲ r^2) (hd : u' - u - r * d ≲ r^2)
    (hr : Ev (r ≠ 0)) :
    r⁻¹ * (a' - a) - d ≲ r := by
  have eq : Ev (r⁻¹ * (a' - a) - d =
      r⁻¹ * ((a' - u') - (a - u) + (u' - u - r * d))) := by
    filter_upwards [hr] with k hk
    field_simp
    ring
  ugrow [ha, ha', hd, hr, eq]

end

variable [Base] [Layout] (e : Cal.Env) (i : Passive e.n)

local notation "b" => Base.show0 e
local notation "C" => Base.readScale e i

structure Duet (δ : Hy ℝ) (τ : Hy (Take e.θ)) (s₀ s : Hy (Song e.θ)) : Prop
    extends Echo e i δ τ s₀ s where
  low : Low e i ((b).portRead s₀)
  reads {z : Hy Sky} (hz : Near (𝓝 (Layout.spot e i)) z) :
    Ev ((b).portRead s₀ z = refrain e s₀ z)

variable [Plan] [Fill.Rim] {e} {i}

lemma Strip.duet (h : Strip e i)
    {δ : Hy ℝ} {τ : Hy (Take e.θ)}
    {S : Hy (Cx (Song e.θ))} (hs : Probe.Listens e i S)
    {m : Hy ℂ} (ht : Ev (Cx.map (Song.shift (b).P 1) S = m • S))
    (hm : Ev (Real.exp ((b).P * (b).rates.κ) < ‖m‖))
    (w : ℂ) {s : Hy (Song e.θ)} (g : Echo e i δ τ (S w) s) :
    Duet e i δ τ (S w) s where
  toEcho := g
  low z hz := ⟨hs.jet z hz w (by ugrow []), fun _ => (hs.cd z hz).mono (fun h => h w)⟩
  reads hz := h.portRead_eq hz hs ht hm w (g.base_ok hz)

lemma measure (h : Strip e i) (l : List (Fin 2))
    {x : Hy (V 2)} (hx : Near (𝓝 0) x) {r : Hy ℝ} (hr : r ≺ 1) (hr' : 1 ≲[pulse.sub] r) :
    ∃ v : Hy Fields, Ev (Photocell v) ∧
      ∀ {δ : Hy ℝ} {τ : Hy (Take e.θ)} {s₀ s : Hy (Song e.θ)}, Duet e i δ τ s₀ s →
      Photocell.value v s.u - pds l ((b).portRead s₀ ∘ cap e i) x ≲ r := by
  induction l generalizing x r with
  | nil =>
    have hz := cap_near e i hx
    obtain ⟨v, hv, read⟩ := h.dial hz
    refine ⟨v, hv, ?_⟩
    intro δ τ s₀ s g
    have q := ((read g.toEcho).trans_bound hr').strict
    exact Bound.trans (.of_ev_eq ((g.reads hz).mono fun he => congrArg (_ - ·) he)) q.bound
  | cons j l ih =>
    have h₂ : r^2 ≺ 1 := by ugrow [hr]
    have h₂' : 1 ≲[pulse.sub] r^2 := by ugrow [hr']
    obtain ⟨v, hv, read⟩ := ih hx h₂ h₂'
    obtain ⟨v', hv', read'⟩ := ih (step_near j hx hr) h₂ h₂'
    refine ⟨r⁻¹ • (v' + (-1 : ℝ) • v), ?_, ?_⟩
    · filter_upwards [hv, hv'] with k hv hv'
      exact (hv'.add (hv.smul _)).smul _
    intro δ τ s₀ s g
    have t := diff j (fun z hz => (g.low.cap_jet hz).pds l) hx hr
    refine Bound.trans (.of_ev_eq ?_) (propagate (read g) (read' g) t (by ugrow [hr']))
    filter_upwards [hv, hv', g.cont] with k hv hv' hs
    rw [Photocell.value_smul, Photocell.value_add hv' (hv.smul _) hs,
      Photocell.value_smul, neg_one_mul, ← sub_eq_add_neg]
    rfl

/-- A fixed sensor for the aperture reading at a given node. -/
lemma Strip.sensor (h : Strip e i) :
    ∃ v : Hy Fields, Ev (Photocell v) ∧
      ∀ {δ : Hy ℝ} {τ : Hy (Take e.θ)} {s₀ s : Hy (Song e.θ)}, Duet e i δ τ s₀ s →
      Photocell.value v s.u - Probe.reading e i s₀ ≺ 1 := by
  let r : Hy ℝ := (Real.log pulse.K)⁻¹
  have hr : r ≺ 1 := by
    unfold r
    ugrow [pulse.huge.log.one_strict]
  have hr' : 1 ≲[pulse.sub] r := by
    unfold r
    ugrow [pulse.log_slim.1.mono pulse.slim_le, pulse.log_pos]
  obtain ⟨v, hv, read⟩ := measure h (List.ofFn id) (.const _) hr hr'
  refine ⟨C • v, hv.mono (fun h => h.smul _), ?_⟩
  intro δ τ s₀ s g
  have eq : Ev (Photocell.value (C • v) s.u - sample e i ((b).portRead s₀) =
      C * (Photocell.value v s.u - pds (List.ofFn id) ((b).portRead s₀ ∘ cap e i) 0)) := by
    filter_upwards [g.low.sample_eq] with k he
    rw [Photocell.value_smul, he, mul_sub]
  refine Bound.trans_strict (.of_ev_eq eq) ?_
  ugrow [read g, hr]

end

/-!
## Mixing the window readings

For a real song we record the value of the low aperture reading up
to an infinitesimal. In particular this value survives addition of
infinitesimal multiples of the other songs.
-/

section
open Stabilization.Branching Stabilization.Branching.Stab

open SmoothBranching.Ultra SmoothBranching.EAlg Stabilization.Branching.EAlg Bichar SmoothBranching.Stab.Port Stabilization.Branching.Stab.Port SmoothBranching.Stab.Port.Control Stabilization.Branching.Stab.Port.Control SmoothBranching.Stab.Laser Stabilization.Branching.Stab.Laser SmoothBranching.Stab.Laser.Ray Stabilization.Branching.Stab.Laser.Ray SmoothBranching.Stab.Pole Stabilization.Branching.Stab.Pole Pigment
open scoped Topology FastInstances Weyl.Fast Cx

namespace PastOK

open MeasureTheory

variable {g : Met} {u v w : V 4 → Ten ℝ} {z : Sky}

lemma add (hv : PastOK g u v z) (hw : PastOK g u w z) :
    PastOK g u (v + w) z ∧ past g u (v + w) z = past g u v z + past g u w z := by
  have eq (s : Sky) : Sky.rhs g (Sky.variation u (v+w)) s =
      Sky.rhs g (Sky.variation u v) s + Sky.rhs g (Sky.variation u w) s := by
    simp only [Sky.rhs, map_add, Pi.add_apply, dotProduct_add, neg_add]
  refine ⟨⟨hv.lives, ?_⟩, ?_⟩
  · simp only [eq]
    exact hv.int.add hw.int
  · simp only [past, Pigment.phase, eq]
    exact integral_add hv.int hw.int

lemma smul (hv : PastOK g u v z) (a : ℝ) :
    PastOK g u (a • v) z ∧ past g u (a • v) z = a • past g u v z := by
  have eq (s : Sky) : Sky.rhs g (Sky.variation u (a • v)) s =
      a * Sky.rhs g (Sky.variation u v) s := by
    simp only [Sky.rhs, map_smul, Pi.smul_apply, dotProduct_smul, smul_eq_mul, mul_neg]
  refine ⟨⟨hv.lives, ?_⟩, ?_⟩
  · simp only [eq]
    exact hv.int.const_mul _
  · simp only [past, Pigment.phase, eq, integral_const_mul, smul_eq_mul]

end PastOK

variable [Base] [Layout] (e : Cal.Env) (i : Passive e.n)

local notation "z₀" => Layout.spot e i

structure Scope (δ : Hy ℝ) (τ : Hy (Take e.θ)) (s : Hy (Song e.θ)) (y : Hy ℝ) : Prop where
  ok {z : Hy Sky} (hz : Near (𝓝 z₀) z) :
    Ev (PastOK (metric τ) τ.u.uncurry s.u.uncurry z)
  phase : ∃ Z Z' : Hy (Sky → ℝ),
    Tri.Halo pulse δ (level e.θ) (Tri.trio Z Z' (incoming τ s)) z₀ ∧
    Low e i Z ∧ sample e i Z - y ≺ 1

variable {e} {i} {δ : Hy ℝ} {τ : Hy (Take e.θ)} {s t : Hy (Song e.θ)} {x y : Hy ℝ}

lemma Duet.scope (h : Duet e i δ τ s t) : Scope e i δ τ t (Probe.reading e i s) := by
  obtain ⟨Z', hZ'⟩ := h.phase
  refine ⟨fun hz => h.past_ok hz, _, Z', ?_, h.low, ?_⟩
  · refine hZ'.congr fun j z hz => ?_
    cases j with
    | lo => exact h.reads hz
    | mid | hi => exact .of_forall rfl
  · change Probe.reading e i s - Probe.reading e i s ≺ 1
    simp only [sub_self]; ugrow []

namespace Scope

local notation "Seen" => Scope e i δ τ

lemma add (h : Seen s x) (k : Seen t y) : Seen (s + t) (x + y) := by
  obtain ⟨Z, Z', h₁, h₂, h₃⟩ := h.phase
  obtain ⟨Y, Y', k₁, k₂, k₃⟩ := k.phase
  let a := Tri.trio Z Z' (incoming τ s)
  let b := Tri.trio Y Y' (incoming τ t)
  have g : Tri.Halo pulse δ (level e.θ) (fun j => a j + b j) z₀ :=
    fun z hz => (h₁ z hz).add (k₁ z hz)
  refine ⟨?_, Z + Y, Z' + Y', ?_, h₂.add k₂, ?_⟩
  · intro z hz
    filter_upwards [h.ok hz, k.ok hz] with j hj kj
    exact (hj.add kj).1
  · refine g.congr fun j z hz => ?_
    cases j with
    | lo | mid => exact .of_forall rfl
    | hi =>
      filter_upwards [h.ok hz, k.ok hz] with j hj kj
      exact (hj.add kj).2
  · have eq : Ev (sample e i (Z+Y) - (x+y) =
        (sample e i Z - x) + (sample e i Y - y)) := by
      filter_upwards [h₂.sample_add k₂] with j he
      rw [he, add_sub_add_comm]
    ugrow [eq, h₃, k₃]

lemma tiny_smul (h : Seen s x) {r : Hy ℝ} (hr : r ≺ 1) : Seen (r • s) 0 := by
  obtain ⟨Z, Z', h₁, h₂, -⟩ := h.phase
  let a := Tri.trio Z Z' (incoming τ s)
  have b : ‖r‖ ≲[pulse.sub] 1 := by ugrow [hr]
  have g : Tri.Halo pulse δ (level e.θ) (fun j => r • a j) z₀ :=
    fun z hz => (Tri.At.const b).smul (h₁ z hz)
  refine ⟨?_, r • Z, r • Z', ?_, h₂.smul hr.bound, ?_⟩
  · intro z hz
    exact (h.ok hz).mono fun hj => (hj.smul r).1
  · refine g.congr fun j z hz => ?_
    cases j with
    | lo | mid => exact .of_forall rfl
    | hi => exact (h.ok hz).mono fun hj => (hj.smul r).2
  · simp only [sub_zero]
    ugrow [h₂.sample_smul r, h₂.bound, hr]

lemma tiny {S : Hy (Cx (Song e.θ))} (h : Seen S.re x) (k : Seen S.im y)
    {c : Hy ℂ} (hc : ‖c‖ ≺ 1) :
    Seen ((c • S).re) 0 := by
  have re : c.re ≺ 1 := by vgrow [hc]
  have im : -c.im ≺ 1 := by vgrow [hc]
  simp only [Cx.re, Cx.smul_apply, one_mul]
  simp only [Cx.formula, sub_eq_add_neg, ← neg_smul]
  simpa only [add_zero] using (h.tiny_smul re).add (k.tiny_smul im)

lemma updates {S : Hy (Cx (Song e.θ))} (h : Seen S.re x)
    {ι : Type} (B : Hy (ι → Cx (Song e.θ))) (k : ∀ j, Seen (B j).re 0) (t : Finset ι) :
    Seen (S + ∑ j ∈ t, B j).re x := by
  classical
  induction t using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty, add_zero]
  | @insert j t hj ih =>
    have a : Seen (B j + (S + ∑ j ∈ t, B j)).re x := by
      simpa only [zero_add] using! (k j).add ih
    simpa only [Finset.sum_insert hj, add_left_comm] using a

end Scope

omit [Base] [Layout] in
lemma relax {E : Type} [NormedAddCommGroup E] {a b c : Hy E}
    {ε : Hy ℝ} (hε : 1 ≲ ε) (ha : ‖a - b‖ ≺ 1) (hb : Ev (‖b - c‖ ≤ ε)) :
    Ev (‖a - c‖ ≤ 2 * ε) := by
  have h : Ev (‖a - b‖ ≤ ε) := by ugrow [ha, hε, hb]
  filter_upwards [h, hb] with j hj hbj
  rw [two_mul]
  exact (norm_sub_le_norm_sub_add_norm_sub a b c).trans (add_le_add hj hbj)

variable [Lamp]

local notation "α" => Probe.error e.n (Emitter.eps (Lamp.source e))

lemma Scope.window {j : Fin e.n} {p : Fin e.n × Fin e.n} (hα : 1 ≲ α)
    (h : Scope e (.win p) δ τ s x)
    (hx : Ev (|x - (if p.1 = j then 1 else 0)| ≤ α)) :
    WindowRead e δ τ j s p := by
  obtain ⟨Z, Z', h₁, h₂, h₃⟩ := h.phase
  refine ⟨fun hz => h.ok hz, Z, Z', h₁, h₂, ?_⟩
  have hs : ‖sample e (.win p) Z - x‖ ≺ 1 := by ugrow [h₃]
  exact relax hα hs hx

end

/-!
## Normalizing the pole tests

If we have exact responses with infinitesimal errors on sensor
readings, we can normalize them exactly while preserving actuator
and window estimates. See IV Hm5 and Hp1.
-/

section
open Stabilization.Branching Stabilization.Branching.Stab

open SmoothBranching.Ultra SmoothBranching.EAlg Stabilization.Branching.EAlg SmoothBranching.Stab.Port.Control Stabilization.Branching.Stab.Port.Control SmoothBranching.Stab.Laser Stabilization.Branching.Stab.Laser SmoothBranching.Stab.Laser.Ray Stabilization.Branching.Stab.Laser.Ray SmoothBranching.Stab.Pole Stabilization.Branching.Stab.Pole
open scoped Topology FastInstances Weyl.Fast Cx

section

variable {d : ℕ} {θ : Turf}

/-- Complex reading of one song by one sensor. -/
def entry (r : Receiver d) (k : Fin d) : Cx (Song θ) →ₗ[ℂ] ℂ :=
  Cx.realEquiv.symm.toLinearMap.comp (Cx.map {
    toFun s := r.read s.u k
    map_add' x y := congrFun (map_add r.read x.u y.u) k
    map_smul' a x := congrFun (map_smul r.read a x.u) k })

lemma entry_apply (r : Receiver d) (k : Fin d) (S : Cx (Song θ)) (w : ℂ) :
    r.read (S w).u k = (w * entry r k S).re := by
  rw [← Cx.probeReal_apply]
  unfold entry
  change _ = (Cx.realEquiv (Cx.realEquiv.symm _)) w
  rw [LinearEquiv.apply_symm_apply]
  rfl

local notation "M" => Matrix (Fin d) (Fin d) ℂ

lemma near_entries {A : Hy M} :
    Near (𝓝 1) A ↔ ∀ k j, Near (𝓝 ((1 : M) k j)) (A k j) :=
  near_pi.trans (forall_congr' fun _ => near_pi)

lemma correction {A : Hy M} (ha : Near (𝓝 1) A) (i : Fin d) :
    ∃ D : Hy (Fin d → ℂ), (∀ j : Fin d, ‖D j‖ ≺ 1) ∧
      Ev (∀ k, A k i + ∑ j, D j * A k j = if k = i then 1 else 0) := by
  have hn : (1 : M).det ≠ 0 := by simp
  have ci : ContinuousAt Inv.inv (1 : M) := by
    refine continuousAt_matrix_inv _ ?_
    rw [show Ring.inverse = (Inv.inv : ℂ → _) by funext x; simp]
    exact continuousAt_inv₀ hn
  have hi : Near (𝓝 1) A⁻¹ := by simpa using ha.map_nhds ci
  have hd : Ev (A.det ≠ 0) :=
    (ha.map_nhds continuous_id.matrix_det.continuousAt).ev (eventually_ne_nhds hn)
  refine ⟨fun j => (A⁻¹ - 1) j i, fun j => ?_, ?_⟩
  · exact near0V.mp ((near_entries.mp hi j i).diffV (.const _))
  filter_upwards [hd] with n hd k
  have eq : A + A * (A⁻¹ - 1) = 1 := by
    rw [mul_sub, Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hd), mul_one]
    abel
  have h := congrArg (fun X => X k i) eq
  rw [Matrix.add_apply, Matrix.mul_apply, Matrix.one_apply] at h
  rw [← h]
  exact congrArg (_ + ·) (Finset.sum_congr rfl fun _ _ => mul_comm ..)

structure Almost (r : Hy (Receiver d)) (i : Fin d) (S : Hy (Cx (Song θ))) : Prop where
  re (k : Fin d) : Near (𝓝 (if k = i then 1 else 0)) (r.read S.re.u k)
  im (k : Fin d) : Near (𝓝 0) (r.read S.im.u k)

lemma convert {r : Hy (Receiver d)} {S : Hy (Fin d → Cx (Song θ))}
    (h : ∀ j, Almost r j (S j)) (i : Fin d) :
    ∃ D : Hy (Fin d → ℂ), (∀ j : Fin d, ‖D j‖ ≺ 1) ∧
      Ev (∀ w : ℂ,
        r.read ((S i + ∑ j, D j • S j) w).u = Pi.single i w.re) := by
  let A : Hy M := Matrix.of fun k j => entry r k (S j)
  have mk : Continuous (fun x : ℝ × ℝ => Complex.mk x.1 x.2) :=
    Complex.equivRealProdCLM.symm.continuous
  have ha : Near (𝓝 1) A := by
    refine near_entries.mpr fun k j => ?_
    rw [Matrix.one_apply, show (if k = j then 1 else 0) =
      Complex.mk (if k = j then 1 else 0) 0 by split <;> rfl]
    exact (((h j).re k).prodMk ((h j).im k)).map_nhds mk.continuousAt
  obtain ⟨D, hd, e⟩ := correction ha i
  refine ⟨D, hd, ?_⟩
  filter_upwards [e] with n he w
  funext k
  rw [entry_apply, map_add, map_sum, Pi.single_apply]
  simp only [map_smul, smul_eq_mul]
  dsimp [A] at he
  rw [he]
  split <;> simp

end

lemma sum_small {ι E : Type} [Fintype ι] [NormedAddCommGroup E] (f : Hy (ι → E))
    (h : ∀ j : ι, ‖f j‖ ≺ 1) :
    ‖∑ j, f j‖ ≺ 1 := by
  apply near0V.mp
  have g : Near (𝓝 0) f := near_pi.mpr fun j => near0V.mpr (h j)
  have cs : Continuous (fun x : ι → E => ∑ j, x j) :=
    continuous_finsetSum _ fun _ _ => continuous_apply _
  simpa using g.map_nhds cs.continuousAt

variable [Tracks] [Base] [Layout] [Lamp]
  (e : Cal.Env) (δ : Hy ℝ) (τ : Hy (Take e.θ))
  (r : Hy (Receiver e.n)) (z : Hy ℂ) (x : Hy (Pole.Mat e.n))

local notation "l" => Lamp.source e
local notation "α" => Probe.error e.n (Emitter.eps l)
local notation "Act" => Cx (V e.n)
local notation "Line" => Cx (Song e.θ)

/-- One column of probes before normalization. -/
structure Shot (i : Fin e.n) (S : Hy Line) (c : Hy Act) : Prop where
  fly : Ev (τ.Fly z ((l).send τ.P z c) S)
  sensor : Almost r i S
  actuator : ∃ c₀ : Hy Act, ‖c₀‖ ≲ 1 ∧ ‖c - c₀‖ ≺ 1 ∧
    Ev (‖c₀ - ideal τ.P (l).eps z x i‖ ≤ α)
  window (p : Fin e.n × Fin e.n) : ∃ a b : Hy ℝ,
    Scope e (.win p) δ τ S.re a ∧ Scope e (.win p) δ τ S.im b ∧
    Ev (|a - (if p.1 = i then 1 else 0)| ≤ α)

variable {e δ τ r z x}

lemma normalize [StateAPI] (hα : 1 ≲ α)
    (shots : ∀ i : Fin e.n, ∃ S c, Shot e δ τ r z x i S c) (i : Fin e.n) :
    ∃ (S : Hy Line) (c : Hy Act),
      Ev (τ.Fly z ((l).send τ.P z c) S ∧
        (∀ w, r.read (S w).u = Pi.single i w.re) ∧
        ‖c - ideal τ.P (l).eps z x i‖ ≤ 2 * α) ∧
      ∀ p, WindowRead e δ τ i (S 1) p := by
  choose S c h using shots
  obtain ⟨D, hD, hr⟩ := convert (S := fun j => S j) (fun j => (h j).sensor) i
  refine ⟨S i + ∑ j, D j • S j, c i + ∑ j, D j • c j, ?_, ?_⟩
  · have flew : Ev (∀ j, τ.Fly z ((l).send τ.P z (c j)) (S j)) :=
      Filter.eventually_all.mpr fun j => (h j).fly
    have tiny : ‖∑ j, D j • c j‖ ≺ 1 := by
      refine sum_small (fun j => D j • c j) fun j => ?_
      obtain ⟨c₀, h₀, hc, -⟩ := (h j).actuator
      vgrow! [hD j, h₀, hc]
    obtain ⟨c₀, -, hc, ha⟩ := (h i).actuator
    have close : ‖(c i + ∑ j, D j • c j) - c₀‖ ≺ 1 := by
      simp only [add_sub_right_comm]
      vgrow [tiny, hc]
    filter_upwards [flew, hr, relax hα close ha] with n hf hr' ha'
    refine ⟨?_, hr', ha'⟩
    rw [map_add, map_sum]
    simp only [map_smul]
    exact (hf i).add (.sum fun j _ => (hf j).csmul _)
  · intro p
    choose a b u v w using fun j => (h j).window p
    refine Scope.window hα ?_ (w i)
    exact (u i).updates (fun j => D j • S j) (fun j => (u j).tiny (v j) (hD j)) _

omit [Tracks] [Lamp]

/-- A fixed receiver for exact passive responses. -/
structure Fixed (e : Cal.Env) (r : Hy (Receiver e.n)) : Prop where
  good : Ev r.Good
  read (k : Fin e.n) {δ : Hy ℝ} {τ : Hy (Take e.θ)}
      {s₀ s : Hy (Song e.θ)} (h : Duet e (.sensor k) δ τ s₀ s) :
    r.read s.u k - Probe.reading e (.sensor k) s₀ ≺ 1

lemma fixed [Plan] [Fill.Rim] (h : ∀ k : Fin e.n, Strip e (.sensor k)) :
    ∃ r, Fixed e r := by
  choose v hv he using fun k => (h k).sensor
  let r : Hy (Receiver e.n) := ⟨fun k => v k⟩
  have hc : Ev (∀ k, Photocell (r.recv k)) := Filter.eventually_all.mpr hv
  have g : Ev r.Good := hc.mono Photocell.good
  refine ⟨r, g, ?_⟩
  intro k δ τ s₀ s d
  refine Bound.trans_strict (.of_ev_eq ?_) (he k d)
  filter_upwards [g, d.cont] with j gj cj
  rw [Photocell.read gj cj]

lemma Fixed.near (hr : Fixed e r) {k : Fin e.n} {v : ℝ} {s₀ s : Hy (Song e.θ)}
    (d : Duet e (.sensor k) δ τ s₀ s)
    (hv : Ev (Probe.reading e (.sensor k) s₀ = v)) :
    Near (𝓝 v) (r.read s.u k) := by
  refine (Near.const v).of_diffV <| near0V.mpr ?_
  have eq : Ev (r.read s.u k - v = r.read s.u k - Probe.reading e (.sensor k) s₀) :=
    hv.mono fun h => congrArg (_ - ·) h.symm
  ugrow [eq, hr.read k d]

lemma Fixed.almost (hr : Fixed e r) {i : Fin e.n} {S₀ S : Hy Line}
    (norm : ∀ k : Fin e.n, Ev (∀ w : ℂ, Probe.reading e (.sensor k) (S₀ w) =
      if k = i then w.re else 0))
    (re : ∀ k : Fin e.n, Duet e (.sensor k) δ τ S₀.re S.re)
    (im : ∀ k : Fin e.n, Duet e (.sensor k) δ τ S₀.im S.im) :
    Almost r i S where
  re k := hr.near (re k) ((norm k).mono fun h => h 1)
  im k := hr.near (im k) ((norm k).mono fun h => by rw [Cx.im, h]; simp)

end

/-! ## Running both experiments -/

section
open Stabilization.Branching Stabilization.Branching.Stab

open SmoothBranching.Ultra SmoothBranching.EAlg Stabilization.Branching.EAlg SmoothBranching.Stab.Port.Control Stabilization.Branching.Stab.Port.Control SmoothBranching.Stab.Laser Stabilization.Branching.Stab.Laser SmoothBranching.Stab.Laser.Ray Stabilization.Branching.Stab.Laser.Ray SmoothBranching.Stab.Laser.GlobalK Stabilization.Branching.Stab.Laser.GlobalK SmoothBranching.Stab.Laser.Exterior Stabilization.Branching.Stab.Laser.Exterior SmoothBranching.Stab.Pole Stabilization.Branching.Stab.Pole Pigment
open scoped FastInstances Weyl.Fast Cx

variable [Tracks] [Cusp.Engine] [Keys] [Base] [Album.Base] [Plan] [Layout]
    [Lamp] [Aperture.Data] [Fill.Rim] [CutD] [FixM] [Mount] [Wrap.Data] [Bouquet] [Requested]

variable (e : Cal.Env) (δ : Hy ℝ) (r : Hy (Receiver e.n)) (p : Hy (Cue e)) (z : Hy ℂ)

local notation "b" => Base.show0 e
set_option quotPrecheck false in
local notation "P" => (b).P
local notation "τ" => FixM.now e p
set_option quotPrecheck false in
local notation "p₁" => (CutD.tilt e).fn p
local notation "send" => Emitter.send (Lamp.source e) P z
local notation "α" => Probe.error e.n (Emitter.eps (Lamp.source e))
local notation "G" => Ground (Ten ℝ)
local notation "S" => Cx (Song e.θ)
local notation "V₀" => Cx (V e.n)

/-- All data for transferring a probe through the solution operators. -/
structure Stage : Prop where
  valid : Requested.valid e
  small : Ev (‖p‖ < 4.5)
  pin : Ev ((b).Pinning (Album.Base.R e) p.1 z true)
  strip (i : Passive e.n) : Strip e i
  fixed : Fixed e r
  big : Ev (Real.exp (P * (b).rates.κ) < ‖z‖)
  norm : ‖z‖ ≐ 1
  accuracy : 1 ≲ α
  lamp : Emitter.Fueled e (Lamp.source e)
  settings : Settings e (Plan.mold e) pulse width width (Bouquet.dev e)
  large : Base.radius e ≤ Album.Base.R e
  power : Ev ((p₁).1 = p.1)
  projector : ∃ l₀ l, Projector e p₁ l₀ l ∧ Backdrop e δ p l₀ l
  rough : Rough e p

namespace Stage

variable {e δ r p z} (h : Stage e δ r p z)

include h

def config : Probe.Config e where
  mold := Plan.mold e
  δ := width
  r := width
  dev := Bouquet.dev e
  settings := h.settings
  R := Album.Base.R e
  large := h.large
  pot := (p₁).1
  z := z
  pin := by
    filter_upwards [h.pin, h.power] with i hz hp
    rw [hp]
    exact hz

structure Force (e : Cal.Env) (z : Hy ℂ) (q : Hy (Cx G)) : Prop where
  ok : Request.TargetOK (Base.show0 e) z q 0
  clear (i) : Ev (∀ w, Set.EqOn (q w).uncurry 0
    ((key e).fleet.diamond i (15 * (key e).fleet.L)))

omit h [Tracks] [Cusp.Engine] [Keys] [Album.Base] [Lamp] [Aperture.Data] [Fill.Rim] [CutD]
  [FixM] [Mount] [Wrap.Data] [Bouquet] [Requested] in
lemma Force.add {q a : Hy (Cx G)} (f : Force e z q) (g : Force e z a) : Force e z (q+a) where
  ok := f.ok.append g.ok
  clear i := by
    filter_upwards [f.clear i, g.clear i] with n u v w x hx
    exact (congrArg₂ (· + ·) (u w hx) (v w hx)).trans (zero_add _)

lemma fuel {d} {a : Hy (Emitter d)} (ha : Emitter.Fueled e a)
    {c : Hy (Cx (V d))} (hc : ‖c‖ ≲ 1) : Force e z (a.send P z c) where
  ok := .of_fuel ha h.norm (by ugrow [hc])
  clear i := ha.clear.mono fun H w => H _ _ w i

variable [LawAPI]

/-- Macroscopic broadcast → focused answer → exact solution,
with sensor and window comparisons ready for any listening probe. -/
lemma animate {q : Hy (Cx G)} (f : Force e z q) {s₀ : Hy S}
    (play : h.config.plays q s₀) :
    ∃ (c : Hy V₀) (s : Hy S), ‖c‖ ≺ 1 ∧ Ev ((τ).Fly z (q + send c) s) ∧
      ∀ i, Probe.Listens e i s₀ → ∀ j,
        Duet e i δ τ (s₀ (probe j)) (s (probe j)) := by
  obtain ⟨l₀, l, hl, base⟩ := h.projector
  obtain ⟨w, Z, hb⟩ := play
  obtain ⟨c, d, hc, hd, dl₀, dl, hf⟩ := hl.flash h.config.pin f.ok f.clear hb
  have tiny := hc.trans_strict pulse.a_sub
  obtain ⟨c', s, hc', hs, hr⟩ := h.rough.decode h.pin f.ok tiny.bound hd
  refine ⟨c', s, ?_, hs, ?_⟩
  · vgrow! [tiny.strict, hc']
  · intro i listens j
    apply (h.strip i).duet listens hb.shift h.big
    refine ⟨?_, .of_forall rfl, base.frame, ?_⟩
    · exact base.tail (h.pin.mono fun a => a.2.2.2.2.2.2) hf hd.twist
        (hs.mono fun g => g.2.1) hr i j
    filter_upwards [hs, h.rough.on] with n g on
    have := ((g.2.2 (probe j)).1.tune on.toBasic).smooth.contDiffOn
    exact continuousOn_univ.mp this.continuousOn

variable [Probe.API]

lemma shot (i : Fin e.n) : ∃ s c, Shot e δ τ r z p.1.2 i s c := by
  obtain ⟨c, s₀, t⟩ := Probe.API.sound h.valid h.config i
  obtain ⟨c', s, hc, hs, D⟩ := h.animate (h.fuel h.lamp t.bound) t.plays
  refine ⟨s, c+c', ?_, ?_, ?_, ?_⟩
  · exact hs.mono fun g => by rw [map_add]; exact g
  · exact h.fixed.almost t.norm_sensor
      (fun j => D _ (t.listens_sensor j) false)
      (fun j => D _ (t.listens_sensor j) true)
  · refine ⟨c, t.bound, by simpa using hc, ?_⟩
    filter_upwards [h.power, t.actuator] with n hp ha
    rw [← hp]
    exact ha
  · intro w
    exact ⟨_, _, (D _ (t.listens_win w) false).scope,
      (D _ (t.listens_win w) true).scope, t.win w⟩

lemma trial [MintAPI] [StateAPI] : Trial e δ τ r z p.1.2 where
  glass := by obtain ⟨_, _, _, bg⟩ := h.projector; exact bg.glass
  border := h.rough.border h.pin
  sensor := normalize h.accuracy h.shot
  packet {w} {T} dur {t} ht {F} {_} small lower gift pack := by
    obtain ⟨c, s₀, R⟩ := Probe.API.send h.valid h.config dur ht pack
    have f : Force e z (Probe.prompt P T (F .lo) z) := h.fuel R.fueled (by ugrow [])
    obtain ⟨c', s, hc', hs, -⟩ := h.animate (f.add (h.fuel h.lamp R.bound)) R.plays
    obtain ⟨v, m, hm, hv⟩ := MintAPI.mint h.valid h.small h.pin small lower dur gift
    refine ⟨s + v, c + (c'+m), ?_⟩
    have tiny : ‖c + (c'+m) - c‖ ≺ 1 := by
      simp only [add_sub_cancel_left]
      vgrow [hc', hm]
    filter_upwards [hs, hv, relax h.accuracy tiny R.actuator] with n g k acc
    refine ⟨?_, acc⟩
    rw [map_add, map_add]
    convert g.kite.add k using 1
    rw [show (τ).P = P by rfl]
    abel

end Stage

variable [LawAPI] [StateAPI] [Frame.ComoveAPI] [Spot] [Plan.API] [TableAPI] [Wick]
  [BouquetAPI] [Album.Media] [Optics.Booth] [Piano] [CutD.API] [Layout.ClearanceAPI]
  [Lamp.API] [Probe.API] [ProjectorAPI] [RoughAPI] [MintAPI]
  [Cal.SiteCore] [Cal.SiteData] [Stab.Stage] [Fill.Data] [Fill.Aux] [Layout.Suit]
  [RenderBaseAPI] [StoryAPI] [Mount.API] [Aperture.API] [Fill.API] [Wrap.API] [Solar.Evening]
  [Frame.InstantAPI] [Frame.ReadingAPI] [Frame.ZoomAPI]

public theorem proof : API where
  trial {e} he := by
    have live := Spot.on he
    have tr := Tripod.ofLive live.toLive
    obtain ⟨arc, δ, hd⟩ := passive_tails he
    have strip (i) := Strip.make tr (arc i) (Layout.ClearanceAPI.clearance he i)
    obtain ⟨r, hr⟩ := fixed (fun _ => strip _)
    refine ⟨δ, r, hr.good, ?_⟩
    intro hn p hp one z win
    have tilt := (CutD.good he).map
    have h5 : Ev (p ∈ Metric.ball 0 5) :=
      hp.mono fun g => mem_ball_zero_iff.mpr (g.trans (by norm_num))
    have hz : Ev ((Base.show0 e).Pinning (Album.Base.R e) p.1 z true) := by
      have lg : 0 < (Base.show0 e).γ :=
        mul_pos (by unfold Turf.α; positivity) live.aligned.valid.κ_pos
      filter_upwards [hp, one, win] with i p0 amp w
      refine ⟨amp.symm ▸ Set.right_mem_Icc.mpr zero_le_one, ?_,
        ⟨?_, w.norm_le_double.trans (Album.good he).sun.le⟩, Or.inl amp, hn, amp, w⟩
      · exact le_trans (le_max_right ..) (le_trans (le_max_left ..) (p0.le.trans (by norm_num)))
      · refine le_trans (Real.exp_le_one_iff.mpr ?_) (w.norm_big live.one).le
        exact mul_nonpos_of_nonpos_of_nonneg
          (mul_nonpos_of_nonpos_of_nonneg (by norm_num) lg.le)
          (zero_le_one.trans live.one)
    have rough := RoughAPI.rough he hp
    refine Stage.trial ⟨he, hp, hz, strip, hr, ?_, ?_, ?_, Lamp.API.good he, Bouquet.settings he,
      le_of_lt (lt_of_le_of_lt (le_max_right ..) (Album.good he).large), ?_,
      ?_, rough⟩
    · apply win.mono
      intro i g
      apply lt_trans _ (g.norm_high live.one)
      rw [mul_comm]
      exact Real.exp_lt_exp.mpr (mul_lt_mul_of_pos_right
        (tr.speed.trans (by norm_num)) (zero_lt_one.trans_le live.one))
    · ugrow [win.mono (fun g => g.norm_le_double), win.mono (fun g => g.norm_big live.one)]
    · unfold Probe.error
      have h : 0 < 1 / (10^6 * ((e.n : ℝ) + 1)) := by positivity
      ugrow [h, Lamp.API.eps he]
    · filter_upwards [h5, tilt.power] with i hi f using f _ hi
    · obtain ⟨_, _, proj⟩ := ProjectorAPI.showtime he rough.lt
      exact ⟨_, _, proj, hd p hp rough proj.toScreening⟩

end

public section
scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.Stab.Iris.proof

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Iris
