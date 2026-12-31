module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ObsAJ
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Obs.Signal
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Obs.AngularAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ObsAJKit
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Obs.EGain.Actual
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Graph.Scene.Scene
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Pin.Dynamics
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.World.Workspace.Shape
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.World.Switch
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.WorldSignalStrip
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.MergerBase
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.LorSpaceIso

/-!
# Observable conclusions

“Tidal focusing and the first arrival of light”: conclusions about the
maximal Jacobi exponent, about reading an exceptional direction purely
from first light on the predictable side, and the finer laws and programmed
limits for these observations. This file gathers the results for a single
spacetime. They are expressed with parameters shared across initial data.

Arguments:

* `f s w`: fixed firmware, input script, further dials.
* `g`: physical metric. `M`: predictable part. `h`: conformally related metric
  for the completion. `B`: predictable part with conformal boundary.
* `c`: horizon cylinder, with one distinguished generator.
* `sky`: how to listen at each angle. In the asymptotically flat case this is
  `Sky.listen`, using Bondi time; at a reflecting wall it listens at that angle
  with wall time.
* `a`: start parameter of the null emitter. `γ`: the two emitters, with `false`
  labeling the null and `true` the timelike one. Their parameter increases to
  zero.

The angle sphere (`sph 2`) is definitionally `Angle` in the statistical laws.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Obs

set_option autoImplicit false
@[expose] public section

open Filter Set Topology

namespace EGain

open Bichar Pin
open Graph.HJ (seam)

open scoped Matrix.Norms.Elementwise in
/-- E ticket provenance for the displacement in the source log-gain
approximation `Z`. Periodic normalized ticket geometries, tracked by
the actual normalized geometry `g`. `z` is the conormal pin phase on
the limiting horizon.

The displacement is read by shooting (`Pin.Device`), in a half-height
coordinate. In the display at the end: if `F` is the normalized return,
`a` the shot center, `b` its axis, `L` the height functional (`L b=1`),
then

`L(F(a + 2x b) - a)/2 = detune + x - x² + O(x³)`

in this phase-space coordinate. -/
def HasTickets (c : Calendar) (s : Script) (P : ℝ) (g₀ : Met) (z : Phase) (g : Met) : Prop :=
  ∃ D : Device, ∃ K : Set (V 3), ∃ m : ℕ → Met, ∃ n : ℕ,
    Setup g₀ P K ∧ Tangency g₀ P K z ∧ D.Centered g₀ P (cage K) z ∧
    (∀ i, Function.Periodic (m i) (tx P 0)) ∧ (∀ i x, (m i x).IsSymm) ∧
    (∀ x, TendsCAt 4 atTop m g₀ x) ∧
    (∀ x, TendsCAt 3 atTop (fun i y =>
      ((c.yearOfCycle (n+i : ℕ) : ℝ) + 1) ^ 3 •
        (g (tx (seam P i) 0 + y) - m (n+i) y)) 0 x) ∧
    Tendsto (fun i => D.state (m i) P) atTop (𝓝 z) ∧
    ∀ᶠ i : ℕ in atTop,
      let F := fun x => pRay (m i) 0 x P
      let a := D.state (m i) P
      let b := D.axis (m i) P
      let L := fun x => (taut a b)⁻¹ * taut a x
      D.Armed (m i) P 1 (cage K) ∧ D.scale (m i) P = c.detune s i ∧
      ContDiffAt ℝ 3 F a ∧ taut a b < 0 ∧
      L (F a - a) = 2 * c.detune s i ∧
      fderiv ℝ F a b = b ∧ (∀ y, L (fderiv ℝ F a y) = L y) ∧
      L (fderiv ℝ (fderiv ℝ F) a b b) = -1

end EGain

/-! ## Keeping the geometric witnesses too

For the internal construction-dependent readings, we retain provenance
of the rates and terms in the laws: the actual chambers and emission times,
I tangential expansion and spatial-covector decay, limiting E sink and
its return, and actual gains and sink depths one can use. In particular
the two E angular rates found by the observations will be the rates of
that return, in units of its log-frequency rate. -/

section
open EGain Graph World

/-- Bi-Lipschitz bijection identifying end angles with chamber labels. -/
def GoodKey (f : sph 2 → sph 2) : Prop :=
  Function.Bijective f ∧ ∃ K : ℝ, 0 < K ∧ ∀ θ η,
    dist (f θ) (f η) ≤ K * dist θ η ∧ dist θ η ≤ K * dist (f θ) (f η)

/-- Limiting station in I, including exponential factor. -/
noncomputable def Dials.i (w : Dials) : Bichar.Met :=
  contracting 0 w.iModel

/-- Normalized limiting station in E. -/
noncomputable def Dials.scene (w : Dials) : Scene :=
  ⟨w.cal.P, w.eModel, ⟨w.graph⟩, w.src, w.sink, w.chi⟩

open scoped Matrix.Norms.Elementwise in
/-- The pair of limiting metrics, approached after taking length units
on windows. E's chamber metric is auxiliary on the post side. -/
def Dials.Windows (w : Dials) (gi ge : Bichar.Met) : Prop :=
  Function.Periodic w.iModel (tx w.cal.P 0) ∧
  ∃ L : ℕ → ℝ, (∀ n, 0 < L n) ∧
    (∀ x ∈ iCoords, TendsCAt 4 atTop
      (fun n : ℕ => Coord.window gi (n * w.cal.P) (L n)) w.i x) ∧
    ∀ x, TendsCAt 4 atTop (fun n : ℕ => Coord.window ge (-(n * w.cal.P)) (L n))
      (expanding 0 w.eModel) x

/-- Witnesses in E: normalized chamber metric, graph generator
velocity field and label depths. -/
structure Expansion where
  radius : ℝ
  g : Bichar.Met
  o : ℝ
  v : ℝ × V 3 → V 3
  depth : V 3 → ℕ∞
  star : Angle

structure Expansion.Valid (X : Expansion) (w : Dials) (s : Script)
    (ge : Bichar.Met) (G : Horizon) : Prop where
  stride : ∃ n : ℕ, 0 < n ∧ w.T = n * w.scene.P
  scene : ∃ k ≥ 10000, w.scene.Local k
  ready : Ready ge X.g w.scene.g G (w.scene.model X.radius) X.o w.T w.chi X.v X.depth
  angular : Angular.Input w.chi w.T w.scene.B w.scene.src w.scene.sink X.radius X.o X.v
    X.depth G.star
  beta_eq : w.beta = beta w.T (fun x => SphereField.φ w.scene.B (w.T, x)) w.scene.sink
  slow_eq : w.slow = slow w.T (fun x => SphereField.φ w.scene.B (w.T, x)) w.scene.sink
  star : X.star.val = G.star
  law : DepthLaw w X.star (X.depth ∘ Subtype.val)
  crease : Crease w (X.depth ∘ Subtype.val) (fun n =>
    Solid.logJac (fun x => G.flow (-(n * w.T), x)) G.star)
  tickets : HasTickets w.cal s w.scene.P w.scene.g (lift w.scene.Γ 0 w.scene.src) X.g
  actual (a : Angle) : a ≠ X.star →
    let U := total ge G w.T a.val
    let W := total ge G w.T G.star
    Costs ge G w.T U W X.depth ∧ w.Gains s U W

/-- The readings take place in this geometry.
`watchers` takes the observer traces as input; a final homothety of the
physical metric is allowed, not affecting the data here. -/
structure Roots (f : Firmware) (s : Script) (w : Dials) (z : Workspace)
    (M B : Set z.N) (c : Cylinder z.N) (sky : sph 2 → Listener z.N)
    (γ : Bool → ℝ → Tangent z.N) (τ : Bool → ℝ → ℝ)
    (scar : Angle) (watchers : Angle → Set Trace)
    (p : Emitter.Profile) (gi ge rp : Emitter.MatField) (G : Horizon)
    (F : Sky z.N) (σ : Strip z.N) (X : Expansion) (key : sph 2 → sph 2) : Prop where
  -- workspace
  completion : B = z.preA G σ
  physical : M = B ∩ z.P
  cyl : c = z.cylinder G σ
  shape : ∃ r, z.ShapeA r gi ge rp G F σ
  switch_eq : ∀ x ∈ z.I ∩ z.E, z.ec ∘ z.ic.symm =ᶠ[𝓝 (z.ic x)] switch
  windows : w.Windows gi ge
  chatter : Chatter gi ge p.P p.x G.toRadGraph
  -- contraction
  disk : p.D = World.disk
  stride : w.T = p.P
  decay : p.d = f.d
  clock : τ = fun i => z.emitTime (γ i)
  pair : TrackerPair z p M γ
  red : IOrigin f s p w.i gi z (γ false)
  -- expansion
  station : X.Valid w s ge G
  labels : GoodKey key
  endpoint : ∀ θ, c.e (1, key θ) = (sky θ).pt (sky θ).stop
  scar_eq : key scar = X.star
  passage (a : Angle) : a ≠ X.star → ∀ u : UnitsChange,
    Readings.Passage f s w scar (u.clock τ) (u.sky (skyTrace z.h M B γ sky)) (u.watchers watchers)
      (total ge G w.T a.val) (total ge G w.T G.star)
      (X.depth ∘ Subtype.val ∘ key)

/-- Read with `watchers = observers g M h B c sky γ`. -/
def Provenance (f : Firmware) (s : Script) (w : Dials) {N : Mfd 4}
    (g : Lor N) (M : Set N) (h : Lor N) (B : Set N) (c : Cylinder N)
    (sky : sph 2 → Listener N) (γ : Bool → ℝ → Tangent N)
    (τ : Bool → ℝ → ℝ) (scar : Angle) (watchers : Angle → Set Trace) : Prop :=
  ∃ (g₀ : Lor N) (u : ℝ), 0 < u ∧ g = g₀.scale u ∧
  ∃ W D P start ring fold σ I E ann ic ec,
    let z : Workspace := { N, g := g₀, h, W, D, P, start, ring, fold, σ, I, E, ann, ic, ec }
    ∃ p gi ge rp G F S X key,
      Roots f s w z M B c sky γ τ scar watchers p gi ge rp G F S X key

lemma Roots.provenance {f s w z M B c sky γ τ scar watchers p gi ge rp G F S X key}
    (h : Roots f s w z M B c sky γ τ scar watchers p gi ge rp G F S X key) :
    Provenance f s w z.g M z.h B c sky γ τ scar watchers :=
  ⟨z.g, 1, zero_lt_one, z.g.scale_one.symm,
    z.W, z.D, z.P, z.start, z.ring, z.fold, z.σ, z.I, z.E, z.ann, z.ic, z.ec,
    p, gi, ge, rp, G, F, S, X, key, h⟩

lemma Provenance.scale {N : Mfd 4} {g : Lor N} {f s w M h B c sky γ τ scar watchers} {u : ℝ}
    (r : Provenance f s w g M h B c sky γ τ scar watchers) (pos : 0 < u) :
    Provenance f s w (g.scale u) M h B c sky γ τ scar watchers := by
  obtain ⟨g, v, hv, rfl, r⟩ := r
  exact ⟨g, u * v, mul_pos pos hv, g.scale_scale .., r⟩

end

/-! ## Headline -/

/-- First-light readings and angular laws. The exceptional angle (`scar`)
is the one whose deadline event is the endpoint of the distinguished
generator. The laws for freely falling receivers use their corresponding
angle (see `watch`). We allow arbitrary units in arrival laws; take
`u = 1` and use `one_sky`, `one_clock`, `one_watchers` for the original
emitter units. -/
def ArrivalAt (f : Firmware) (s : Script) (w : Dials) {N : Mfd 4}
    (g : Lor N) (M : Set N) (h : Lor N) (B : Set N) (c : Cylinder N)
    (sky : sph 2 → Listener N) (γ : Bool → ℝ → Tangent N)
    (τ : Bool → ℝ → ℝ) : Prop :=
  Listening g M h B c sky γ ∧ ∃ scar,
    c.e (1, c.star) = (sky scar).pt (sky scar).stop ∧
    (∀ u : UnitsChange, ArrivalLaw f s w scar (u.clock τ) (u.sky (skyTrace h M B γ sky))
      (u.watchers (observers g M h B c sky γ))) ∧
    Provenance f s w g M h B c sky γ τ scar (observers g M h B c sky γ)

/-- Same, hiding the chamber clock functions used for tracking the emission.
In the construction we prove the law with the actual chamber clock. -/
def Arrival (f : Firmware) (s : Script) (w : Dials) {N : Mfd 4}
    (g : Lor N) (M : Set N) (h : Lor N) (B : Set N) (c : Cylinder N)
    (sky : sph 2 → Listener N) (γ : Bool → ℝ → Tangent N) : Prop :=
  ∃ τ, ArrivalAt f s w g M h B c sky γ τ

structure Conclusion (f : Firmware) (s : Script) (w : Dials) {N : Mfd 4}
    (g : Lor N) (M : Set N) (h : Lor N) (B : Set N) (c : Cylinder N)
    (sky : sph 2 → Listener N) (a : ℝ) (γ : Bool → ℝ → Tangent N) : Prop where
  valid : w.Valid f
  jacobi : Jacobi f s g M a (γ false)
  arrival : Arrival f s w g M h B c sky γ

variable {N : Mfd 4}
variable {g : Lor N} {M : Set N} {h : Lor N} {B : Set N} {c : Cylinder N}

open Classical in
/-- Example: the exceptional direction, in the asymptotically flat case
(introduction, right after Theorem A). -/
theorem Conclusion.sky_gap
    {f : Firmware} {s : Script} {w : Dials} {F : Sky N} {a : ℝ} {γ : Bool → ℝ → Tangent N}
    (result : Conclusion f s w g M h B c (F.listen B) a γ) :
    ∃ scar, c.e (1, c.star) = F.e (F.cut B scar, scar) ∧
      ∀ i θ, Tendsto (fun r : ℝ => Real.log (F.gap h B (γ i (-r)).base θ) / Real.log r)
        (𝓝[>] 0) (𝓝 (if θ = scar then w.k f else 0)) := by
  obtain ⟨_, _, scar, hc, laws, _⟩ := result.arrival
  specialize laws 1
  rw [UnitsChange.one_sky, UnitsChange.one_clock, UnitsChange.one_watchers] at laws
  refine ⟨scar, hc, fun i θ => ?_⟩
  let y (r : ℝ) := -Real.log (F.gap h B (γ i (-r)).base θ)
  have hr : (skyTrace h M B γ (F.listen B) θ).ReadsY (i, false) y :=
    Eventually.of_forall fun _ => mem_singleton _
  have hl : Tendsto (fun r => y r / speed r) (𝓝[>] 0)
      (𝓝 (if θ = scar then w.k f else 0)) := by
    split_ifs with e
    · exact (laws.fixed_sky θ).exceptional _ _ e hr
    · exact ((laws.fixed_sky θ).ordinary _ _ e hr).1
  simpa only [y, speed, neg_div_neg_eq] using hl

/-- For interior receivers, the arrival laws apply on any segment ending
at the crossing. E.g. take [−t,0] after setting clock zero at the horizon;
for observers launched from the initial surface with first exit through
the horizon (`Lor.Cross`), use the corresponding geodesic segment from
launch through exit. They get an angular label because the cylinder ends
on the sky cut (in the asymptotically flat case, `Cylinder.NullEnd`). -/
lemma Observer.watch {γ : ℝ → Tangent N} {a : ℝ} (obs : Observer g M γ a)
    {sky : sph 2 → Listener N} (ends : range (fun θ => c.e (1, θ)) =
      range (fun θ => (sky θ).pt (sky θ).stop)) (cross : (γ 0).base ∈ c.image) :
    ∃ θ, ride γ a ∈ watch g M c sky θ := by
  obtain ⟨⟨t, φ⟩, ht, hφ⟩ := cross
  have stop : c.e (1, φ) ∈ range (fun θ => (sky θ).pt (sky θ).stop) := by
    rw [← ends]
    exact ⟨_, rfl⟩
  obtain ⟨θ, hθ⟩ := stop
  exact ⟨θ, γ, a, obs, ⟨t, φ, ht, hφ.symm, hθ.symm⟩, rfl⟩

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Obs
