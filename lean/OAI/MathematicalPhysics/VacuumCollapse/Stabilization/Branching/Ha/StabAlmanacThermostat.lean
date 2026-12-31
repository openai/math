module

public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Gear.ThermalLaw
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Gear.Cooling
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Ha.Guard
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Ha.Wire
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManCoordsTX
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Ha

open scoped Names

open_stabilization_methods

/-!
# Thermal checks on chambers

Adapter from scene hypotheses (profiles and a damping certificate) on
a chamber to the thermal bound of Gear: transportation rates on trapped
rays. Also, stability of the conditions of a studio, damping and safety
for clipping under perturbations of profiles.
-/

set_option autoImplicit false

@[expose] public section
noncomputable section

open scoped Extensions.Matrix
open SmoothBranching SmoothBranching.Ha

open Set Branching.EAlg SmoothBranching.EAlg Branching.Gear SmoothBranching.Gear Branching.Micro SmoothBranching.Micro SmoothBranching.He Branching.Ground SmoothBranching.Ground SmoothBranching.Ultra
open scoped ENat Matrix.Norms.Elementwise
open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Elementwise

sb_fix_matrix

local notation "Film" => Ground (Ten ℝ)

structure Season (s : Scene) (P : ℝ) (u : Film) (K : Set (V 3)) : Prop where
  shape : Shape 2 s
  period : s.Periodic P
  field : u.Class 2 univ
  periodic : Function.Periodic u P
  compact : IsCompact K

/-- Closeness, uniformly at all times on a spatial set. -/
def Feeling {E : Type} [NormedAddCommGroup E]
    (u : Ground E) (v : Hy (Ground E)) (K : Set (V 3)) : Prop :=
  ∀ (t : Hy ℝ) (x : Hy (V 3)), Ev (x ∈ K) → ‖v t x - u t x‖ ≺₀ 1

class ThermostatAPI : Prop where
  primed {s : Scene} {P : ℝ} {u : Film} {K : Set (V 3)}
      (h : Season s P u K) (hd : Dry P K u (s.env u))
      {v : ℝ} (hp : s.paint = Paint.basic (-v)) :
    Primed P K u (s.env u) v

  damped {s : Scene} {P : ℝ} {u : Film} {K : Set (V 3)}
      (h : Season s P u K) (hd : s.Damped P u K)
      {s' : Hy Scene} {v : Hy Film}
      (he : Feeling (s.env u) (s'.env v) K) (hu : Feeling u v K)
      (hj : Feeling u.j1 v.j1 K ∨ Feeling (s.C u) (s'.C v) K) :
    Ev (s'.Damped P v K)
  dry {s : Scene} {P : ℝ} {u : Film} {K : Set (V 3)}
      (h : Season s P u K) (hd : Dry P K u (s.env u))
      {s' : Hy Scene} {v : Hy Film}
      (he : Feeling (s.env u) (s'.env v) K) (hu : Feeling u v K)
      (hj : Feeling u.j1 v.j1 K ∨ Feeling (s.C u) (s'.C v) K) :
    Ev (Dry P K v (s'.env v))

  ready {γ : ℕ} {K : Set (V 3)} {P : ℝ} {u : Film}
      (hK : IsCompact K)
      (hc : Continuous u.uncurry) (hp : 0 < P) (hu : Function.Periodic u P)
      (hr : Ready γ K u) {v : Hy Film} (h : Feeling u v K) :
    Ev (Ready γ K v)

  persistI {s : Scene} {d : Damp} {f : ℝ} {u : Film} {k : ℕ∞} {P : ℝ}
      (h : StudioI s d f u k P)
      (hc : Continuous u.uncurry) (hp : Function.Periodic u P)
      {v : Hy Film} (hv : Feeling u v ki)
      {s' : Hy Setup} {k' : Hy ℕ∞} (hs : Ev (s'.RightI k' P))
      {f' : Hy ℝ} (hf : Ev (f' = 0 ∨ 1 ≤ f')) :
    Ev (StudioI s'.shrink d f' v k' P)
  persistE {s : Setup} {ξ : Slots ℝ} {r : ℝ} {u : Film} {k : ℕ∞} {P : ℝ}
      (h : StudioE s ξ r u k P)
      (hc : Continuous u.uncurry) (hp : Function.Periodic u P)
      {v : Hy Film} (hv : Feeling u v (ke r))
      {s' : Hy Setup} {k' : Hy ℕ∞} (hs : Ev (s'.RightE k' P))
      {ξ' : Hy (Slots ℝ)} (hx : Ev (s'.Valid P ξ')) :
    Ev (StudioE s' ξ' r v k' P)

namespace Season

export ThermostatAPI (primed damped dry)
end Season
namespace StudioI

export ThermostatAPI (persistI)
end StudioI
namespace StudioE

export ThermostatAPI (persistE)
end StudioE

/-! ### Damping and rates -/

variable {s : Scene} {P : ℝ} {u : Film} {K : Set (V 3)}

theorem Scene.Damped.dry (h : s.Damped P u K) : Dry P K u (s.env u) := by
  obtain ⟨e, hp, hc, hd⟩ := h
  refine ⟨curry e, fun t => funext fun x => ?_, fun z hz => ?_⟩
  · change e (tx (t + P) x) = e (tx t x)
    simpa only [← tx_add, add_zero] using hp (tx t x)
  · rw [uncurry_curry, ← Ground.uncurry_j1]
    exact ⟨hc.contDiffAt, hd z hz⟩

theorem Season.rates [ThermostatAPI] [ThermalLaw] (h : Season s P u K)
    (hd : Dry P K u (s.env u)) {v : ℝ} (hp : s.paint = Paint.basic (-v))
    {ν : ℝ} (hz : Zephyr P ν (met u) K)
    (hn : ν ≤ 1) (h₁ : -1 ≤ v) (h₂ : v ≤ 1) :
    Rated P K (met u) (s.lc u) v ∧
    Rated P K (met u) (fun t x => Reduced.cw (s.env u t x, u.j1 t x)) (-30) ∧
    Rated P K (met u) (fun t x => Reduced.xw (s.env u t x, u.j1 t x)) (-30) := by
  have ht := ThermalLaw.rated (h.primed hd hp) hz hn h₁ h₂
  rw [← Ground.uncurry_j1, ← Ground.uncurry_j2] at ht
  rw [← Ground.curry_uncurry (s.lc u),
    ← Ground.curry_uncurry (fun t x => Reduced.cw (s.env u t x, u.j1 t x)),
    ← Ground.curry_uncurry (fun t x => Reduced.xw (s.env u t x, u.j1 t x))]
  exact ht

variable {I : Type} [Fintype I] {M : Machine I} {l : Ground (WJ.LC I ℝ)}

theorem Machine.realizes
    (hr : Reel P M.w)
    (he : ∀ t, EqOn (M.lc t) (l t) K) :
    Realizes P K l M.w :=
  ⟨hr, fun z hz => congrArg WJ.LC.a (he (z 0) hz),
    fun z hz => congrArg (fun q => q.toComplex.b) (he (z 0) hz)⟩

theorem Shop.Good.cold_panel [DecidableEq I] {c : Shop} (hc : c.Good)
    (hsub : (closure c.out \ c.inner 0) ∩ cube ⊆ K)
    {w : ℝ → WC 3 I} {j α : ℝ} (h : Cold P w j (inflate K) α) :
    Cold P w j (inflate (closure c.out \ c.inner 0)) α := by
  obtain ⟨_, hi⟩ := hc.inner 0
  have hp (x) (k : Λ 3) :
      x + grid k ∈ (closure c.out \ c.inner 0) ↔ x ∈ (closure c.out \ c.inner 0) :=
    and_congr (hc.out.torOpen.shift_closure x k) (not_congr (hi.torOpen.shift x k))
  refine h.subset (compact_inflate_of_periodic (isClosed_closure.sdiff hi.torOpen.isOpen)
    hp).isClosed ?_
  rw [inflate_cut hp]
  exact inflate_mono (by simpa only [cube, Metric.closedBall, dist_zero_right] using hsub)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Ha
