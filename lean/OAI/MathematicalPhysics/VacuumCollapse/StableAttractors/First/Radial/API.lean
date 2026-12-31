module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Radial.Config
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Chart
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Red.Basic
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoWitnessDefs
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Radial.Implementation -- internal
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoODEDefs

/-!
# Spherical self-similar solutions through two horizons

[V] C5, before solving global transport on the cap.

This is the main API for the solutions themselves with their parameter
dependence. See `RayAPI` for the additional spherical formulas used in
the geometric tests; `PolarAPI` for formulas in areal gauge used in C6.

* Fix a configuration (`Config`) determining target regularity and a
  positive upper bound on the first horizon rate. This gives a family
  indexed by the real parameter. `Seed` bundles config and parameter.
* Coordinates: X, with time first. Both horizons have spatial radius
  1/4 the absolute value of time. The second bounds the cap (time
  greater than `lip` times Euclidean length of X).
* `css`: scale invariance. Brightness here includes a squared-length
  factor, so transport treats it divided by that factor.
-/

public section

noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Radial

set_option autoImplicit false

open Red

namespace Seed

/-- Physical metric, on punctured space. -/
def g (s : Seed) : Met := /-impl-/
  s.record.g

/-- Preliminary scaled square-root brightness. Transport equation
through the second horizon, not necessarily in the cap. -/
def root (s : Seed) : Br := /-impl-/
  s.record.root

/-- Launch beta. -/
@[expose] def beta (s : Seed) : GasDir := initial s.root

/-- Preliminary brightness, before solving on the cap. -/
@[expose] def bright (s : Seed) : Br := fun x p => s.root x p ^ 2

/-- First horizon rate. -/
def κ (s : Seed) : ℝ := /-impl-/
  s.record.κ

/-- Second horizon rate. -/
def χ (s : Seed) : ℝ := /-impl-/
  s.record.χ

end Seed

/-! ### Path properties

Arbitrarily small rates, continuity, and high finite regularity of
metric and gas fields (derivatives in field variables jointly
continuous away from zeros of X or momentum; no differentiation
in parameter). -/

namespace Config

variable (cfg : Config)

theorem small_rate (ε : ℝ) (hε : 0 < ε) : ∃ t, (cfg.seed t).κ < ε := /-impl-/ by
  simpa only [Seed.κ, Seed.record_def] using! cfg.range ε hε

theorem continuous_κ : Continuous (fun t => (cfg.seed t).κ) := /-impl-/ by
  simpa only [Seed.κ, Seed.record_def] using! cfg.family.rate _

theorem continuous_χ : Continuous (fun t => (cfg.seed t).χ) := /-impl-/ by
  simpa only [Seed.χ, Seed.record_def] using! cfg.family.rate _

theorem joint_g (t) {x : X 4} (hx : x ≠ 0) :
    Joint cfg.reg (fun t => (cfg.seed t).g) t x := /-impl-/ by
  simpa only [Seed.g, Seed.record_def] using! cfg.family.met (Nat.lt_succ_self _) t hx

theorem joint_root (t) {x : X 4} {p : X 3} (hx : x ≠ 0) (hp : p ≠ 0) :
    Joint cfg.reg (fun t => Function.uncurry (cfg.seed t).root) t (x, p) := /-impl-/ by
  simpa only [Seed.root, Seed.record_def] using!
    cfg.family.root (z := (x, p)) (Nat.lt_succ_self _) t hx hp

theorem joint_bright (t) {x : X 4} {p : X 3} (hx : x ≠ 0) (hp : p ≠ 0) :
    Joint cfg.reg (fun t => Function.uncurry (cfg.seed t).bright) t (x, p) := /-impl-/ by
  exact JointEst.pow (cfg.joint_root t hx hp) _

theorem joint_beta (t) {x : X 3} {p : X 3} (hx : x ≠ 0) (hp : p ≠ 0) :
    Joint cfg.reg (fun t => Function.uncurry (cfg.seed t).beta) t (x, p) := /-impl-/ by
  exact (cfg.joint_root t (x := X.cons 0 x) (Model.ne_tail (by simpa using hx)) hp).comp
    (x := (x, p)) (f := fun _ (z : X 3 × X 3) => (X.cons 0 z.1, z.2))
    (joint_const_param (by fun_prop))

end Config

namespace Seed

variable (s : Seed)

/-! ### Geometry -/

theorem κ_pos : 0 < s.κ := /-impl-/ by
  simpa only [κ, record_def] using! s.sound.rate_pos _

theorem κ_lt : s.κ < s.cfg.κmax := /-impl-/ by
  simpa only [κ, record_def] using! s.small

theorem χ_lower : 0.005 * s.κ < s.χ := /-impl-/ by
  simpa only [κ, χ, record_def] using! s.sound.diagonal.1

theorem χ_upper : s.χ < 0.009 * s.κ := /-impl-/ by
  simpa only [κ, χ, record_def] using! s.sound.diagonal.2

theorem g_zero : s.g 0 = 0 := /-impl-/ by
  simpa only [g, record_def] using! s.model.met_zero

theorem g_css (x) {a : ℝ} (ha : 0 < a) : s.g (a • x) = s.g x := /-impl-/ by
  simpa only [g, record_def] using! s.model.met_css x ha

theorem temporal (x : X 4) (hx : x ≠ 0) : TemporalAt s.reg s.g x := /-impl-/ by
  simpa only [g, record_def] using! s.cfg.family.temporal s.param (Nat.lt_succ_self _) hx

/-- Good in two-cylinder coordinates. -/
theorem good : Cyl.Good s.reg (toPair s.g) := /-impl-/ by
  simpa only [g, record_def] using! s.cfg.family.cyl s.param (Nat.lt_succ_self _)

/-- Forward wind at cap boundary points into the cap or is tangent. -/
theorem barrier :
    ∀ x : X 4, x ≠ 0 → x 0 = lip * len x →
      ∀ p : X 3, p ≠ 0 → lip * (x ⬝ᵥ (wind s.g x p).1) ≤ len x := /-impl-/ by
  simpa only [g, record_def] using! s.sound.barrier

/-- Full-rank scalar-invariant map at cap center point. -/
theorem witness : HasWit false s.g (X.cons 1 0) := /-impl-/ by
  simpa only [g, record_def] using! s.sound.witness

/-! ### Gas and equations -/

theorem root_gas : Gas 2 s.root := /-impl-/ by
  simpa only [root, record_def] using! s.sound.gas

theorem root_nonneg (x : X 4) (p : X 3) : 0 ≤ s.root x p := /-impl-/ by
  simpa only [root, record_def] using! s.sound.root_nonneg (x, p)

theorem root_css (x) {a : ℝ} (ha : 0 < a) : s.root (a • x) = s.root x := /-impl-/ by
  simp only [root, record_def]
  funext p; exact s.sound.root_css x p ha

theorem root_tr (x : X 4) (p : X 3) (hx : x ≠ 0) (hp : p ≠ 0)
    (h : x 0 ≤ lip * len x) :
    fderiv ℝ (fun pair : X 4 × X 3 => (len pair.1)⁻¹ * s.root pair.1 pair.2)
      (x, p) (wind s.g x p) = 0 := /-impl-/ by
  simpa only [g, root, record_def] using! (s.sound.transport (z := (x, p)) hx hp h).velocity

theorem beta_gas : Gas 2 s.beta := /-impl-/ {
  zeroX p := by simpa [beta, initial] using s.root_gas.zeroX p
  zeroP _ := s.root_gas.zeroP _
  hom _ := s.root_gas.hom _
  reg _ _ hx hp := (s.cfg.joint_beta s.param hx hp).contDiffAt.of_le (by
    exact_mod_cast (by unfold Config.reg; omega : 1 ≤ s.cfg.reg))
  bound := s.root_gas.bound.imp fun _ hb _ => hb _ }

theorem beta_css (x) {a : ℝ} (ha : 0 < a) : s.beta (a • x) = s.beta x := /-impl-/ by
  simpa only [← X.cons_smul, mul_zero] using! s.root_css (X.cons 0 x) ha

theorem bright_gas : Gas 4 s.bright := /-impl-/ {
  zeroX _ := by simp [bright, s.root_gas.zeroX]
  zeroP _ := by simp [bright, s.root_gas.zeroP]
  hom x p t hp := by rw [bright, bright, s.root_gas.hom x p t hp]; ring
  reg x p hx hp := (s.root_gas.reg x p hx hp).pow _
  bound := by
    obtain ⟨c, hc⟩ := s.root_gas.bound
    refine ⟨c^2, fun x p hp => ?_⟩
    rw [bright, abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (hc x p hp) _ }

theorem bright_css (x) {a : ℝ} (ha : 0 < a) : s.bright (a • x) = s.bright x := /-impl-/ by
  funext p; rw [bright, bright, s.root_css _ ha]

/-- Transport through second horizon. -/
theorem bright_tr (x : X 4) (p : X 3) (h : x 0 ≤ lip * len x) :
    tr s.g s.bright x p = 0 := /-impl-/ by
  unfold bright
  simpa only [g, root, record_def] using! s.sound.bright_tr x p h

/-- Einstein through second horizon. -/
theorem einstein (x : X 4) (h : x 0 ≤ lip * len x) :
    E s.g x = mom s.g s.bright x := /-impl-/ by
  unfold bright
  simpa only [g, root, record_def] using! s.sound.equation x h

/-- Some positive brightness at each horizon event. -/
theorem horizon_pos (x : X 4) (hx : x ≠ 0)
    (h : len x.tail = 0.25 * |x 0|) :
    ∃ p : X 3, p ≠ 0 ∧ 0 < s.bright x p := /-impl-/ by
  simpa only [bright, root, record_def] using! s.sound.horizon_some hx h

/-! ### Rotation symmetry

Metric symmetry is broken near cap center to have the witness.
-/

theorem g_rot (R : Mat 3) (hR : ∀ v, len (R.mv v) = len v)
    (A : Mat 4) (hA : ∀ x : X 4, A.mv x = X.cons (x 0) (R.mv x.tail))
    (x : X 4) (hx : x 0 ≤ 5 * len x.tail) :
    (s.g (A.mv x)).pull A = s.g x := /-impl-/ by
  simpa only [g, record_def] using! Model.Rotation.met hR s.model A hA hx

theorem root_rot (R : Mat 3) (hR : ∀ v, len (R.mv v) = len v)
    (x : X 4) (p : X 3) :
    s.root (X.cons (x 0) (R.mv x.tail)) (R.mv p) = s.root x p := /-impl-/ by
  simpa only [root, record_def] using! Model.Rotation.root hR s.sound x p

theorem beta_rot (R : Mat 3) (hR : ∀ v, len (R.mv v) = len v)
    (x p : X 3) : s.beta (R.mv x) (R.mv p) = s.beta x p := /-impl-/ by
  simpa using! s.root_rot R hR (X.cons 0 x) p

theorem bright_rot (R : Mat 3) (hR : ∀ v, len (R.mv v) = len v)
    (x : X 4) (p : X 3) :
    s.bright (X.cons (x 0) (R.mv x.tail)) (R.mv p) = s.bright x p := /-impl-/ by
  rw [bright, bright, s.root_rot R hR]

end Seed

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Radial
