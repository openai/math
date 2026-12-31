module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Cyl.CalMetric
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManKillingPatch
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManTends

/-!
# Cylinder Killing witnesses

The cap witness `Render.Witness` for regularity arguments (V C5 etc.)
is a Cartesian ball well inside the cap.

`Cyl.Wards` collects the spacetime witnesses for splicing, sensors
and Killing exclusion (Xe3, Hb6 etc.). We ask directly for exclusion of
infinitesimal homotheties in addition to Killing fields. In vacuum this
also rules out conformal Killing fields, so we save a separate
genericity step in Hb6.3.

Wards need not postulate exclusion on arbitrarily small balls. We allow
a fixed ball known in advance to be suitable for a local test – in
particular we use `Coord.WBall` with fixed radius, providing for the
passage to slice adjoint constraints.

Both witness conditions are open, even for certain weak perturbations.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching

set_option autoImplicit false
@[expose] public section
noncomputable section

open Filter Set Coord Cyl Metric
open scoped Topology ContDiff Matrix.Norms.Elementwise

/-- A cap Killing witness. -/
def Render.Witness (α : ℝ) (g : Fabric) : Prop :=
  ∃ (x : V 4) (r : ℝ), 0 < r ∧ (∀ y ∈ closedBall x r, y ≠ 0 ∧ α < lat y) ∧
    NoKilling (met g) (ball x r)

theorem Render.Witness.mono {α β : ℝ} {g : Fabric} (w : Render.Witness α g)
    (h : β ≤ α) : Render.Witness β g := by
  obtain ⟨x, r, hr, hcap, hw⟩ := w
  exact ⟨x, r, hr, fun y hy => ⟨(hcap y hy).1, h.trans_lt (hcap y hy).2⟩, hw⟩

namespace Sphere

/-!
An explicit way to install a witness in the filler near the future axis,
as in V C5.5 (here no differential-rank witness is needed).
-/

def frostRadius : ℝ := (1 / 8) * (1 / 4) ^ 100 / 100

def frost (p : V 4) : ℝ :=
  let a := 1 / √(1 + frostRadius ^ 2)
  Real.exp (Real.smoothTransition ((lat p - a) * 2 / (1 - a)) *
    (p 1 * p 2 * p 3 / rad p ^ 3))

class FrostAPI : Prop where
  pos (p : V 4) : 0 < frost p
  eq_one {p : V 4} (h : frostRadius * p 0 ≤ rad (sp p)) : frost p = 1
  smul {a : ℝ} (ha : 0 < a) (p : V 4) : frost (a • p) = frost p
  smooth {p : V 4} (hp : p ≠ 0) : ContDiffAt ℝ ∞ frost p
  witness {α C : ℝ} {g : Fabric} (hα : α < 1) (hC : 0 < C)
    (h : ∀ᶠ p in 𝓝 (tx 1 0), met g p = (C * frost p) • eta 4) :
    Render.Witness α g

end Sphere

namespace Cyl

namespace Ward

/-!
We store cartesian witness balls. This detail allows passing to weak
perturbations with just a Cartesian test.

To cover a center at any chamber time, we work equivalently with a
center at chamber time 0 and arbitrary scale `a`. Then for Wards we can
pose all tests using 1 ≤ a ≤ 2 and dyadic translates of the metric.
-/

inductive Eye
  | rim | inner | overlap | outer | post

def Eye.c : Eye → V 4 → V 4
  | .rim => id
  | .inner | .overlap => ofI
  | .outer | .post => ofE

def Eye.level : Eye → ℝ
  | .rim => 0.125
  | .inner => 0.099
  | .overlap | .outer => 0.1315
  | .post => 0.181

def Eye.radius : Eye → ℝ
  | .rim => 0.001
  | _ => 0.00001

def Eye.time : Eye → ℝ
  | .rim => 0.001
  | _ => 0

def Cell (g : Fabric) : Prop :=
  ∀ (e : Eye) (a : ℝ), a ∈ Icc 1 2 → ∀ (z : V 4),
    |z 0| ≤ e.time → rad (sp z) = e.level →
    let f := a • e.c
    ∃ c > (1 : ℝ), (∀ x ∈ closedBall z e.radius,
      ∀ᶠ h in 𝓝 (pullback f (met g) x), ∀ v, bil h v v ≤ 0 → ‖v‖ ≤ c * |v 0|) ∧
      ∃ (y : V 4) (r : ℝ), 0 < r ∧ closedBall y r ⊆ f '' ball z (e.radius / (16 * c)) ∧
        NoHomothety (met g) (ball y r)

/-- A small-ball hypothesis in a bright chamber band, all scales.
In the high-frequency step this is tested using statistical estimates. -/
def Band (M : ℝ) (g : Fabric) : Prop :=
  ∀ (j : ℤ) (z : V 4), rad z ∈ Icc 1 2 →
    z ∈ ofI '' {u | rad (sp u) ∈ Icc 0.098 0.2035} →
      NoHomothety (met g ∘ dy j) (ball z (1 / M))

theorem Band.recenter {M : ℝ} {g : Fabric} (h : Band M g) (j : ℤ) :
    Band M (g ∘ dy j) := by
  intro k
  rw [show met (g ∘ dy j) ∘ dy k = met g ∘ dy (j + k) by
        funext x
        simp only [Function.comp_apply, dy_add]
        rfl]
  exact h (j + k)

end Ward

/-- Spacetime witnesses on fixed balls, with some leeway for stability. -/
structure Wards (g : Fabric) : Prop where
  rim (a q : ℝ) (y : V 3) : 0 < a → |q| ≤ 0.001 → rad y = 0.125 →
    WBall (fun x => met g (a • x)) (tx q y) 0.001
  inner (t : ℝ) (y : V 3) : rad y = 0.099 →
    WBall (pullback ofI (met g)) (tx t y) 0.00001
  overlap (t : ℝ) (y : V 3) : rad y = 0.1315 →
    WBall (pullback ofI (met g)) (tx t y) 0.00001
  outer (t : ℝ) (y : V 3) : rad y = 0.1315 →
    WBall (pullback ofE (met g)) (tx t y) 0.00001
  post (t : ℝ) (y : V 3) : rad y = 0.181 →
    WBall (pullback ofE (met g)) (tx t y) 0.00001
  cells (j : ℤ) : Ward.Cell (g ∘ dy j)

namespace Ward

class API : Prop where
  birth {g : Fabric} (hg : Base g) (cg : ContinuousOn g X) :
    ∃ K, IsCompact K ∧ K ⊆ X ∧ ∃ ε > (0 : ℝ), ∃ M₀ : ℝ, ∀ M ≥ M₀, ∀ h : Fabric,
      Good h → (∀ x ∈ X, ContDiffAt ℝ 2 h x) → (∀ x ∈ K, ‖h x - g x‖ ≤ ε) →
      Band M h → Cell h
  birth_cap :
    ∃ M₀ : ℝ, ∀ M ≥ M₀, ∀ g, Band M g → Render.Witness (cut 0.202) g
  cell_stable {g : Fabric} (w : Cell g) (hg : Good g)
    (cg : ∀ x ∈ X, ContDiffAt ℝ 50 g x) :
    ∃ K, IsCompact K ∧ K ⊆ X ∧ ∃ ε > (0 : ℝ), ∀ h : Fabric,
      Good h → (∀ x ∈ X, ContDiffAt ℝ 2 h x) → (∀ x ∈ K, ‖h x - g x‖ ≤ ε) →
      (∀ x ∈ K, ‖fderiv ℝ h x - fderiv ℝ g x‖ ≤ ε) → Cell h
  cell_eventually {ι : Type} {l : Filter ι} {g : Fabric} (w : Cell g) (hg : Good g)
    (cg : ∀ x ∈ X, ContDiffAt ℝ 50 g x) {h : ι → Fabric} (hh : TendsCOn 1 l h g X) :
    ∀ᶠ i in l, Good (h i) → (∀ x ∈ X, ContDiffAt ℝ 2 (h i) x) → Cell (h i)
  assemble {g : Fabric} (hg : Good g) (cg : ∀ x ∈ X, ContDiffAt ℝ 2 g x)
    (w : ∀ j, Cell (g ∘ dy j)) : Wards g
  stable {g : Fabric} {p : ℕ} (w : Wards g) (hg : Good g)
    (cg : ∀ x ∈ X, ContDiffAt ℝ 50 g x) (hp : 0 < p) :
    ∃ K, IsCompact K ∧ K ⊆ ofI '' {u | 0.098 < rad (sp u)} ∧ ∃ ε > (0 : ℝ), ∀ h : Fabric,
      Good h → (∀ x ∈ X, ContDiffAt ℝ 2 h x) → Echo p h → (∀ x ∈ K, ‖h x - g x‖ ≤ ε) →
      (∫ x in K, ‖fderiv ℝ h x - fderiv ℝ g x‖ ^ 4) ≤ ε → Wards h

end Ward

namespace Wards
export Cyl.Ward.API (stable)
end Wards

end Cyl

namespace Render.Witness

class API : Prop where
  stable {α : ℝ} {g : Fabric} (w : Witness α g) (hg : Good g)
    (cg : ∀ x ∈ X, ContDiffAt ℝ 50 g x) :
    ∃ K, IsCompact K ∧ K ⊆ {x | x ≠ 0 ∧ α < lat x} ∧ ∃ ε > (0 : ℝ), ∀ h : Fabric,
      Good h → (∀ x ∈ X, ContDiffAt ℝ 2 h x) → (∀ x ∈ K, ‖h x - g x‖ ≤ ε) →
      (∫ x in K, ‖fderiv ℝ h x - fderiv ℝ g x‖ ^ 4) ≤ ε → Witness (α + ε) h
  eventually {ι : Type} {l : Filter ι} {α : ℝ} {g : Fabric} (w : Witness α g)
    (hg : Good g) (cg : ∀ x ∈ X, ContDiffAt ℝ 50 g x) {a : ι → ℝ} {h : ι → Fabric}
    (ha : Tendsto a l (𝓝 α)) (hh : TendsCOn 1 l h g X) :
    ∀ᶠ i in l, Good (h i) → (∀ x ∈ X, ContDiffAt ℝ 2 (h i) x) → Witness (a i) (h i)
  dilate {α : ℝ} {g : Fabric} (w : Witness α g) (hg : Good g)
    (cg : ∀ x ∈ X, ContDiffAt ℝ 2 g x) {a : ℝ} (ha : 0 < a) :
    Witness α (fun x => g (a • x))

export API (stable eventually dilate)

end Render.Witness

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching
