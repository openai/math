module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Laser.P1
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.JGrow
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.BudgetScale
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManCoordsTX
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManRadius

/-!
# The real blow-up class at a focus

A way of implementing the inner/outer calculus of visible K/Hk. Write `b` for an
auxiliary signed variable, eventually instantiated at (laser frequency)⁻¹ᐟ⁴. The
profiles depend on focus coordinates `z` (time + 3-space) and `b`, with two singular
limits:

* `b → 0`, space fixed nonzero (outer);
* `b → 0`, space `= b^4 X` (inner).

Rather than bookkeeping the expansions separately, we resolve the corner. Use coordinates
`s p = b^4` and space `= s q`. On suitable bounded annuli in `q, p`, the profiles in our
class are jointly smooth, with polynomial log dependence (log `s`, log `p`). Outer
leading trace comes from restricting to `p = 0`, inner to `s = 0`. If *both* traces
vanish one can divide by `b` staying in the class. Thus we can work with *actual*
profiles while inductively improving the order of error.

Since we want uniform estimates, the profiles are internal and all smoothness statements
include a budget bound on every (standard order) derivative. The log polynomial degree
bounds are standard.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Laser.Polar

set_option autoImplicit false

@[expose] public section

noncomputable section

open Filter Set Ultra
open scoped Topology ContDiff
open scoped FastInstances FastInstances.Normed

variable {X L E : Type}
  [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup L] [NormedSpace ℝ L]
  [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Internal smoothness with jet bounds at a point. -/
abbrev TameAt (β : Budget) (f : Hy (X → E)) (x : Hy X) : Prop := SmoothJetAt β 1 f x

/-- Smooth representation with formal log variables in `L`, polynomial in them
in the sense of restriction to affine lines. Jet estimates in any enlarged budget
that controls the log variables. -/
structure LogChart (β : Budget) (s : Hy (Set X)) (g : Hy (X × L → E)) : Prop where
  lines : ∃ d : ℕ, Ev (∀ x ∈ s, ∀ u v : L, P1 d (fun t => g (x, u + t • v)))
  tame : ∀ β' ≥ β, ∀ x : Hy X, Ev (x ∈ s) →
    ∀ u : Hy L, ‖u‖ ≲[β'] 1 → TameAt β' g (x, u)

/-! ## Geometry -/

def rz (z : V 4) := rad (sp z)
def sh (s : ℝ) (z : V 4) : V 4 := tx (z 0) (s • sp z)

def diamond (d : ℝ) (z : V 4) : Prop := |z 0| + 2 * rz z < d
def punct (d : ℝ) (z : V 4) : Prop := diamond d z ∧ 0 < rz z
def slab (d : ℝ) (z : V 4) : Prop := |z 0| < d

def ann (p : ℝ) (z : V 4) : Prop := 1/2 < max (rz z) p ∧ max (rz z) p < 2

def kap (p : ℝ) (z : V 4) := √(rz z ^ 2 + p ^ 2)
def rho (b : ℝ) (z : V 4) := kap (b ^ 4) z
def frac (b : ℝ) (z : V 4) := b ^ 4 / rho b z
def base (b : ℝ) (z : V 4) := sh (rho b z)⁻¹ z

def bOK (a b : ℝ) : Prop := b ≠ 0 ∧ |b| ≤ min a 1

def axisDom (d : ℝ) : Set (ℝ × V 4) :=
  {x | 0 ≤ x.1 ∧ ann 0 x.2 ∧ diamond d (sh x.1 x.2)}

def farDom (d : ℝ) : Set (ℝ × V 4) :=
  {x | 0 ≤ x.1 ∧ ann x.1 x.2 ∧ slab d x.2}

/-- Outer face class on `punct d`: polylog smooth near the axis. -/
def Axis (β : Budget) (d : ℝ) (f : Hy (V 4 → E)) : Prop :=
  ∃ g : Hy ((ℝ × V 4) × ℝ → E),
    LogChart β (axisDom d) g ∧
    Ev (∀ s z, (s,z) ∈ axisDom d → 0 < s → f (sh s z) = g ((s,z), Real.log s))

/-- Inner face class on `slab d`: polylog smooth at infinity. -/
def Far (β : Budget) (d : ℝ) (f : Hy (V 4 → E)) : Prop :=
  ∃ g : Hy ((ℝ × V 4) × ℝ → E),
    LogChart β (farDom d) g ∧
    Ev (∀ p z, (p,z) ∈ farDom d → 0 < p → f (sh p⁻¹ z) = g ((p,z), Real.log p))

/-- Non-log coordinates for the two-face representation: `s,p,z,b`. -/
abbrev BCoord := ℝ × ℝ × V 4 × ℝ

def bDom (a d : ℝ) : Set BCoord :=
  {x | 0 ≤ x.1 ∧ 0 ≤ x.2.1 ∧ ann x.2.1 x.2.2.1 ∧ diamond d (sh x.1 x.2.2.1) ∧
    x.1 * x.2.1 ≤ 1 ∧ |x.2.2.2| ≤ min a 1}

def BRep (a d : ℝ) (f : ℝ → V 4 → E) (g : BCoord × ℝ × ℝ → E) : Prop :=
  ∀ s p z b, (s,p,z,b) ∈ bDom a d → 0 < s → 0 < p → s * p = b ^ 4 →
    f b (sh s z) = g ((s,p,z,b), Real.log s, Real.log p)

/-- Two-face profile class on `bOK a`, `diamond d`. -/
def B (β : Budget) (a : Hy ℝ) (d : ℝ) (f : Hy (ℝ → V 4 → E)) : Prop :=
  ∃ g : Hy (BCoord × ℝ × ℝ → E), LogChart β (bDom a d) g ∧ Ev (BRep a d f g)

/-! ## Basic chart lemmas -/

namespace LogChart

variable {β : Budget} {s : Hy (Set X)} {g : Hy (X × L → E)}

theorem mono_budget (h : LogChart β s g) {β' : Budget} (hb : β ≤ β') : LogChart β' s g :=
  ⟨h.lines, fun γ hγ => h.tame γ (hb.trans hγ)⟩

theorem mono (h : LogChart β s g) {s' : Hy (Set X)} (hs : Ev (s' ⊆ s)) : LogChart β s' g := by
  obtain ⟨n, hn⟩ := h.lines
  refine ⟨⟨n, ?_⟩, fun γ hγ x hx => h.tame γ hγ x ?_⟩
  · filter_upwards [hn, hs] with i hi hi' x hx using hi x (hi' hx)
  · filter_upwards [hx, hs] with i hi hi' using hi' hi

theorem enlarge (β : Budget) (a : Hy ℝ) : ∃ β' ≥ β, a ≲[β'] 1 := by
  let γ := Budget.poly 0 |a|
  have hb : a ≲[γ] 1 :=
    γ.bound_one.mpr ⟨1, .const _, .of_forall (by intro i; rw [Real.rpow_one]; exact le_max_right ..)⟩
  have : β ≤ γ ∨ γ ≤ β := _root_.Std.Total.total β γ
  rcases this with h | h
  · exact ⟨γ, h, hb⟩
  · exact ⟨β, le_rfl, hb.mono h⟩

theorem smooth (h : LogChart β s g) : Ev (∀ x ∈ s, ∀ u, ContDiffAt ℝ ∞ g (x, u)) := by
  refine ev_forall.mpr fun x => ev_imp.mpr fun hx => ev_forall.mpr fun u => ?_
  obtain ⟨γ, he, hb⟩ := enlarge β ‖u‖
  exact (h.tame γ he x hx u hb).sm

section Real

variable {k : Hy (X × ℝ → E)}

theorem poly (h : LogChart β s k) : ∃ d : ℕ, Ev (∀ x ∈ s, P1 d (fun t => k (x, t))) := by
  obtain ⟨d, hd⟩ := h.lines
  refine ⟨d, ?_⟩
  filter_upwards [hd] with i hi x hx
  simpa only [smul_eq_mul, mul_one, zero_add] using hi x hx 0 1

theorem real (poly : ∃ d : ℕ, Ev (∀ x ∈ s, P1 d (fun t => k (x, t))))
    (tame : ∀ β' ≥ β, ∀ x : Hy X, Ev (x ∈ s) →
      ∀ u : Hy ℝ, ‖u‖ ≲[β'] 1 → TameAt β' k (x, u)) : LogChart β s k := by
  obtain ⟨d, hd⟩ := poly
  refine ⟨⟨d, ?_⟩, tame⟩
  filter_upwards [hd] with i hi x hx u v
  have hp : P1 1 (fun t => u + t • v) := (P1.const u).add (P1.id.smul_const v)
  simpa only [Nat.mul_one] using (hi x hx).comp hp

end Real
end LogChart

/-! ## Flatness notation -/

open Asymptotics

/-- Decays faster than every power (with respect to some approach to zero). -/
def FlatAlong (l : Filter ℝ) (f : ℝ → E) : Prop := ∀ n : ℕ, f =O[l] (· ^ n)

abbrev Flat (f : ℝ → E) := FlatAlong (𝓝[≠] 0) f
abbrev RightFlat (f : ℝ → E) := FlatAlong (𝓝[>] 0) f

/-- Rapid decay at spatial infinity along one direction. -/
def FarFlat (f : V 4 → E) (z : V 4) := RightFlat (fun p => f (sh p⁻¹ z))

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Laser.Polar
