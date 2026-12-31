module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.NP.Reduced
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.NP.TailCalc
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.JetAt

/-!
# Conormal estimates for the incoming radiation theorem: interface

This is our version of the conormal estimates of CLK (NE in the CLK
proof). As there, we work in two overlapping chambers. The wave system
and profile assumptions here are tailored to a different regular reduction
used in our proof (see `News.Law`); the energy argument in particular has
the benefit of strict weight gains after triangularization.

We will apply these estimates to (possibly short!) smooth solutions from
prepared characteristic data. Given smallness conditions on the equation
and characteristic traces we obtain bounds through first derivatives
everywhere in the chamber, and through all standard orders away from
the cone — all with suitable weights at the ends.

We also extract persistence through all orders for a single run from
the perturbative family, provided its data satisfy the appropriate
bounds. This is useful for the asymptotics at spatial infinity.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.NP.CE

open scoped VacuumCollapse.Extensions.Matrix

set_option autoImplicit false
sb_fix_matrix

@[expose] public section
noncomputable section

open Ultra Set Filter
open scoped Topology ContDiff Matrix Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise FastInstances.Normed

inductive Chamber
| vertex
| tail (a : ℝ)

namespace Chamber

def Valid : Chamber → Prop
  | .vertex => True
  | .tail a => a ∈ Ioo 0 0.1

def sign : Chamber → ℝ
  | .vertex => 1
  | .tail _ => -1

def shift : Chamber → V 3 → ℝ
  | .vertex, _ => 0
  | .tail _, x => 0.4 * rad x

def p : Chamber → ℝ
  | .vertex => 3.6
  | .tail _ => 0.62

def q : Chamber → ℝ
  | .vertex => 3.8
  | .tail _ => 0.8

def core : Chamber → Set (V 4)
  | .vertex => {x | rad (sp x) ≤ x 0 ∧ 0 < x 0}
  | .tail a => zone a

def Tilt : Chamber → Mat 4 4 → Prop
  | .vertex, _ => True
  | .tail _, g =>
      ∀ y : V 4, sp y ≠ 0 → ∀ a ∈ Icc (0:ℝ) 0.4, (Cone.ofSlice g).temporal (slant a y)

variable (c : Chamber)

def Hyperbolic (g : Mat 4 4) : Prop := Sliced g ∧ c.Tilt g

def time (x : V 4) : ℝ := x 0 - c.shift (sp x)
def depth (x : V 4) : ℝ := c.sign * c.time x
def edge (x : V 4) : ℝ := x 0 - c.sign * rad (sp x)
def slice (t : ℝ) : Set (V 4) := c.core ∩ {x | c.time x = t}

end Chamber

/-! ## Profiles in the scaled coordinates -/

/-- Model for coefficients in a scaled wave equation. Parameters `a`
have unit cost; deviations of `b` from constant `b0` small at the ends;
`k` is the small forcing parameter. -/
structure Model (E G : Type) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup G] [NormedSpace ℝ G] where
  b0 : E
  B : ℝ → E → WVal → Mat 4 4
  S : ℝ → E → G → WJet → WVal
  smoothB (a) : ContDiffAt ℝ ∞ (fun p : _ × _ × _ => B p.1 p.2.1 p.2.2) (a, b0, 0)
  smoothS (a) : ContDiffAt ℝ ∞ (fun p : _ × _ × _ × _ => S p.1 p.2.1 p.2.2.1 p.2.2.2)
    (a, b0, 0, 0)
  rest (a b) : S a b 0 0 = 0

section

variable {E G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup G] [NormedSpace ℝ G]

/-- Triangularity assumption in final slot (wave and first derivatives;
only used at asymptotic ends). -/
def Model.Flat (M : Model E G) : Prop :=
  (∀ a, M.B a M.b0 0 = eta 4) ∧
    ∀ a (i : Slot) (v : WJet),
      (∀ k : Slot, grade i < grade k → v.1 k = 0 ∧ ∀ j, v.2 j k = 0) →
      fderiv ℝ (M.S a M.b0 0) 0 v i = 0

/-- Wave equation via profile, locally at a point on the closed region s. -/
def Model.Applies (M : Model E G)
    (s : Hy (Set (V 4))) (u : Hy WField) (g : Hy BField) (x : Hy (V 4))
    (d f : Hy ℝ) : Prop :=
  (d ≺ 1 → M.Flat) ∧
  ∃ (a : Hy (V 4 → ℝ)) (b : Hy (V 4 → E)) (k : Hy (V 4 → G)),
    Near (𝓝 M.b0) (b x) ∧
    AllJetAt .base 1 a x ∧
    AllJetAt .base (d ^ (0.8 : ℝ)) (fun y => b y - M.b0) x ∧
    AllJetAt .base f k x ∧
    Ev (∀ᶠ y in 𝓝 x,
      (g y)⁻¹ = M.B (a y) (b y) (u y) ∧
      (y ∈ s → wavePrincipal (g y)⁻¹ u y = M.S (a y) (b y) (k y) (u y, grad u y)))

end

inductive HasModel (s : Hy (Set (V 4))) (u : Hy WField) (g : Hy BField)
    (x : Hy (V 4)) (d f : Hy ℝ) : Prop
  | mk {E G : Type}
      [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
      [NormedAddCommGroup G] [NormedSpace ℝ G] [FiniteDimensional ℝ G]
      (M : Model E G) (hm : M.Applies s u g x d f)

/-! ## Hypotheses and conclusions for a chamber -/

structure Run where
  lo : ℝ
  hi : ℝ
  u : WField
  g : BField
  v : WField

namespace Run

def region (r : Run) (c : Chamber) : Set (V 4) :=
  c.core ∩ {x | c.time x ∈ Icc r.lo r.hi}

structure Good (r : Run) (c : Chamber) : Prop where
  smooth (x) : x ∈ r.region c → ContDiffAt ℝ ∞ r.u x ∧ ContDiffAt ℝ ∞ r.g x
  symm (x) : (r.g x).IsSymm
  sliced (x) : x ∈ r.region c → c.Hyperbolic (r.g x)
  null (x) : x ∈ r.region c → c.edge x = 0 →
    bil (r.g x)⁻¹ (eta 4 *ᵥ x) (eta 4 *ᵥ x) = 0
  trace (x) : x ∈ r.region c → c.edge x = 0 → ContDiffAt ℝ ∞ r.v x ∧
    ∀ l : List (Fin 4), l.length ≤ 2 → pds l r.u x = pds l r.v x

/-- Vertex regularity and agreement through low orders at 0. -/
def Vertex (r : Run) : Prop :=
  ContDiffAt ℝ ∞ r.u 0 ∧ ContDiffAt ℝ ∞ r.g 0 ∧ Sliced (r.g 0) ∧
  ∀ (l : List (Fin 4)) (i : Slot),
    l.length + (grade i).val < 4 → pds l r.u 0 i = 0

end Run

def Point (c : Chamber) (r : Hy Run) (d : Hy ℝ) (x : Hy (V 4)) : Prop :=
  Ev (0 < d ∧ d • x ∈ r.region c ∧ c.depth x = 1)

structure Input (c : Chamber) (r : Hy Run) (ε : Hy ℝ) : Prop where
  valid : c.Valid
  pos : Ev (0 < ε)
  good : Ev (r.Good c)
  shadow_g (x : Hy (V 4)) : Ev (x ∈ r.region c) →
    ∃ g, c.Hyperbolic g ∧ Near (𝓝 g) (r.g x)
  model (d : Hy ℝ) (x : Hy (V 4)) : Point c r d x →
    HasModel {y | d • y ∈ r.region c} (zoomW d r.u) (zoom d r.g) x d (ε * d ^ c.q)
  trace (d : Hy ℝ) (x : Hy (V 4)) : Point c r d x → Ev (c.edge x = 0) →
    AllJetAt .base (ε * d ^ c.q) (zoomW d r.v) x

def Output (c : Chamber) (r : Hy Run) (ε : Hy ℝ) : Prop :=
  ∀ (d : Hy ℝ) (x : Hy (V 4)), Point c r d x →
    ∀ n : ℕ, (n ≤ 1 ∨ c.edge x ≐ 1) →
      JetAt .base n (ε * d ^ c.p) (zoomW d r.u) x

/-- Persistence: a run with the right weights on the input data also has
them on the solution (individual, not perturbative, estimates). -/
def Persists (c : Chamber) (r : Run) : Prop :=
  Input c r 1 → Output c r 1

/-- Compatibility of chambers for transferring initial estimates
to the tail. Times differ by constant here. -/
structure Seam (a t₁ t₂ : ℝ) (F : V 4 → V 4) : Prop where
  inj : InjOn F ((Chamber.tail a).slice t₂)
  image : MapsTo F ((Chamber.tail a).slice t₂) (Chamber.vertex.slice t₁)
  local_map (y) : y ∈ (Chamber.tail a).slice t₂ →
    ∀ᶠ x in 𝓝 y,
      ContDiffAt ℝ ∞ F x ∧ (jacmat F x).det ≠ 0 ∧
      Chamber.vertex.time (F x) = (Chamber.tail a).time x - t₂ + t₁ ∧
      (Chamber.vertex.edge (F x) = 0 ↔ (Chamber.tail a).edge x = 0)

class API : Prop where
  vertex {ε : Hy ℝ} {r : Hy Run} :
    ε ≺ 1 → Input .vertex r ε → Ev (r.lo = 0 ∧ 0 < r.hi ∧ r.Vertex) → r.hi ≲ 1 →
    Output .vertex r ε

  tail {a t₁ t₂ : ℝ} {F} {ε : Hy ℝ} {r₁ r₂ : Hy Run} :
    ε ≺ 1 → Seam a t₁ t₂ F →
    Input .vertex r₁ ε → Input (.tail a) r₂ ε →
    Ev (r₁.lo = 0 ∧ r₁.hi = t₁ ∧ 0 < t₁ ∧ r₁.Vertex ∧
      r₂.lo = t₂ ∧ t₂ < r₂.hi ∧ r₂.hi ≤ 0 ∧ r₂.u = r₁.u ∘ F) →
    Output (.tail a) r₂ ε ∧ Ev (Persists (.tail a) r₂)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.NP.CE
