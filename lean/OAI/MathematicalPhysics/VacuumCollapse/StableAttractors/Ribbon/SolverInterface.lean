module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ribbon.SolverApprox
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ribbon.Channels
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ribbon.LinAPI

/-!
# Statements for the inner ribbon solver
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ribbon

set_option autoImplicit false

@[expose] public noncomputable section

open ER

/-- Initial oscillatory profile (before `dt`). -/
def Incoming.field (b : Incoming) (x : X 3 × ℝ) : Ten ℝ :=
  onlyTT (b.tt x.1 x.2) + onlyGauge (b.gauge x.1 x.2)

namespace Tube

variable (g : Tube) (s : Span)

/-- Residual equation in tube variables (ambient components). -/
def residWave (Q : Fields) (z : X 4 × ℝ) : Ten ℝ :=
  g.resid s Q (z.2 - z.1 0 / s.lam) (g.emb z.1)

/-- Leading TT profile, positive harmonic. -/
def chief (b : Incoming) : X 4 → ℂ :=
  (g.ttLead s).chief s s.lo (fun z => s.dt s.lo • b.b z)

/-- Poisson approximation to the mean equation. Left in depth-scaled form. -/
def poisson (b : Incoming) (Q : Fields) (x : X 4) : ℝ :=
  (∑ i, ∑ j, g.A s x (tx i) (tx j) *
    pd (tx i) (pd (tx j) (fun y => Q.p y s(0, 0))) x)
  + (g.djFrame s x 0 0 / s.lam) ^ 2 / s.d (x 3) * Complex.normSq (g.chief s b x)

end Tube

namespace Test

variable {P ι : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] [Axes P ι]
  (T : Test ι)

/-- Estimates including TT and Poisson approximations. -/
structure Strong (param : ℋ P) (g : ℋ (P → Tube)) (b : ℋ (P → Incoming))
    (Q : ℋ (P → Fields)) : Prop extends Bounds T param Q where
  chief : T.Mode param (fun v => (g v).chief T.s (b v)) (T.hRad 1.5)
  chief_error : T.H param (fun v z => tt ((Q v).h z) - ph z.2 * (g v).chief T.s (b v) z.1)
    (T.hRad 2.5)
  poisson : T.Edg param (fun v => (g v).poisson T.s (b v) (Q v))
    (fun x => T.pRad x / T.s.ℓ)

end Test

/-! ## Selection of internal representatives -/

abbrev Selector (P ι : Type) :=
  Span → ℝ → ℝ → (ℝ → ℝ) → (ℝ → ι → ℝ) → Set P →
    (P → Tube) → (P → Incoming) → P → Fields

instance : Inhabited Fields := ⟨⟨0, 0, 0⟩⟩

def SelectorSpec {P ι : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] [Axes P ι]
    (K : Scale) (w : ℋ (Selector P ι)) : Prop :=
  ∀ (T : Test ι), T.K = K → T.Valid →
  ∀ (S : ℋ (Set P)) (g : ℋ (P → Tube)) (b : ℋ (P → Incoming)),
    (∀ p : ℋ P, Ev (p ∈ S) → T.Geometry p g ∧ T.IncomingOK p b) →
    ∀ p : ℋ P, Ev (p ∈ S) →
      T.Graph p g b (w T.s T.R T.hi T.taper T.w S g b)

/-- Choose a selector at each scale and parameter space.
When plot inputs are admissible, realizes the graph on an internal set. -/
def selector (K : Scale) (P : Type) {ι : Type}
    [NormedAddCommGroup P] [NormedSpace ℝ P] [Axes P ι] : ℋ (Selector P ι) :=
  Classical.epsilon (α := ℋ (Selector P ι)) (SelectorSpec K)

/-! ## Restriction of estimates -/

namespace Test

variable {P P' ι κ : Type}
  [NormedAddCommGroup P] [NormedSpace ℝ P] [Axes P ι]
  [NormedAddCommGroup P'] [NormedSpace ℝ P'] [Axes P' κ]

/-- Restrict parameters, shorten time and weaken caps.
`f` is the insertion of new parameters into old space, optionally dropping some. -/
structure Slice (T : Test ι) (S : Test κ) (f : ℋ (P' → P)) (j : κ → Option ι) : Prop where
  scale : T.K = S.K
  span : Ev (T.s = S.s)
  hi : Ev (S.hi ≤ T.hi)
  cap : T.K.g.Dom T.R S.R
  taper (u : ℋ ℝ) : T.K.g.Dom (T.taper u) (S.taper u)
  injective {i i' k} : j i = some k → j i' = some k → i = i'
  affine : Ev (∃ m : P' →L[ℝ] P, (∀ p', f p' = f 0 + m p') ∧
    ∀ i, m (axis P' i) = ((j i).map (axis P)).getD 0)
  cost (t : ℋ ℝ) (ht : S.At t) (i k) : j i = some k → T.K.g.Dom (T.w t k) (S.w t i)

end Test

/-! ## Equality of tube germs along a prefix -/

open Filter
open scoped Topology

structure Test.Agree {P ι : Type} [TopologicalSpace P] (T : Test ι)
    (p : ℋ P) (g g' : ℋ (P → Tube)) : Prop where
  tube (x : ℋ (X 4)) (hx : T.In x) : Ev (∀ᶠ z : P × X 4 in 𝓝 (p, x),
    (g z.1).emb z.2 = (g' z.1).emb z.2 ∧ (g z.1).frm z.2 = (g' z.1).frm z.2)
  base (x : ℋ (X 4)) (hx : T.In x) : Ev (∀ᶠ z : P × X 4 in 𝓝 (p, (g p).emb x),
    (g z.1).back z.2 = (g' z.1).back z.2 ∧
    (g z.1).base.G z.2 = (g' z.1).base.G z.2 ∧
    (g z.1).base.a z.2 = (g' z.1).base.a z.2 ∧
    (g z.1).base.clock z.2 = (g' z.1).base.clock z.2)

end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ribbon
