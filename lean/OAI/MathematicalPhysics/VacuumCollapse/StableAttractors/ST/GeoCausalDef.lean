module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoSTBasic

/-!
# Causality

These definitions use total curves `x : ℝ → S` with separate parameter interval
`I : Set ℝ`. Interpret in regular spacetimes (e.g. `S.Regular 1`) and over
order-connected `I`. We allow constant portions of causal curves and arbitrary continuous
monotone reparametrizations. Informally, the temporal tests in our
definition say exactly that locally we have a continuous nondecreasing
reparametrization of a Lipschitz curve with future causal tangents a.e.,
possibly constant. One convenience is that to
take limits of causal curves we don't require a speed hypothesis.

Our chronological relation uses finite concatenations (of positive length) of
`C^1` future timelike curves, timelike up to both endpoints.
-/

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ST

open Set Filter Topology
set_option autoImplicit false

variable (S : ST)

/-- A real-valued `C^1` temporal test **at a point**: positive derivative on the
future cone minus zero. -/
structure TempoAt (f : S → ℝ) (p : S) : Prop where
  reg : S.FuncAt 1 f p
  pos : ∀ v, S.Future p v → v ≠ 0 → 0 < S.deriv f p v

/-- Continuous future causal curve (intended for order-connected `I`). -/
structure Causal (x : ℝ → S) (I : Set ℝ) : Prop where
  maps : MapsTo x I S.pts
  cont : ContinuousOn x I
  test : ∀ t ∈ I, ∀ f, S.TempoAt f (x t) →
    ∃ u ∈ 𝓝[I] t, MonotoneOn (f ∘ x) u

/-- `C¹` strictly future timelike arc with (manifold-frame) velocity. -/
structure Arc (x : ℝ → S) (v : ℝ → X 4) (I : Set ℝ) : Prop where
  tangent : S.Tangent x v I
  cont : ∀ c ∈ S.charts,
    ContinuousOn (fun t => (c.jac (x t)).mv (v t)) (I ∩ x ⁻¹' c.dom)
  time : ∀ t ∈ I, S.Timelike (x t) (v t)

/-- Causal order in a subset. -/
def LeIn (D : Set S) (p q : S) : Prop :=
  ∃ x, S.Causal x (Icc 0 1) ∧ MapsTo x (Icc 0 1) D ∧ x 0 = p ∧ x 1 = q

def ArcIn (D : Set S) (p q : S) : Prop :=
  ∃ x v, S.Arc x v (Icc 0 1) ∧ MapsTo x (Icc 0 1) D ∧ x 0 = p ∧ x 1 = q

/-- Chronological relation in a subset. -/
def LtIn (D : Set S) : S → S → Prop :=
  Relation.TransGen (S.ArcIn D)

/-- Causal order. -/
abbrev Le := S.LeIn S.pts

/-- Chronological relation. -/
abbrev Lt := S.LtIn S.pts

/-- Causal and chronological futures of a set. The past versions are just these
for `S.rev`. -/
def J (s : Set S) : Set S := {q | ∃ p ∈ s, S.Le p q}

def Chron (s : Set S) : Set S := {q | ∃ p ∈ s, S.Lt p q}

/-- Strong causality, in the formulation: the causal diamond of a sufficiently
small neighbourhood lies in any given neighbourhood. -/
def Strong : Prop :=
  ∀ p ∈ S.pts, ∀ u ∈ 𝓝[S.pts] p, ∃ v ∈ 𝓝[S.pts] p,
    ∀ ⦃a b c⦄, a ∈ v → c ∈ v → S.Le a b → S.Le b c → b ∈ u

/-- Has an endpoint in spacetime (along the specified filter). -/
def Ends (x : ℝ → S) (l : Filter ℝ) : Prop :=
  ∃ p ∈ S.pts, Tendsto x l (𝓝 p)

/-- Acausality: no nonconstant causal segment has both endpoints on the set.
This says any intermediate point `q` equals `p` (so also `r` by using
`q = r` and reflexivity). -/
def Acausal (s : Set S) : Prop :=
  ∀ ⦃p q r⦄, p ∈ s → r ∈ s → S.Le p q → S.Le q r → p = q

/-- Cauchy condition: no nonconstant causal segment has both endpoints on
`s`, and every doubly inextendible causal curve hits `s`. Intended for
spacetimes without boundary (nonexistence of endpoint is how we say
“inextendible”). -/
structure Cauchy (s : Set S) : Prop where
  sub : s ⊆ S.pts
  acausal : S.Acausal s
  hit : ∀ x, S.Causal x univ → ¬ S.Ends x atBot → ¬ S.Ends x atTop → ∃ t, x t ∈ s

/-- Future domain of dependence (in a spacetime without boundary). -/
def DomPlus (s : Set S) : Set S :=
  {p ∈ S.pts | ∀ x, S.Causal x (Iic 0) → x 0 = p →
    ¬ S.Ends x atBot → ∃ t ≤ 0, x t ∈ s}

/-- Future Cauchy horizon, using the convention
`closure (D⁺) \ I⁻(D⁺)`. -/
def HorizonPlus (s : Set S) : Set S :=
  (S.pts ∩ closure (S.DomPlus s)) \ S.rev.Chron (S.DomPlus s)

/-- One-sided Cauchy condition. Intended for spacetimes with a spacelike past
boundary. -/
def Based : Prop :=
  ∀ x, S.Causal x (Iic 0) → S.Ends x atBot

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ST
