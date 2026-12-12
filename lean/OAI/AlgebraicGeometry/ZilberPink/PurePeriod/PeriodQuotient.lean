module

public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
public import Mathlib.Topology.Covering.Basic
public import OAI.NumberTheory.Transcendence.Geo.Proj.Defs
public import OAI.NumberTheory.Transcendence.Groups.Arith.Defs
public import OAI.AlgebraicGeometry.ZilberPink.Varieties
public import OAI.AlgebraicGeometry.ZilberPink.PurePeriod.DomainData

/-!
# Inputs to pure descent: geometry

Smooth quotient of a stage, Hecke correspondence, hypotheses for descent.
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.PurePeriod

open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.MumfordTate Analytic
open Matrix Set Filter Topology
open scoped Matrix.Norms.Operator

open AG

/-- Algebraic model of a quotient. -/
structure PeriodQuotient (s : PureDomain) where
  X : Type
  [inst : Var X]
  smooth : _root_.AlgebraicGeometry.Smooth (model X).π
  qp : _root_.AlgebraicGeometry.IsQuasiProjective (model X).π
  p : s.D → X
  Γ : Subgroup s.G
  rat : Γ ≤ s.H
  integral (g) : g ∈ Γ → ∀ i j, ∃ z : ℤ, ↑z = s.r g i j
  neat (g) : g ∈ Γ → ∀ A : GL s.n ℂ, A.val = s.r g → Groups.NeatElement A
  free (g) : g ∈ Γ → ∀ x : s.D, g • x = x → g = 1
  surj : Function.Surjective p
  fiber (x y) : p x = p y ↔ ∃ g ∈ Γ, g • x = y
  cover : IsCoveringMap p
  hol (x) : HolAt p x
  inverse (x) : ∃ i : X → s.D, HolAt i (p x) ∧ ∀ᶠ y in 𝓝 x, i (p y) = y

attribute [instance] PeriodQuotient.inst

variable {s : PureDomain}

/-- Arrow induced by a group action. -/
structure PeriodQuotient.Arrow (U V : PeriodQuotient s) (g : s.G) where
  conj (h) : h ∈ U.Γ → g * h * g⁻¹ ∈ V.Γ
  map : U.X → V.X
  morph : Morph map
  proper : IsProperMap map
  eqn (x) : map (U.p x) = V.p (g • x)

/-- Hecke correspondence. -/
structure Hecke (V : PeriodQuotient s) (g : s.G) where
  U : PeriodQuotient s
  fst : U.Arrow V 1
  snd : U.Arrow V g

/-- Hypotheses for pure descent. -/
structure HasHeckeForms (V : PeriodQuotient s) : Prop where
  span : Submodule.span ℂ (s.r '' (V.Γ : Set s.G)) = ⊤
  glow : SeparatingForms s V.Γ
  hecke (g) : g ∈ s.H → Nonempty (Hecke V g)

end OAI.AlgebraicGeometry.ZilberPink.PurePeriod
