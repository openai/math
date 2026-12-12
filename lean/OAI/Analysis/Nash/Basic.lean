module

public import OAI.NumberTheory.Transcendence.Geo.SA.ComplexDefs
public import Mathlib.Analysis.Analytic.Basic
public import Mathlib.Analysis.Complex.Basic

/-!
# Complex Nash germs

A complex Nash germ is analytic and agrees near its base point with a parameter-free
semialgebraic function.
-/

@[expose] public section

set_option autoImplicit false

namespace OAI.Analysis.Nash

open OAI.NumberTheory.Transcendence Filter Geo Topology

/-- Germ of a holomorphic map given locally by a semialgebraic function
over no parameters. -/
@[fun_prop]
structure NashAt {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X] [SACoord X]
    [NormedAddCommGroup Y] [NormedSpace ℂ Y] [SACoord Y] (x : X) (f : X → Y) : Prop where
  analyticAt : AnalyticAt ℂ f x
  sa : ∃ g, SA ∅ g ∧ f =ᶠ[𝓝 x] g

end OAI.Analysis.Nash
