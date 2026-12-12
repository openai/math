module

public import OAI.AlgebraicGeometry.ZilberPink.Nonstandard.Linear.Index
public import OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems.FormalFlags.ModuleFlag

/-!
# Externalizations
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.Nonstandard

open OAI.NumberTheory.Transcendence.Groups Matrix

open OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems.FormalFlags

variable [M : World]

abbrev iVec (K I : Type) [FrameIx I] : Type := ★((⬡(ixOf I)).α → K)
abbrev iMat (K I J : Type) [FrameIx I] [FrameIx J] : Type :=
  ★(Matrix (⬡(ixOf I)).α (⬡(ixOf J)).α K)
abbrev iGL (K I : Type) [Semiring K] [FrameIx I] : Type :=
  ★(GL (⬡(ixOf I)).α K)
abbrev iSub (K I : Type) [Semiring K] [FrameIx I] : Type :=
  ★(Submodule K ((⬡(ixOf I)).α → K))
abbrev iFlt (K I : Type) [CommRing K] [FrameIx I] : Type :=
  ★(ModuleFlag K (⬡(ixOf I)).α)

/-- Externalize a vector. -/
def asVec (K I : Type) [Nonempty K] [FrameIx I]
    (x : iVec K I) (a : I) : ★ K := ☆(x ⬡(toIx I a))

/-- Externalize a matrix. -/
def asMat (K I J : Type) [Nonempty K] [FrameIx I] [FrameIx J]
    (x : iMat K I J) : Matrix I J (★ K) :=
  of fun a b => ☆(x ⬡(toIx I a) ⬡(toIx J b))

open scoped Classical in
/-- Externalize a general linear group element (with default value for
worlds where invertibility doesn't behave as expected). -/
def asGL (K I : Type) [Semiring K] [HasSemiring M K] [FrameIx I]
    [DecidableEq I] [Fintype I] (g : iGL K I) : GL I (★ K) :=
  if h : IsUnit (asMat K I I ☆g.val) then h.unit else 1

/-- Externalize a submodule: take the span of externalizations of members. -/
def asSub (K I : Type) [Semiring K] [HasSemiring M K] [FrameIx I]
    (S : iSub K I) : Submodule (★ K) (I → ★ K) :=
  Submodule.span _ (asVec K I '' {x | ☆(x ∈ S)})

variable [Arith M]

/-- Evaluate an internal filtration at an internal level. -/
abbrev fltLevel (K I : Type) [CommRing K] [FrameIx I]
    (F : iFlt K I) (z : ★ ℤ) : iSub K I := ☆(F z)

/-- Externalize a filtration, looking only at standard levels. -/
def asFlt (K I : Type) [CommRing K] [HasCommRing M K] [FrameIx I]
    (F : iFlt K I) : ModuleFlag (★ K) I :=
  fun z => asSub K I (fltLevel K I F z)

/-- Postpone elaboration of `☆` via `by exact`, e.g. when relying on
an expected ★ type which is only fully determined after elaborating a
larger term or doing typeclass synthesis. -/
scoped macro:max "✧" t:term:max : term => `(by exact ☆$t)

end OAI.AlgebraicGeometry.ZilberPink.Nonstandard
