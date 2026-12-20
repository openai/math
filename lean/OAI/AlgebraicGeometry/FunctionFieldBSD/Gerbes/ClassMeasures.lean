module

public import OAI.AlgebraicGeometry.FunctionFieldBSD.Gerbes.ClassSheaf
public import OAI.AlgebraicGeometry.FunctionFieldBSD.Gerbes.ClassTag
public import OAI.AlgebraicGeometry.FunctionFieldBSD.CoherentSheaves.Bound
public import OAI.AlgebraicGeometry.FunctionFieldBSD.CoherentSheaves.Euler

/-! # Bounds and cohomology numbers for neutral twisted classes -/

@[expose] public section
noncomputable section

open CategoryTheory OAI.NumberTheory.Transcendence

namespace AlgebraicGeometry.Scheme.TC

variable {X : Scheme.{0}} {k : Type} [Field k]

structure Bound (A : X.TC) (L : X.Line) (b : ℤ) : Prop where
  neutral : A.Neutral
  bd : A.sheaf.HasBound L b

lemma Bound.mono {A : X.TC} {L : X.Line} {b c : ℤ} (h : A.Bound L b) (le : b ≤ c) :
    A.Bound L c := ⟨h.neutral,h.bd.mono le⟩

def h (A : X.TC) (π : X ⟶ Sp k) (i : ℤ) : ℕ := A.sheaf.h π i
def euler (A : X.TC) (π : X ⟶ Sp k) : ℤ := A.sheaf.euler π

end AlgebraicGeometry.Scheme.TC
