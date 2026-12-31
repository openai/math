module

public import OAI.ArithmeticGeometry.Langlands.Marker.Defs
public import Mathlib.GroupTheory.Index
public import Mathlib.LinearAlgebra.Matrix.ToLin

/-!
# Tags on a finite module

Two nested subgroups, to define a temperature ray. In intended usage
`R = Word L B`, module `ι → R`. Tag size at most d iff cold and hot
groups at most `card R ^ d`. Crossing relation means respective
opposite tags orthogonal (inner subgroup contained in the other's
covered subgroup). Extension means increasing both cold and hot.
-/

@[expose] public section

noncomputable section

namespace OAI.ArithmeticGeometry.Langlands.Marker

open NumberTheory.Langlands

/-- A two-step flag `S ≤ T` defining thermal tags: cold subgroup `S`,
hot quotient by `T`. -/
structure Tag (ι R : Type) [AddCommGroup R] where
  S : AddSubgroup (ι → R)
  T : AddSubgroup (ι → R)

variable {ι R : Type}

namespace Tag

variable [AddCommGroup R]

/-- Orthogonality of each cold tag with the other's hot. -/
def Cross (u v : Tag ι R) : Prop := u.S ≤ v.T ∧ v.S ≤ u.T

/-- `u` covers `v` on both sides. -/
def Covers (u v : Tag ι R) : Prop := v.S ≤ u.S ∧ u.T ≤ v.T

def Valid (u : Tag ι R) : Prop := u.S ≤ u.T

/-- Size ≤ d on each side. -/
def Small (u : Tag ι R) (d : ℕ) : Prop :=
  Nat.card u.S ≤ Nat.card R ^ d ∧ u.T.index ≤ Nat.card R ^ d

/-- Basic marker: size exactly 1 on each side. -/
structure Unit (u : Tag ι R) : Prop where
  valid : u.Valid
  card : Nat.card u.S = Nat.card R
  index : u.T.index = Nat.card R

end Tag


variable [Fintype ι]

/-- Tag from the column line and the row-kernel. -/
def toTag [CommRing R] (m : Marker ι R) : Tag ι R where
  S := (Submodule.span R {m.cold}).toAddSubgroup
  T := (LinearMap.ker (dotProductBilin R R m.hot)).toAddSubgroup

/-- Tag by reduction from integral data. -/
def tag {L : Type} [NontriviallyNormedField L] [LocalFld L] [IsUltrametricDist L]
    (m : Marker ι L) (B : ℕ) : Tag ι (Word L B) :=
  (m.sig B).toTag

end OAI.ArithmeticGeometry.Langlands.Marker
