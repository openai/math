module

public import OAI.ArithmeticGeometry.Langlands.Word.Red

/-!
# Cold line / hot row raw thermal marker

Labels a pair of vectors in a finite-dimensional module over a local field.
Positive slope for read-out on the quotient (`hot` covector), negative on the
line (`cold` vector). These are actual vectors, not projective tags, since it
helps to speak of exact equality of the markings.

Application: P8 arithmetic comparison (Annuli, Local, Probe); P9 calibration.
-/

@[expose] public section

noncomputable section

namespace OAI.ArithmeticGeometry.Langlands

/-- Raw (basis-dependent) marker. -/
@[ext]
structure Marker (ι L : Type) where
  cold : ι → L
  hot : ι → L

namespace Marker

open NumberTheory.Langlands

variable {ι L : Type}

variable [Fintype ι]

/-- Pair incidence, both directions. -/
structure Cross [Semiring L] (m m' : Marker ι L) : Prop where
  dot : m.hot ⬝ᵥ m'.cold = 0
  rev : m'.hot ⬝ᵥ m.cold = 0

theorem Cross.symm [Semiring L] {m m' : Marker ι L} (h : m.Cross m') : m'.Cross m :=
  ⟨h.rev, h.dot⟩

variable [NontriviallyNormedField L]

/-- Opposite primitive vector and row, orthogonal. -/
structure Valid (m : Marker ι L) : Prop where
  cold_unit : ‖m.cold‖ = 1
  hot_unit : ‖m.hot‖ = 1
  dot : m.hot ⬝ᵥ m.cold = 0

theorem Valid.cross {m : Marker ι L} (h : m.Valid) : m.Cross m := ⟨h.dot, h.dot⟩


variable [LocalFld L] [IsUltrametricDist L]

/-- Signature at word length B. -/
def sig (m : Marker ι L) (B : ℕ) : Marker ι (Word L B) :=
  ⟨Word.redVec B m.cold, Word.redVec B m.hot⟩

end Marker
end OAI.ArithmeticGeometry.Langlands
