module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.CoeffGeo
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.CoeffAPI
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Coeff.Designated
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GeoHigh
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.High
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.OneMotive.RealizationMark
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS.BoundedAt
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Fax.Input

/-!
# Marking a coefficient

A `Marking Y` specifies one mark, including its extension with its
coefficient maps and the matrix splitting over ℤ, invariant under
complex conjugation. This interface treats markings both on
split semi-abelian varieties over ℚ (given by everywhere bounded
points with real logarithms), and for extensions by positive twists
used in sample interpolation.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory _root_.Matrix Matrix

namespace BSD

namespace Common.OneMotive

open P4

variable {Y : GS ℚ} [Y.IsSplitSemiAV] {a : Shape} (M : OneMotive Y a)

@[instance_reducible] def primaryι : Y.primary ⟶ M.primary :=
  ⟨M.ι⟩

@[instance_reducible] def primaryπ : M.primary ⟶ Primary.triv a :=
  ⟨M.π⟩

theorem designated :
    Coeff.Designated M.primaryι.hom M.primaryπ.hom where
  split := ⟨M.splitting⟩
  tag := .inl ⟨Y.cof_low, M.cof_low, Coeff.isLow_triv _⟩
  weights := .inl (Coeff.DRWeights.trivial _)

end Common.OneMotive

namespace P4

open Common

structure Marking (Y : Primary) where
  E : Primary
  ι : Y ⟶ E
  π : E ⟶ Primary.unit
  splitting : Matrix.Splitting ι.hom.matrix π.hom.matrix
  invariant : E.obj.conj * splitting.s = splitting.s
  designated : Coeff.Designated ι.hom π.hom
  input (p : Nat.Primes) : Fax.Input π p

namespace Marking

variable {Y : Primary} (B : Marking Y)

abbrev s : Matrix B.E.obj.ι Shape.one ℤ :=
  B.splitting.s

abbrev r : Matrix Y.obj.ι B.E.obj.ι ℤ :=
  B.splitting.r

theorem zero : B.ι ≫ B.π = 0 :=
  CategoryTheory.InducedCategory.hom_ext B.designated.zero

theorem conj_s : B.E.obj.conj * B.s = B.s :=
  B.invariant

private theorem eq_of_eq
    (a b : Matrix Y.obj.ι B.E.obj.ι ℤ)
    (h : a * B.ι.hom.matrix = b * B.ι.hom.matrix)
    (h' : a * B.s = b * B.s) :
    a = b := by
  rw [← Matrix.mul_one a, ← Matrix.mul_one b, ← B.splitting.id]
  rw [Matrix.mul_add, Matrix.mul_add, ← Matrix.mul_assoc, h, Matrix.mul_assoc]
  rw [← Matrix.mul_assoc a, h', Matrix.mul_assoc]

theorem conj_r : Y.obj.conj * B.r = B.r * B.E.obj.conj := by
  apply B.eq_of_eq
  · rw [Matrix.mul_assoc, Matrix.mul_assoc, B.ι.hom.conj, ← Matrix.mul_assoc B.r,
      B.splitting.ri, Matrix.mul_one, Matrix.one_mul]
  · rw [Matrix.mul_assoc, Matrix.mul_assoc, B.conj_s, B.splitting.rs, Matrix.mul_zero]

/-- Betti lift of 1. -/
def lift : B.E.obj.ι → ℤ := B.s.col ()

theorem conj_lift : B.E.obj.conj *ᵥ B.lift = B.lift :=
  congrArg (Matrix.col · ()) B.conj_s

end Marking
end P4
end BSD

end OAI.NumberTheory.BirchSwinnertonDyer
