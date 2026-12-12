module

public import OAI.AlgebraicGeometry.ZilberPink.Availability.Grading
public import OAI.AlgebraicGeometry.ZilberPink.Availability.WeightDiagonal
import OAI.NumberTheory.Transcendence.Groups.RSys.RectField

/-!
# Tensor operations on the grading
-/

@[expose] public section
noncomputable section
namespace OAI.AlgebraicGeometry.ZilberPink.Availability

open OAI.NumberTheory.Transcendence Groups Matrix
open scoped Kronecker
open Function OAI.NumberTheory.Transcendence.PeriodBounds
open MarkedSystems.FormalFlags FlagInterpolation

variable {K : Type} [Field K] [CharZero K]
variable {i j : Type} [Fintype i] [Fintype j] [DecidableEq i] [DecidableEq j]

variable {X g : GL i K} {Y h : GL j K}
variable {p : i → ℤ} {q : j → ℤ} {m n : ℕ}

namespace DiagonalGrading

lemma one : DiagonalGrading (1 : GL i K) 1 (fun _ => 0) := by
  rw [DiagonalGrading, weightedBasisHom_apply, weightDiag_zero]
  simp

lemma sum (hx : DiagonalGrading X g p) (hy : DiagonalGrading Y h q) :
    DiagonalGrading (glSum (X,Y)) (glSum (g,h)) (Sum.elim p q) := by
  unfold DiagonalGrading at *
  rw [weightedBasisHom_apply, weightDiag_sum, ← map_inv, ← map_mul, ← map_mul, hx, hy]
  rfl

lemma tensor (hx : DiagonalGrading X g p) (hy : DiagonalGrading Y h q) :
    DiagonalGrading (glTens (X,Y)) (glTens (g,h)) (fun r => p r.1 + q r.2) := by
  unfold DiagonalGrading at *
  rw [weightedBasisHom_apply, weightDiag_tens, ← map_inv, ← map_mul, ← map_mul, hx, hy]
  rfl

lemma dual (hx : DiagonalGrading X g p) :
    DiagonalGrading (glDual X) (glDual g) (-p) := by
  unfold DiagonalGrading at *
  rw [weightedBasisHom_apply, weightDiag_dual, ← map_inv, ← map_mul, ← map_mul, hx]
  rfl

end DiagonalGrading

namespace Casts

lemma one : Casts (1 : GL i K) 0 :=
  ⟨_,_,DiagonalGrading.one,fun _ => by omega⟩

lemma sum (hx : Casts X m) (hy : Casts Y n) : Casts (glSum (X,Y)) (max m n) := by
  obtain ⟨_,_,hx,s⟩ := hx.mono (le_max_left _ n)
  obtain ⟨_,_,hy,t⟩ := hy.mono (le_max_right m _)
  refine ⟨_,_,hx.sum hy,?_⟩
  rintro (r|r)
  · exact s r
  · exact t r

lemma tensor (hx : Casts X m) (hy : Casts Y n) : Casts (glTens (X,Y)) (m+n) := by
  obtain ⟨_,_,hx,s⟩ := hx
  obtain ⟨_,_,hy,t⟩ := hy
  exact ⟨_,_,hx.tensor hy, fun r => by have := s r.1; have := t r.2; omega⟩

lemma dual (hx : Casts X m) : Casts (glDual X) m := by
  obtain ⟨_,_,hx,s⟩ := hx
  exact ⟨_,_,hx.dual, fun r => by rw [Pi.neg_apply]; have := s r; omega⟩

lemma of_surj (hx : Casts X m) {f : Matrix j i K} (e : f * X.val = Y.val * f)
    (hs : Surjective f.mulVec) : Casts Y m :=
  (hx.dual.of_inj (msq_dual e) (minj_transpose.mpr hs)).dual

lemma read_sum (hx : Casts X m) (hy : Casts Y n) :
    quiescent (glSum (X,Y)) = ModuleFlag.plus (quiescent X) (quiescent Y) := by
  obtain ⟨_,_,hx,_⟩ := hx
  obtain ⟨_,_,hy,_⟩ := hy
  rw [(hx.sum hy).read, hx.read, hy.read, FlagGeneration.plus_framed]

lemma read_tensor (hx : Casts X m) (hy : Casts Y n) :
    quiescent (glTens (X,Y)) = ModuleFlag.tensor (quiescent X) (quiescent Y) := by
  obtain ⟨_,_,hx,_⟩ := hx
  obtain ⟨_,_,hy,_⟩ := hy
  rw [(hx.tensor hy).read, hx.read, hy.read, FlagGeneration.tensor_framed]

lemma read_dual (hx : Casts X m) :
    quiescent (glDual X) = FlagGeneration.dualF (quiescent X) := by
  obtain ⟨_,_,hx,_⟩ := hx
  rw [hx.dual.read, hx.read, FlagGeneration.dual_framed]

end Casts

lemma quiescent_one :
    quiescent (1 : GL i K) = ModuleFlag.jump 0 := by
  rw [DiagonalGrading.one.read, FlagGeneration.jump_framed]
  rfl

end OAI.AlgebraicGeometry.ZilberPink.Availability
