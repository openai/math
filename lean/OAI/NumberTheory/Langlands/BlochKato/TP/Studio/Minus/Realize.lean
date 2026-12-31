module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Minus.Factors
public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Multiplier
import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Mellin

/-!
# The annihilator multiplies smooth transforms
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Studio


namespace Minus

open Complex _root_.MeasureTheory Set
open scoped ComplexOrder

open ArithmeticIntersections HurwitzZeta Multiplier

private theorem weak (P : WeakFEPair ℂ) (s : ℂ) : HasMellin P.f_modif s (P.Λ₀ s) :=
  ⟨(P.isStrongFEPair_toStrongFEPair.hasMellin s).1, rfl⟩

variable {U : Set ℝ}

private theorem zeta : Multiplier U (fun z => completedRiemannZeta₀ (1/2+z)) := by
  refine ((ofMellin (weak (hurwitzEvenFEPair 0)) (a := 2) (by norm_num) (1/2)).mul
    (const (2:ℂ)⁻¹)).congr (fun z _ => ?_)
  rw [completedRiemannZeta₀, completedHurwitzZetaEven₀, ofReal_ofNat, add_comm z]
  rfl

private theorem oddMult (t : UnitAddCircle) :
    Multiplier U (fun z => completedHurwitzZetaOdd t (1/2+z)) := by
  refine ((ofMellin (isStrong_hurwitzOddFEPair t).hasMellin (a := 2) (by norm_num) (3/2)).mul
    (const (2:ℂ)⁻¹)).congr (fun z _ => ?_)
  rw [completedHurwitzZetaOdd, ofReal_ofNat, show z+3/2 = 1/2+z+1 by ring]
  rfl

private theorem chi : Multiplier U (fun z => signXi (1/2+z)) := by
  refine ((three (1/2) (1/4)).mul ((three (-1) (-1/2)).mul (Multiplier.sum Finset.univ
    (fun j => (const (chi3 j)).mul (oddMult (ZMod.toAddCircle j)))))).congr (fun z _ => ?_)
  rw [signXi, DirichletCharacter.completedLFunction, ZMod.completedLFunction_def_odd chi3_odd.to_fun]
  push_cast
  rw [show 1/2*z+1/4 = (1/2+z)/2 by ring, show -1*z+-1/2 = -(1/2+z) by ring]

theorem multiplier : Multiplier U annihilator := by
  unfold annihilator xi
  simp only [sq]
  have id : Multiplier U (fun z => 1/2 + z) := (const _).add coord
  exact (((const _).sub (coord.mul coord)).mul
    (((id.mul (id.sub (const _))).mul zeta).add (const _))).mul chi

end Minus

end OAI.NumberTheory.Langlands.BlochKato.TP.Studio
