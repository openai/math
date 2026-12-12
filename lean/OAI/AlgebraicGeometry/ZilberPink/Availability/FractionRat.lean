module

public import OAI.AlgebraicGeometry.ZilberPink.Availability.Width
public import OAI.AlgebraicGeometry.ZilberPink.Availability.FractionalIsomorphism
import OAI.AlgebraicGeometry.ZilberPink.Availability.CaseScalar
import Mathlib.LinearAlgebra.Matrix.Integer

/-! Measurement on ordinary rational matrices. -/

@[expose] public section
noncomputable section
namespace OAI.AlgebraicGeometry.ZilberPink.Availability

open OAI.NumberTheory.Transcendence Groups
open Nonstandard Grid

variable [M : World] [Arith M] [BandRules M]

open Matrix ValuedLattice

section
variable {i j : Type} [Fintype i] [Fintype j]

private lemma realize (f : Matrix j i ℚ) :
    ∃ (n : ℕ) (g : Matrix j i (★ℤ)), n ≠ 0 ∧
    g.map zReal = n • f.map (Rat.castHom _) ∧
    Numer (f.map (Rat.castHom _)) (g.map (algebraMap (★ℤ) (★ℤ_[2]))) := by
  have aux (R : Type) [Field R] [CharZero R] (a b) :
      (f.num a b : R) = f.den • (f a b : R) := by
    rw [nsmul_eq_mul,mul_comm]
    exact_mod_cast (div_eq_iff (by exact_mod_cast f.den_ne_zero)).mp (f.num_div_den a b)
  refine ⟨f.den, f.num.map (Int.castRingHom _), f.den_ne_zero,?_,f.den,f.den_ne_zero,?_⟩
  · ext a b
    change zReal ↑(f.num a b) = _
    rw [map_intCast]; exact aux _ _ _
  · ext a b
    change dyMap (algebraMap (★ℤ) (★ℤ_[2]) ↑(f.num a b)) = _
    rw [map_intCast,map_intCast]; exact aux _ _ _

end

variable {k β : ★ℝ} {v n m : ℕ} {N : ℕ → ℕ} {J K : Band}
variable {b : ValuedLattice (sLog k)}

variable {i j t : Type} [DecidableEq i] [Fintype i] [FrameIx i]
  [DecidableEq j] [Fintype j] [FrameIx j]
  [DecidableEq t] [Fintype t] [FrameIx t]
variable {X : Case i} {Y : Case j} {Z : Case t}
open ValuedLattice Matrix

variable {f : Matrix j i ℚ}

lemma BandSelector.arr_rat (d : BandSelector k β v N b) (w : Valid k J)
    (a : X.Good k) (c : Y.Good k) (h : X.Carries k Y (f.map (Rat.castHom _))) :
    qpush (f.map (Rat.castHom _)) (d.run J X) ≤ d.run J Y := by
  have := d.giant
  obtain ⟨n,g,_,e,t⟩ := realize f
  rw [t.push, Band.pMap_int,push_le]
  apply d.arr w a c
  rw [e,← Nat.cast_smul_eq_nsmul (★ℝ)]
  exact h.smul _ ((Limited.natCast n).abs.subpower d.huge)

namespace Measure
variable (d : Measure k β v N b)

lemma into_rat (w : Wide k (N m) J) (a : X.Costs k m) (c : Y.Costs k m)
    (h : X.Into k β Y (f.map (Rat.castHom _))) :
    qpull (f.map (Rat.castHom _)) (d.run J Y) = d.run J X := by
  have := d.giant; have := d.swell_giant
  obtain ⟨n,g,p,e,t⟩ := realize f
  rw [t.pull,Band.pMap_int]
  exact d.into w a c (e.symm ▸ h.nat d.gap p)

lemma onto_rat (w : Wide k (N m) J) (a : X.Costs k m) (c : Y.Costs k m)
    (h : X.Onto k β Y (f.map (Rat.castHom _))) :
    qpush (f.map (Rat.castHom _)) (d.run J X) = d.run J Y := by
  have := d.giant; have := d.swell_giant
  obtain ⟨n,g,p,e,t⟩ := realize f
  rw [t.push,Band.pMap_int]
  exact d.onto w a c (e.symm ▸ h.nat d.gap p)

end Measure
end OAI.AlgebraicGeometry.ZilberPink.Availability
