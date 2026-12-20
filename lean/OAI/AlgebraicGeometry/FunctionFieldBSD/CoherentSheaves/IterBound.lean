module

public import OAI.AlgebraicGeometry.FunctionFieldBSD.CoherentSheaves.Polarized
public import OAI.AlgebraicGeometry.FunctionFieldBSD.CoherentSheaves.Bound
public import Mathlib.AlgebraicGeometry.Morphisms.Flat
import OAI.AlgebraicGeometry.FunctionFieldBSD.CoherentSheaves.BoundPush

/-! # Uniform bounds for pushes by iterates -/

public section

open _root_.AlgebraicGeometry CategoryTheory

namespace OAI.NumberTheory.Transcendence.LineBundle.Polarized

variable {X : Scheme.{0}} {L : X.Line}

lemma bound_iter (pol : L.Polarized) (Q : X ⟶ X) [IsFinite Q] [Flat Q]
    {q : ℤ} (e : (Q.lineMap L).Isomorphic (L ^ q)) (hq : 2 ≤ q)
    (f : ℕ → (X ⟶ X)) (f₀ : f 0 = 𝟙 _) (fs : ∀ n, f (n+1) = f n ≫ Q) :
    ∃ C : ℤ, 0 ≤ C ∧ ∀ {M : X.Mod} {b : ℤ}, M.HasBound L b →
      ∀ (n : ℕ) {d : ℤ}, b ≤ q^n * d →
        (M.fwd (f n)).HasBound L (d+C) := by
  obtain ⟨C,hC,t⟩ := bound_push Q pol pol e (by omega)
  refine ⟨2*C, by omega, ?_⟩
  intro M b m n
  induction n with
  | zero =>
    intro d hd
    rw [pow_zero, one_mul] at hd
    rw [f₀]
    exact (m.of_equiv M.fwdId).mono (by omega)
  | succ n ih =>
    intro d hd
    rw [pow_succ, mul_assoc] at hd
    rw [fs, two_mul, ← add_assoc]
    refine ModSh.HasBound.of_equiv (t (ih hd) ?_) (M.fwdComp ..)
    rw [mul_add]
    exact add_le_add_right (mul_le_mul_of_nonneg_right hq hC) _

end OAI.NumberTheory.Transcendence.LineBundle.Polarized
