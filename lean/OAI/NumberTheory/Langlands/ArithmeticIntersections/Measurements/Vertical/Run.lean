module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.ReserveAPI
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.Kit.KitLive

/-!
# Evaluating polynomial schedules
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical

open Oscillator OC Literal Filter

variable {p : ℕ} [Fact p.Prime] {N L L' : Type}

variable {s : Scale} {X H : Type} {K : Kit s p N L} {t : ℝ}
variable (z : X → Signal p L) (P : Poly p (X ⊕ H)) (u : H → QpBar p)

lemma run_live (hz : ∀ j, K.Live t (z j)) :
    K.Live t (run z P u) := by
  unfold run
  induction P using MvPolynomial.induction_on with
  | C a => rw [MvPolynomial.aeval_C]; exact Kit.live_C _
  | add A B h h' => rw [map_add]; exact h.add h'
  | mul_X A j h =>
    rw [map_mul,MvPolynomial.aeval_X]
    apply h.mul
    cases j with
    | inl _ => exact hz _
    | inr _ => exact Kit.live_C _

lemma run_eq (l : L) :
    run z P u l =
      MvPolynomial.bind₁ (fun j => z j l)
        (MvPolynomial.aeval (Sum.elim MvPolynomial.X (MvPolynomial.C ∘ u)) P) := by
  unfold run
  induction P using MvPolynomial.induction_on with
  | C a =>
    rw [MvPolynomial.aeval_C, MvPolynomial.aeval_C, AlgHom.commutes]
    rfl
  | add A B h h' => rw [map_add, map_add, map_add, Pi.add_apply, h,h']
  | mul_X A j h =>
    rw [map_mul, map_mul, map_mul, MvPolynomial.aeval_X, MvPolynomial.aeval_X,
      Pi.mul_apply,h]
    congr 1
    cases j with
    | inl j => exact (MvPolynomial.bind₁_X_right (fun j => z j l) j).symm
    | inr j => exact (MvPolynomial.bind₁_C_right (fun j => z j l) (u j)).symm

lemma run_pull (f : L' → L) : run (fun j => z j ∘ f) P u = run z P u ∘ f := by
  funext l
  rw [run_eq, Function.comp_apply, run_eq]
  rfl

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical
