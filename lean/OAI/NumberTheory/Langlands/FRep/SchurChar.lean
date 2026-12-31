module

public import OAI.NumberTheory.Langlands.FRep.SchurTrace
public import OAI.LinearAlgebra.Langlands.PermutationCycles
public import Mathlib.Algebra.MvPolynomial.Eval
import OAI.LinearAlgebra.Langlands.PermCycles.Trace


/-!
## Character of a Schur operation in characteristic zero
-/

@[expose] public noncomputable section

set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.FRep

open LinearAlgebra.Langlands

open _root_.Equiv (Perm)
open MvPolynomial

variable {n : ℕ} (s : Perm (Fin n) → ℤ)

/-- A universal polynomial computing the Schur character from power traces.
Variable 0 not needed. -/
def schurPoly : MvPolynomial ℕ ℚ :=
  ∑ σ, C ((SchurTrace.projector s).coeff σ) *
    ∏ j, X ((exists_permCycles σ).choose_spec.choose j)

variable {k : Type} [Field k] [CharZero k] {G : Type*} [Group G]
  (X : FRep k G) (g : G)

theorem char_schur' {t : ℕ → k} (h : ∀ j : ℕ, 0 < j → t j = X.char (g ^ j)) :
    (X.schur s).char g = eval₂Hom (Rat.castHom k) t (schurPoly s) := by
  rw [SchurTrace.char_schur, schurPoly, map_sum]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [map_mul, eval₂Hom_C, map_prod]
  have c := (exists_permCycles σ).choose_spec.choose_spec.choose_spec
  refine congrArg (_ * ·) ?_
  trans ∏ j, LinearMap.trace k _ (X.ρ g ^ (exists_permCycles σ).choose_spec.choose j)
  · exact c.trace_const (X.ρ g)
  · refine Finset.prod_congr rfl fun j _ => ?_
    rw [eval₂Hom_X', h _ (c.pos j), ← map_pow]
    rfl

theorem char_schur :
    (X.schur s).char g =
      eval₂Hom (Rat.castHom k) (fun j => X.char (g ^ j)) (schurPoly s) :=
  X.char_schur' s g (fun _ _ => rfl)

theorem Class.char_schur (x : Class k G) :
    (x.schur s).char g =
      eval₂Hom (Rat.castHom k) (fun j => x.char (g ^ j)) (schurPoly s) := by
  cases x
  simp only [← cl_schur, char_cl, FRep.char_schur]

end OAI.NumberTheory.Langlands.FRep
