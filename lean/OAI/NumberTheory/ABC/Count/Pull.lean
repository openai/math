module

public import OAI.NumberTheory.ABC.Count.Statement
public import OAI.NumberTheory.ABC.Witt.Eval

/-! Evaluation and composition for two natural substitutions: pullback by a matrix and
substitution of a power for the first variable. -/

public section
namespace OAI.NumberTheory.ABC.Count
open OAI.NumberTheory.ABC.Witt MvPolynomial

variable {p s : ℕ} [Fact p.Prime] {R A : Type*} [CommRing R] [CommRing A]

theorem waeval_pull [Algebra R A] (x : Fin 2 → W p s A) (c : Matrix (Fin 2) (Fin 2) (W p s R))
    (f : WP (Fin 2) s R) :
    waeval x (pull c f) = waeval ((c.map (W.map (algebraMap R A))).mulVec x) f := by
  rw [pull, algHom_waeval]
  apply waeval_congr
  intro i
  simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, map_sum, map_mul,
    W.algHom_map_C, map_waeval_wx]

theorem waeval_pull_self (x : Fin 2 → W p s R) (c : Matrix (Fin 2) (Fin 2) (W p s R))
    (f : WP (Fin 2) s R) :
    waeval x (pull c f) = waeval (c.mulVec x) f :=
  waeval_pull ..

theorem pull_pull (c c' : Matrix (Fin 2) (Fin 2) (W p s R)) (f : WP (Fin 2) s R) :
    pull c (pull c' f) = pull (c' * c) f := by
  rw [pull, waeval_pull, Matrix.mulVec_mulVec, pull, Matrix.map_mul]
  rfl

@[simp] theorem pull_one (f : WP (Fin 2) s R) : pull (p := p) 1 f = f := by
  rw [pull, Matrix.map_one, Matrix.one_mulVec, waeval_wx]
  · exact map_zero _
  · exact map_one _

theorem waeval_powX [Algebra R A] (x : Fin 2 → W p s A) (e : ℕ) (f : WP (Fin 2) s R) :
    waeval x (powX p e f) = waeval ![x 0 ^ e, x 1] f := by
  rw [powX, algHom_waeval]
  apply waeval_congr
  exact Fin.forall_fin_two.mpr ⟨by simp, by simp⟩

@[simp] theorem powX_one (f : WP (Fin 2) s R) : powX p 1 f = f := by
  rw [powX, pow_one]
  have hx (x : Fin 2 → W p s (WP (Fin 2) s R)) : ![x 0, x 1] = x :=
    funext (Fin.forall_fin_two.mpr ⟨rfl, rfl⟩)
  rw [hx, waeval_wx]

theorem map_pull (g : R →+* A) (c : Matrix (Fin 2) (Fin 2) (W p s R)) (f : WP (Fin 2) s R) :
    map g (pull c f) = pull (c.map (W.map g)) (map g f) := by
  rw [pull, map_waeval, pull]
  apply waeval_congr
  intro i
  simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, map_sum, map_mul,
    map_map_map_C, map_map_wx]

theorem map_powX (g : R →+* A) (e : ℕ) (f : WP (Fin 2) s R) :
    map g (powX p e f) = powX p e (map g f) := by
  rw [powX, map_waeval, powX]
  apply waeval_congr
  exact Fin.forall_fin_two.mpr ⟨by simp, by simp⟩

end OAI.NumberTheory.ABC.Count
