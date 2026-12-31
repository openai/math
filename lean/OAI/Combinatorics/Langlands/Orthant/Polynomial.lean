module

public import OAI.Combinatorics.Langlands.Orthant.Basic
public import Mathlib.Algebra.Module.LinearMap.Polynomial
import Mathlib.Analysis.Complex.Polynomial.Basic

/-! # Testing recurrence by polynomial annihilators. -/

@[expose] public section
noncomputable section
namespace OAI.Combinatorics.Langlands.Orthant

variable {ι V : Type*} [AddCommGroup V] [Module ℂ V]

open Polynomial

theorem rec_of_aeval {i : ι} {R : Set ℂ} (T : Module.End ℂ V)
    (F : (ι → ℤ) → V →ₗ[ℂ] ℂ) (hT : ∀ x w, F x (T w) = F (x + step i) w)
    {p : ℂ[X]} (hp : p ≠ 0) (hr : ∀ a, p.IsRoot a → a ∈ R) (v : V)
    (he : Tail i fun x => F x (aeval T p v)) : Rec i R fun x => F x v := by
  have halg (c : ℂ) (w : V) : (algebraMap ℂ (Module.End ℂ V) c) w = c • w := rfl
  induction hdeg : p.natDegree generalizing p v with
  | zero =>
    obtain ⟨c, rfl⟩ : ∃ c, p = C c := ⟨_, eq_C_of_natDegree_eq_zero hdeg⟩
    have hc : c ≠ 0 := fun h => hp (by rw [h, map_zero])
    rw [aeval_C, halg] at he
    obtain ⟨N, hN⟩ := he
    exact .tail ⟨N, fun x hx => by simpa [hc] using hN x hx⟩
  | succ n ih =>
    have hpos : 0 < p.degree := natDegree_pos_iff_degree_pos.mp (by omega)
    obtain ⟨a, ha⟩ := IsAlgClosed.exists_root p hpos.ne'
    apply Rec.step (hr a ha)
    obtain ⟨q, rfl⟩ := dvd_iff_isRoot.mpr ha
    have hq := (mul_ne_zero_iff.mp hp).2
    rw [natDegree_mul (mul_ne_zero_iff.mp hp).1 hq, natDegree_X_sub_C] at hdeg
    rw [mul_comm, map_mul, map_sub, aeval_C, aeval_X, Module.End.mul_apply,
      LinearMap.sub_apply, halg] at he
    have ha' : ∀ b, q.IsRoot b → b ∈ R := by
      intro b hb
      apply hr
      rw [IsRoot, eval_mul, hb, mul_zero]
    convert ih hq ha' _ he (by omega) using 1
    funext x
    simp only [diff, map_sub, map_smul, hT, smul_eq_mul]

end OAI.Combinatorics.Langlands.Orthant
