module

public import OAI.AlgebraicGeometry.Langlands.Betti.Blade.Bands
public import Mathlib.LinearAlgebra.Determinant

/-!
Top blade and its determinant transformation.
-/

@[expose] public section
noncomputable section
namespace OAI.AlgebraicGeometry.Langlands.Betti

namespace Blade
open scoped ComplexConjugate
variable {n : ℕ}

def full (n : ℕ) : Word n := fun _ => .v

lemma p_full : (full n).p = n := by simp [Word.p, full, Letter.p]
lemma q_full : (full n).q = n := by simp [Word.q, full, Letter.q]

lemma eq_full (w : Word n) (h : w.p + w.q = 2*n) : w = full n := by
  induction n with
  | zero => exact Subsingleton.elim ..
  | succ n ih =>
    obtain ⟨l,w,rfl⟩ := cons_exists w
    rw [p_cons, q_cons] at h
    have hp := w.p_le
    have hq := w.q_le
    have hl : l = .v := by
      cases l <;> simp [Letter.p, Letter.q] at h ⊢ <;> omega
    subst l
    simp only [Letter.p, Letter.q] at h
    rw [ih w (by omega)]
    funext i
    cases i using Fin.cases <;> simp [cons, full]

/-- Standard volume blade. -/
def volumeBlade (n : ℕ) : Blade n := word (full n)

/-- Pull out the top coefficient, with respect to `volumeBlade`. -/
def top : Blade n →ₗ[ℂ] ℂ := coeff (full n)

lemma top_word (w : Word n) :
    top (word w) = if full n = w then 1 else 0 :=
  coeff_word ..

lemma top_volumeBlade (n : ℕ) : top (volumeBlade n) = 1 := by
  simp [volumeBlade, top_word]

lemma top_paint (f : ℕ → ℕ → ℂ) (a : Blade n) :
    top (paint f a) = f n n * top a := by
  rw [top, coeff_paint, p_full, q_full]

lemma top_zero {P : ℕ → ℕ → Prop} {a : Blade n} (ha : a ∈ band n P)
    (h : ¬ P n n) : top a = 0 :=
  ha (full n) (by rwa [p_full, q_full])

lemma paint_top (a : Blade n) :
    paint (fun p q => if p+q=2*n then 1 else 0) a =
      top a • volumeBlade n := by
  apply ext
  intro w
  rw [coeff_paint, map_smul, volumeBlade, coeff_word]
  by_cases h : w = full n
  · subst w
    simp [top, p_full, q_full, two_mul]
  · rw [ite_eq_right h, ite_eq_right (mt (eq_full w) h), zero_mul, smul_zero]

lemma of_grade_top {a : Blade n} (ha : a ∈ band n (fun p q => p+q=2*n)) :
    a = top a • volumeBlade n := by
  rw [← paint_top, paint_eq_of_mem_band (r := 1) ha (fun _ _ h => ite_eq_left h), one_smul]

lemma cc_volumeBlade : cc (volumeBlade n) = volumeBlade n :=
  cc_word _

lemma top_cc (a : Blade n) : top (cc a) = conj (top a) := by
  have e := paint_top (cc a)
  rw [paint_cc] at e
  have h : (fun p q => conj (if q+p=2*n then (1 : ℂ) else 0)) =
      (fun p q => if p+q=2*n then 1 else 0) := by
    funext p q
    rw [Nat.add_comm q p]
    split <;> simp
  rw [h, paint_top, cc_smul, cc_volumeBlade] at e
  simpa [top_volumeBlade] using congrArg top e.symm

/-! ### Products of covectors -/

def wedge (k : ℕ) : Cot n [⋀^Fin k]→ₗ[ℂ] Blade n :=
  ExteriorAlgebra.ιMulti ℂ k

lemma wedge_zero (u : Fin 0 → Cot n) : wedge 0 u = 1 :=
  ExteriorAlgebra.ιMulti_zero_apply ..

lemma wedge_succ {k} (u : Fin (k+1) → Cot n) :
    wedge (k+1) u = cov (u 0) * wedge k (Fin.tail u) :=
  ExteriorAlgebra.ιMulti_succ_apply ..

lemma wedge_cons {k} (u : Cot n) (v : Fin k → Cot n) :
    wedge (k+1) (Fin.cons u v) = cov u * wedge k v := by
  simp [wedge_succ]

lemma wedge_mem {k} (u : Fin k → Cot n) :
    wedge k u ∈ band n (fun p q => p+q=k) := by
  induction k with
  | zero => rw [wedge_zero]; exact one_mem_band rfl
  | succ k ih =>
    rw [wedge_succ]
    have h : cov (u 0) ∈ band n (fun p q => p+q=1) := cov_mem_band rfl rfl _
    exact mul_mem_band h (ih _) (by intros; omega)

lemma along_wedge {m} (L : Cot n →ₗ[ℂ] Cot m) {k} (u : Fin k → Cot n) :
    along L (wedge k u) = wedge k (L ∘ u) :=
  ExteriorAlgebra.map_apply_ιMulti ..

@[elab_as_elim]
lemma induction_wedge {P : Blade n → Prop} (w : ∀ k u, P (wedge k u))
    (add : ∀ a b, P a → P b → P (a+b))
    (smul : ∀ (r : ℂ) a, P a → P (r • a)) (a : Blade n) : P a := by
  suffices h : ∀ b, (∀ k u, P (b * wedge k u)) → P (b*a) by
    simpa using h 1 (fun k u => by rw [one_mul]; exact w ..)
  induction a using induction with
  | one =>
    intro b hb
    rw [← wedge_zero (n := n) Fin.elim0]
    exact hb ..
  | add _ _ h g =>
    intro b hb
    rw [mul_add]
    exact add _ _ (h b hb) (g b hb)
  | smul _ _ h =>
    intro b hb
    rw [mul_smul_comm]
    exact smul _ _ (h b hb)
  | cov _ _ h =>
    intro b hb
    rw [← mul_assoc]
    refine h _ (fun k u => ?_)
    rw [mul_assoc, ← wedge_cons]
    exact hb ..

/-! ### Determinant -/

open Module

lemma cot_finrank (n : ℕ) : finrank ℂ (Cot n) = 2*n := by
  rw [← Cot.iso.finrank_eq, finrank_prod, two_mul]
  simp [V]

lemma top_along (L : Cot n →ₗ[ℂ] Cot n) (a : Blade n) :
    top (along L a) = L.det * top a := by
  induction a using induction_wedge with
  | add _ _ h g => simp only [map_add, h, g, mul_add]
  | smul _ _ h => simp only [map_smul, h, mul_smul_comm]
  | w k u =>
    rw [along_wedge]
    by_cases hk : n+n=k
    · let : Module.Finite ℂ (Cot n) := Module.Finite.equiv Cot.iso
      let e := Module.finBasisOfFinrankEq ℂ (Cot n)
        (show finrank ℂ (Cot n) = k by rw [cot_finrank, two_mul, hk])
      let g := top.compAlternatingMap (wedge (n := n) k)
      change g (L ∘ u) = L.det * g u
      rw [AlternatingMap.eq_smul_basis_det e g,
        AlternatingMap.smul_apply, AlternatingMap.smul_apply, Basis.det_comp]
      exact (mul_left_comm ..)
    · rw [top_zero (wedge_mem _) hk, top_zero (wedge_mem _) hk, mul_zero]

end Blade
end OAI.AlgebraicGeometry.Langlands.Betti
