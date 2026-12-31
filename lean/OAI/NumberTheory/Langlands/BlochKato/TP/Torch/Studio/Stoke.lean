module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Torch.Studio.Flake
public import OAI.NumberTheory.Langlands.BlochKato.TP.Torch.Bill

/-!
# Profile allowance for powers
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Torch

namespace Studio

open Filter MPoly MvPolynomial

variable {μ : Type} {F : GField} {f : Poly μ}

lemma flake_through {a : K} (ha : a ∈ F.subfield) : (flake a).Through F := by
  obtain ⟨a,rfl⟩ := LField.mem_subfield.mp ha
  intro x y h
  dsimp only at h
  rw [flake_eq, flake_eq, ← PinPoint.abv_place, ← PinPoint.abv_place, h]

lemma span_flakes {ι : Type} (s : Finset ι) (a : ι → K) (ha : ∀ i, a i ∈ F.subfield) :
    ∃ p : Pin, 0 ≤ p ∧ p.Through F ∧ ∀ i ∈ s, flake (a i) ≤ p := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨0, le_rfl, Pin.through_zero, by simp⟩
  | @insert i s _ ih =>
    obtain ⟨p,hp,hF,h⟩ := ih
    refine ⟨_, hp.trans le_sup_left, hF.sup (flake_through (ha i)), fun j hj => ?_⟩
    rcases Finset.mem_insert.mp hj with rfl|hj
    · exact le_sup_right
    · exact (h j hj).trans le_sup_left

def Heat (f : Poly μ) (p : Pin) : Prop :=
  ∀ (x : PinPoint) (e), x.abv (f.coeff e) ≤ Real.exp (p x)

lemma heat_exists (hf : overAt F f) : ∃ p, 0 ≤ p ∧ p.Through F ∧ Heat f p := by
  obtain ⟨p,hp,hF,h⟩ := span_flakes f.support _ hf
  refine ⟨p,hp,hF, fun x e => ?_⟩
  by_cases he : f.coeff e = 0
  · rw [he,map_zero]; exact (Real.exp_pos _).le
  · exact (abv_le_flake _ _).trans (Real.exp_le_exp.mpr (h e (mem_support_iff.mpr he) x))

lemma heat_one : Heat (1 : Poly μ) 0 := by
  classical
  intro x e
  rw [coeff_one]
  split <;> simp

lemma Heat.mul {g : Poly μ} {p q} (hf : Heat f p) (hg : Heat g q) :
    Heat (f*g) ((sky f.support.card+p)+q) := by
  classical
  intro x e
  conv_lhs => rw [f.as_sum, Finset.sum_mul, coeff_sum]
  rw [Voice.add_apply, Voice.add_apply, add_assoc]
  have h (i) : x.abv ((monomial i (f.coeff i) * g).coeff e) ≤ Real.exp (p x + q x) := by
    rw [coeff_monomial_mul']
    split
    · rw [map_mul, Real.exp_add]
      exact mul_le_mul (hf _ _) (hg _ _) (x.abv.nonneg _) (Real.exp_pos _).le
    · rw [map_zero]; exact (Real.exp_pos _).le
  by_cases hx : x.rational = noon
  · refine (x.abv.sum_le ..).trans ((Finset.sum_le_sum fun i _ => h i).trans ?_)
    rw [Finset.sum_const, nsmul_eq_mul, sky_arch hx, Real.exp_add (f.support.card : ℝ)]
    exact mul_le_mul_of_nonneg_right (Real.add_one_le_exp _ |>.trans' (by linarith))
      (Real.exp_pos _).le
  · rw [sky_finite hx, zero_add]
    exact finite_sum_le hx _ _ (Real.exp_pos _).le (fun i _ => h i)

def Coal (f : Poly μ) (p : Pin) : Prop := 0 ≤ p ∧ ∀ k : ℕ, Heat (f^k) ((k:ℝ) • p)

lemma coal_exists (hf : overAt F f) : ∃ p : Pin, p.Through F ∧ Coal f p := by
  obtain ⟨p,hp,hF,h⟩ := heat_exists hf
  have hs : 0 ≤ sky f.support.card := smul_nonneg (Nat.cast_nonneg _) Pin.H_nonneg
  refine ⟨_, (sky_through _ _).add hF, add_nonneg hs hp, fun k => ?_⟩
  induction k with
  | zero =>
    rw [pow_zero, Nat.cast_zero, zero_smul]
    exact heat_one
  | succ _ ih =>
    rw [pow_succ', Nat.cast_succ, add_comm _ (1:ℝ), add_smul, one_smul]
    exact h.mul ih

lemma Coal.vapor {n k : ℕ} {C : ℝ} {p : Pin} (h : Coal f p)
    (hk : k ≤ (n.factorial : ℝ) * C) : boundAt n (C • p) 0 (f^k) := by
  intro x e
  apply (h.2 k x e).trans
  rw [cap, Voice.smul_apply, Voice.smul_apply, zero_mul, add_zero,
    Real.exp_le_exp, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right hk (h.1 x)

end Studio
end OAI.NumberTheory.Langlands.BlochKato.TP.Torch
