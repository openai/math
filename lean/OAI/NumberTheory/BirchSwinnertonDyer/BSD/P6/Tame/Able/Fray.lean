module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Tame.Able.Shift

/-!
# Uniformly small tails
-/

set_option autoImplicit false

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Tame.Able

open Common CategoryTheory
open Filter hiding principal

open Sch Cartier EC.Capstan
open scoped LocalNorm

attribute [local instance] integral_curve proper_curve smooth_dim_curve

variable {E : EC ℚ} {q : Nat.Primes} {C : E.Capstan q}

variable {δ : ℝ}

/-- Agreement up to a relative error of norm at most δ. -/
def Match (δ : ℝ) (x y : Pool q) : Prop :=
  ∃ t : Pool q, ‖t-1‖ ≤ δ ∧ x = y * t

namespace Match

variable {x y a b : Pool q}

lemma refl (hδ : 0 ≤ δ) : Match δ x x := ⟨1, by simpa, (mul_one _).symm⟩


open IsUltrametricDist

private lemma unit {t : Pool q} (hδ : δ < 1) (h : ‖t - 1‖ ≤ δ) : ‖t‖ = 1 := by
  have h₁ := norm_add_le_max (t-1) 1
  have h₂ := norm_add_le_max (-(t-1)) t
  rw [sub_add_cancel,norm_one] at h₁
  rw [norm_neg,show -(t-1)+t = 1 by ring,norm_one] at h₂
  exact (h₁.trans (max_le (h.trans hδ.le) le_rfl)).antisymm
    ((le_max_iff.mp h₂).resolve_left (not_le.mpr (h.trans_lt hδ)))

lemma mul (hδ : δ < 1) (h : Match δ x y) (k : Match δ a b) :
    Match δ (x*a) (y*b) := by
  obtain ⟨t,ht,rfl⟩ := h
  obtain ⟨s,hs,rfl⟩ := k
  refine ⟨t*s, ?_, mul_mul_mul_comm ..⟩
  rw [show t*s - 1 = t*(s-1)+(t-1) by ring]
  refine (norm_add_le_max ..).trans (max_le ?_ ht)
  rwa [norm_mul,unit hδ ht,one_mul]

lemma inv (hδ : δ < 1) (h : Match δ x y) : Match δ x⁻¹ y⁻¹ := by
  obtain ⟨t,ht,rfl⟩ := h
  refine ⟨t⁻¹, ?_, mul_inv ..⟩
  have nt := norm_ne_zero_iff.mp ((unit hδ ht).trans_ne one_ne_zero)
  rwa [show t⁻¹-1 = -(t-1)/t by field_simp;ring,norm_div,norm_neg,unit hδ ht,div_one]


lemma zpow (hδ₀ : 0 ≤ δ) (hδ : δ < 1) (h : Match δ x y) (n : ℤ) :
    Match δ (x^n) (y^n) := by
  have H (m : ℕ) : Match δ (x^m) (y^m) := by
    induction m with
    | zero => simp only [pow_zero]; exact .refl hδ₀
    | succ m ih => simpa [pow_succ] using mul hδ ih h
  rcases n with n|n
  · simpa using H n
  · rw [zpow_negSucc,zpow_negSucc]; exact inv hδ (H _)

lemma prod (hδ₀ : 0 ≤ δ) (hδ : δ < 1) {ι : Type} (s : Finset ι)
    {f g : ι → Pool q} (h : ∀ i ∈ s, Match δ (f i) (g i)) :
    Match δ (∏ i ∈ s, f i) (∏ i ∈ s, g i) := by
  classical
  induction s using Finset.induction with
  | empty => rw [Finset.prod_empty,Finset.prod_empty]; exact .refl hδ₀
  | insert i s hi ih =>
    rw [Finset.prod_insert hi,Finset.prod_insert hi]
    exact mul hδ (h i (by simp)) (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

lemma one : Match δ x 1 ↔ ‖x - 1‖ ≤ δ := by simp [Match]

lemma error (hδ : δ < 1) (h : Match δ x y) : ‖y - x‖ ≤ δ * ‖x‖ := by
  obtain ⟨t,ht,rfl⟩ := h
  rw [norm_sub_rev, show y*t-y = (t-1)*y by ring, norm_mul,norm_mul,unit hδ ht,mul_one]
  gcongr

end Match

def hem (Q : Pool q) (N : ℕ) (u : Pool q) : Pool q :=
  ∏ i ∈ Finset.range N, (1-Q^i*u)

def fringe (Q : Pool q) (N : ℕ) (u : Pool q) : Pool q :=
  hem Q N u * hem Q N (Q*u⁻¹)

variable (C)

lemma veil_small (hδ : δ < 1) (u : Pool q) (hu : ‖u‖ ≤ δ) :
    ‖veil C.q u - 1‖ ≤ δ := by
  refine isClosed_le (f := fun x => ‖x-1‖) (g := fun _ => δ) (by fun_prop)
    continuous_const |>.mem_of_tendsto (hasProd C.small u).tendsto_prod_nat
      (Eventually.of_forall fun n => ?_)
  have h (i : ℕ) : Match δ (1-C.q^i*u) 1 := by
    rw [Match.one,show 1-C.q^i*u-1 = -(C.q^i*u) by ring,norm_neg,norm_mul,norm_pow]
    calc _ ≤ 1 * ‖u‖ :=
            mul_le_mul_of_nonneg_right (pow_le_one₀ (norm_nonneg _) C.small.le) (norm_nonneg _)
         _ ≤ δ := by simpa
  have := Match.prod ((norm_nonneg _).trans hu) hδ (Finset.range n) (fun i _ => h i)
  rw [Finset.prod_const_one, Match.one] at this
  exact this

lemma veil_tail (u : Pool q) (N : ℕ) :
    veil C.q u = hem C.q N u * veil C.q (C.q^N * u) := by
  induction N with
  | zero => simp [hem]
  | succ N ih =>
    unfold hem at *
    rw [ih,veil_step C (C.q^N * u),Finset.prod_range_succ,pow_succ',mul_assoc C.q,
      ←mul_assoc]

lemma hem_ev (hδ₀ : 0 < δ) (hδ : δ < 1) (B : ℝ) :
    ∀ᶠ N in atTop, ∀ u : Pool q, ‖u‖ ≤ B → Match δ (veil C.q u) (hem C.q N u) := by
  have h : Tendsto (fun n : ℕ => ‖C.q‖^n * B) atTop (nhds 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg _) C.small).mul_const B
  filter_upwards [h.eventually (ge_mem_nhds hδ₀)] with N hN u hu
  refine ⟨_,veil_small C hδ _ ?_,veil_tail C u N⟩
  rw [norm_mul,norm_pow]
  exact (mul_le_mul_of_nonneg_left hu (by positivity)).trans hN

/-- Uniform relative precision on a fundamental annulus. -/
lemma fringe_ev (hδ₀ : 0 < δ) (hδ : δ < 1) (v : Pool q) :
    ∀ᶠ N in atTop, ∀ u : Pool q, ‖C.q‖ ≤ ‖u‖ → ‖u‖ ≤ 1 →
      Match δ (fan C.q (u/v)) (fringe C.q N (u/v)) := by
  filter_upwards [hem_ev C hδ₀ hδ (1/‖v‖),hem_ev C hδ₀ hδ ‖v‖] with N a b u hu h
  refine Match.mul hδ (a _ ?_) (b _ ?_)
  · rw [norm_div]; gcongr
  · rw [inv_div,norm_mul,norm_div,←mul_div_assoc,
      div_le_iff₀ ((norm_pos_iff.mpr C.q_ne).trans_le hu),mul_comm]
    gcongr

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Tame.Able
