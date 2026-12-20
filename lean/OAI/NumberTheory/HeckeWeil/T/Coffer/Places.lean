module
public import OAI.NumberTheory.Transcendence.Arith.Place.Product

@[expose] public noncomputable section
namespace OAI.NumberTheory.Transcendence.Schanuel.TensorHeight.PlaceGrid

open Arith NumberField
open scoped Classical

variable {K : Type} [Field K] [NumberField K]

lemma product_ineq (s : Finset (Place K)) (hs : ∀ σ, Place.inf σ ∈ s)
    (x : K) (hx : IsIntegral ℤ x) :
    0 ≤ ∑ v ∈ s, v.weight * Real.log (v.abv x) := by
  by_cases h : x = 0
  · simp [h]
  let f (v : Place K) := v.weight * Real.log (v.abv x)
  have hf : Function.HasFiniteSupport f := by
    refine (Place.hasFiniteMulSupport h).subset ?_
    exact fun v hv (e : v.abv x = 1) => hv (by simp [f, e])
  rw [← Place.product_formula x]
  apply le_trans (finsum_eq_sum_of_support_subset (f := f)
    (s := s ∪ hf.toFinset) (by
      intro v hv
      exact Finset.mem_union_right _ (hf.mem_toFinset.mpr hv))).le
  change (∑ v ∈ _, f v) ≤ ∑ v ∈ s, f v
  rw [← neg_le_neg_iff, ← Finset.sum_neg_distrib, ← Finset.sum_neg_distrib]
  apply Finset.sum_le_sum_of_subset_of_nonneg Finset.subset_union_left
  rintro (_ | v) _ hv
  · exact (hv (hs _)).elim
  · exact neg_nonneg.mpr <| mul_nonpos_of_nonneg_of_nonpos (Place.weight_pos _).le
      (Real.log_nonpos (v.abv.nonneg _) (v.abv_le_one ⟨x, hx⟩))

/-- Ambient finite set of places (ports) — instanced locally during a proof. -/
class Ports (K : Type) [Field K] [NumberField K] where
  tests : Finset (Place K)
  arch : ∀ σ, Place.inf σ ∈ tests

variable [Ports K]

/-- Current set of places. -/
def ports (K : Type) [Field K] [NumberField K] [Ports K] : Finset (Place K) :=
  @Ports.tests K _ ‹NumberField K› _

lemma mem_ports (σ : InfinitePlace K) : Place.inf σ ∈ ports K :=
  @Ports.arch K _ _ _ σ

variable (K)

/-- Its nonarchimedean places. -/
abbrev FinPorts := {v : FinPlace K // Place.fin v ∈ ports K}

instance : Fintype (FinPorts K) :=
  ((ports K).finite_toSet.preimage Place.fin_injective.injOn).fintype

/-- The ports presented as finite and infinite. -/
abbrev Till := FinPorts K ⊕ InfinitePlace K

variable {K}

/-- Sum to finite-set indexing. -/
def listed : Till K ≃ ↥(ports K) where
  toFun
    | .inl v => ⟨_, v.property⟩
    | .inr σ => ⟨_, mem_ports σ⟩
  invFun
    | ⟨.fin v, hv⟩ => .inl ⟨v, hv⟩
    | ⟨.inf σ, _⟩ => .inr σ
  left_inv := by rintro (_ | _) <;> rfl
  right_inv := by rintro ⟨(_ | _), _⟩ <;> rfl

/-- Product formula weight. -/
def toll (t : Till K) : ℝ := (listed t).val.weight

lemma toll_pos (t : Till K) : 0 < toll t := Place.weight_pos _

lemma total_pos : 0 < ∑ t : Till K, toll t :=
  Finset.sum_pos (fun _ _ => toll_pos _) Finset.univ_nonempty

/-- Weighted mean. -/
def tax (u : Till K → ℝ) : ℝ := (∑ t, toll t * u t) / ∑ t : Till K, toll t

theorem tax_const (x : ℝ) : tax (K := K) (fun _ => x) = x := by
  rw [tax, ← Finset.sum_mul, mul_comm, mul_div_cancel_right₀ x total_pos.ne']

theorem tax_add (u v : Till K → ℝ) :
    tax (fun t => u t + v t) = tax u + tax v := by
  simp only [tax, mul_add, Finset.sum_add_distrib, add_div]

theorem tax_scale (c : ℝ) (u : Till K → ℝ) :
    tax (fun t => c * u t) = c * tax u := by
  simp only [tax, mul_left_comm _ c, ← Finset.mul_sum, mul_div_assoc]

theorem tax_neg_iff (u : Till K → ℝ) :
    tax u < 0 ↔ ∑ t, toll t * u t < 0 := by
  rw [tax, div_lt_iff₀ total_pos, zero_mul]

/-- Size bound at finite place. -/
def Small (v : FinPorts K) (a : ℝ) (x : K) : Prop :=
  v.val.abv x ≤ (2 : ℝ) ^ a

lemma exit_zero (u : Till K → ℝ) (x : K) (hi : IsIntegral ℤ x)
    (hu : tax u < 0)
    (ha : ∀ σ : InfinitePlace K, ‖σ.embedding x‖ ≤ (2 : ℝ) ^ (u (.inr σ)))
    (hd : ∀ v : FinPorts K, Small v (u (.inl v)) x) : x = 0 := by
  by_contra hx
  have h := product_ineq (ports K) mem_ports x hi
  have neg := mul_neg_of_neg_of_pos ((tax_neg_iff u).mp hu)
    (Real.log_pos (show (1 : ℝ) < 2 by norm_num))
  rw [← Finset.sum_attach] at h
  rw [Finset.attach_eq_univ, ← listed.sum_comp] at h
  apply neg.not_ge
  rw [Finset.sum_mul]
  apply h.trans
  apply Finset.sum_le_sum
  intro t _
  rw [mul_assoc, ← Real.log_rpow (by norm_num : (0 : ℝ) < 2)]
  apply mul_le_mul_of_nonneg_left _ (Place.weight_pos _).le
  apply Real.log_le_log ((listed t).val.abv.pos hx)
  rcases t with v | σ
  · exact hd v
  · rw [show (listed (.inr σ)).val.abv x = σ x from rfl, ← σ.norm_embedding_eq]
    exact ha σ

end OAI.NumberTheory.Transcendence.Schanuel.TensorHeight.PlaceGrid
