module
public import OAI.NumberTheory.HeckeWeil.T.Exact.Anchor
public import OAI.NumberTheory.HeckeWeil.T.Exact.Convert
public import OAI.NumberTheory.HeckeWeil.T.Exact.Laws
public import OAI.NumberTheory.HeckeWeil.T.Coffer.Close

/-!
# Existence of an anchor
-/

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.inferInstanceAs.wrap.reuseSubInstances false

namespace OAI.NumberTheory.HeckeWeil.T

open OAI.NumberTheory.Transcendence Tensor Arith
open Filter
open scoped Classical

variable {E K : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [Field K] [NumberField K]

open OAI.NumberTheory.Transcendence.Schanuel
open TensorHeight.PlaceGrid

private lemma fits [Ports K] {X : Type} [Fintype X]
    {t : ℝ} (ht : 0 < t) (w : Till K) (k : Coeff (listed w).val) (D : X → K) (b : ℝ)
    (h : (k.tariff ht).mass (k.emb ∘ D) ≤ ↑b) :
    Fits w D (b / (t * Real.log 2)) := by
  have l : 0 < Real.log 2 := Real.log_pos (by norm_num)
  let C := k.tariff ht
  rw [Tariff.mass, C.charge_le (C.F_nonneg _)] at h
  change C.F (k.emb ∘ D) ≤ Real.exp (t⁻¹ * b) at h
  rw [show Real.exp (t⁻¹ * b) = (2 : ℝ) ^ (b / (t * Real.log 2)) by
      rw [Real.rpow_def_of_pos (by norm_num)]
      congr 1
      field_simp] at h
  rcases w with v | σ
  · intro x
    change (listed (.inl v)).val.abv (D x) ≤ _
    rw [← k.isom]
    exact (C.le_F (k.emb ∘ D) x).trans h
  · rw [Tariff.F, Tariff.magnitude, ite_eq_left (show C.arch from rfl),
      finsum_eq_sum_of_fintype] at h
    change Real.sqrt (∑ x, ‖k.emb (D x)‖ ^ 2) ≤ _ at h
    simp_rw [k.isom] at h
    rw [Fits]
    simp_rw [σ.norm_embedding_eq]
    exact (Real.sqrt_le_iff.mp h).2

open TensorPrice (Raw Obj)

variable (K) in
theorem anchor_exists [Nontrivial E] (seed : ∃ p : TensorPrice.Price ℚ E, p.d = dist) :
    ∃ H : ExactPrice E K, Anchor H := by
  have := TensorPrice.Laws.hwAssembled
  obtain ⟨p, hd, hp, fence⟩ := exists_fence K seed
  have l : 0 < Real.log 2 := Real.log_pos (by norm_num)
  refine ⟨Convert.exactPrice p hd hp, ?_, ?_⟩
  · intro I X _ L T f g
    simp_rw [Convert.real]
    rw [← add_mul]
    exact mul_le_mul_of_nonneg_right (Convert.subadd p hd hp _ _ (Raw.of L T).obj) l.le
  intro k t ht X _ L T ne hi s hs b δ pos h
  let := Fintype.ofFinite X
  let : Ports K := ⟨s, hs⟩
  by_contra! lo
  let a (w : Till K) := b (listed w) / (t * Real.log 2)
  have ha : tax a < 0 := by
    change ∑ v ∈ ports K, _ < 0 at lo
    rw [← Finset.sum_attach, Finset.attach_eq_univ, ← listed.sum_comp] at lo
    rw [tax_neg_iff]
    simpa only [a, ← mul_div_assoc, ← Finset.sum_div, toll] using!
      div_neg_of_neg_of_pos lo (mul_pos ht l)
  apply fence L T ne hi a ha _ (div_pos pos l)
  apply h.mono
  intro n hn w
  obtain ⟨Z, hz, hu⟩ := hn _ (listed w).property
  refine ⟨tpow T n - Z, ?_, ?_⟩
  · dsimp only [a]
    rw [← mul_div_assoc]
    exact fits ht w _ _ _ hu
  rw [sub_sub_cancel]
  intro nz
  rw [Convert.real] at hz
  change Convert.v p _ Z ≤ _ at hz
  rwa [Convert.v_eq _ (mt Raw.obj_zero.mpr nz), WithBot.coe_le_coe,
    ← le_div_iff₀ l, mul_div_assoc, sub_div, mul_div_cancel_right₀ _ l.ne'] at hz

end OAI.NumberTheory.HeckeWeil.T
