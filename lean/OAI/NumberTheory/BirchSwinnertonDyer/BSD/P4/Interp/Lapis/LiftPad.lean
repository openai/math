module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Interp.Lapis.Treat
import Mathlib.Analysis.LocallyConvex.HahnBanach

/-!
# Padding the local dual test

A linear estimate on tests, through a finite collection of low jets plus
another bounded restriction, gives a dual filling by Hahn–Banach. Output
the modified functional explicitly by coefficient pairings.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Interp.Lapis

open PowerSeries
open scoped Classical
variable {ι : Type} [Fintype ι]

local notation "Array" => ι → ℂ⟦X⟧

/-- Pair to degrees N, weights w. -/
def pairing (w : ι → ℂ) (N : ι → ℕ) (θ : Array) : Module.Dual ℂ (Array) where
  toFun v := ∑ i, w i * (θ i * v i).coeff (N i)
  map_add' := by simp [mul_add, Finset.sum_add_distrib]
  map_smul' := by simp [Finset.mul_sum, mul_left_comm]

lemma pair (w : ι → ℂ) (N : ι → ℕ) (θ v : Array) :
    pairing w N θ v = ∑ i, w i * (θ i * v i).coeff (N i) := rfl

/-- Low jets for filling after prefix K. -/
def low (N K : ι → ℕ) :
    (Array) →ₗ[ℂ] (∀ i, Fin (N i + 1 - K i) → ℂ) :=
  LinearMap.pi fun i => LinearMap.pi fun q => (coeff q.val).comp (LinearMap.proj i)

lemma low_norm_le (N K : ι → ℕ) (v : Array) {B : ℝ} (hB : 0 ≤ B) :
    ‖low N K v‖ ≤ B ↔ ∀ i q, q+K i ≤ N i → ‖(v i).coeff q‖ ≤ B := by
  simp only [pi_norm_le_iff_of_nonneg hB]
  constructor
  · exact fun h i q hq => h i ⟨q, by omega⟩
  · exact fun h i q => h i q.val (by omega)

lemma encode {w : ι → ℂ} (hw : ∀ i, w i ≠ 0) (N K : ι → ℕ)
    (L : Module.Dual ℂ (Array)) (hL : ∀ v, low N K v = 0 → L v = 0) :
    ∃ ζ : Array, (∀ i, Agree (K i) (ζ i) 0) ∧ ∀ v, pairing w N ζ v = L v := by
  let basis (i : ι) (q : ℕ) : Array := Pi.single i (X^q)
  let ζ (i : ι) := PowerSeries.mk fun j =>
    if j ≤ N i then L (basis i (N i-j)) / w i else 0
  refine ⟨ζ, fun i j hj => ?_, fun v => ?_⟩
  · rw [map_zero]
    simp only [ζ, coeff_mk]
    split
    · rw [hL, zero_div]
      ext k q
      change (basis _ _ k).coeff q.val = 0
      by_cases h : k=i
      · subst k
        rw [show basis _ _ i = _ from Pi.single_eq_same .., coeff_X_pow, _root_.ite_eq_right]
        omega
      · simp [basis, h]
    · rfl
  let y := ∑ i, ∑ q ∈ Finset.range (N i+1), (v i).coeff q • basis i q
  have t : low N K y = low N K v := by
    ext i q
    change (y i).coeff q.val = (v i).coeff q.val
    dsimp [y]
    simp only [Finset.sum_apply, Pi.smul_apply, basis]
    rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ _)]
    · rw [map_sum, Finset.sum_eq_single_of_mem q.val (Finset.mem_range.mpr (by omega))]
      · simp
      · intro j _ hj
        simp [coeff_X_pow, Ne.symm hj]
    · intro j _ hj; simp [Ne.symm hj]
  have h := hL (y-v) (by rw [map_sub, t, sub_self])
  rw [map_sub, sub_eq_zero] at h
  rw [pair, ← h]
  simp only [y, map_sum, map_smul, smul_eq_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [mul_comm (ζ i), coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, Finset.mul_sum]
  refine Finset.sum_congr rfl fun q hq => ?_
  have := Finset.mem_range.mp hq
  simp only [ζ, coeff_mk, _root_.ite_eq_left (Nat.sub_le ..),
    Nat.sub_sub_self (show q ≤ N i by omega)]
  field_simp [hw]

open Module
open scoped NNReal

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]

lemma split {V W : Type} [AddCommGroup V] [Module ℂ V]
    [NormedAddCommGroup W] [NormedSpace ℂ W]
    (A : V →ₗ[ℂ] W) (P : Dual ℂ V) (S : Submodule ℂ (V × E)) {B : ℝ} (hB : 0 < B)
    (bounded : ∀ x ∈ S, ‖A x.1‖ ≤ 1 → ‖x.2‖ ≤ 1 →
      ‖P x.1‖ ≤ B) :
    ∃ L : Dual ℂ V, (∀ v, ‖L v‖ ≤ B * ‖A v‖) ∧
      ∀ x ∈ S, ‖P x.1 - L x.1‖ ≤ B * ‖x.2‖ := by
  let D := (A).prodMap (LinearMap.id (M:=E))
  let B₀ : NNReal := ⟨B, hB.le⟩
  let p := B₀ • (normSeminorm ℂ _).comp D
  let f : Dual ℂ S := P.comp ((LinearMap.fst ..).comp S.subtype)
  have h (x : S) : ‖f x‖ ≤ p x := by
    change ‖f x‖ ≤ B * ‖D x‖
    rw [mul_comm, ← div_le_iff₀ hB]
    refine le_of_forall_gt_imp_ge_of_dense fun t ht => ?_
    have ht' := (norm_nonneg _).trans_lt ht
    have eq : ‖(t:ℂ)⁻¹‖ = t⁻¹ := by simp [abs_of_pos ht']
    rw [div_le_iff₀ hB, ← inv_mul_le_iff₀ ht', ← eq, ← norm_smul, ← map_smul]
    have hD : ‖D ((t:ℂ)⁻¹ • x.val)‖ ≤ 1 := by
      rw [map_smul, norm_smul, eq, inv_mul_le_iff₀ ht', mul_one]
      exact ht.le
    exact bounded ((t:ℂ)⁻¹ • x.val) (S.smul_mem _ x.prop) ((norm_fst_le _).trans hD)
      ((norm_snd_le (D ((t:ℂ)⁻¹ • x.val))).trans hD)
  obtain ⟨g, hg, hb⟩ := Dual.exists_extension_of_le_seminorm S f h
  let L := g.comp (LinearMap.inl ..)
  have nL (v) : ‖L v‖ ≤ B * ‖A v‖ := by
    have t : ‖L v‖ ≤ B * max ‖A v‖ ‖(0:E)‖ := hb (v, 0)
    simpa using t
  refine ⟨L, nL, fun x hx => ?_⟩
  rw [show P x.1 = g x from (hg ⟨x, hx⟩).symm]
  change ‖g x - g (x.1, 0)‖ ≤ _
  rw [← map_sub, show x - (x.1, 0) = (0, x.2) from Prod.ext (sub_self _) (sub_zero _)]
  have t := hb (0, x.2)
  change _ ≤ B * max ‖A 0‖ ‖x.2‖ at t
  simpa using t

lemma pad {w : ι → ℂ} (hw : ∀ i, w i ≠ 0) (N K : ι → ℕ)
    (θ : Array) (S : Submodule ℂ ((Array) × E)) {B : ℝ} (hB : 0 < B)
    (bounded : ∀ x ∈ S, ‖low N K x.1‖ ≤ 1 → ‖x.2‖ ≤ 1 →
      ‖pairing w N θ x.1‖ ≤ B) :
    ∃ θ' : Array, (∀ i, Agree (K i) (θ' i) (θ i)) ∧
      (∀ v, ‖pairing w N θ' v‖ ≤ ‖pairing w N θ v‖ + B * ‖low N K v‖) ∧
      ∀ x ∈ S, ‖pairing w N θ' x.1‖ ≤ B * ‖x.2‖ := by
  obtain ⟨L, nL, hL⟩ := split (low N K) (pairing w N θ) S hB bounded
  obtain ⟨ζ, hζ, eζ⟩ := encode hw N K L fun v hv => by simpa [hv] using nL v
  have e (v) : pairing w N (θ-ζ) v = pairing w N θ v - L v := by
    simp only [← eζ, pair, Pi.sub_apply, sub_mul, map_sub, mul_sub, Finset.sum_sub_distrib]
  refine ⟨θ-ζ, fun i j hj => ?_, fun v => ?_, fun x hx => ?_⟩
  · rw [Pi.sub_apply, map_sub, hζ i j hj, map_zero, sub_zero]
  · rw [e]
    exact (norm_sub_le ..).trans (add_le_add le_rfl (nL v))
  rw [e]
  exact hL x hx

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Interp.Lapis
