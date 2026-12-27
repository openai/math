module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Orbit.Regulator
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Orbit.Sieve.Cost
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Orbit.Sieve.Sieve

/-!
# Logarithmic rows
-/

public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Orbit.Sieve

open NumberField Function Filter

variable {K L : Type} [Field K] [Field L]
variable {G : Type} [CommGroup G]
variable [Algebra K L] [Fintype G]
open scoped Classical

variable (σ : G ≃* Gal(L/K)) (w : InfinitePlace L)

variable (ξ : Ch G)

/-- Character-weighted log sum on multiplicative units. -/
@[expose] def tone (x : Lˣ) : ℂ := coeff σ w x ξ

lemma tone_one : tone σ w ξ 1 = 0 := by simp [tone, coeff, logVec]

lemma tone_mul (x y : Lˣ) :
    tone σ w ξ (x*y) = tone σ w ξ x + tone σ w ξ y := by
  unfold tone coeff
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun g _ => ?_
  unfold logVec
  rw [Units.val_mul, map_mul, map_mul, Real.log_mul, mul_add, Complex.ofReal_add, mul_add]
  all_goals simp

lemma tone_inv (x : Lˣ) : tone σ w ξ x⁻¹ = -tone σ w ξ x := by
  rw [eq_neg_iff_add_eq_zero, ← tone_mul, inv_mul_cancel, tone_one]

lemma tone_prod {ι : Type} (s : Finset ι) (x : ι → Lˣ) :
    tone σ w ξ (∏ i ∈ s, x i) = ∑ i ∈ s, tone σ w ξ (x i) := by
  induction s using Finset.induction_on with
  | empty => rw [Finset.prod_empty, tone_one, Finset.sum_empty]
  | insert _ _ h ih => rw [Finset.prod_insert h, Finset.sum_insert h, tone_mul, ih]

lemma tone_pow (x : Lˣ) (n : ℕ) :
    tone σ w ξ (x^n) = n * tone σ w ξ x := by
  induction n with
  | zero => rw [pow_zero, tone_one, Nat.cast_zero, zero_mul]
  | succ n ih => rw [pow_succ, tone_mul, ih, Nat.cast_succ, add_mul, one_mul]

lemma tone_torsion {x : (𝓞 L)ˣ} (hx : x ∈ Units.torsion L) :
    tone σ w ξ (Rill.rise L x) = 0 := by
  obtain ⟨n, hn, he⟩ := ((CommGroup.mem_torsion x).mp hx).exists_pow_eq_one
  rw [← mul_eq_zero_iff_left (Nat.cast_ne_zero.mpr hn.ne'), ← tone_pow,
      ← map_pow, he, map_one, tone_one]

lemma tone_un (g : G) (x : Lˣ) :
    tone σ w ξ (un (σ g).toRingHom x) = (ξ g : ℂ)⁻¹ * tone σ w ξ x := by
  rw [eq_inv_mul_iff_mul_eq₀ (Units.ne_zero _)]
  unfold tone coeff
  rw [Finset.mul_sum]
  refine Fintype.sum_equiv (Equiv.mulRight g) _ _ fun h => ?_
  rw [Equiv.coe_mulRight, map_mul, Units.val_mul, ← mul_assoc, mul_comm (ξ g : ℂ)]
  unfold logVec
  rw [map_mul σ, AlgEquiv.mul_apply]
  rfl

omit [Fintype G] in
lemma root_char (g : G) : (ξ g : ℂ) ^ Nat.card G = 1 := by
  rw [← Units.val_pow_eq_pow_val, ← map_pow, pow_card_eq_one', map_one, Units.val_one]

lemma tint_char (p : Nat.Primes) (g : G) : tint p (ξ g) = 1 :=
  pow_left_inj₀ ((tint p).nonneg _) zero_le_one Nat.card_pos.ne' |>.mp (by
    rw [← map_pow, root_char (G := G), map_one, one_pow])

/-- Fourier orthogonality. -/
lemma chord (η : Ch G) :
    ∑ g, (ξ g : ℂ) * (η g : ℂ)⁻¹ =
      if ξ = η then (Fintype.card G : ℂ) else 0 := by
  split
  · subst η; simp
  · rename_i h
    obtain ⟨a, ha⟩ : ∃ a, (ξ a : ℂ) ≠ η a := not_forall.mp (fun e =>
      h (MonoidHom.ext (fun a => Units.ext (e a))))
    have hn : (ξ a : ℂ) * (η a : ℂ)⁻¹ ≠ 1 := by
      rw [← div_eq_mul_inv, Ne, div_eq_one_iff_eq (Units.ne_zero _)]; exact ha
    rw [← mul_eq_zero_iff_left (sub_ne_zero.mpr hn), sub_mul, one_mul, sub_eq_zero, Finset.mul_sum]
    refine Fintype.sum_equiv (Equiv.mulLeft a) _ _ fun g => ?_
    simp only [Equiv.coe_mulLeft, map_mul, Units.val_mul, mul_inv]
    ring

private lemma tint_tuning {p : Nat.Primes} (hp : p.val.Coprime (Nat.card G)) :
    tint p (tuning G).det = 1 := by
  have hX := tint_det_one p (tuning G) (by
    intro a i
    change tint p (_ - 1) ≤ _
    rw [sub_eq_add_neg]
    exact (tint_na p _ _).trans
      (max_le (tint_char _ _ _).le (by rw [(tint p).map_neg, map_one])))
  have hY := tint_det_one p (counter G) (fun i a => (tint_char _ p _).le)
  have e : tint p (tuning G).det * tint p (counter G).det = 1 := by
    rw [← map_mul, ← Matrix.det_mul, tuning_counter, Matrix.det_smul, Matrix.det_one,
      mul_one, map_pow, ← Nat.card_eq_fintype_card, tint_nat p hp, one_pow]
  exact le_antisymm hX
    (e ▸ mul_le_of_le_one_right ((tint p).nonneg _) hY)

/-- Square matrix with character rows for a unit family. -/
@[expose] def pitch (u : Away G → (𝓞 L)ˣ) : Matrix (Away G) (Away G) ℂ :=
  .of fun i j => tone σ w (offset i) (Rill.rise L (u j))

variable [NumberField L] [IsGalois K L] [Subsingleton (InfinitePlace K)]
open InfinitePlace

private lemma zero_sum (hw : w.IsUnramified K) (u : (𝓞 L)ˣ) :
    ∑ g, logVec σ w (Rill.rise L u) g = 0 := by
  rw [← Units.sum_mult_mul_log u]
  refine Fintype.sum_equiv (places σ w hw) _ _ fun g => ?_
  have hm : (places σ w hw g).mult = w.mult := by
    simp [places_eq, mult, isReal_smul_iff]
  rw [hm, places_eq]
  rfl

private lemma pitch_eq (hw : w.IsUnramified K) (u : Away G → (𝓞 L)ˣ) :
    pitch σ w u =
      ((Complex.ofRealHom.mapMatrix (sheet σ w u)) * tuning G).transpose := by
  ext i j
  let ξ := (offset i).val
  let f := logVec σ w (Rill.rise L (u j))
  rw [Matrix.transpose_apply, Matrix.mul_apply]
  change ∑ g, (ξ g : ℂ) * f g = ∑ a : Away G, (f a : ℂ) * ((ξ a : ℂ) - 1)
  have h := Fintype.sum_eq_add_sum_subtype_ne
    (fun g => (f g : ℂ) * ((ξ g : ℂ) - 1)) 1
  rw [map_one, Units.val_one, sub_self, mul_zero, zero_add] at h
  have hz : ∑ g, f g = 0 := zero_sum σ w hw _
  rw [← h]
  simp only [mul_sub, mul_one, Finset.sum_sub_distrib, ← Complex.ofReal_sum,
    hz, Complex.ofReal_zero, sub_zero]
  exact Finset.sum_congr rfl (fun _ _ => mul_comm ..)

lemma pitch_det {p : Nat.Primes} (hp : p.val.Coprime (Nat.card G))
    (hw : w.IsUnramified K) (u : Away G → (𝓞 L)ˣ) :
    cost p ((Subgroup.closure (Set.range u) ⊔ Units.torsion L).index * Units.regulator L) =
      (tint p (pitch σ w u).det)⁻¹ := by
  rw [sheet_det σ w hw u, cost_abs, cost_tint,
    pitch_eq σ w hw, Matrix.det_transpose, Matrix.det_mul, map_mul, tint_tuning hp, mul_one]
  rw [← RingHom.map_det]
  rfl

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Orbit.Sieve
