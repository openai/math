module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Orbit.Sieve.Pluck

/-!
# Selected convolution determinant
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

variable (a b : G) (shape : Ch G → Prop)

/-- Selected rows. -/
abbrev Spot := {ξ : Ch G // shape ξ}

@[expose] def part (f : Ch G → ℝ) : ℝ := ∏ ξ : Spot shape, f ξ

lemma part_away (f : Ch G → ℝ) (h : ∀ ξ, ξ ≠ 1 → ¬ Pick a b ξ → f ξ = 1) :
    part (Pick a b) f = ∏ ξ : Away (Ch G), f ξ := by
  refine Fintype.prod_of_injective
    (fun ξ => ⟨_, ξ.property.ne⟩) ?_ _ _ ?_ (fun _ => rfl)
  · intro ξ η e
    have z := congrArg Subtype.val e
    exact Subtype.ext z
  · exact fun ξ hn => h _ ξ.property (fun hk => hn ⟨⟨_, hk⟩, rfl⟩)

lemma part_ne (f : Ch G → ℝ) (h : ∀ ξ, shape ξ → f ξ ≠ 0) :
    part shape f ≠ 0 :=
  Finset.prod_ne_zero_iff.mpr fun ξ _ => h _ ξ.property

lemma part_congr {f g : Ch G → ℝ} (h : ∀ ξ, shape ξ → f ξ = g ξ) :
    part shape f = part shape g :=
  Finset.prod_congr rfl fun ξ _ => h _ ξ.property

lemma part_mul (f g : Ch G → ℝ) :
    part shape (fun ξ => f ξ * g ξ) = part shape f * part shape g :=
  Finset.prod_mul_distrib

lemma part_div (f g : Ch G → ℝ) :
    part shape (fun ξ => f ξ / g ξ) = part shape f / part shape g :=
  Finset.prod_div_distrib _ _

section Fourier

variable (y : Lˣ) (k : ℕ)

/-- Log-translate matrix. Inverse-indexed columns and with denominator k. -/
@[expose] def convolution : Matrix G G ℂ :=
  .of fun g h => logVec σ w y (g * h⁻¹) / (k : ℂ)

@[expose] def waves (G : Type) [CommGroup G] : Matrix (Ch G) G ℂ :=
  .of fun ξ g => ξ g

@[expose] def reverseWaves (G : Type) [CommGroup G] [Fintype G] : Matrix G (Ch G) ℂ :=
  .of fun g ξ => (ξ g : ℂ)⁻¹ / Fintype.card G

/-- Selected block after Fourier change of basis. -/
@[expose] def drum : Matrix (Spot shape) (Spot shape) ℂ :=
  (waves G * convolution σ w y k * reverseWaves G).submatrix Subtype.val Subtype.val

lemma waves_mul : waves G * reverseWaves G = 1 := by
  ext ξ η
  simp only [Matrix.mul_apply, Matrix.one_apply, waves, reverseWaves, Matrix.of_apply,
    ← mul_div_assoc, ← Finset.sum_div, chord]
  split
  · exact div_self (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
  · exact zero_div _

lemma spectral :
    waves G * convolution σ w y k =
      Matrix.diagonal (fun ξ => tone σ w ξ y / k) * waves G := by
  ext ξ h
  rw [Matrix.diagonal_mul]
  simp only [Matrix.mul_apply, waves, convolution, Matrix.of_apply,
    tone, coeff, Finset.sum_div, Finset.sum_mul]
  symm
  refine Fintype.sum_equiv (Equiv.mulRight h) _ _ fun g => ?_
  rw [Equiv.coe_mulRight, mul_inv_cancel_right, map_mul, Units.val_mul]
  ring

lemma drum_det :
    (drum σ w shape y k).det = ∏ ξ : Spot shape, tone σ w ξ y / k := by
  rw [drum, spectral, Matrix.mul_assoc, waves_mul, Matrix.mul_one]
  have e (f : Ch G → ℂ) : (Matrix.diagonal f).submatrix
      (Subtype.val : Spot shape → _) Subtype.val =
      Matrix.diagonal (fun ξ : Spot shape => f ξ) := by
    ext
    simp only [Matrix.submatrix_apply, Matrix.diagonal_apply, Subtype.val_inj]
  rw [e, Matrix.det_diagonal]

open scoped ComplexConjugate

lemma drum_real : conj (drum σ w (Pick a b) y k).det = (drum σ w (Pick a b) y k).det := by
  rw [drum_det, map_prod]
  let e : Spot (Pick a b) ≃ Spot (Pick a b) :=
    (Equiv.inv (Ch G)).subtypeEquiv (fun ξ => by
      change Pick a b ξ ↔ Pick a b ξ⁻¹
      simp [Pick])
  refine Fintype.prod_equiv e _ _ fun ξ => ?_
  have h (g : G) : conj (ξ.val g : ℂ) = ((e ξ).val g : ℂ) := by
    change _ = (((ξ.val g)⁻¹ : ℂˣ) : ℂ)
    rw [Units.val_inv_eq_inv_val]
    exact (Complex.inv_eq_conj
      (Complex.norm_eq_one_of_pow_eq_one (root_char _ g) Nat.card_pos.ne')).symm
  simp only [tone, coeff, map_div₀, map_natCast, map_sum, map_mul, Complex.conj_ofReal, h]

lemma drum_cost (p : Nat.Primes) (hk : p.val.Coprime k) :
    cost p ‖(drum σ w (Pick a b) y k).det‖ =
      part (Pick a b) (fun ξ => (tint p (tone σ w ξ y))⁻¹) := by
  rw [cost_norm p (drum_real ..), drum_det, map_prod]
  simp only [map_div₀, tint_nat p hk, div_one, part, Finset.prod_inv_distrib]

lemma tone_ne (hd : (drum σ w (Pick a b) y k).det ≠ 0)
    (ξ : Ch G) (hk : Pick a b ξ) : tone σ w ξ y ≠ 0 := by
  rw [drum_det, Finset.prod_ne_zero_iff] at hd
  exact fun h => hd ⟨ξ, hk⟩ (Finset.mem_univ _) (by simp [h])

end Fourier

local notation "R" => MonoidHom.range (Rill.rise L)

/-- Regulator cost of selected block. -/
@[expose] def register (p : Nat.Primes) : ℝ :=
  part (Pick a b) (volume σ w p R)

variable [NumberField L] [IsGalois K L] [Subsingleton (InfinitePlace K)]

theorem drum_index (p : Nat.Primes) (hp : p.val.Coprime (Nat.card G))
    (hw : w.IsUnramified K)
    (ht : ∀ n : ℕ, ∀ x ∈ T L (p.val^n), mask (ride (p.val^n) σ) a b x = 0)
    {y} (hy : y ∈ R) {k} (hk : p.val.Coprime k)
    (hd : (drum σ w (Pick a b) y k).det ≠ 0) :
    ∀ᶠ n : ℕ in atTop,
      let q := p.val ^ n
      let P := mask (ride q σ) a b
      (((orbitY q σ y).map P).relIndex ((U L q).map P) : ℝ) =
        cost p ‖(drum σ w (Pick a b) y k).det‖ / register σ w a b p := by
  have s := all_roll σ w p hp hw
  filter_upwards [eventually_all.mpr fun ξ : Spot (Pick a b) =>
    picked σ w a b y p ξ hp hy ξ.property s.toScore
      (tone_ne σ w a b y k hd ξ ξ.property)] with n hn
  have t := stack_roll σ w a b y _ p hp hw n rfl (ht n)
  have e : cost p ‖(drum σ w (Pick a b) y k).det‖ =
      part (Pick a b) (volume σ w p (stack σ a b y (p.val^n))) := by
    rw [drum_cost σ w a b y k p hk]
    exact (part_congr (Pick a b) fun ξ hx => hn ⟨ξ, hx⟩ t.toScore).symm
  rw [e, register, ← part_div, part_away]
  · dsimp only
    rw [Finset.prod_div_distrib, t.total, map_mul, s.product,
      mul_div_cancel_right₀ _ ((map_ne_zero _).mpr (Units.regulator_ne_zero L)),
      stack_idx_cost σ a b y _ p n rfl]
  · intro ξ hξ hn
    rw [unpicked σ w a b y _ p ξ hp hξ hn s.toScore t.toScore, div_self (s.ne ξ hξ)]

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Orbit.Sieve
