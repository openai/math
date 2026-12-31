module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.SensorSample.Residues
public import Mathlib.RingTheory.DedekindDomain.AdicValuation
import Mathlib.NumberTheory.NumberField.Ideal.Asymptotics

/-!
# Common shifts for a dyadic window

The loss in log house is linear in the log-window scale `j`, for all
lengths (and `j` sufficiently large, for the chosen fixed ideal).
-/

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.SensorSample

open _root_.NumberField Filter Module Real

variable {F : Type} [Field F] [NumberField F]
local notation "D" => finrank ℚ F

public theorem coprime_high (I : Ideal (𝓞 F)) (hI : I ≠ 0) :
    ∀ᶠ j : ℝ in atTop, ∀ w : FinPlace F, j ≤ log w.q → IsCoprime I w.asIdeal := by
  filter_upwards [tendsto_exp_atTop.eventually (eventually_gt_atTop (I.absNorm : ℝ))] with j hj
  intro w hw
  have : I.absNorm < w.q := by
    have : (0 : ℝ) < w.q := by exact_mod_cast w.q_pos
    exact_mod_cast hj.trans_le ((exp_le_exp.mpr hw).trans_eq (exp_log this))
  rw [Ideal.isCoprime_iff_sup_eq]
  by_contra hn
  have h : I ≤ w.asIdeal := le_sup_left.trans_eq (w.isMaximal.eq_of_le hn le_sup_right).symm
  exact this.not_ge (Nat.le_of_dvd
    (Nat.pos_of_ne_zero (mt Ideal.absNorm_eq_zero_iff.mp hI))
    (map_dvd Ideal.absNorm (Ideal.dvd_iff_le.mpr h)))

@[expose] public def window (F : Type) [Field F] [NumberField F] (j : ℝ) : Set (FinPlace F) :=
  {w | log w.q ∈ Set.Icc j (2*j)}

private theorem q_le {j : ℝ} {w : FinPlace F} (hw : w ∈ window F j) :
    (w.q : ℝ) ≤ exp (2*j) :=
  (log_le_iff_le_exp (by exact_mod_cast w.q_pos)).mp hw.2

public theorem finite_window (j : ℝ) : (window F j).Finite :=
  (FinPlace.finite_q_le ⌊exp (2*j)⌋₊).subset fun _ hw => Nat.le_floor (q_le hw)

private theorem count : ∀ᶠ j : ℝ in atTop, (Nat.card (window F j) : ℝ) ≤ exp (3*j) := by
  obtain ⟨C, hC⟩ := (NumberField.Ideal.tendsto_norm_le_div_atTop F).isBoundedUnder_le
  rw [eventually_map] at hC
  have ht : Tendsto (fun j : ℝ => exp (2*j)) atTop atTop :=
    tendsto_exp_atTop.comp (tendsto_id.const_mul_atTop (by norm_num))
  filter_upwards [ht.eventually hC, tendsto_exp_atTop.eventually (eventually_ge_atTop C)]
    with j hj hj'
  rw [show 3*j = j + 2*j by ring, exp_add, ← div_le_iff₀ (exp_pos _)]
  refine le_trans (div_le_div_of_nonneg_right ?_ (exp_pos _).le) (hj.trans hj')
  simp only [Nat.cast_le]
  have h : {I : Ideal (𝓞 F) | (I.absNorm : ℝ) ≤ exp (2*j)}.Finite :=
    (Ideal.finite_setOfPred_absNorm_le ⌊exp (2*j)⌋₊).subset fun _ hw => Nat.le_floor hw
  have : Finite {I : Ideal (𝓞 F) // (I.absNorm : ℝ) ≤ exp (2*j)} := h.to_subtype
  refine Nat.card_le_card_of_injective (fun w => ⟨w.val.asIdeal, q_le w.property⟩) ?_
  intro v w e
  exact Subtype.ext (IsDedekindDomain.HeightOneSpectrum.asIdeal_injective
    (congrArg Subtype.val e))

/-- Shifts for all places in the window. -/
public theorem window_shifts (I : Ideal (𝓞 F)) (hI : I ≠ 0) :
    ∀ᶠ j : ℝ in atTop, ∀ L : ℝ, 0 ≤ L →
      ∃ (G : Lab finiteKit) (d : G → 𝓞 F),
        (∀ g, d g ∈ I) ∧
        (∀ g, house (d g : F) ≤ exp (L / D + 6*j)) ∧
        ∀ w ∈ window F j, ∃ m : ℕ, L ≤ m * log w.q ∧ UniformMod d w m := by
  obtain ⟨C, hC, h⟩ := exists_residues_in F I hI
  filter_upwards [eventually_gt_atTop 0, tendsto_exp_atTop.eventually (eventually_ge_atTop C),
    count (F := F), coprime_high I hI] with j hj hc hn hp
  intro L hL
  have hw := finite_window (F := F) j
  let m := fun w : FinPlace F => ⌈L / log w.q⌉₊
  obtain ⟨G, d, hd, hd', hb⟩ := h hw.toFinset m fun w hv => hp w (hw.mem_toFinset.mp hv).1
  refine ⟨G, d, hd', fun g => (hb g).trans ?_, fun w hv =>
    ⟨m w, (div_le_iff₀ (hj.trans_le hv.1)).mp (Nat.le_ceil _), hd _ (hw.mem_toFinset.mpr hv)⟩⟩
  rw [show L / D + 6*j = j + (3*j + (L / D + 2*j)) by ring, exp_add, exp_add (3*j)]
  refine mul_le_mul_of_nonneg_left ?_ hC.le |>.trans (mul_le_mul_of_nonneg_right hc (by positivity))
  rw [Nat.card_coe_set_eq, Set.ncard_eq_toFinset_card _ hw] at hn
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hn (exp_pos _).le)
  rw [← nsmul_eq_mul]
  refine Finset.sum_le_card_nsmul _ _ _ ?_
  intro w hv
  replace hv := hw.mem_toFinset.mp hv
  have hq := hj.trans_le hv.1
  have hm : (m w : ℝ) - 1 ≤ L / log w.q :=
    sub_le_iff_le_add.mpr (Nat.ceil_lt_add_one (by positivity)).le
  have hD : (1 : ℝ) ≤ D := by exact_mod_cast (finrank_pos (R := ℚ) (M := F))
  rw [le_div_iff₀ hq] at hm
  rw [rpow_def_of_pos (by exact_mod_cast w.q_pos), exp_le_exp, ← mul_div_assoc,
    div_le_iff₀ (by positivity : (0 : ℝ) < D), add_mul, div_mul_cancel₀ _ (by positivity)]
  linarith [hv.2, mul_le_mul_of_nonneg_left hD hj.le]

/-! ## Additional digits -/

variable {w : FinPlace F} {α : F} {m a : ℕ}

public abbrev Digit (w : FinPlace F) (a : ℕ) := 𝓞 F ⧸ (w.asIdeal ^ a)
public abbrev digit (w : FinPlace F) (a : ℕ) := Ideal.Quotient.mk (w.asIdeal ^ a)

public lemma card_digit (w : FinPlace F) (a : ℕ) : Nat.card (Digit w a) = w.q ^ a :=
  map_pow Ideal.absNorm w.asIdeal a

public lemma finite_digit (w : FinPlace F) (a : ℕ) : Finite (Digit w a) :=
  Nat.finite_of_card_ne_zero (by rw [card_digit]; exact pow_ne_zero _ w.q_pos.ne')

private lemma digit_eq (x y : 𝓞 F) :
    digit w m x = digit w m y ↔ w.valuation F ((x : F) - y) ≤ WithZero.exp (-(m : ℤ)) := by
  rw [RingOfIntegers.coe_eq_algebraMap, RingOfIntegers.coe_eq_algebraMap, ← map_sub,
    w.valuation_of_algebraMap, w.intValuation_le_pow_iff_mem]
  exact Ideal.Quotient.eq

/-- Read the additional digit through an affine operation. -/
public lemma digit_low (hα : w.valuation F α = WithZero.exp (-(a : ℤ)))
    {x y b : 𝓞 F} (he : (y : F) = α * x + b) :
    digit w a y = digit w a b := by
  rw [digit_eq, he, add_sub_cancel_right, map_mul, hα]
  rw [RingOfIntegers.coe_eq_algebraMap, w.valuation_of_algebraMap]
  exact mul_le_of_le_one_right' (w.intValuation_le_one x)

private lemma equip_same {A B C : Type} [Nonempty A] [Finite C]
    {f : A → B} {g : A → C} (h : ∀ x y, f x = f y ↔ g x = g y)
    (hc : Nat.card B = Nat.card C) (hf : Equip f) : Equip g := by
  choose k hk using hf.surjective
  have hb : Function.Bijective (g ∘ k) := by
    refine (Nat.bijective_iff_injective_and_card _).mpr ⟨fun x y he => ?_, hc⟩
    simpa only [hk] using (h _ _).mpr he
  have : (g ∘ k) ∘ f = g := funext fun x => (h _ _).mp (hk _)
  exact this ▸ (Equip.of_bijective hb).comp hf

/-- Add an independent digit. -/
public lemma UniformMod.power {A : Type} [Nonempty A] {y : A → 𝓞 F}
    (hy : UniformMod y w m) (hα : w.valuation F α = WithZero.exp (-(a : ℤ)))
    {β : Digit w a → 𝓞 F} (hβ : ∀ b, digit w a (β b) = b)
    {z : A × Digit w a → 𝓞 F} (he : ∀ p, (z p : F) = α * y p.1 + β p.2) :
    UniformMod z w (m+a) := by
  have := finite_digit w (m+a)
  change Equip (fun i => digit w m (y i)) at hy
  change Equip (fun p => digit w (m+a) (z p))
  refine equip_same ?_ ?_ (hy.prodMap (Equip.equiv (Equiv.refl (Digit w a))))
  · rintro ⟨i, b⟩ ⟨j, c⟩
    change (_,b) = (_,c) ↔ _
    rw [Prod.mk.injEq]
    by_cases e : b = c
    · subst c
      rw [and_iff_left rfl, digit_eq, digit_eq, he, he]
      dsimp only
      rw [add_sub_add_right_eq_sub, ← mul_sub, map_mul, hα, Nat.cast_add,
        neg_add_rev, WithZero.exp_add, mul_le_mul_iff_right₀ (by simp)]
    refine iff_of_false (fun h => e h.2) (fun eq => e ?_)
    have el : digit w a (z (i, b)) = digit w a (z (j, c)) :=
      (digit_eq ..).mpr (((digit_eq ..).mp eq).trans (WithZero.exp_le_exp.mpr (by omega)))
    rwa [digit_low hα (he _), digit_low hα (he (j,c)), hβ, hβ] at el
  · rw [Nat.card_prod, card_digit, card_digit, card_digit, pow_add]

open scoped nonZeroDivisors
open FractionalIdeal

variable {I J : Ideal (𝓞 F)}

private lemma exists_val_one (hi : IsCoprime I w.asIdeal) :
    ∃ x ∈ I, w.intValuation x = 1 := by
  obtain ⟨x, hx, he⟩ := exists_residue_lift hi 1
  refine ⟨x, hx, (w.intValuation_eq_one_iff_mem_primeCompl _).mpr (fun h => ?_)⟩
  exact one_ne_zero (he.symm.trans (Ideal.Quotient.eq_zero_iff_mem.mpr h))

public lemma val_of_ideal_eq (hi : IsCoprime I w.asIdeal) (hj : IsCoprime J w.asIdeal)
    (he : spanSingleton (𝓞 F)⁰ α * I = ((w.asIdeal ^ a * J : Ideal (𝓞 F)) :
      FractionalIdeal (𝓞 F)⁰ F)) :
    w.valuation F α = WithZero.exp (-(a : ℤ)) := by
  apply le_antisymm
  · obtain ⟨x, hx, hv⟩ := exists_val_one hi
    have h : α * (algebraMap _ F x) ∈ spanSingleton (𝓞 F)⁰ α * I :=
      mem_singleton_mul.mpr ⟨_, (mem_coeIdeal _).mpr ⟨_, hx, rfl⟩, rfl⟩
    rw [he, mem_coeIdeal] at h
    obtain ⟨y, hy, ey⟩ := h
    rw [← mul_one (w.valuation F α), ← hv,
      ← w.valuation_of_algebraMap (K := F), ← map_mul,
      ← ey, w.valuation_of_algebraMap, w.intValuation_le_pow_iff_mem]
    exact Ideal.mul_le_left hy
  · obtain ⟨x, hx, hv⟩ := exists_val_one hj
    obtain ⟨p, hp⟩ := w.intValuation_exists_uniformizer
    have ha : w.intValuation (p ^ a) = WithZero.exp (-(a : ℤ)) := by
      rw [map_pow, hp, ← WithZero.exp_nsmul]
      simp
    have h : algebraMap (𝓞 F) F (p ^ a * x) ∈ spanSingleton (𝓞 F)⁰ α * I := by
      rw [he, mem_coeIdeal]
      refine ⟨_, Ideal.mul_mem_mul ?_ hx, rfl⟩
      exact (w.intValuation_le_pow_iff_mem ..).mp ha.le
    obtain ⟨t, ht, et⟩ := mem_singleton_mul.mp h
    obtain ⟨y, _, rfl⟩ := (mem_coeIdeal _).mp ht
    replace et := congrArg (w.valuation F) et
    rw [w.valuation_of_algebraMap, map_mul, ha, hv, mul_one, map_mul,
      w.valuation_of_algebraMap] at et
    rw [et]
    exact mul_le_of_le_one_right' (w.intValuation_le_one _)

end OAI.NumberTheory.Langlands.ArithmeticIntersections.SensorSample
