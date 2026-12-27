module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.RamificationDefs
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Level.Unram
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.FullSha.PinPlace
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Level.Discrim
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.FPlace.Action
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Below


public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.FullSha

open P2 MeasureTheory

private def pick (K : Level) (p : Nat.Primes) : Pins K p :=
  Classical.arbitrary _

/-- The normalized log different at `p`. -/
def logDiff (K : Level) (p : Nat.Primes) : ℝ :=
  Real.log p * ∫ t in Set.Ioi (-1 : ℝ),
    (1 - (Nat.card ((pick K p).finite.upper ℚ t) : ℝ)⁻¹)

variable {K : Level} {p : Nat.Primes}

lemma logDiff_eq (v : FPlace K) :
    logDiff K v.p =
      Real.log v.p * ∫ t in Set.Ioi (-1 : ℝ), (1 - (Nat.card (v.upper ℚ t) : ℝ)⁻¹) := by
  have h : v.below ℚ = (pick K v.p).finite.below ℚ := by simp [FPlace.below_rat]
  obtain ⟨g, hg⟩ := FPlace.exists_smul_eq h
  simp [logDiff, ← hg, FPlace.card_upper_smul]

private lemma log_pos (p : Nat.Primes) : 0 < Real.log p :=
  Real.log_pos (Nat.one_lt_cast.mpr p.2.one_lt)

lemma logDiff_nonneg (K : Level) (p : Nat.Primes) : 0 ≤ logDiff K p :=
  mul_nonneg (log_pos p).le (integral_nonneg fun _ =>
    sub_nonneg.mpr (inv_le_one_of_one_le₀ (Nat.one_le_cast.mpr Nat.card_pos)))

lemma logDiff_trunc (v : FPlace K) (x : ℝ) (h : ∀ t > x, v.upper ℚ t = ⊥) :
    logDiff K v.p =
      Real.log v.p * ∫ t in Set.Ioc (-1 : ℝ) x, (1 - (Nat.card (v.upper ℚ t) : ℝ)⁻¹) := by
  rw [logDiff_eq]
  congr 1
  refine setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioi
    Set.Ioc_subset_Ioi_self (fun t ht => ?_)
  have : x < t := lt_of_not_ge fun hx => ht.2 ⟨ht.1, hx⟩
  simp [h t this]

lemma logDiff_le (v : FPlace K) {x : ℝ} (hx : -1 ≤ x) (h : ∀ t > x, v.upper ℚ t = ⊥) :
    logDiff K v.p ≤ Real.log v.p * (x + 1) := by
  rw [logDiff_trunc v x h]
  refine mul_le_mul_of_nonneg_left ?_ (log_pos _).le
  calc
    _ ≤ ∫ _ in Set.Ioc (-1 : ℝ) x, (1 : ℝ) := by
      refine integral_mono_of_nonneg (.of_forall fun t => ?_) (integrable_const _)
        (.of_forall fun _ => sub_le_self _ (by positivity))
      exact sub_nonneg.mpr (inv_le_one_of_one_le₀ (Nat.one_le_cast.mpr Nat.card_pos))
    _ = _ := by
      rw [setIntegral_const, Real.volume_real_Ioc_of_le hx, smul_eq_mul, mul_one, sub_neg_eq_add]

/-! ### Tame case -/

open NumberField

private lemma lower_increase (v : FPlace K) {m : ℕ} (hm : m ≠ 0)
    {σ : K.G} (h : σ ∈ v.lower ℚ m) {x : 𝓞 K}
    (hx : x ∈ v.asIdeal ^ (m + 1)) :
    σ • x - x ∈ v.asIdeal ^ (m + 2) := by
  rw [pow_succ] at hx
  refine Submodule.mul_induction_on hx (fun a ha b hb => ?_) (fun a b ha hb => ?_)
  · have hσ := (v.mem_lower ℚ σ m).mp h
    have haa : σ • a ∈ v.asIdeal := by
      rw [← sub_add_cancel (σ • a) a]
      exact Ideal.add_mem _ (Ideal.pow_le_self (by omega) (hσ a)) (Ideal.pow_le_self hm ha)
    rw [smul_mul', show σ • a * σ • b - a * b =
        (σ • a - a) * b + (σ • b - b) * σ • a by ring, pow_succ]
    exact Ideal.add_mem _ (Ideal.mul_mem_mul (hσ a) hb) (Ideal.mul_mem_mul (hσ b) haa)
  · rw [smul_add, add_sub_add_comm]
    exact Ideal.add_mem _ ha hb

private lemma lower_le_succ (v : FPlace K) (hp : ¬v.p.val ∣ v.ramificationIdx ℚ)
    {m : ℕ} (hm : m ≠ 0) : v.lower ℚ m ≤ v.lower ℚ (m + 1) := by
  intro σ h
  rw [FPlace.mem_lower]
  intro x
  let y := σ • x - x
  have hy : y ∈ v.asIdeal ^ (m + 1) := (v.mem_lower ℚ σ m).mp h x
  have hσ (n : ℕ) : n * y - (σ ^ n • x - x) ∈ v.asIdeal ^ (m + 2) := by
    induction n with
    | zero => simp
    | succ n ih =>
      have hid : ↑(n + 1 : ℕ) * y - (σ^(n+1) • x - x) =
          (n * y - (σ ^ n • x - x)) - (σ ^ n • y - y) := by
        dsimp only [y]
        rw [Nat.cast_add, Nat.cast_one, pow_succ, mul_smul, smul_sub]
        ring
      rw [hid]
      exact Ideal.sub_mem _ ih (lower_increase v hm (Subgroup.pow_mem _ h n) hy)
  have hi : σ ∈ v.inertiaOver ℚ := by
    rw [← FPlace.lower_zero]
    exact v.antitone_lower ℚ (Nat.zero_le m) h
  let e := v.ramificationIdx ℚ
  have hse : σ ^ e = 1 := by
    rw [show e = _ from (v.card_inertiaOver ℚ).symm]
    exact congrArg Subtype.val (pow_card_eq_one' (x := (⟨σ, hi⟩ : v.inertiaOver ℚ)))
  have he : e * y ∈ v.asIdeal ^ (m + 2) := by simpa [hse] using hσ e
  obtain ⟨a, b, hb, hab⟩ := Ideal.IsMaximal.exists_inv inferInstance
    ((v.natCast_mem e).not.mpr hp)
  change y ∈ _
  rw [← one_mul y, ← hab, add_mul, mul_assoc]
  refine Ideal.add_mem _ (Ideal.mul_mem_left _ a he) ?_
  rw [pow_succ']
  exact Ideal.mul_mem_mul hb hy

lemma upper_tame (v : FPlace K) (hp : ¬v.p.val ∣ v.ramificationIdx ℚ)
    (t : ℝ) (ht : 0 < t) : v.upper ℚ t = ⊥ := by
  let m := Common.Herbrand.psi (v.lower ℚ) t
  have hm : m ≠ 0 := (Common.Herbrand.psi_eq_zero _).not.mpr ht.not_ge
  obtain ⟨n, hn, hbot⟩ := ((Filter.eventually_ge_atTop m).and
    (v.isLower ℚ).eventually_bot).exists
  refine bot_unique (le_trans ?_ hbot.le)
  clear hbot
  change v.lower ℚ m ≤ _
  induction n, hn using Nat.le_induction with
  | base => exact le_rfl
  | succ _ _ ih => exact ih.trans (lower_le_succ v hp (by omega))

lemma logDiff_tame (v : FPlace K) (hp : ¬v.p.val ∣ v.ramificationIdx ℚ) :
    logDiff K v.p = Real.log v.p * (1 - (v.ramificationIdx ℚ : ℝ)⁻¹) := by
  rw [logDiff_trunc v 0 (upper_tame v hp),
      setIntegral_congr_fun measurableSet_Ioc (g := fun _ => (1 - (v.ramificationIdx ℚ : ℝ)⁻¹))]
  · simp
  · exact fun t ht => by simp_rw [v.upper_nonpos ℚ ht.2, v.card_inertiaOver ℚ]

lemma logDiff_le_two (v : FPlace K) (h : v.ramificationIdx ℚ ≤ 2) (hp : 2 < v.p.val) :
    logDiff K v.p ≤ Real.log v.p / 2 := by
  have he : 0 < (v.ramificationIdx ℚ : ℝ) := Nat.cast_pos.mpr (v.ramificationIdx_pos ℚ)
  have hn : ¬v.p.val ∣ v.ramificationIdx ℚ :=
    fun hd => (h.trans_lt hp).not_ge (Nat.le_of_dvd (v.ramificationIdx_pos ℚ) hd)
  rw [logDiff_tame v hn, div_eq_mul_inv]
  refine mul_le_mul_of_nonneg_left ?_ (log_pos _).le
  have : (2 : ℝ)⁻¹ ≤ (v.ramificationIdx ℚ : ℝ)⁻¹ :=
    inv_anti₀ he (by exact_mod_cast h)
  linarith

lemma logDiff_unram (h : K.Unram p) : logDiff K p = 0 := by
  let v := (pick K p).finite
  have hv : v.p = p := Fiber.finite_p _
  have he := (Level.unram_iff_ramificationIdx v).mp (by rwa [hv])
  rw [← hv, logDiff_tame v (by rw [he]; exact v.p.2.not_dvd_one), he]
  simp

lemma logDiff_finite (K : Level) : (Function.support (logDiff K)).Finite := by
  change ∀ᶠ p in Filter.cofinite, logDiff K p = 0
  exact K.eventually_unram.mono fun _ h => logDiff_unram h

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.FullSha
