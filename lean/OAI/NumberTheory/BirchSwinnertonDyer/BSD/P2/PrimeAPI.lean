module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Primes
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.ProfileBasic
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Profile.Mass
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P1.PrimeCorr

/-!
# Prime pairing

Bands as wave samples averaged over Frobenius laws. For compact
profiles, only finitely many prime powers can contribute; the pairing
is bilinear. It is invariant under joint translation in balanced
(signal) units.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2

open MeasureTheory Common Real Set

variable (F : Level)

namespace Displacement

variable (p q : Profile)

/-- Integrated in first argument of the kernel. -/
def wave (y : F.Time) : ℝ :=
  ∫ x : F.Time, x.R * p.down F x * q.down F (x*y)

lemma wave_integrable (y : F.Time) :
    Integrable (fun x : F.Time ↦ x.R * p.down F x * q.down F (x*y)) := by
  obtain ⟨C, h⟩ := q.bounded
  apply (p.integrable_R_down F).mul_bdd (c := C) (by apply Measurable.aestronglyMeasurable; fun_prop)
  filter_upwards with x
  exact h _

lemma wave_bounded : ∃ C, ∀ y, |wave F p q y| ≤ C := by
  obtain ⟨C, h⟩ := q.bounded
  have hi := (p.integrable_R_down F).abs.mul_const C
  refine ⟨_, fun y ↦ abs_integral_le_integral_abs.trans
    (integral_mono (wave_integrable F p q y).abs hi fun x ↦ ?_)⟩
  dsimp only
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_left (h _) (abs_nonneg _)

variable {p q}

lemma wave_nonneg (hp : 0 ≤ p) (hq : 0 ≤ q) (y : F.Time) :
    0 ≤ wave F p q y :=
  integral_nonneg fun x ↦ mul_nonneg (mul_nonneg x.R_pos.le (hp _)) (hq _)

lemma wave_eq_zero (y : F.Time)
    (h : ∀ x z : TimeAxis, p x ≠ 0 → q z ≠ 0 → z.t ≠ x.t + y.t) :
    wave F p q y = 0 := by
  apply integral_eq_zero_of_ae
  filter_upwards with x
  by_cases hx : p.down F x = 0
  · simp [hx]
  have : q.down F (x*y) = 0 := by
    by_contra hz
    exact h _ _ hx hz rfl
  simp [this]

lemma wave_support (hp : p.Compact) (hq : q.Compact) :
    ∃ R, ∀ y : F.Time, R < |y.t| → wave F p q y = 0 := by
  obtain ⟨a, ha⟩ := hp
  obtain ⟨b, hb⟩ := hq
  refine ⟨a+b, fun y hy ↦ wave_eq_zero F y fun x z hx hz h ↦ ?_⟩
  exact hy.not_ge ((show |y.t| ≤ |x.t| + |z.t| by
    simpa [h] using abs_add_le (-x.t) z.t).trans (add_le_add (ha x hx) (hb z hz)))

variable (p q) (r : Profile)

lemma wave_add_left (y : F.Time) :
    wave F (p+q) r y = wave F p r y + wave F q r y := by
  simp only [wave, Profile.down_add, mul_add, add_mul]
  exact integral_add (wave_integrable F _ _ y) (wave_integrable F _ _ y)

lemma wave_add_right (y : F.Time) :
    wave F p (q+r) y = wave F p q y + wave F p r y := by
  simp only [wave, Profile.down_add, mul_add]
  exact integral_add (wave_integrable F _ _ y) (wave_integrable F _ _ y)

lemma wave_smul_left (c : ℝ) (y : F.Time) :
    wave F (c • p) q y = c * wave F p q y := by
  simp only [wave, Profile.down_smul, mul_left_comm _ c, mul_assoc c, integral_const_mul]

lemma wave_smul_right (c : ℝ) (y : F.Time) :
    wave F p (c • q) y = c * wave F p q y := by
  simp only [wave, Profile.down_smul, mul_left_comm _ c, integral_const_mul]

variable (a : ℝ)

private lemma down_U (x : F.Time) :
    (p.U ⟨a,1⟩).down F x = exp (-a/2) * p.down F (x * ⟨-a,1⟩) := by
  simp [Profile.down, Level.liftTime]
  exact congrArg _ (TimeType.ext rfl (by simp))

lemma wave_U_right (y : F.Time) :
    wave F p (q.U ⟨a,1⟩) y = exp (-a/2) * wave F p q (y * ⟨-a,1⟩) := by
  simp only [wave, down_U, mul_left_comm _ (exp _), mul_assoc, integral_const_mul]

lemma wave_U (y : F.Time) :
    wave F (p.U ⟨a,1⟩) (q.U ⟨a,1⟩) y = wave F p q y := by
  rw [wave, ← integral_mul_left_eq_self _ ⟨a,1⟩]
  have e (x : F.Time) : ⟨a,1⟩ * x * ⟨-a,1⟩ = x :=
    TimeType.ext (by simp) (by simp)
  refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
  dsimp only
  rw [down_U, e, mul_assoc (⟨a,1⟩ : F.Time), down_U, e, TimeType.mul_R]
  have h : (TimeType.mk a (1 : F.G)).R * exp (-a/2) * exp (-a/2) = 1 := by
    rw [TimeType.R, ← exp_add, ← exp_add, exp_eq_one_iff]
    dsimp; ring
  linear_combination x.R * p.down F x * q.down F (x*y) * h

end Displacement

open Displacement

variable (l : Nat.Primes) (primes : Set Nat.Primes) (J : Set ℕ+) (j : ℕ)
  (p q r : Profile)

section Band

lemma primeBand_eq :
    primeBand F l j p q = log l *
      (frobLaw F l j).expect (fun g ↦ wave F p q ⟨j * log l, g⟩) := rfl

lemma primeBand_U (a : ℝ) :
    primeBand F l j (p.U ⟨a,1⟩) (q.U ⟨a,1⟩) = primeBand F l j p q := by
  simp only [primeBand_eq, wave_U]

lemma primeBand_add_left :
    primeBand F l j (p+q) r = primeBand F l j p r + primeBand F l j q r := by
  simp only [primeBand_eq, wave_add_left, Law.expect_add, mul_add]

lemma primeBand_add_right :
    primeBand F l j p (q+r) = primeBand F l j p q + primeBand F l j p r := by
  simp only [primeBand_eq, wave_add_right, Law.expect_add, mul_add]

private lemma expect_mul (L : Law F.G) (c : ℝ) (f : F.G → ℝ) :
    L.expect (fun g ↦ c * f g) = c * L.expect f :=
  L.expect_smul c f

lemma primeBand_smul_left (c : ℝ) :
    primeBand F l j (c • p) q = c * primeBand F l j p q := by
  simp only [primeBand_eq, wave_smul_left, expect_mul, mul_left_comm _ c]

lemma primeBand_smul_right (c : ℝ) :
    primeBand F l j p (c • q) = c * primeBand F l j p q := by
  simp only [primeBand_eq, wave_smul_right, expect_mul, mul_left_comm _ c]

variable {p q}

lemma primeBand_nonneg (hp : 0 ≤ p) (hq : 0 ≤ q) :
    0 ≤ primeBand F l j p q :=
  mul_nonneg (P1.log_prime_pos _).le
    (Law.expect_nonneg _ fun _ ↦ wave_nonneg F hp hq _)

variable {F l j}

lemma primeBand_wave_zero (h : ∀ g, wave F p q ⟨j * log l, g⟩ = 0) :
    primeBand F l j p q = 0 := by
  simp [primeBand_eq, h]

lemma primeBand_eq_zero
    (h : ∀ x z : TimeAxis, p x ≠ 0 → q z ≠ 0 → z.t ≠ x.t + j * log l) :
    primeBand F l j p q = 0 :=
  primeBand_wave_zero fun _ ↦ wave_eq_zero F _ h

end Band

lemma primeSum_univ :
    primeSum F l univ p q = ∑' j : ℕ+, (primeBand F l j p q + primeBand F l j q p) :=
  tsum_univ (f := fun j : ℕ+ ↦ primeBand F l j p q + primeBand F l j q p)

lemma primeSum_comm : primeSum F l J p q = primeSum F l J q p := by
  simp only [primeSum, add_comm]

lemma primeSum_U (a : ℝ) :
    primeSum F l J (p.U ⟨a,1⟩) (q.U ⟨a,1⟩) = primeSum F l J p q := by
  simp only [primeSum, primeBand_U]

lemma primeSum_smul_left (c : ℝ) :
    primeSum F l J (c • p) q = c * primeSum F l J p q := by
  simp only [primeSum, primeBand_smul_left, primeBand_smul_right, ← mul_add, tsum_mul_left]

lemma primePair_comm :
    primePair F primes J p q = primePair F primes J q p := by
  simp only [primePair, add_comm, primeSum_comm]

lemma primePair_smul_left (c : ℝ) :
    primePair F primes J (c • p) q = c * primePair F primes J p q := by
  simp only [primePair, primeSum_smul_left, tsum_mul_left, Profile.mu_smul, Profile.nu_smul]
  ring

lemma primePair_smul_right (c : ℝ) :
    primePair F primes J p (c • q) = c * primePair F primes J p q := by
  rw [primePair_comm, primePair_smul_left, primePair_comm]

@[simp] lemma primePair_zero_left : primePair F primes J 0 q = 0 := by
  simpa using primePair_smul_left F primes J 0 q 0

@[simp] lemma primePair_zero_right : primePair F primes J p 0 = 0 := by
  rw [primePair_comm, primePair_zero_left]

lemma primePair_U (a : ℝ) :
    primePair F primes J (p.U ⟨a,1⟩) (q.U ⟨a,1⟩) = primePair F primes J p q := by
  simp only [primePair, primeSum_U, Profile.mu_U, Profile.nu_U]
  have h : exp (-a/2) * exp (a/2) = 1 := by
    rw [← exp_add, exp_eq_one_iff]; ring
  linear_combination (p.mu * q.nu + q.mu * p.nu) * h

variable {p q r}

lemma primeSum_nonneg (hp : 0 ≤ p) (hq : 0 ≤ q) :
    0 ≤ primeSum F l J p q :=
  tsum_nonneg fun _ ↦ add_nonneg (primeBand_nonneg F l _ hp hq) (primeBand_nonneg F l _ hq hp)

lemma finite_support_primeBand (hp : p.Compact) (hq : q.Compact) :
    (Function.support (fun i : Nat.Primes × ℕ+ ↦ primeBand F i.1 i.2 p q)).Finite := by
  obtain ⟨R, hR⟩ := wave_support F hp hq
  exact (P1.finite_primeTime_le R).subset fun i hi ↦ le_of_not_gt fun h ↦
    hi (primeBand_wave_zero fun _ ↦ hR _ (h.trans_le (le_abs_self (P1.primeTime i))))

lemma summable_primeBand (hp : p.Compact) (hq : q.Compact) :
    Summable (fun j : ℕ+ ↦ primeBand F l j p q) :=
  (summable_of_hasFiniteSupport (finite_support_primeBand F hp hq)).prod_factor l

lemma hasSum_primeSum (hp : p.Compact) (hq : q.Compact) :
    HasSum (fun j : J ↦ primeBand F l j.val p q + primeBand F l j.val q p) (primeSum F l J p q) :=
  (((summable_primeBand F l hp hq).add (summable_primeBand F l hq hp)).subtype J).hasSum

lemma primeSum_add_compl (hp : p.Compact) (hq : q.Compact) :
    primeSum F l J p q + primeSum F l Jᶜ p q = primeSum F l univ p q := by
  rw [primeSum_univ]
  have hs := (summable_primeBand F l hp hq).add (summable_primeBand F l hq hp)
  exact (hs.subtype J).tsum_add_tsum_compl (hs.subtype Jᶜ)

lemma primeSum_add_left (hp : p.Compact) (hq : q.Compact) (hr : r.Compact) :
    primeSum F l J (p+q) r = primeSum F l J p r + primeSum F l J q r := by
  unfold primeSum
  rw [← (hasSum_primeSum F l J hp hr).summable.tsum_add
    (hasSum_primeSum F l J hq hr).summable]
  refine tsum_congr fun j ↦ ?_
  rw [primeBand_add_left, primeBand_add_right, add_add_add_comm]

lemma primeSum_eq_zero
    (h : ∀ j ∈ J, primeBand F l j p q = 0 ∧ primeBand F l j q p = 0) :
    primeSum F l J p q = 0 := by
  unfold primeSum
  exact (tsum_congr (g := fun _ ↦ 0) fun j ↦ by
    rw [(h _ j.prop).1, (h _ j.prop).2, add_zero]).trans tsum_zero

lemma finite_support_primeSum (hp : p.Compact) (hq : q.Compact) :
    (Function.support (fun l ↦ primeSum F l J p q)).Finite := by
  apply (((finite_support_primeBand F hp hq).union
    (finite_support_primeBand F hq hp)).image Prod.fst).subset
  intro l hl
  by_contra h
  apply hl
  apply primeSum_eq_zero
  intro j _
  exact ⟨of_not_not fun hz ↦ h ⟨(l,j), .inl hz, rfl⟩,
    of_not_not fun hz ↦ h ⟨(l,j), .inr hz, rfl⟩⟩

lemma summable_primeSum (hp : p.Compact) (hq : q.Compact) :
    Summable (fun l ↦ primeSum F l J p q) :=
  summable_of_hasFiniteSupport (finite_support_primeSum F J hp hq)

lemma primePair_add_left (hp : p.Compact) (hq : q.Compact) (hr : r.Compact) :
    primePair F primes J (p+q) r = primePair F primes J p r + primePair F primes J q r := by
  simp only [primePair, Profile.mu_add, Profile.nu_add, primeSum_add_left F _ J hp hq hr]
  rw [Summable.tsum_add]
  · ring
  · exact (summable_primeSum F J hp hr).subtype primes
  · exact (summable_primeSum F J hq hr).subtype primes

lemma primePair_add_right (hp : p.Compact) (hq : q.Compact) (hr : r.Compact) :
    primePair F primes J p (q+r) = primePair F primes J p q + primePair F primes J p r := by
  rw [primePair_comm, primePair_add_left F primes J hq hr hp,
    primePair_comm F primes J q, primePair_comm F primes J r]

variable {ι : Type*} {s : Finset ι} {f : ι → Profile}

lemma primePair_sum_left (hf : ∀ i ∈ s, (f i).Compact) (hp : p.Compact) :
    primePair F primes J (∑ i ∈ s, f i) p = ∑ i ∈ s, primePair F primes J (f i) p := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    have hi' := hf i (Finset.mem_insert_self ..)
    have hs j (hj : j ∈ s) := hf j (Finset.mem_insert_of_mem hj)
    rw [Finset.sum_insert hi, Finset.sum_insert hi,
      primePair_add_left F primes J hi' (.sum hs) hp, ih hs]

lemma primePair_sum_right (hp : p.Compact) (hf : ∀ i ∈ s, (f i).Compact) :
    primePair F primes J p (∑ i ∈ s, f i) = ∑ i ∈ s, primePair F primes J p (f i) := by
  rw [primePair_comm, primePair_sum_left F primes J hf hp]
  simp only [primePair_comm]

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2
