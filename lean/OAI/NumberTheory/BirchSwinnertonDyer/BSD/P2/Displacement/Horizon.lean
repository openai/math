module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Primes
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Profile.Defs
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Profile.Phase
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Displacement.Explicit
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.DisplacementRate
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P1.Places
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Profile.Basic
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.ProfileBasic
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Profile.BV
import Mathlib.NumberTheory.Chebyshev

/-!
# Distant translates

The displacement formula beyond the horizon of the two supports.
Rate 1/2 in the error due to archimedean places and finitely many
primes. Discarding powers from j on (notably j = 3) costs 1/j
in this exponent, by Chebyshev.
-/

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Displacement

open P1 Common _root_.MeasureTheory MeasureTheory Real Set Filter Asymptotics

variable {F : Level} {p q : Profile}

namespace Forward

variable (h : Forward F p q)
include h

lemma contact_eq :
    p.contact q = (∑' l, primeSum F l univ p q) + infinitePart F p q := by
  have hi := off_diagonal h.hp h.hq h.hd
  rw [hi.2, integral_prod_symm _ hi.1]
  trans half F p q
  · rw [half, h.front_eq]
    rfl
  simp only [h.toOff.half_split, h.finitePart_eq]

lemma error_eq (primes : Set Nat.Primes) (J : Set ℕ+) :
    primePair F primes J p q - p.cross q =
      infinitePart F p q + (∑' l : ↥(primesᶜ), primeSum F l J p q) +
        ∑' l, primeSum F l Jᶜ p q := by
  have he := h.contact_eq
  simp only [Profile.contact, ← primeSum_add_compl F _ J h.hp.compact h.hq.compact] at he
  have hs J := summable_primeSum F J h.hp.compact h.hq.compact
  rw [(hs J).tsum_add (hs Jᶜ),
    ← ((hs J).subtype primes).tsum_add_tsum_compl ((hs J).subtype primesᶜ)] at he
  unfold primePair
  linarith only [he]

end Forward

structure Slice (F : Level) (p q : Profile) (a R C : ℝ) : Prop extends Off F p q where
  radius : 0 ≤ R
  height : 0 ≤ C
  gap : 1 ≤ a - R
  support : ∀ y : F.Time, y.t ∉ Icc (a-R) (a+R) → wave F p q y = 0
  upper : ∀ y, wave F p q y ≤ C * exp (-a/2)

lemma eventual_slice (hp : p.Phase F) (hq : q.Phase F) :
    ∃ R C, ∀ᶠ a in atTop, Slice F p (q.U ⟨a,1⟩) a R C := by
  obtain ⟨C, hC⟩ := wave_bounded F p q
  obtain ⟨R, hR⟩ := wave_support F hp.compact hq.compact
  obtain ⟨u, hu⟩ := hp.compact
  obtain ⟨v, hv⟩ := hq.compact
  refine ⟨|R|, C, ?_⟩
  filter_upwards [eventually_gt_atTop (u+v), eventually_ge_atTop (1 + |R|)] with a ha h
  refine ⟨⟨hp, hq.U _, ?_⟩, abs_nonneg _, (abs_nonneg _).trans (hC 1), by linarith, ?_, ?_⟩
  · filter_upwards with x
    rw [Profile.U_apply]
    by_contra he
    obtain ⟨hx, hq⟩ := mul_ne_zero_iff.mp he
    have h' := hv _ (mul_ne_zero_iff.mp hq).2
    rw [TimeType.mul_t, TimeType.inv_t] at h'
    linarith [hu x hx, le_abs_self x.t, neg_le_abs (x.t + -a)]
  · intro y hy
    rw [wave_U_right, hR, mul_zero]
    by_contra! he
    rw [TimeType.mul_t, abs_le] at he
    exact hy ⟨by linarith [le_abs_self R], by linarith [le_abs_self R]⟩
  · intro y
    rw [wave_U_right, mul_comm C]
    exact mul_le_mul_of_nonneg_left (le_of_abs_le (hC _)) (exp_pos _).le

namespace Slice

variable {a R C : ℝ} (h : Slice F p q a R C)

lemma avg_le {ι : Type*} [Fintype ι] (f : ι → ℝ) {B : ℝ} (hB : 0 ≤ B)
    (hf : ∀ i, |f i| ≤ B) :
    |∑ i, (Nat.card ι : ℝ)⁻¹ * f i| ≤ B := by
  cases isEmpty_or_nonempty ι
  · simp [hB]
  have hi : 0 < (Fintype.card ι : ℝ) := by exact_mod_cast Fintype.card_pos
  rw [← Finset.mul_sum, Nat.card_eq_fintype_card, abs_mul, abs_of_pos (inv_pos.mpr hi),
    inv_mul_le_iff₀ hi]
  simpa using (Finset.abs_sum_le_sum_abs _ _).trans
    (Finset.sum_le_sum (s := Finset.univ) fun i _ ↦ hf i)

include h

lemma pos : 0 < a - R := zero_lt_one.trans_le h.gap

lemma forward : Forward F p q :=
  ⟨h.toOff, fun y hy ↦ h.support y fun he ↦ (h.pos.trans_le he.1).not_ge hy⟩

lemma integral_bound (w : Place F) :
    |∫ y, front F p q y ∂gamma F w| ≤
      C * exp (-a/2) * (gamma F w).real {y | y.t ∈ Icc (a-R) (a+R)} := by
  rw [h.forward.front_eq, ← setIntegral_eq_integral_of_forall_compl_eq_zero
    (s := {y : F.Time | y.t ∈ Icc (a-R) (a+R)}) h.support]
  rw [← Real.norm_eq_abs]
  apply norm_setIntegral_le_of_norm_le_const (gamma_Icc_lt_top w h.pos _)
  intro y _
  rw [norm_of_nonneg (h.toOff.nonneg _)]
  exact h.upper _

def fee (a R C : ℝ) := C * exp (-a/2) * (4*R + 1)

lemma fee_nonneg : 0 ≤ fee a R C :=
  mul_nonneg (mul_nonneg h.height (exp_pos _).le) (by linarith [h.radius])

lemma arch_bound : |infinitePart F p q| ≤ fee a R C := by
  let := Fintype.ofFinite (IPlace F)
  simp only [infinitePart, tsum_fintype, mass_infinite]
  apply avg_le _ h.fee_nonneg
  intro w
  refine (h.integral_bound _).trans (mul_le_mul_of_nonneg_left ?_
    (mul_nonneg h.height (exp_pos _).le))
  apply ENNReal.toReal_le_of_le_ofReal (by linarith [h.radius])
  refine (gamma_infinite_Icc_le w h.pos).trans ?_
  rw [show a+R-(a-R) = 2*R by ring, ← ENNReal.ofReal_mul
    (mul_nonneg (by norm_num) (idDensity_nonneg _))]
  apply ENNReal.ofReal_le_ofReal
  have hb : idDensity (a-R) ≤ 1 := by
    apply (idDensity_le zero_lt_one h.gap).trans
    simpa using abs_mul_idDensity_le 1
  linarith [mul_le_mul_of_nonneg_right hb h.radius]

lemma prime_bound (l : Nat.Primes) (J) :
    |primeSum F l J p q| ≤ fee a R C * log l := by
  have hn J := primeSum_nonneg F l J h.hp.nonneg h.hq.nonneg
  rw [abs_of_nonneg (hn J)]
  apply le_trans (le_add_of_nonneg_right (hn Jᶜ))
  rw [primeSum_add_compl F l J h.hp.compact h.hq.compact, ← h.forward.finitePart_eq]
  simp only [finitePart, mass_finite]
  apply le_of_abs_le
  apply avg_le _ (mul_nonneg h.fee_nonneg (log_prime_pos _).le)
  intro w
  rw [fee, mul_assoc]
  refine (h.integral_bound _).trans (mul_le_mul_of_nonneg_left ?_
    (mul_nonneg h.height (exp_pos _).le))
  rw [Measure.real, gamma_finite_Icc_eq _ h.pos, place_above, ENNReal.toReal_ofReal
    (mul_nonneg (by positivity) (log_prime_pos _).le)]
  have hl := le_of_abs_le (card_steps_err (log_prime_pos l)
    (show a-R ≤ a+R by linarith [h.radius]))
  have hb : 1/2 ≤ log l := by
    apply le_trans _ (log_two_le_log_prime l)
    have e := log_le_sub_one_of_pos (show (0:ℝ) < 2⁻¹ by norm_num)
    rw [log_inv] at e
    linarith
  linarith [mul_le_mul_of_nonneg_left hb h.radius]

variable {J : Set ℕ+} {d : ℝ}

lemma late_zero (hd : 0 ≤ d) (hJ : ∀ j ∉ J, 1 ≤ d * (j : ℕ))
    {l : Nat.Primes} (hl : d * (a+R) < log l) :
    primeSum F l Jᶜ p q = 0 := by
  apply primeSum_eq_zero
  intro j hj
  refine ⟨primeBand_wave_zero (fun _ ↦ h.support _ ?_), h.forward.band_rev _ _⟩
  intro hy
  apply hl.not_ge
  calc
    _ ≤ d * (j : ℕ) * log l := le_mul_of_one_le_left (log_prime_pos _).le (hJ j hj)
    _ ≤ d * (a+R) := by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hy.2 hd

omit h in
lemma cheb (L : ℝ) :
    ∑ l ∈ (finite_log_prime_le L).toFinset, log l ≤ log 4 * exp L := by
  refine le_of_eq_of_le ?_ (Chebyshev.theta_le_log4_mul_x (exp_pos L).le)
  have hm (l : Nat.Primes) : log l ≤ L ↔ l.val ≤ ⌊exp L⌋₊ :=
    (log_le_iff_le_exp (by exact_mod_cast l.prop.pos)).trans (Nat.le_floor_iff (exp_pos L).le).symm
  rw [Chebyshev.theta]
  apply Finset.sum_bij (fun l _ ↦ l.val)
  · intro l hl
    exact Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨l.prop.pos,
      (hm l).mp ((finite_log_prime_le L).mem_toFinset.mp hl)⟩, l.prop⟩
  · exact fun _ _ _ _ ↦ Subtype.ext
  · intro n hn
    obtain ⟨hn, hp⟩ := Finset.mem_filter.mp hn
    exact ⟨⟨n,hp⟩, (finite_log_prime_le _).mem_toFinset.mpr ((hm _).mpr (Finset.mem_Ioc.mp hn).2), rfl⟩
  · intros; rfl

lemma late_bound (hd : 0 ≤ d) (hJ : ∀ j ∉ J, 1 ≤ d * (j : ℕ)) :
    |∑' l, primeSum F l Jᶜ p q| ≤ fee a R C * (log 4 * exp (d*(a+R))) := by
  rw [tsum_eq_sum (s := (finite_log_prime_le (d*(a+R))).toFinset)]
  · refine (Finset.abs_sum_le_sum_abs ..).trans (le_trans ?_
      (mul_le_mul_of_nonneg_left (cheb _) h.fee_nonneg))
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun l _ ↦ h.prime_bound l _
  · exact fun l hl ↦ h.late_zero hd hJ
      (lt_of_not_ge fun he ↦ hl ((finite_log_prime_le _).mem_toFinset.mpr he))

variable {primes : Set Nat.Primes}

lemma omitted_bound (hS : primesᶜ.Finite) (J) :
    |∑' l : ↥(primesᶜ), primeSum F l J p q| ≤
      fee a R C * ∑' l : ↥(primesᶜ), log l.val := by
  let := hS.fintype
  rw [tsum_fintype, tsum_fintype, Finset.mul_sum]
  exact (Finset.abs_sum_le_sum_abs ..).trans (Finset.sum_le_sum fun l _ ↦ h.prime_bound _ _)

def cost (R C d : ℝ) (primes : Set Nat.Primes) :=
  C * (4*R + 1) * ((1 + ∑' l : ↥(primesᶜ), log l.val) + log 4) * exp (d*R)

lemma bound (hS : primesᶜ.Finite) (hd : 0 ≤ d) (hJ : ∀ j ∉ J, 1 ≤ d * (j : ℕ)) :
    |primePair F primes J p q - p.cross q| ≤ cost R C d primes * exp ((d-1/2)*|a|) := by
  have ha : 0 ≤ a := by linarith [h.gap, h.radius]
  rw [h.forward.error_eq, abs_of_nonneg ha]
  refine (abs_add_le ..).trans ((add_le_add
    ((abs_add_le ..).trans (add_le_add h.arch_bound (h.omitted_bound hS J)))
    (h.late_bound hd hJ)).trans ?_)
  let S := ∑' l : ↥(primesᶜ), log l.val
  have hs : 0 ≤ S := tsum_nonneg fun _ ↦ (log_prime_pos _).le
  have he := one_le_exp (mul_nonneg hd (add_nonneg ha h.radius))
  calc
    _ ≤ fee a R C * (1 + S + log 4) * exp (d*(a+R)) := by
      change _ + fee a R C * S + _ ≤ _
      linear_combination mul_le_mul_of_nonneg_left he
        (mul_nonneg h.fee_nonneg (show 0 ≤ 1 + S by positivity))
    _ = _ := by
      rw [mul_add d, exp_add, show (d-1/2)*a = d*a + -a/2 by ring, exp_add]
      unfold fee cost S
      ring

end Slice

/-! ## Asymptotics and extension -/

def Decay (F : Level) (primes : Set Nat.Primes) (J : Set ℕ+) (d : ℝ)
    (L : Filter ℝ) (p q : Profile) : Prop :=
  (fun a ↦ primePair F primes J p (q.U ⟨a,1⟩) - p.cross (q.U ⟨a,1⟩))
    =O[L] fun a ↦ exp ((d-1/2)*|a|)

variable {primes : Set Nat.Primes} {J : Set ℕ+} {d : ℝ}

public lemma cross_U (p q : Profile) (z : TimeAxis) :
    (p.U z).cross (q.U z) = p.cross q := by
  simp only [Profile.cross, ← Profile.U_add, Profile.energy_U]

lemma Decay.flip_of {L L' : Filter ℝ} (h : Decay F primes J d L p q)
    (hL : Tendsto Neg.neg L' L) : Decay F primes J d L' q p := by
  unfold Decay at *
  apply (h.comp_tendsto hL).congr
  · intro a
    simp only [Function.comp_apply]
    rw [← primePair_U F primes J _ _ a, ← cross_U _ _ ⟨a,1⟩, Profile.U_U,
      show (⟨-a,1⟩ : TimeAxis) * ⟨a,1⟩ = 1 by ext <;> simp, Profile.U_one,
      primePair_comm, Profile.cross_comm]
  · intro a
    simp

lemma Decay.flip (h : Decay F primes J d (cocompact ℝ) p q) :
    Decay F primes J d (cocompact ℝ) q p :=
  h.flip_of (Homeomorph.neg ℝ).map_cocompact.le

lemma Decay.of_phase
    (hpF : p.AtLevel F) (hp : p.Compact) (hpB : p.BV)
    (hq : q.Compact) (hqB : q.BV)
    (h : ∀ r : Profile, r.Phase F → Decay F primes J d (cocompact ℝ) r q) :
    Decay F primes J d (cocompact ℝ) p q := by
  unfold Decay at *
  have hp' : p⁺.Phase F := ⟨posPart_nonneg _, hp.posPart, hpF.posPart, hpB.posPart⟩
  have hn : p⁻.Phase F := ⟨negPart_nonneg _, hp.negPart, hpF.negPart, hpB.negPart⟩
  refine ((h _ hp').sub (h _ hn)).congr (fun a ↦ ?_) (fun _ ↦ rfl)
  rw [sub_eq_iff_eq_add.mp (posPart_sub_negPart p),
    hpB.cross_add_left hn.bv (hqB.U _),
    primePair_add_left F primes J hp hn.compact (hq.U _)]
  ring

variable (hS : primesᶜ.Finite) (hd : 0 ≤ d) (hJ : ∀ j ∉ J, 1 ≤ d * (j : ℕ))
include hS hd hJ

lemma decay_top (hp : p.Phase F) (hq : q.Phase F) :
    Decay F primes J d atTop p q := by
  obtain ⟨R, C, h⟩ := eventual_slice hp hq
  rw [Decay, isBigO_iff]
  refine ⟨Slice.cost R C d primes, ?_⟩
  filter_upwards [h] with a ha
  rw [norm_of_nonneg (exp_pos _).le]
  exact ha.bound hS hd hJ

lemma decay_phase (hp : p.Phase F) (hq : q.Phase F) :
    Decay F primes J d (cocompact ℝ) p q := by
  rw [cocompact_eq_atBot_atTop]
  exact IsBigO.sup ((decay_top hS hd hJ hq hp).flip_of tendsto_neg_atBot_atTop)
    (decay_top hS hd hJ hp hq)

public lemma decay (hpF : p.AtLevel F) (hp : p.Compact) (hpB : p.BV)
    (hqF : q.AtLevel F) (hq : q.Compact) (hqB : q.BV) :
    (fun a ↦ primePair F primes J p (q.U ⟨a,1⟩) - p.cross (q.U ⟨a,1⟩))
      =O[cocompact ℝ] (fun a ↦ exp ((d-1/2)*|a|)) :=
  Decay.of_phase hpF hp hpB hq hqB fun _ hr ↦
    (Decay.of_phase hqF hq hqB hr.compact hr.bv fun _ hr' ↦ decay_phase hS hd hJ hr' hr).flip

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Displacement
