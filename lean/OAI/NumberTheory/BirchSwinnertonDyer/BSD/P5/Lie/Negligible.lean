module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Lie.Defs
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Lie

open Filter
open scoped ENNReal


/-! ## Calculus for negligible costs / lengths -/

/-- A negligible error allowance (for `c > 0`). -/
def decay (n : ℕ) (c : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (Real.exp (-c * Real.log n ^ 4))

variable {I J : Type*}

theorem event_n {P : ℕ → Prop} (h : ∀ᶠ n in atTop, P n) (n : I → ℕ) :
    ∀ᶠ i in comap n atTop, P (n i) :=
  tendsto_comap.eventually h

theorem neg_iff {n : I → ℕ} {f : I → ℝ≥0∞} :
    Negligible n f ↔ ∃ c : ℝ, 0 < c ∧ ∀ᶠ i in comap n atTop, f i ≤ decay (n i) c :=
  Iff.rfl

namespace decay

variable {a b : ℝ}

theorem negligible (n : I → ℕ) (ha : 0 < a) :
    Negligible n (fun i ↦ decay (n i) a) :=
  neg_iff.mpr ⟨a, ha, Eventually.of_forall fun _ ↦ le_rfl⟩

theorem anti (n) : Antitone (decay n) := by
  intro a b h
  unfold decay
  gcongr


theorem pow_mul_le (h : b < a) (k : ℕ) :
    ∀ᶠ n : ℕ in atTop, (n : ℝ≥0∞) ^ k * decay n a ≤ decay n b := by
  have he : ∀ᶠ n : ℕ in atTop, (k : ℝ) / (a - b) ≤ Real.log n ^ 3 :=
    ((tendsto_pow_atTop (by decide : 3 ≠ 0)).comp
      (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)).eventually (eventually_ge_atTop _)
  filter_upwards [he, eventually_ge_atTop 1] with n hlog hn
  have hn' : 1 ≤ (n : ℝ) := by exact_mod_cast hn
  rw [div_le_iff₀ (by linarith : 0 < a - b)] at hlog
  unfold decay
  rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_pow (by positivity),
    ← ENNReal.ofReal_mul (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  calc
    _ = Real.exp ((k : ℝ) * Real.log n + -a * Real.log n ^ 4) := by
      rw [Real.exp_add, Real.exp_nat_mul, Real.exp_log (by linarith)]
    _ ≤ _ := Real.exp_le_exp.mpr (by
      linarith only [mul_le_mul_of_nonneg_right hlog (Real.log_nonneg hn')])

theorem twice_le (h : b < a) :
    ∀ᶠ n in atTop, decay n a + decay n a ≤ decay n b := by
  filter_upwards [pow_mul_le h 1, eventually_ge_atTop 2] with n hn hn'
  refine le_trans ?_ hn
  rw [pow_one, ← two_mul]
  gcongr
  exact_mod_cast hn'

end decay


namespace Negligible

variable {n : I → ℕ} {f g : I → ℝ≥0∞}

theorem zero (n : I → ℕ) : Negligible n (fun _ ↦ 0) :=
  ⟨1, by norm_num, Eventually.of_forall fun _ ↦ bot_le⟩

theorem mono (hf : Negligible n f) (h : ∀ᶠ i in comap n atTop, g i ≤ f i) :
    Negligible n g := by
  obtain ⟨a, ha, h'⟩ := hf
  exact ⟨a, ha, (h.and h').mono fun i h2 ↦ h2.1.trans h2.2⟩

theorem of_le (hf : Negligible n f) (h : ∀ i, g i ≤ f i) :
    Negligible n g :=
  hf.mono (Eventually.of_forall h)

theorem reindex (hf : Negligible n f) (r : J → I) :
    Negligible (fun j ↦ n (r j)) (fun j ↦ f (r j)) := by
  obtain ⟨a, ha, h⟩ := hf
  refine ⟨a, ha, ?_⟩
  rw [show (fun j ↦ n (r j)) = n ∘ r from rfl, ← comap_comap]
  exact tendsto_comap.eventually h

theorem add (hf : Negligible n f) (hg : Negligible n g) :
    Negligible n (fun i ↦ f i + g i) := by
  obtain ⟨a, ha, h⟩ := neg_iff.mp hf
  obtain ⟨b, hb, h'⟩ := neg_iff.mp hg
  obtain ⟨c, hc, hc'⟩ := exists_between (lt_min ha hb)
  refine neg_iff.mpr ⟨c, hc, ?_⟩
  filter_upwards [h,h',event_n (decay.twice_le hc') n] with i hf hg hc

  exact (add_le_add (hf.trans (decay.anti _ (min_le_left ..)))
    (hg.trans (decay.anti _ (min_le_right ..)))).trans hc

theorem pow_mul (hf : Negligible n f) (k : ℕ) :
    Negligible n (fun i ↦ (n i : ℝ≥0∞) ^ k * f i) := by
  obtain ⟨a, ha, h⟩ := neg_iff.mp hf
  obtain ⟨c, hc, hc'⟩ := exists_between ha
  refine neg_iff.mpr ⟨c, hc, ?_⟩
  filter_upwards [h,event_n (decay.pow_mul_le hc' k) n] with i hf hc
  exact (mul_le_mul_right hf _).trans hc

theorem pow_mul_le_one (hf : Negligible n f) (k : ℕ) :
    ∀ᶠ i in comap n atTop, (n i : ℝ≥0∞) ^ k * f i ≤ 1 := by
  obtain ⟨a, ha, h⟩ := neg_iff.mp (hf.pow_mul k)
  filter_upwards [h] with i hf
  simpa [decay] using hf.trans (decay.anti _ ha.le)

theorem le_inv_pow (hf : Negligible n f) (k : ℕ) :
    ∀ᶠ i in comap n atTop, f i ≤ ((n i : ℝ≥0∞) ^ k)⁻¹ := by
  filter_upwards [hf.pow_mul_le_one k] with i h
  rwa [← one_div, ENNReal.le_div_iff_mul_le (by simp) (by simp), mul_comm]


theorem sum_fiber {K : I → Type*} [∀ i, Fintype (K i)]
    {f : ∀ i, K i → ℝ≥0∞}
    (hf : Negligible (fun i : Sigma K ↦ n i.1) (fun i ↦ f i.1 i.2))
    (k : ℕ) (hcard : ∀ᶠ i in comap n atTop, Fintype.card (K i) ≤ n i ^ k) :
    Negligible n (fun i ↦ ∑ j, f i j) := by
  obtain ⟨a, ha, h⟩ := neg_iff.mp hf
  apply ((decay.negligible n ha).pow_mul k).mono
  filter_upwards [event_n (eventually_comap.mp h) n, hcard] with i hf hc
  refine (Finset.sum_le_card_nsmul _ _ (decay (n i) a)
    (fun j _ ↦ hf ⟨i,j⟩ rfl)).trans ?_
  rw [nsmul_eq_mul, Finset.card_univ]
  gcongr
  exact_mod_cast hc

theorem sup_fiber {r : J → I} {f : J → ℝ≥0∞}
    (hf : Negligible (fun j ↦ n (r j)) f) :
    Negligible n (fun i ↦ ⨆ j, ⨆ (_ : r j = i), f j) := by
  obtain ⟨a, ha, h⟩ := neg_iff.mp hf
  refine neg_iff.mpr ⟨a, ha, ?_⟩
  filter_upwards [event_n (eventually_comap.mp h) n] with i hf
  refine iSup_le fun j ↦ iSup_le ?_
  rintro rfl
  exact hf j rfl

end Negligible


namespace Ops

variable {p : Nat.Primes} {O : Ops p} {n : I → ℕ}
variable {a b c : I → Type} [∀ i, Finite (a i)] [∀ i, Finite (b i)] [∀ i, Fintype (c i)]
variable {X Y : ∀ i, Matrix (a i) (b i) O.R}
variable {S : ∀ i, Matrix (a i) (c i) O.R} {T : ∀ i, Matrix (c i) (b i) O.R}

/-- Negligible cost for requested real log-radius `r`. -/
def Achieves (O : Ops p) (n : I → ℕ) (X : ∀ i, Matrix (a i) (b i) O.R) (r : I → ℝ) : Prop :=
  Negligible n (fun i ↦ O.cost (X i) (r i))

namespace Achieves

variable {r s t : I → ℝ}

theorem reindex (hx : O.Achieves n X t) (f : J → I) :
    O.Achieves (fun j ↦ n (f j)) (fun j ↦ X (f j)) (fun j ↦ t (f j)) :=
  Negligible.reindex hx f

variable [Laws O]

theorem mono (hx : O.Achieves n X s) (h : ∀ᶠ i in comap n atTop, s i ≤ t i) :
    O.Achieves n X t :=
  Negligible.mono hx (h.mono fun _ ↦ Laws.cost_mono _)

theorem neg (hx : O.Achieves n X s) : O.Achieves n (fun i ↦ -X i) s :=
  Negligible.of_le hx (fun _ ↦ (Laws.cost_neg ..).le)



theorem zero : O.Achieves n (fun i ↦ (0 : Matrix (a i) (b i) O.R)) t :=
  Negligible.of_le (Negligible.zero _) (fun _ ↦ (Laws.cost_zero _).le)

theorem add (hx : O.Achieves n X s) (hy : O.Achieves n Y t)
    (h : ∀ᶠ i in comap n atTop, s i + 1 ≤ r i ∧ t i + 1 ≤ r i) :
    O.Achieves n (fun i ↦ X i + Y i) r := by
  refine (Negligible.add hx hy).mono (h.mono fun i hi ↦ Laws.cost_add _ _ ?_)
  have he : ∀ a b : ℝ, a + 1 ≤ b → 2 * Real.exp a ≤ Real.exp b := by
    intro a b hab
    calc
      _ ≤ Real.exp 1 * _ := by
        gcongr
        linarith only [Real.add_one_le_exp 1]
      _ ≤ _ := by rw [← Real.exp_add, add_comm]; gcongr
  linarith only [he _ _ hi.1, he _ _ hi.2]

theorem mul (hx : O.Achieves n S s) (hy : O.Achieves n T t)
    (h : ∀ᶠ i in comap n atTop, s i + t i ≤ r i) :
    O.Achieves n (fun i ↦ S i * T i) r :=
  (Negligible.add hx hy).mono (h.mono fun _ hi ↦
    (Laws.cost_mono _ hi).trans (Laws.cost_mul ..))

theorem rsmul (hx : O.Achieves n X s)
    (h : ∀ᶠ i in comap n atTop, |r i| * Real.exp (s i) ≤ Real.exp (t i)) :
    O.Achieves n (fun i ↦ r i • X i) t :=
  Negligible.mono hx (h.mono fun _ ↦ Laws.cost_smul _)

end Achieves


theorem cost_sum [Laws O] {a b : Type} [Finite a] [Finite b]
    (s : Finset I) (X : I → Matrix a b O.R) (r : I → ℝ) (t : ℝ)
    (h : ∑ i ∈ s, Real.exp (r i) ≤ Real.exp t) :
    O.cost (∑ i ∈ s, X i) t ≤ ∑ i ∈ s, O.cost (X i) (r i) := by
  classical
  induction s using Finset.induction_on generalizing t with
  | empty => simp [Laws.cost_zero]
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi] at h
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    rcases s.eq_empty_or_nonempty with hem | hne
    · subst s
      simp only [Finset.sum_empty, add_zero, Real.exp_le_exp] at *
      exact Laws.cost_mono _ h
    let b := Real.log (∑ j ∈ s, Real.exp (r j))
    have hb : Real.exp b = ∑ j ∈ s, Real.exp (r j) :=
      Real.exp_log (Finset.sum_pos (fun _ _ ↦ Real.exp_pos _) hne)
    rw [← hb] at h
    exact (Laws.cost_add _ _ h).trans (add_le_add le_rfl (ih _ hb.ge))


theorem Achieves.sum [Laws O] {K : I → Type*} [∀ i, Fintype (K i)]
    {X : ∀ i, K i → Matrix (a i) (b i) O.R} {s t : I → ℝ}
    (h : O.Achieves (fun i : Sigma K ↦ n i.1) (fun i ↦ X i.1 i.2) (fun i ↦ s i.1))
    (k : ℕ) (hcard : ∀ᶠ i in comap n atTop, Fintype.card (K i) ≤ n i ^ k)
    (hst : ∀ᶠ i in comap n atTop, s i + k * Real.log (n i) ≤ t i) :
    O.Achieves n (fun i ↦ ∑ j, X i j) t := by
  apply (Negligible.sum_fiber (f := fun i j ↦ O.cost (X i j) (s i)) h k hcard).mono
  filter_upwards [hcard,hst,event_n (eventually_gt_atTop 0) n] with i hcard hst hn
  apply cost_sum
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  refine le_trans ?_ (Real.exp_le_exp.mpr hst)
  rw [add_comm, Real.exp_add, Real.exp_nat_mul, Real.exp_log (by exact_mod_cast hn)]
  gcongr
  exact_mod_cast hcard

end Ops



/-! ## Elementary scale inequalities -/

theorem event_nat (n : I → ℕ) (c : ℝ) :
    ∀ᶠ i in comap n atTop, c ≤ (n i : ℝ) :=
  event_n (tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop _)) n

theorem event_linear_sq (n : I → ℕ) (c : ℝ) {d : ℝ} (hd : 0 < d) :
    ∀ᶠ i in comap n atTop, c * n i ≤ d * (n i : ℝ)^2 := by
  filter_upwards [event_nat n (c / d)] with i hi
  rw [div_le_iff₀ hd] at hi
  calc
    _ ≤ ((n i : ℝ) * d) * _ := by gcongr
    _ = _ := by ring

private lemma absorb_two {x : ℝ} (hx : 2 ≤ x) (k l : ℕ) :
    x^k + x^l ≤ x^(max k l + 1) := by
  have : 1 ≤ x := by linarith
  rw [pow_succ]
  calc
    _ ≤ x^(max k l) * 2 := by rw [mul_two]; gcongr <;> simp
    _ ≤ _ := by gcongr

theorem event_pow_add (n : I → ℕ) (k l : ℕ) :
    ∀ᶠ i in comap n atTop,
      (n i : ℝ)^k + (n i : ℝ)^l ≤ (n i : ℝ)^(max k l + 1) :=
  (event_nat n 2).mono fun _ h => absorb_two h k l

theorem event_log (n : I → ℕ) (c : ℝ) :
    ∀ᶠ i in comap n atTop, c ≤ Real.log (n i) :=
  event_n ((Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually
    (eventually_ge_atTop _)) n

namespace Ops

theorem event_polylog_add (n : I → ℕ) (k l : ℕ) :
    ∀ᶠ i in comap n atTop,
      polylog k (n i) + polylog l (n i) ≤ polylog (max k l + 1) (n i) :=
  (event_log n 2).mono fun _ h => absorb_two h k l

theorem event_polylog_one (n : I → ℕ) (k : ℕ) :
    ∀ᶠ i in comap n atTop, 1 ≤ polylog k (n i) :=
  (event_log n 1).mono fun _ h => one_le_pow₀ h

theorem polylog_nonneg (k n : ℕ) : 0 ≤ polylog k n :=
  pow_nonneg (Real.log_natCast_nonneg _) _

theorem event_polylog_mono (n : I → ℕ) {k l : ℕ} (h : k ≤ l) :
    ∀ᶠ i in comap n atTop, polylog k (n i) ≤ polylog l (n i) :=
  (event_log n 1).mono fun _ h' => pow_le_pow_right₀ h' h

theorem event_polylog_linear (n : I → ℕ) (k : ℕ) {d : ℝ} (hd : 0 < d) :
    ∀ᶠ i in comap n atTop, polylog k (n i) ≤ d * (n i : ℝ) := by
  have h := (isLittleO_log_rpow_rpow_atTop k (by norm_num : (0:ℝ) < 1)).bound hd
  filter_upwards [event_n (tendsto_natCast_atTop_atTop.eventually h) n] with i hi
  rw [Real.rpow_natCast, Real.rpow_one, ← polylog,
    Real.norm_of_nonneg (polylog_nonneg k _), Real.norm_of_nonneg (Nat.cast_nonneg _)] at hi
  exact hi

theorem event_polylog_sq (n : I → ℕ) (k : ℕ) {d : ℝ} (hd : 0 < d) :
    ∀ᶠ i in comap n atTop, polylog k (n i) ≤ d * (n i : ℝ)^2 := by
  filter_upwards [event_polylog_linear n k hd,event_linear_sq n d hd] with _ ha hb
  exact ha.trans hb

end Ops
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Lie
