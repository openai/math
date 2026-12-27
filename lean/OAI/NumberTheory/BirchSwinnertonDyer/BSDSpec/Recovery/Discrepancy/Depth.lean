module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Recovery.Target.Flux
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Recovery.Moment.Defs
import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Recovery.P5RecoveryTarget
import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Recovery.Moment.API

/-! # Energy to matrix discrepancy, uniform in bounded weights -/

set_option autoImplicit false

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Recovery.Discrepancy

open Filter Real Moment Kernel
open Complex (I)

lemma mem_primes {x : ℝ} {n : ℕ} : n ∈ primes x ↔ n.Prime ∧ log n ≤ 8*x := by
  rw [primes, Finset.mem_filter, and_comm, and_congr_right_iff]
  intro hp
  rw [terms, Finset.mem_Icc, and_iff_right (show 1 ≤ n from hp.pos), Nat.le_floor_iff (exp_pos _).le,
    log_le_iff_le_exp (by exact_mod_cast hp.pos)]

lemma primes_mono : Monotone primes :=
  fun _ _ le _ hm => mem_primes.mpr ⟨(mem_primes.mp hm).1,
    (mem_primes.mp hm).2.trans (mul_le_mul_of_nonneg_left le (by norm_num))⟩

open Sonar

/-! Higher powers: square summable -/

private lemma flux_size (T : Target) (p : ℕ) (hp : p.Prime) (k : ℕ) :
    T.flux (p^(k+2)) ^ 2 ≤
      (8*(T.g:ℝ))^2 * (p:ℝ)^(-(3/2 : ℝ)) * (1/2:ℝ)^k := by
  have hp2 : (2:ℝ) ≤ p := by exact_mod_cast hp.two_le
  have hp1 : (1:ℝ) ≤ p := by linarith
  have hp0 : (0:ℝ) < p := by linarith
  rw [T.flux_primePow hp (by omega), Nat.cast_pow, div_pow, mul_pow, neg_sq]
  calc
    _ ≤ (((p:ℝ)^(1/4:ℝ)/(1/4))^2 * (2*(T.g:ℝ)*√p^(k+2))^2) / ((p:ℝ)^(k+2))^2 := by
      rw [← sq_abs (↑(T.t p _) : ℝ)]
      gcongr
      · exact log_le_rpow_div hp0.le (by norm_num)
      · exact T.trace_bound ..
    _ = (8*(T.g:ℝ))^2 * (p:ℝ)^(-(3/2 : ℝ)) * (1/(p:ℝ))^k := by
      have e : ((p:ℝ)^(1/4:ℝ))^2 = (p:ℝ)^(-(3/2 : ℝ)) * (p:ℝ)^2 := by
        rw [← rpow_mul_natCast hp0.le, ← rpow_natCast (n := 2), ← rpow_add hp0]
        norm_num
      rw [div_pow, e, mul_pow, ← pow_right_comm _ 2, sq_sqrt hp0.le, div_pow (1:ℝ) p]
      field_simp
      ring
    _ ≤ _ := by gcongr

lemma summable_rest (T : Target) :
    Summable (fun n => if n.Prime then 0 else T.flux n ^ 2) := by
  let f (n : ℕ) := if n.Prime then 0 else T.flux n ^ 2
  have hs : Summable (fun i => f (size (fun p : Nat.Primes => p.val) i)) := by
    have s := T.radio.toCarrier.toBand.summable_q (σ := 3/2) (by norm_num)
    have sg : Summable (fun k : ℕ => (1/2:ℝ)^k) :=
      summable_geometric_of_lt_one (by norm_num) (by norm_num)
    refine (((s.mul_left ((8*(T.g:ℝ))^2)).mul_of_nonneg sg ?_ ?_).mul_left 2).of_nonneg_of_le
      (fun i => by dsimp only [f]; split <;> positivity) ?_
    · intro p; simp only [Pi.zero_apply]; positivity
    · intro k; simp only [Pi.zero_apply]; positivity
    · rintro ⟨p,_|k⟩
      · rw [size, pow_one, show f p.val = 0 from ite_eq_left p.prop]
        positivity
      · rw [size]
        dsimp only [f]
        split
        · positivity
        · exact (flux_size T _ p.prop k).trans_eq (by ring)
  exact ((Target.hasSum_size f (fun n hn => by simp [f, T.flux_zero hn]) _).mpr
    hs.hasSum).summable

variable {ι : Type} [Fintype ι] (E : ι → Target) (D : ι → ι → ℝ)

/-- Pairwise weighted prime asymptotics up to log-prime s. -/
def Match : Prop :=
  ∀ i j, ∃ A : ℝ, ∀ s : ℝ, 1 ≤ s →
    |(∑ p ∈ primes (s/8), (E i).flux p * (E j).flux p) - D i j * (s^2/2)| ≤ A

def mass (α : ι → ℝ) : ℝ := ∑ i, ∑ j, α i * α j * D i j

structure Rich (α : ι → ℝ) : Prop where
  bound : ∀ i, |α i| ≤ 1
  mass : 1 ≤ mass D α

def wire (α : ι → ℝ) (Y : ℝ) (n : ℕ) : ℂ :=
  (↑(∑ i, α i * (E i).flux n : ℝ) : ℂ) * Complex.exp (-I*Y*log n)

lemma sq_wire (α : ι → ℝ) (Y : ℝ) (n : ℕ) :
    ‖wire E α Y n‖^2 = (∑ i, α i * (E i).flux n)^2 := by
  rw [wire, norm_mul, Complex.norm_exp, Complex.norm_real, Real.norm_eq_abs,
    Complex.mul_re, Complex.ofReal_im, Complex.mul_re, Complex.ofReal_im]
  simp

private lemma small {x y : ℝ} (hx : |x| ≤ 1) : |x*y| ≤ |y| := by
  rw [abs_mul]
  exact mul_le_of_le_one_left (abs_nonneg y) hx

private lemma upper_mass :
    ∃ A : ℝ, ∀ {α : ι → ℝ}, Rich D α → mass D α ≤ A := by
  refine ⟨∑ i, ∑ j, |D i j|, fun {α} h => ?_⟩
  refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
  rw [mul_assoc]
  exact le_trans (le_abs_self _) ((small (h.bound i)).trans (small (h.bound j)))

lemma flow (hD : Match E D) :
    ∃ A : ℝ, ∀ {α : ι → ℝ}, Rich D α → ∀ Y s : ℝ, 1 ≤ s →
      |energy (wire E α Y) (primes (s/8)) - mass D α * (s^2/2)| ≤ A := by
  choose C hC using fun i j => hD i j
  refine ⟨∑ i, ∑ j, C i j, fun {α} h Y s hs => ?_⟩
  have e (n : ℕ) : ‖wire E α Y n‖ ^ 2 =
      ∑ i, ∑ j, α i * α j * ((E i).flux n * (E j).flux n) := by
    rw [sq_wire, pow_two, Finset.sum_mul]
    simp_rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  simp_rw [energy, e]
  rw [Finset.sum_comm, mass, Finset.sum_mul, ← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs ..).trans (Finset.sum_le_sum fun i _ => ?_)
  rw [Finset.sum_comm, Finset.sum_mul, ← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs ..).trans (Finset.sum_le_sum fun j _ => ?_)
  rw [← Finset.mul_sum, mul_assoc (_ * α j), ← mul_sub, mul_assoc]
  exact (small (h.bound i)).trans ((small (h.bound j)).trans (hC i j s hs))


lemma overflow :
    ∃ A : ℝ, ∀ {α : ι → ℝ}, Rich D α → ∀ Y L : ℝ,
      energy (wire E α Y) (rest L) ≤ A := by
  let g (n : ℕ) := (∑ _ : ι, (1:ℝ)) * ∑ i, if n.Prime then 0 else (E i).flux n ^ 2
  have hs : Summable g :=
    (summable_sum fun i _ => summable_rest (E i)).mul_left _
  refine ⟨∑' n, g n, fun {α} h Y L =>
    le_trans ?_ (hs.sum_le_tsum (rest L) (fun n _ => ?_))⟩
  · refine Finset.sum_le_sum fun n hn => ?_
    rw [sq_wire]
    simp only [g, ite_eq_right (Finset.mem_filter.mp hn).2]
    refine (Finset.sum_mul_sq_le_sq_mul_sq ..).trans ?_
    gcongr with i
    simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (h.bound i) 2
  · exact mul_nonneg (by positivity) (Finset.sum_nonneg fun i _ => by split <;> positivity)

/-- Energy survives even on this central band of offsets. -/
lemma power (hD : Match E D) :
    ∃ C ≥ (1:ℝ), ∀ᶠ L in atTop, ∀ t : ℝ, 0 ≤ t → t ≤ 6*L →
      ∀ {α : ι → ℝ}, Rich D α → ∀ Y : ℝ,
        energy (wire E α Y) (primes L) ≤ C * L^2 ∧ energy (wire E α Y) (rest L) ≤ C ∧
        L^2 ≤ C * energy (wire E α Y) (band L t) := by
  obtain ⟨A,hA⟩ := flow E D hD
  obtain ⟨M,hM⟩ := upper_mass D
  obtain ⟨F,hF⟩ := overflow E D
  let C := max (max 32 F) (32*M + 1)
  have hc : 32 ≤ C := le_max_of_le_left (le_max_left ..)
  refine ⟨C, by linarith, ?_⟩
  filter_upwards [eventually_ge_atTop 4,
    (tendsto_pow_atTop (by decide : 2 ≠ 0)).eventually (eventually_ge_atTop (32*A))]
    with L h4 hAL t ht ht' α h Y
  specialize hA h Y
  change 32*A ≤ L^2 at hAL
  refine ⟨?_, (hF h Y L).trans (le_max_of_le_left (le_max_right ..)), ?_⟩
  · have hi := (abs_le.mp (hA (8*L) (by linarith))).2
    rw [show 8*L/8 = L by ring] at hi
    have hm : 32 * mass D α + 1 ≤ C := le_max_of_le_right (by gcongr; exact hM h)
    linarith [mul_le_mul_of_nonneg_right hm (sq_nonneg L), sq_nonneg L]

  · have hb :
        energy (wire E α Y) (primes ((t+L/2)/8)) -
        energy (wire E α Y) (primes ((t+L/4)/8)) ≤ energy (wire E α Y) (band L t) := by
      unfold energy
      rw [← Finset.sum_sdiff_eq_sub (primes_mono (by linarith))]
      refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => sq_nonneg _)
      intro n hn
      rw [Finset.mem_sdiff, mem_primes, mem_primes] at hn
      obtain ⟨⟨hp,h2⟩,h1⟩ := hn
      have h1' := lt_of_not_ge (fun h0 => h1 ⟨hp,h0⟩)
      rw [band, Finset.mem_filter, mem_primes, abs_le]
      exact ⟨⟨hp, by linarith⟩, by constructor <;> linarith⟩
    have h1 := (abs_le.mp (hA (t+L/4) (by linarith))).2
    have h2 := (abs_le.mp (hA (t+L/2) (by linarith))).1
    have he : 3*L^2/32 ≤ (t+L/2)^2/2 - (t+L/4)^2/2 := by nlinarith only [ht,h4]
    have h3 := he.trans (le_mul_of_one_le_left ((by positivity : 0 ≤ 3*L^2/32).trans he) h.mass)
    have h4' : 0 ≤ energy (wire E α Y) (band L t) := Finset.sum_nonneg fun _ _ => sq_nonneg _
    linarith only [mul_le_mul_of_nonneg_right hc h4', hAL, h1, h2, h3, hb]

/-- Scale specialization throughout. -/
def depth (R : ℝ) := log R / 100

lemma depth_top : Tendsto depth atTop atTop := tendsto_log_atTop.atTop_div_const (by norm_num)

lemma eventually_scale : ∀ᶠ R in atTop, Scale R (depth R) := by
  filter_upwards [depth_top.eventually (eventually_ge_atTop 1), eventually_gt_atTop 0] with R h hR
  exact ⟨h, (by rw [depth, show 100 * (log R / 100) = log R by ring, exp_log hR])⟩

/-- Projecting for a large positive peek, even avoiding sparse columns. -/
def Appraise (c R L : ℝ) : Prop :=
  ∀ (α : ι → ℝ), Rich D α → ∀ Y t : ℝ, 0 ≤ t → t ≤ 6*L →
    ∀ Φ : ℝ → ℂ, (∀ v, ‖Φ v‖ ≤ phi (R*v)) →
    (∀ v, |v| ≤ 1 / √R → phi (R*v)/2 ≤ ‖Φ v‖) →
    ∀ {X : Type} (s : Finset X), s.card ≤ c*R*log R → ∀ col : X → Fin (d R L) → ℂ,
    ∃ ζ : ℂ, ‖ζ‖ = 1 ∧ (t = 0 → ζ = 1) ∧
    ∃ P : Mask (Fin (d R L)), (∀ x ∈ s, P.kills (col x)) ∧
      10^12*c*d R L*L ≤ (P.peek (ζ • total R L t Φ (wire E α Y))).re

theorem appraise (hD : Match E D) :
    ∃ c > 0, ∀ᶠ R in atTop, Appraise E D c R (depth R) := by
  obtain ⟨C,hC,hp⟩ := power E D hD
  obtain ⟨δ,hδ,hm⟩ := diagonals.detect C hC
  refine ⟨δ/10^12, by positivity, ?_⟩
  filter_upwards [eventually_scale, depth_top.eventually hp, depth_top.eventually hm] with
    R h hp' hm' α ha Y t ht ht' Φ hΦ lo X s card col
  obtain ⟨a,b,e⟩ := hp' t ht ht' ha Y
  have cc : s.card ≤ δ * d R (depth R) := calc
    _ ≤ δ / 10^12 * R * log R := card
    _ = δ * (R * depth R / 10^10) := by unfold depth; ring
    _ ≤ _ := by
      gcongr
      refine le_trans ?_ h.le_d
      have hz := mul_pos h.Rpos h.Lpos
      gcongr
      norm_num
  rw [show 10^12 * (δ / 10^12) = δ by ring]
  exact hm' _ h.rad _ _ _ hΦ lo a b e s cc col

end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Recovery.Discrepancy
