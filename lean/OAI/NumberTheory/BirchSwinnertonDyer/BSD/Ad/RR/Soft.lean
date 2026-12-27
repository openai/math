module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.RR.Stamp

/-! # Soft bounds, coefficients and tails -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.RR
open Set Filter Topology Metric RS
open scoped Classical

variable {X : Type} [MetricSpace X] [Surface X]

open Laurent Note
variable {R S : ℝ} {p : Gauge X} {f g : X → ℂ} {x y : X}
variable {m : ℂ → ℂ} {z w : ℂ} {k : ℤ} {N : ℕ}


variable {n : ℂ → ℂ} {B C s t : ℝ}

lemma soft_analytic (h : ∀ z, ‖z‖ ≤ R → AnalyticAt ℂ m z ∧ ‖m z‖ ≤ B) : Soft R m B := by
  intro z hz
  obtain ⟨ha,hB⟩ := h z hz
  have hh := holAt_complex.mpr ha
  exact ⟨hh.depth,by rwa [hh.fill_eq]⟩

namespace Soft

lemma nonneg (h : Soft R m B) (hR : 0 ≤ R) : 0 ≤ B :=
  (norm_nonneg _).trans (h 0 (by simpa)).2

lemma shrink (h : Soft R m B) (hS : S ≤ R) : Soft S m B := fun z hz => h z (hz.trans hS)

lemma analytic (h : Soft R m B) (hz : ‖z‖ ≤ R) : AnalyticAt ℂ (fill m) z :=
  holAt_complex.mp (h _ hz).1.fill_hol

lemma add (h : Soft R m B) (g : Soft R n C) : Soft R (m+n) (B+C) := by
  intro z hz
  refine ⟨(h z hz).1.add (g z hz).1,?_⟩
  rw [map_add,Pi.add_apply]
  exact (norm_add_le ..).trans (add_le_add (h z hz).2 (g z hz).2)

lemma sub (h : Soft R m B) (g : Soft R n C) : Soft R (m-n) (B+C) := by
  intro z hz
  refine ⟨(h z hz).1.sub (g z hz).1,?_⟩
  rw [map_sub,Pi.sub_apply]
  exact (norm_sub_le ..).trans (add_le_add (h z hz).2 (g z hz).2)

lemma mul (h : Soft R m B) (g : Soft R n C) : Soft R (m*n) (B*C) := by
  intro z hz
  refine ⟨(h z hz).1.mul_reg (g z hz).1,?_⟩
  rw [fill_mul (h z hz).1 (g z hz).1,norm_mul]
  exact mul_le_mul (h z hz).2 (g z hz).2 (norm_nonneg _)
    ((norm_nonneg _).trans (h z hz).2)

lemma comp (h : Soft R m B) (hn : ∀ z, ‖z‖ ≤ S → ÉtAt n z ∧ ‖n z‖ ≤ R) :
    Soft S (m ∘ n) B := by
  intro z hz
  obtain ⟨he,hz'⟩ := hn z hz
  obtain ⟨hd,hB⟩ := h _ hz'
  exact ⟨hd.comp he, by rwa [fill_comp he hd]⟩

lemma shift (h : Soft R m B) (hz : ‖z‖ + S ≤ R) : Soft S (offset z m) B :=
  h.comp (n:=(z + ·)) fun _ hw =>
    ⟨ét_add_left ..,(norm_add_le ..).trans ((add_le_add_right hw _).trans hz)⟩

lemma cauchy (h : Soft R m B) (hR : 0 < R) (i : ℕ) :
    ‖coeff i m‖ ≤ R⁻¹ ^ i * B := by
  have h0 := (h 0 (by simpa using hR.le)).1
  rw [coeff_congr _ h0.mer.fill_eq.symm]
  simpa using norm_coeff_le i hR (fun _ _ hz => h.analytic hz) (fun z hz => (h z hz.le).2)

lemma cauchy_one (h : Soft R m B) (hR : 1 ≤ R) (i : ℕ) : ‖coeff i m‖ ≤ B := by
  simpa using (h.shrink hR).cauchy one_pos i

lemma schwarz (h : Soft R m B) (hR : 0 < R) (hS : 0 ≤ S) (hs : S ≤ R) (hm : Starts N m) :
    Soft S m ((S/R)^N * B) := by
  intro z hz
  have hz' := hz.trans hs
  refine ⟨(h z hz').1,?_⟩
  have hB := h.nonneg hR.le
  have h0 := (h 0 (by simpa using hR.le)).1
  by_cases hz0 : z = 0
  · subst z
    rcases N with _|N
    · simpa using (h 0 hz').2
    · rw [h0.depth_one_iff.mp (depth_complex.mpr (hm.weaken (by omega))),norm_zero]
      positivity
  have hle := (hm.congr h0.mer.fill_eq.symm).norm_le hR
    (fun _ _ hz => h.analytic hz) (fun z hz => (h z hz.le).2) z hz0 hz'
  rw [zpow_natCast] at hle
  exact hle.trans (by gcongr)

end Soft

def posExp : Fin N → ℤ := fun i => i

lemma posExp_inj : Function.Injective (posExp (N:=N)) :=
  Int.ofNat_injective.comp Fin.val_injective

lemma posExp_span (h : 0 ≤ k) (h' : k < N) : ∃ i : Fin N, posExp i = k :=
  ⟨⟨k.toNat,by omega⟩,Int.toNat_of_nonneg h⟩

def taylor (N : ℕ) (m : ℂ → ℂ) := poly (posExp (N:=N)) fun i => coeff i m

lemma taylor_eq (N : ℕ) (m : ℂ → ℂ) (z : ℂ) :
    taylor N m z = ∑ i : Fin N, z^i.val * coeff i m := by simp [taylor,poly,posExp]

lemma taylor_tail (h : Starts 0 m) (N : ℕ) : Starts N (m - taylor N m) :=
  h.tail posExp_inj fun _ => posExp_span

lemma taylor_hol (N : ℕ) (m : ℂ → ℂ) (z : ℂ) : HolAt (taylor N m) z := by
  rw [show taylor N m = _ from funext (taylor_eq N m),holAt_complex]
  exact Finset.analyticAt_fun_sum _ fun _ _ => (analyticAt_id.pow _).mul analyticAt_const

namespace Soft

lemma trunc (h : Soft R m B) (ht : 0 ≤ t) (htr : t < R) (N : ℕ) :
    Soft t (taylor N m) ((1-t/R)⁻¹ * B) := by
  have hR := ht.trans_lt htr
  have hB := h.nonneg hR.le
  refine soft_analytic fun z hz => ⟨holAt_complex.mp (taylor_hol ..),?_⟩
  rw [taylor_eq]
  calc
    _ ≤ ∑ i : Fin N, (t/R)^i.val * B := by
      refine norm_sum_le_of_le _ fun i _ => ?_
      rw [norm_mul,norm_pow,div_eq_mul_inv,mul_pow,mul_assoc]
      gcongr
      exact h.cauchy hR i
    _ ≤ _ := by
      rw [← Finset.sum_mul,Fin.sum_univ_eq_sum_range (fun i => (t/R)^i)]
      gcongr
      have he := hasSum_geometric_of_lt_one (by positivity) ((div_lt_one hR).mpr htr)
      rw [← he.tsum_eq]
      exact he.summable.sum_le_tsum _ fun _ _ => by positivity

end Soft

def tailK (t R : ℝ) := 1+(1-t/R)⁻¹

lemma tailK_pos (hR : 0 < R) (htr : t < R) : 0 < tailK t R := by
  have := sub_pos.mpr ((div_lt_one hR).mpr htr)
  unfold tailK; positivity

lemma Soft.tail (h : Soft R m B) (hs : 0 < s) (hst : s ≤ t) (htr : t < R) (N : ℕ) :
    Soft s (m - taylor N m) ((tailK t R * B) * (s/t)^N) := by
  have ht := hs.trans_le hst
  have hR := ht.trans htr
  rw [mul_comm,tailK,add_mul,one_mul]
  exact ((h.shrink htr.le).sub (h.trunc ht.le htr N)).schwarz ht hs.le hst
    (taylor_tail (depth_complex.mp (h 0 (by simpa using hR.le)).1) N)

lemma minus_eq (i : ℕ) : minus i = -((i+1:ℕ):ℤ) := by unfold minus; omega

lemma minus_pow (w : ℂ) (i : ℕ) : w ^ minus i = w⁻¹ ^ (i+1) := by
  rw [minus_eq,zpow_neg,zpow_natCast,inv_pow]

lemma minus_bound (i : ℕ) (hw : ‖w‖⁻¹ ≤ B) : ‖w ^ minus i‖ ≤ B ^ (i+1) := by
  rw [minus_pow,norm_pow,norm_inv]; gcongr

lemma tone_collar {d : ℝ} (hd : 0 < d) (hz : ‖z‖+d ≤ s) (R : ℝ) (i : ℕ) :
    Collar R s (tone z (minus i)) (d⁻¹ ^ (i+1)) := by
  have h w (hw : ‖w‖ ∈ Icc s R) : d ≤ ‖w-z‖ := by linarith [hw.1,norm_le_norm_sub_add w z]
  exact ⟨by positivity,
    fun w hw => tone_hol (sub_ne_zero.mp (norm_pos_iff.mp (hd.trans_le (h w hw)))) _,
    fun w hw => minus_bound _ ((inv_le_inv₀ (hd.trans_le (h w hw)) hd).mpr (h w hw))⟩

lemma collar_one (hz : ‖z‖+1 ≤ s) (R : ℝ) (i : ℕ) :
    Collar R s (tone z (minus i)) 1 := by simpa using tone_collar zero_lt_one hz R i

open Real (exp)

lemma pow_exp (u : ℝ) (n : ℕ) : exp u ^ n = exp (u*n) := by rw [mul_comm,Real.exp_nat_mul]

lemma crude (B A : ℝ) (hA : 0 ≤ A) :
    ∀ᶠ C in atTop, ∀ n : ℕ, B*A^n ≤ C*exp (C*n) := by
  filter_upwards [eventually_ge_atTop B,eventually_ge_atTop A] with C hB hA' n
  rw [← pow_exp]
  exact mul_le_mul hB (pow_le_pow_left₀ hA (by linarith [Real.add_one_le_exp C]) n)
    (by positivity) (hA.trans hA')

lemma small_rate (hR : 1 < R) (k : ℝ) :
    ∃ a : ℝ, 0 < a ∧ exp (k*a) < R := by
  have h : ContinuousAt (fun a => exp (k*a)) 0 := by fun_prop
  exact (eventually_mem_nhdsWithin.and
    ((h.eventually (gt_mem_nhds (by simpa))).filter_mono
      (nhdsWithin_le_nhds (s:=Ioi (0:ℝ))))).exists

lemma pow_exp_div {a b : ℝ} (n : ℕ) :
    (exp a / exp b)^n = exp ((a-b)*n) := by rw [← Real.exp_sub,pow_exp]

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.RR
