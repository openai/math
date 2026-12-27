module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Sonar.Earth.Wind
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Sonar.Shift
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.Rational.Bridge

/-! # Transferring the singularity to count series -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

namespace BSDSpec.Sonar.Earth

open Weighted Abelian Filter Set
open scoped Topology ComplexConjugate

open BSD.Sonar Clock Complex

variable {K : Type} [Field K] [NumberField K]
variable (A : Points K)

def past : Set ℂ := {z | -1/6 < z.re}

lemma cap_past : cap ⊆ past := by
  rintro z (hz|rfl)
  · change -1/6 < z.re; linarith
  · norm_num [past]

/-- Analytic correction to the count series; with specified value at zero. -/
def Correct (t : Bool) (x : ℝ) (U : Set ℂ) : Prop :=
  ∃ J : ℂ → ℂ, AnalyticOnNhd ℂ J U ∧ J 0 = x ∧
    ∀ z ∈ half, (full A (back t)).lap z - (full A now).lap z = J z

/-- Prime-square logarithm, made regular on U by subtracting τ log z. -/
def RegularSquare (U : Set ℂ) : Prop :=
  ∃ f : ℂ → ℂ, AnalyticOnNhd ℂ f U ∧ ∀ z : ℂ, 0 < z.re →
    HasSum (fun v => tones A.euler v 2 / (q v : ℂ)^(2 + z))
      (f z + A.tau * log z)

variable {A} (h : A.IsAV)

lemma tail_zero (A : Points K) (k k' : Clock) :
    (tail A k).lap 0 = (tail A k').lap 0 := by
  simp [Series.lap, Series.sum,Series.term,L,tail,full]

include h

private lemma correct {t : Bool} {x : ℝ} {U : Set ℂ} (hu : U ⊆ past)
    (f : ℂ → ℂ) (hf : AnalyticOnNhd ℂ f U) (hx : f 0 = x)
    (hs : ∀ z ∈ half, HasSum (fun v => if t then 0 else defect A (L z) v) (f z)) :
    Correct A t x U := by
  refine ⟨fun z => f z + ((tail A (back t)).lap z - (tail A now).lap z),
    hf.add (((tail_regular _ h).analytic.mono hu).sub ((tail_regular _ h).analytic.mono hu)), ?_,
    fun z hz => ?_⟩
  · dsimp; rw [tail_zero A _ now,sub_self,add_zero,hx]
  · refine sub_eq_iff_eq_add.mp ((move ?_ t).unique (hs z hz))
    exact fun k => ⟨(full_regular k h).lap hz,
      (tail_regular k h).lap (cap_past (half_cap hz))⟩

lemma correct_two : Correct A true 0 past :=
  correct h (Subset.refl _) _ analyticOnNhd_const (by simp) (fun _ _ => hasSum_zero)

lemma correct_one {U V : Set ℂ} (hs : RegularSquare A V)
    (hu : U ⊆ past) (huv : U ⊆ V) (h2 : MapsTo (fun z => 2*z) U V) :
    Correct A false ((A.tau : ℝ) / 2 * Real.log 2) U := by
  obtain ⟨f,hf,b⟩ := hs
  refine correct h hu (fun z => ((f (2*z) - f z) + A.tau * Real.log 2) / 2)
    (fun z hz => ((((hf (2*z) (h2 hz)).comp
      (analyticAt_const.mul analyticAt_id)).sub (hf _ (huv hz))).add
      analyticAt_const).div analyticAt_const (by norm_num)) ?_ ?_
  · simp; ring
  intro z hz
  have p : 0 < z.re := lt_trans (by norm_num) hz
  have q' : 0 < (2*z).re := by simpa using p
  convert! ((b _ q').sub (b _ p)).div_const 2 using 1
  · funext v
    have id (w : ℂ) :
        tones A.euler v 2 / (q v : ℂ)^(2 + w) =
        (tones A.euler v 2 / (q v : ℂ)^2) * L w (tick v) := by
      have nz : (q v : ℂ) ≠ 0 := by exact_mod_cast (qpos v).ne'
      rw [cpow_add _ _ nz, cpow_ofNat, cpow_def_of_ne_zero nz,
        ← ofReal_natCast (q v), ← ofReal_log (qpos v).le,L, tick,
        neg_mul,mul_comm w, exp_neg]
      ring
    simp only [Bool.false_eq_true, ↓reduceIte, defect]
    rw [id,id, show L z (2 * tick v) = L (2*z) (tick v) from by
      unfold L; push_cast; ring_nf]
    ring
  · rw [show log (2*z) = Real.log 2 + log z from by
      simpa using log_ofReal_mul (show (0:ℝ)<2 by norm_num)
        (show z ≠ 0 from by rintro rfl; simp at p)]
    ring

lemma correct_one_cap (hs : RegularSquare A cap) :
    Correct A false ((A.tau : ℝ) / 2 * Real.log 2) cap :=
  correct_one h hs cap_past (Subset.refl _) <| by
    rintro z (hz|rfl)
    · exact .inl (by simpa)
    · exact .inr (by simp)

lemma correct_one_past (hs : RegularSquare A {z | -1/2 < z.re}) :
    Correct A false ((A.tau : ℝ) / 2 * Real.log 2) past :=
  correct_one h hs (Subset.refl _)
    (fun _ hz => lt_trans (show (-1:ℝ)/2 < -1/6 by norm_num) hz)
    (fun z (hz : -1/6 < z.re) => by simp; linarith)

lemma euler_exp {z} (hz : z ∈ half) :
    exp (-(full A now).lap z) = A.euler.L (1+z) := by
  obtain ⟨u,hu,e⟩ := played h.wellTuned z hz
  rw [((full_regular now h).lap hz).unique hu,e]

lemma euler_real (x : ℝ) : (-(full A now).lap x).im = 0 := by
  apply Complex.conj_eq_iff_im.mp
  simp [Series.lap,Series.sum,Series.term,full,L,Complex.conj_tsum,
    ← Complex.exp_conj,amp,h.conj_tones]

open BSD.Common BSD.P8.Rational

lemma leading_iff {t : Bool} {x : ℝ} {U : Set ℂ} (hu : cap ⊆ U)
    (e : Correct A t x U) (r : ℕ) {c : ℝ} (hc : 0 < c) :
    A.euler.HasLeading r c ↔
      Extends ((full A (back t)).reg r) (x - Real.log c) := by
  obtain ⟨J,hJ,J0,tie⟩ := e
  rw [shift_leading]
  constructor
  · intro hr
    obtain ⟨g,hg,q,g0⟩ := LogLead.of_hasLead hr
      (L := fun z => -(full A now).lap z)
      (full_regular now h).analytic.neg
      (fun z => euler_exp h)
      (fun x _ => euler_real h x)
    refine ⟨J - g,(hJ.mono hu).sub hg, fun z hz => ?_, by simp [J0,g0,ofReal_log hc.le]⟩
    have q := q z hz
    push_cast at q
    rw [Pi.sub_apply,← tie z hz,Series.reg]
    linear_combination -q
  · rintro ⟨g,hg,q,g0⟩
    refine ⟨fun z => exp (J z - g z),
      fun z hz => ⟨((hJ z (hu hz)).sub (hg z hz)).cexp, exp_ne_zero _⟩,
      fun z hz => ?_, by simp [J0,g0,← ofReal_exp,Real.exp_log hc]⟩
    have p : z ≠ 0 := by rintro rfl; norm_num at hz
    dsimp only
    rw [← euler_exp h hz, zpow_natCast,
      show z^r = exp (r * log z) by rw [exp_nat_mul,exp_log p],
      ← exp_add,← q hz,← tie z hz,Series.reg]
    ring_nf

omit h in
lemma estimate_iff (P : ℕ → ℝ → ℝ) (x : ℝ) (r : ℕ) (c a : ℝ) :
    Estimate P x r c a ↔ Fast fun n =>
      (((Real.log (P n a) - (r * (H n - Real.log a) + x - Real.log c) : ℝ)) : ℂ) := by
  rw [Fast.iff_exp]
  simp_rw [norm_real,Real.norm_eq_abs]
  rfl

lemma estimate_product (t : Bool) (x : ℝ) (r : ℕ) (c : ℝ) {a} (ha : 1 ≤ a) :
    Estimate (product A t) x r c a ↔
      (full A (back t)).Estimate r (x - Real.log c) a := by
  rw [estimate_iff,Series.Estimate]
  have w (n) := (product_value h t n ha).2
  simp_rw [w]
  push_cast

  simp_rw [← add_sub_assoc]

lemma criterion {t : Bool} {x : ℝ} {U : Set ℂ} (hu : cap ⊆ U)
    (e : Correct A t x U) : Criterion A (product A t) x where
  estimate r c hc hl a ha :=
    (estimate_product h _ _ _ _ ha).mpr
      ((Series.criterion (full_regular _ h) ha _ _).mp
        (((leading_iff h hu e _ hc).mp hl).across ha))
  converse r c hc est := by
    apply (leading_iff h hu e _ hc).mpr
    apply (Series.criterion_global (full_regular _ h) _ _).mpr
    intro b
    obtain ⟨a,ha,hb,y⟩ := est b
    exact ⟨a,ha,hb,(estimate_product h _ _ _ _ ha).mp y⟩

omit h in
lemma round {P : ℕ → ℝ → ℝ} {x : ℝ} {r : ℕ} {c a : ℝ} (pos : ∀ n, 0 < P n a)
    (e : Estimate P x r c a) :
    ∀ᶠ n : ℕ in atTop, |(n:ℝ)*Real.log (P n a / P (n-1) a)-r| < 1/2 := by
  let E n := Real.log (P n a) - (r * (H n - Real.log a) + x - Real.log c)
  have f : Fast (fun n => E n) := (estimate_iff ..).mp e
  have u := (f.sub f.prev).tendsto_mul
  filter_upwards [u.eventually (Metric.ball_mem_nhds _ (by norm_num : (0:ℝ)<1/2)),
    eventually_gt_atTop 0] with n hn hp
  have hh : H n = H (n-1) + 1 / (n:ℝ) := by
    cases n with
    | zero => omega
    | succ => simp [H,Finset.sum_range_succ]
  rw [Real.log_div (pos _).ne' (pos _).ne',
    show _ - (r:ℝ) = n * (E n - E (n-1)) by
      dsimp [E]; rw [hh]
      field_simp
      ring]
  simpa only [dist_zero_right, ← ofReal_sub, ← ofReal_natCast,← ofReal_mul,
    norm_real,Real.norm_eq_abs] using hn

lemma result {t : Bool} {x : ℝ} {U : Set ℂ} (hu : cap ⊆ U)
    (e : Correct A t x U) (hp : 0 < A.B) (hl : A.euler.HasLeading A.rank A.B) :
    Result A (product A t) x := by
  have c := criterion h hu e
  have p (n a) (ha : 1 ≤ a) := (product_value h t n ha).1
  have f := c.estimate _ _ hp hl
  exact ⟨p,c,f,fun a ha => round (fun n => p n a ha) (f a ha)⟩

end BSDSpec.Sonar.Earth

/-! # Sharp-product correction -/

namespace BSDSpec.Sonar.Earth

open Weighted Abelian Filter Set
open scoped Topology ComplexConjugate

open BSD.Sonar Clock

variable {K : Type} [Field K] [NumberField K]
variable (A : Points K)

/-- Sharp log product of counts. -/
def sharpCount (y : ℝ) : ℝ :=
  ∑ᶠ v : FinitePrime K, if (q v : ℝ) ≤ Real.exp y then Real.log (A.normalized v 1) else 0

/-- The square window on the log scale. -/
def panel (y : ℝ) : ℂ :=
  ∑ᶠ v : FinitePrime K,
    if Real.exp (y/2) < (q v : ℝ) ∧ (q v : ℝ) ≤ Real.exp y
    then tones A.euler v 2 / (q v : ℂ)^2 else 0

variable {A} (h : A.IsAV)

lemma now_sharp (y) :
    (full A now).sharp y = stream q (tones A.euler) y := by
  simp only [Series.sharp, Series.sum, Series.term, full, lag,S,mul_ite,mul_one,mul_zero,stream]
  refine tsum_eq_finsum ?_
  exact ((band K).finite_time y).subset fun i hi => by
    exact by_contra fun hn => hi (_root_.ite_eq_right hn)

include h

lemma one_sharp (y) :
    (full A (back false)).sharp y = sharpCount A y := by
  rw [← (grouping h ((full_regular (back false) h).sharp y)).tsum_eq,
    sharpCount, ← tsum_eq_finsum (L := .unconditional _)]
  · simp [listen,S,tick_bound,ℓ,Complex.ofReal_tsum,apply_ite Complex.ofReal]
  exact ((band K).finite_q _).subset fun v hv => by_contra fun hn => hv (_root_.ite_eq_right hn)

omit h in
lemma has_defect (y) : HasSum (defect A (S y)) (-panel A y / 2) := by
  let F (v : FinitePrime K) :=
    if Real.exp (y/2) < (q v : ℝ) ∧ (q v : ℝ) ≤ Real.exp y
    then tones A.euler v 2 / (q v : ℂ)^2 else 0
  have fin : Function.HasFiniteSupport F := ((band K).finite_q _).subset fun v hv =>
    by_contra fun hn => hv (_root_.ite_eq_right (fun hm => hn hm.2))
  have hp : HasSum F (panel A y) := by
    rw [panel, ← tsum_eq_finsum (L := .unconditional _) fin]
    exact (summable_of_hasFiniteSupport fin).hasSum
  convert! hp.neg.div_const 2 using 1
  funext v
  dsimp only [F,defect,S]
  simp only [← not_le (a := (q v:ℝ)),← tick_bound, le_div_iff₀' (by norm_num : (0:ℝ)<2)]
  have := tick_pos v
  by_cases h1 : tick v ≤ y
  · by_cases h2 : 2*tick v ≤ y <;> simp [h1,h2]
  · have h2 : ¬2*tick v ≤ y := by linarith
    simp [h1,h2]

lemma sharp_approx :
    ∃ η > (0:ℝ), ∃ C : ℝ, ∀ y : ℝ, 1 ≤ y →
      ‖(sharpCount A y : ℂ) - stream q (tones A.euler) y + panel A y/2‖ ≤
        C * Real.exp (-η*y) := by
  have p : (0:ℝ) < 1/7 := by norm_num
  obtain ⟨C,hC⟩ := (tail_regular now h).approx p (by norm_num)
  obtain ⟨B,hB⟩ := (tail_regular (back false) h).approx p (by norm_num)
  refine ⟨_,p,B+C,fun y _ => ?_⟩
  have m : Tests A (S y) :=
    fun k => ⟨(full_regular k h).sharp y, (tail_regular k h).sharp y⟩
  have e := (move m false).unique (has_defect y)
  rw [← one_sharp h, ← now_sharp, add_mul]
  refine le_trans ?_ (add_le_add (hB y) (hC y))
  refine le_trans ?_ (norm_sub_le ..)
  rw [tail_zero A _ now, sub_sub_sub_cancel_right]
  exact le_of_eq (congrArg _ (by unfold Series.sharp; linear_combination e))

/-- Sharp square estimate as obtained from moments. -/
def Panels (A : Points K) : Prop :=
    ∃ η > (0 : ℝ), ∃ C > (0 : ℝ), ∀ x y : ℝ, 2 ≤ y → y ≤ x →
      ‖(∑ᶠ v : FinitePrime K,
          if y < (q v : ℝ) ∧ (q v : ℝ) ≤ x then tones A.euler v 2 / (q v : ℂ)^2 else 0)
        + (A.tau : ℂ) * Real.log (Real.log x / Real.log y)‖ ≤ C * y ^ (-η)

omit h in
private lemma bounded_panel (A : Points K) :
    ∃ B : ℝ, ∀ y ≤ (2:ℝ), ‖panel A y‖ ≤ B := by
  let s := ((band K).finite_q (Real.exp 2)).toFinset
  refine ⟨∑ v ∈ s, ‖tones A.euler v 2 / (q v : ℂ)^2‖, fun y hy => ?_⟩
  rw [panel, finsum_eq_sum_of_support_subset _ (s := s)]
  · refine (norm_sum_le ..).trans (Finset.sum_le_sum fun v _ => ?_)
    split_ifs <;> simp
    positivity
  · intro v hv
    have hq : (q v:ℝ) ≤ Real.exp y := by
      by_contra hn
      exact hv (_root_.ite_eq_right (fun h => hn h.2))
    simpa [s] using hq.trans (Real.exp_le_exp.mpr hy)

omit h in
lemma panel_log (hs : Panels A) :
    ∃ η > (0:ℝ), ∃ C : ℝ, ∀ y : ℝ, 1 ≤ y →
      ‖panel A y + (A.tau : ℂ) * Real.log 2‖ ≤ C * Real.exp (-η*y) := by
  obtain ⟨η,p,C,hC,s⟩ := hs
  obtain ⟨B,hB⟩ := bounded_panel A
  let D := (|B| + ‖(A.tau : ℂ) * Real.log 2‖)*Real.exp η
  refine ⟨η/2, by linarith,max D C,fun y hy => ?_⟩
  rcases le_total y 2 with h2|h2
  · refine le_trans ?_ (mul_le_mul_of_nonneg_right (le_max_left ..) (Real.exp_pos _).le)
    dsimp only [D]
    rw [mul_assoc,← Real.exp_add]
    refine (norm_add_le ..).trans
      ((add_le_add ((hB y h2).trans (le_abs_self _)) le_rfl).trans
        (le_mul_of_one_le_right (by positivity) (Real.one_le_exp_iff.mpr (by nlinarith))))
  · have u : 2 ≤ Real.exp (y/2) := by linarith [Real.add_one_le_exp (y/2)]
    specialize s _ _ u (Real.exp_le_exp.mpr (by linarith : y/2 ≤ y))
    have yp : y ≠ 0 := by linarith
    rw [Real.log_exp,Real.log_exp,show y/(y/2)=2 by field_simp,
      ← Real.exp_mul,show y/2 * _ = -(η/2)*y by ring] at s
    exact s.trans (mul_le_mul_of_nonneg_right (le_max_right ..) (Real.exp_pos _).le)

lemma corrected (hs : Panels A) :
    ∃ η > (0:ℝ), ∃ C : ℝ, ∀ y : ℝ, 1 ≤ y →
      ‖(sharpCount A y : ℂ) - stream q (tones A.euler) y -
        (A.tau : ℂ) / 2 * Real.log 2‖ ≤ C * Real.exp (-η*y) := by
  obtain ⟨a,p,C,hC⟩ := sharp_approx h
  obtain ⟨b,q',B,hB⟩ := panel_log hs
  refine ⟨min a b,lt_min p q',|C| + |B|, fun y hy => ?_⟩
  have : 0 ≤ y := by linarith
  let v := panel A y + (A.tau : ℂ) * Real.log 2
  have v2 : ‖v / 2‖ ≤ ‖v‖ := by
    rw [norm_div,Complex.norm_ofNat]
    exact div_le_self (by positivity) (by norm_num)
  rw [show (sharpCount A y : ℂ) - _ - _ =
    ((sharpCount A y : ℂ) - stream q (tones A.euler) y + panel A y / 2) - v/2 by dsimp [v]; ring,
    add_mul]
  refine (norm_sub_le ..).trans (add_le_add ((hC y hy).trans ?_)
    ((v2.trans (hB y hy)).trans ?_))
  · gcongr
    · exact le_abs_self _
    · exact min_le_left ..
  · gcongr
    · exact le_abs_self _
    · exact min_le_right ..

end BSDSpec.Sonar.Earth

end OAI.NumberTheory.BirchSwinnertonDyer
