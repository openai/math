module
public import OAI.NumberTheory.BSD.C11.B.Moment.Exact
public import OAI.NumberTheory.BSD.C05.Gauss.Cov
public import OAI.NumberTheory.BSD.C05.Gauss.Basic
import OAI.NumberTheory.BSD.C05.Gauss.FrameLaw
import OAI.NumberTheory.RankCircuits.Cash

@[expose] public noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 512

namespace OAI.NumberTheory.BSD.C11.Table

open GFrame MeasureTheory ProbabilityTheory
open scoped Quaternion

variable (T : Table) (q : QHerm Bool)

@[local fun_prop]
private lemma slowDot {I X : Type*} [Fintype I] [PseudoMetricSpace X]
    (w : I → ℝ) {f g : X → I → ℝ} (hf : Slow f) (hg : Slow g) :
    Slow (fun x => wdot w (f x) (g x)) :=
  Slow.bilin (wdotBilin w) hf hg

@[local fun_prop]
private lemma slowNorm {I X : Type*} [Fintype I] [PseudoMetricSpace X]
    (w : I → ℝ) {f : X → I → ℝ} (hf : Slow f) :
    Slow (fun x => wnorm w (f x)) :=
  (slowDot w hf hf).sqrt

section Slow
variable {X : Type*} [PseudoMetricSpace X] {z u : X → Pair T.P}

@[fun_prop] lemma slow_clash (hz : Slow z) (hu : Slow u) (r : T.Row) :
    Slow (fun x => T.clash (z x) (u x) r) := by
  unfold clash
  fun_prop

@[fun_prop] lemma slow_fourth (hz : Slow z) (r : T.Row) :
    Slow (fun x => T.fourth (z x) r) := by
  unfold fourth
  fun_prop

@[fun_prop] lemma slow_envelope (hz : Slow z) (hu : Slow u) (S : Finset T.P) :
    Slow (fun x => T.envelope (z x) (u x) S) := by
  unfold envelope
  fun_prop

@[fun_prop] lemma slow_debitUnit (hz : Slow z) (hu : Slow u) :
    Slow (fun x => T.debitUnit (z x) (u x)) := by
  unfold debitUnit StrongArtin.Marked.Law.avg
  fun_prop

@[fun_prop] lemma slow_cpair (hz : Slow z) : Slow (fun x => T.cpair (z x)) :=
  Slow.bilin T.c hz.fst hz.snd

lemma slow_errRh (ha : 0 < amplitude q) (hz : Slow z) :
    Slow (fun x => T.errRh q (z x)) := by
  simp only [errRh, T.rh_eq q _ ha, cenPair]
  fun_prop

lemma slow_errMixed (ha : 0 < amplitude q) (hz : Slow z) (hu : Slow u) :
    Slow (fun x => T.errMixed q (z x) (u x)) := by
  simp only [errMixed, T.rh_eq q _ ha, cenPair]
  fun_prop

lemma slow_errEuler (ha : 0 < amplitude q) (a δ : ℝ) (hz : Slow z) (hu : Slow u) :
    Slow (fun x => T.errEuler q (z x) (u x) a δ) := by
  simp only [errEuler, T.correct_hprobe q _ _ ha, cenPair, cenPol, cpol]
  fun_prop

end Slow

private lemma av_avg {Ω I : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (ν : StrongArtin.Marked.Law I) (f : Ω → I → ℝ) :
    av μ (fun x => ν.avg (f x)) = ν.avg (fun i => av μ (fun x => f x i)) := by
  simp [StrongArtin.Marked.Law.avg]

section Base

private lemma av_pair_product (r : T.Row) (i j : T.P) :
    av (base T.P) (fun z => z.1 i * z.2 (T.π r i) * (z.1 j * z.2 (T.π r j))) =
      if i = j then 1 else 0 := by
  refine (av_congr (g := fun z : Pair T.P => z.1 i * z.1 j * (z.2 (T.π r i) * z.2 (T.π r j)))
    (fun _ => mul_mul_mul_comm ..)).trans ?_
  rw [base, av_fubini _]
  by_cases h : i = j <;> simp [av_white_mul, h]

lemma av_rawB_sq (S : Finset T.P) (r : T.Row) :
    av (base T.P) (fun z => (T.rawB S z.1 z.2 r)^2) = S.card / T.count := by
  simp only [rawB_apply, div_pow, Real.sq_sqrt T.count_pos.le, av_div_const]
  simp only [sq, Finset.sum_mul_sum, av_sum, av_pair_product]
  congr 1
  calc
    _ = ∑ i ∈ S, (1 : ℝ) := Finset.sum_congr rfl fun i hi => by simp [hi]
    _ = _ := by simp

lemma av_norm_rawB_sq (S : Finset T.P) :
    av (base T.P) (fun z => wnorm T.sched.wt.weight (T.rawB S z.1 z.2)^2) =
      S.card / T.count := by
  simp_rw [T.sched.wt.wnorm_sq_weight]
  rw [av_avg]
  simp [av_rawB_sq]

lemma av_norm_cpair_sq_le :
    av (base T.P) (fun z => wnorm T.sched.wt.weight (T.cpair z)^2) ≤ 1 := by
  refine le_trans (b := av _ (fun z => wnorm T.sched.wt.weight
    (T.rawB Finset.univ z.1 z.2)^2)) (av_mono fun z => ?_) ?_
  · exact pow_le_pow_left₀ (wnorm_nonneg ..) (T.sched.wt.wnorm_demean_le _) _
  · rw [av_norm_rawB_sq, Finset.card_univ, ← count, div_self T.count_pos.ne']

private lemma demean_at_sq (f : T.Row → ℝ) (r : T.Row) :
    (T.sched.wt.demean f r)^2 ≤ 2 * (f r ^ 2 + wnorm T.sched.wt.weight f ^ 2) := by
  rw [T.sched.wt.demean_apply]
  cash only [T.sched.wt.wnorm_sq_demean f, sq_nonneg (f r + T.sched.wt.avg f)]

lemma av_cpair_sq_le (r : T.Row) :
    av (base T.P) (fun z => (T.cpair z r)^2) ≤ 4 := by
  refine le_trans (b := av _ (fun z => 2 * ((T.rawB Finset.univ z.1 z.2 r)^2 +
    wnorm T.sched.wt.weight (T.rawB Finset.univ z.1 z.2)^2)))
    (av_mono fun _ => T.demean_at_sq _ _) ?_
  rw [av_const_mul, av_add, av_rawB_sq, av_norm_rawB_sq, Finset.card_univ,
    ← count, div_self T.count_pos.ne']
  norm_num

end Base

section Uniform

private lemma av_cs_root {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X]
    {μ : Measure X} [Tame μ] {f g : X → ℝ} {C ε : ℝ} (he : 0 ≤ ε)
    (hf : av μ f ≤ C * ε) (hg : av μ g ≤ C) (nf : ∀ x, 0 ≤ f x) (ng : ∀ x, 0 ≤ g x)
    (sf : Slow f := by fun_prop) (sg : Slow g := by fun_prop) :
    av μ (fun x => √(f x) * √(g x)) ≤ C * √ε := by
  refine (av_mul_le sf.sqrt sg.sqrt).trans ?_
  simp only [Real.sq_sqrt (nf _), Real.sq_sqrt (ng _)]
  calc
    _ ≤ √(C*ε) * √C := by gcongr
    _ = _ := by
      rw [Real.sqrt_mul' _ he, mul_right_comm, Real.mul_self_sqrt ((av_nonneg ng).trans hg)]

private lemma cheaper (z u : Pair T.P) :
    T.debitUnit z u ≤
      T.sched.wt.avg (T.fourth z) + T.sched.wt.avg (T.fourth u) + T.envelope z u T.act := by
  rw [← StrongArtin.Marked.Law.avg_add]
  have h := T.sched.wt.avg_mono (fun r _ => T.clash_le z u r)
  unfold debitUnit envelope
  cash

private lemma uniform {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X]
    (μ : Measure X) [Tame μ] {z u : X → Pair T.P} {K : ℝ}
    (sz : Slow z) (su : Slow u) (hk : 0 < K)
    (hp : ∀ S, av μ (fun x => T.envelope (z x) (u x) S) ≤ K * (S.card / T.count))
    (hz : ∀ r, av μ (fun x => T.fourth (z x) r) ≤ K)
    (hu : ∀ r, av μ (fun x => T.fourth (u x) r) ≤ K)
    (hm : 1/40 ≤ amplitude q) {a δ ε : ℝ} (ha : 1 ≤ a) (hd : 0 ≤ δ)
    (hde : δ ≤ ε) (hl : T.loss ≤ ε) (he : ε ≤ 1) :
    av μ (fun x => T.errRh q (z x)) ≤ (1204*K) * √ε ∧
    av μ (fun x => T.errMixed q (z x) (u x)) ≤ (1204*K) * √ε ∧
    av μ (fun x => T.errEuler q (z x) (u x) a δ) ≤ (1204*K) * √ε := by
  have he' : 0 ≤ ε := hd.trans hde
  have hm' : 0 < amplitude q := by cash only [hm]
  have all (S) : av μ (fun x => T.envelope (z x) (u x) S) ≤ K :=
    (hp S).trans (mul_le_of_le_one_right hk.le ((div_le_one T.count_pos).mpr
      (Nat.cast_le.mpr (Finset.card_le_univ _))))
  have loss : av μ (fun x => T.envelope (z x) (u x) (T.actᶜ)) ≤ K * ε := by
    refine (hp _).trans (mul_le_mul_of_nonneg_left ?_ hk.le)
    rw [Finset.card_compl, Nat.cast_sub (Finset.card_le_univ _), card_act]
    exact hl
  have cross (S) :
      av μ (fun x => √(T.envelope (z x) (u x) (T.actᶜ)) * √(T.envelope (z x) (u x) S)) ≤
      K * √ε :=
    av_cs_root he' loss (all S) (fun _ => T.envelope_nonneg ..) (fun _ => T.envelope_nonneg ..)
  refine ⟨?_, ?_, ?_⟩
  · refine le_trans (av_mono (fun x => T.errRh_le q (z x) (u x) hm')
      (T.slow_errRh q hm' sz)) ?_
    exact loss.trans (by gcongr <;> cash only [he, he', hk])
  · refine le_trans (av_mono (fun x => T.errMixed_le q (z x) (u x) hm')
      (T.slow_errMixed q hm' sz su)) ?_
    exact (cross _).trans (by gcongr; cash only [hk])
  · have deb : av μ (fun x => T.debitUnit (z x) (u x)) ≤ K + K + K := by
      refine le_trans (av_mono (fun x => T.cheaper (z x) (u x)) (by fun_prop) (by
        unfold StrongArtin.Marked.Law.avg; fun_prop)) ?_
      rw [av_add, av_add, av_avg, av_avg]
      exact add_le_add (add_le_add (T.sched.wt.avg_le fun i _ => hz i)
        (T.sched.wt.avg_le fun i _ => hu i)) (all _)
    refine le_trans (av_mono (fun x => T.errEuler_le q (z x) (u x) hm ha hd)
      (T.slow_errEuler q hm' _ _ sz su)) ?_
    rw [av_add, av_const_mul, av_add, av_const_mul]
    calc
      _ ≤ 2 * (K * √ε + K * √ε) + √ε * 400 * (K + K + K) := by
        refine add_le_add (mul_le_mul_of_nonneg_left (add_le_add (cross _) (cross _)) (by norm_num))
          ((mul_le_mul_of_nonneg_left deb (by positivity)).trans ?_)
        gcongr
        cash only [hde, he, he']
      _ = _ := by ring

end Uniform

section Scale

private def fourthConstant : ℝ :=
  av (gaussianReal 0 1) (fun x => x^4)

private lemma fourthConstant_nonneg : 0 ≤ fourthConstant :=
  av_nonneg (fun _ => by positivity)

private lemma fourth_left (p : T.P) :
    av (base T.P) (fun z => z.1 p ^ 4) = fourthConstant :=
  av_comp ((measurePreserving_eval (fun _ => gaussianReal 0 1) p).comp
    measurePreserving_fst) (fun x => x^4)

private lemma fourth_right (p : T.P) :
    av (base T.P) (fun z => z.2 p ^ 4) = fourthConstant :=
  av_comp ((measurePreserving_eval (fun _ => gaussianReal 0 1) p).comp
    measurePreserving_snd) (fun x => x^4)

private lemma scaled_fourth (a b : ℝ) (r : T.Row) :
    av (base T.P) (fun z => T.fourth (a • z.1, b • z.2) r) ≤
      (a^4 + b^4) * fourthConstant := by
  simp only [fourth, Pi.smul_apply, smul_eq_mul, mul_pow, av_div_const, av_sum,
    av_add, av_const_mul, fourth_left, fourth_right,
    Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  rw [← add_mul, mul_div_right_comm]
  exact mul_le_of_le_one_left (mul_nonneg (by positivity) fourthConstant_nonneg)
    ((div_le_one T.count_pos).mpr T.card_le)

private lemma scaled_raw (S : Finset T.P) (a b : ℝ) :
    av (base T.P) (fun z => wnorm T.sched.wt.weight (T.rawB S (a • z.1) (b • z.2))^2) =
      (a*b)^2 * (S.card / T.count) := by
  simp only [map_smul, LinearMap.smul_apply, smul_smul,
    wnorm_smul T.sched.wt.weight_nonneg]
  simp only [mul_pow, sq_abs, av_const_mul, av_norm_rawB_sq, mul_comm (b^2) (a^2)]

end Scale

variable {m : ℕ}

private def sx (s : Pair (Fin m)) := √(dotProduct s.1 s.1)
private def sy (s : Pair (Fin m)) := √(dotProduct s.2 s.2)

private def H (s t : Pair (Fin m)) := (sx s * sy t)^2
private def J (s : Pair (Fin m)) := ((sx s)^4 + (sy s)^4) * fourthConstant

private lemma frame_av {I : Type} [Fintype I] (s t : Pair (Fin m))
    (f : Pair I → ℝ) (hf : Slow f := by fun_prop) :
    av (cols I m) (fun F => f ((run F s).1, (run F t).2)) =
      av (base I) (fun z => f (sx s • z.1, sy t • z.2)) := by
  have h (F : Frame I m) : ((run F s).1, (run F t).2) = run F (s.1,t.2) := rfl
  simp only [h]
  exact av_identDistrib (run_law I (s.1, t.2)) f

private lemma frame_raw (S : Finset T.P) (s t : Pair (Fin m)) :
    av (cols T.P m) (fun F => wnorm T.sched.wt.weight
      (T.rawB S (run F s).1 (run F t).2)^2) =
      H s t * (S.card / T.count) :=
  (frame_av s t
    (fun z => wnorm T.sched.wt.weight (T.rawB S z.1 z.2)^2)).trans
    (T.scaled_raw S (sx s) (sy t))

private lemma frame_fourth (s : Pair (Fin m)) (r : T.Row) :
    av (cols T.P m) (fun F => T.fourth (run F s) r) ≤ J s :=
  (frame_av s s (fun z => T.fourth z r)).trans_le
    (T.scaled_fourth (sx s) (sy s) r)

theorem frame_error (s t : Pair (Fin m)) :
    ∃ C : ℝ, 0 < C ∧ ∀ (T : Table) (q : QHerm Bool), 1/40 ≤ amplitude q →
      ∀ a δ ε : ℝ, 1 ≤ a → 0 ≤ δ → δ ≤ ε → T.loss ≤ ε → ε ≤ 1 →
        av (cols T.P m) (fun F => T.errRh q (run F s)) ≤ C * √ε ∧
        av (cols T.P m) (fun F => T.errMixed q (run F s) (run F t)) ≤ C * √ε ∧
        av (cols T.P m) (fun F => T.errEuler q (run F s) (run F t) a δ) ≤ C * √ε := by
  let K := max (max (H s s + H t t + H s t + H t s) 1) (max (J s) (J t))
  have hk : 0 < K := (zero_lt_one.trans_le (le_max_right ..)).trans_le (le_max_left ..)
  refine ⟨1204*K, by positivity, fun T q hm a δ ε ha hd hde hl he =>
    uniform T q _ (slow_run Slow.id (Slow.const s)) (slow_run Slow.id (Slow.const t))
      hk ?_ ?_ ?_ hm ha hd hde hl he⟩
  · intro S
    simp only [envelope, av_add, T.frame_raw, ← add_mul]
    have hc := T.count_pos
    exact mul_le_mul_of_nonneg_right ((le_max_left ..).trans (le_max_left ..)) (by positivity)
  · exact fun r => (T.frame_fourth s r).trans
      ((le_max_left ..).trans (le_max_right ..))
  · exact fun r => (T.frame_fourth t r).trans
      ((le_max_right ..).trans (le_max_right ..))

end OAI.NumberTheory.BSD.C11.Table
