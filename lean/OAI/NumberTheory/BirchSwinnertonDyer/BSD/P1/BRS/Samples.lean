module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P1.BRS.Base
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P1.BRS.Signal
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P1.Demo.Examples
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P1.Riemann
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P1.BRS.Ready


@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P1.BRS

open Complex Filter Topology Set

open scoped Real

def coeff (s : ℂ) : ℕ → ℂ :=
  sieve (completedRiemannZeta s / 2) (alpha s)

/-- Reconstruction sum in the s-variable (s = 1/2 + i y). -/
def reconstruct (h : ℝ → ℝ) (X : ℝ) (s : ℂ) : ℂ :=
  ∑ n ∈ Finset.Icc 1 ⌊X⌋₊, sample h n * coeff s n

open Demo

variable {F F' : ℝ → ℝ} {B B' : ℝ} {s : ℂ}

private lemma axis (s : ℂ) (x : ℝ) : phi s (I * x) = dpow s x := by
  rw [phi, ← mul_assoc, neg_mul, I_mul_I, neg_neg, one_mul, neg_div, dpow]

private def of_strip {G : ℂ → ℂ → ℂ} (e : Expansion G) (hs : s ∈ strip) : Slice where
  s := s
  pos := hs.1
  lt := hs.2
  g x := G s (I * x)
  a := alpha s
  cont _ hx :=
    ((e.analytic hs (by simpa using hx)).continuousAt.comp
      (f := fun x : ℝ => I * x) (by fun_prop)).continuousWithinAt
  rapid := e.rapid hs
  fe x hx := by
    simpa only [axis, show S (I * x) = I * ofReal (x⁻¹) by simp [S, mul_comm]]
      using e.inversion hs (by simpa using hx : 0 < (I * x).im)
  has x hx := by
    convert! e.series hs (by simpa using hx : 0 < (I * x).im) using 1
    ext1 n
    rw [ofReal_exp, q, ← exp_nat_mul, ← mul_assoc _ I (ofReal x), mul_assoc _ I I, I_mul_I]
    push_cast
    congr 2
    ring
  arcSum := by
    obtain ⟨A, hA, a⟩ := e.cumulative isCompact_singleton (singleton_subset_iff.mpr hs)
    exact ⟨A, hA.le, a s rfl⟩

private lemma cancellation {K : Set ℂ} (hK : IsCompact K) (hk : K ⊆ strip) :
    ∃ C, ∀ s ∈ K, Cancellation (coeff s) C := by
  obtain ⟨_, e⟩ := ready
  obtain ⟨A, hA, a⟩ := e.cumulative hK hk
  have z : ContinuousOn (fun s => completedRiemannZeta s / 2) K := by
    intro s hs
    exact ((differentiableAt_completedZeta
      (ne_of_apply_ne re (hk hs).1.ne')
      (ne_of_apply_ne re (hk hs).2.ne)).continuousAt.div_const _).continuousWithinAt
  obtain ⟨Z, hZ⟩ := hK.exists_bound_of_continuousOn z
  exact ⟨Z*A, fun s hs => ArcSum.cancel ⟨hA.le, a s hs⟩ (hZ s hs)⟩

theorem coeff_bound (K : Set ℂ) (hK : IsCompact K) (hk : K ⊆ strip) :
    ∃ C : ℝ, ∀ s ∈ K, ∀ X : ℝ, 1 ≤ X →
      ‖∑ n ∈ Finset.Icc 1 ⌊X⌋₊, coeff s n‖ ≤ C * √X * (1 + Real.log X)^2 := by
  obtain ⟨C, h⟩ := cancellation hK hk
  exact ⟨C, fun s hs => (h s hs).bound⟩

private lemma mk_input (hb : 1/2 < B) (hd : Decay B F) (hc : Cancels F) : Input B F := by
  refine ⟨hb, hd, fun w _ ht h1 => ?_⟩
  rw [riemann_order ht h1]
  split_ifs with hw
  · have : w-1/2 = Interpolation.iy w.im := by apply Complex.ext <;> simp [hw]
    rw [this]; exact hc _
  · simp

private lemma limit (H : Input B F) (hs : s ∈ strip) :
    Tendsto (fun X => reconstruct (evenSignal F) X s) atTop
      (𝓝 (V (evenSignal F) s)) := by
  obtain ⟨_, e⟩ := ready
  exact H.limit (of_strip e hs)

/-- Absolute convergence and analyticity on the strip. -/
theorem hat_evenSignal_at (hb : 1/2 < B) (hd : Decay B F) (hc : Cancels F)
    (hs : s ∈ strip) :
    LaplaceAt (fun x => (evenSignal F x : ℂ)) (s - 1/2) := by
  refine (mk_input hb hd hc).hat_at _ ?_
  rw [sub_re, div_ofNat_re, one_re, abs_lt]
  constructor <;> linarith [hs.1, hs.2]

/-- Tail estimate. -/
theorem reconstruction_bound (hb : 1/2 < B) (hd : Decay B F) (hc : Cancels F)
    (K : Set ℂ) (hK : IsCompact K) (hk : K ⊆ strip) :
    ∃ C : ℝ, ∀ s ∈ K, ∀ X : ℝ, 1 ≤ X →
      ‖reconstruct (evenSignal F) X s - hat (evenSignal F) (s - 1/2)‖ ≤
        C * (X ^ (1/4 - B/2) * (1 + Real.log X)^2) := by
  have H := mk_input hb hd hc
  obtain ⟨M, m⟩ := H.test
  obtain ⟨C, h⟩ := cancellation hK hk
  let a := B/2 - 1/4
  have ha : 0 < a := by unfold a; linarith
  refine ⟨(C * (1 + cost (a/2)/(a/2))) * M, fun s hs X hx => ?_⟩
  have e := tendsto_nhds_unique (limit H (hk hs)) ((h s hs).tendsto ha m)
  change hat _ _ = _ at e
  rw [e, show 1/4 - B/2 = -a by unfold a; ring]
  exact (h s hs).tail ha m hx

theorem reconstruction (hb : 1/2 < B) (hd : Decay B F) (hc : Cancels F) :
    TendstoLocallyUniformlyOn (reconstruct (evenSignal F))
      (fun s => hat (evenSignal F) (s - 1/2)) atTop strip := by
  rw [tendstoLocallyUniformlyOn_iff_forall_isCompact isOpen_strip]
  intro K hk hK
  obtain ⟨C, h⟩ := reconstruction_bound hb hd hc K hK hk
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε he
  have t := (rate_zero (a := B/2-1/4) (by linarith)).const_mul C
  rw [mul_zero] at t
  filter_upwards [eventually_ge_atTop 1, t.eventually (gt_mem_nhds he)] with X hx hr s hs
  rw [dist_comm, dist_eq_norm]
  exact (h s hs X hx).trans_lt (by rw [← neg_sub (B/2)]; exact hr)

/-- Determination by samples. -/
theorem samples_unique (hb : 1/2 < B) (hd : Decay B F) (hc : Cancels F)
    (hb' : 1/2 < B') (hd' : Decay B' F') (hc' : Cancels F')
    (h : ∀ n : ℕ, 1 ≤ n →
      evenSignal F (Real.log n / 2) = evenSignal F' (Real.log n / 2)) :
    evenSignal F = evenSignal F' := by
  have H := mk_input hb hd hc
  have H' := mk_input hb' hd' hc'
  have e (y : ℝ) :
      V (evenSignal F) (rail (1/2) y) = V (evenSignal F') (rail (1/2) y) := by
    have hs : rail (1/2) y ∈ strip := by constructor <;> rw [rail_re] <;> norm_num
    apply tendsto_nhds_unique (limit H hs)
    refine (limit H' hs).congr fun X => Finset.sum_congr rfl fun n hn => ?_
    rw [sample, sample, h n (Finset.mem_Icc.mp hn).1]
  ext x
  have p : (2:ℂ)*π ≠ 0 := mul_ne_zero (by norm_num) (ofReal_ne_zero.mpr Real.pi_ne_zero)
  apply ofReal_injective
  apply mul_left_cancel₀ p
  rw [← H.inverse, ← H'.inverse]
  simp only [e]

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P1.BRS
