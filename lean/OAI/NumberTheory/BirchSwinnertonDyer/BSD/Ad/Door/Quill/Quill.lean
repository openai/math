module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Door.RibbonCore
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Door.Short

/-!
# Quill phase series

The normalized rooted width (`skein`) after truncating the quill. Its
powers satisfy `Wind` and have the required invariance. We also record
its geometry in a disk independent of truncation and rooting (in base
units).
-/

public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Door.Quill
open Laurent Radius Filter Topology Real

variable (w : Quill) (k : ℕ) (e : ℕ+)

@[expose] def skein (z : ℂ) := (w.short k).rootUnit e (z^(e:ℕ))

lemma skein_analytic : AnalyticAt ℂ (w.skein k e) 0 := by
  have h := (w.short k).analytic_rootUnit e
  exact AnalyticAt.comp (g := (w.short k).rootUnit e) (f := fun z => z^(e:ℕ))
    (x := (0:ℂ)) (𝕜 := ℂ) (by simpa) (analyticAt_id.pow _)

lemma skein_ne (z) : w.skein k e z ≠ 0 := qexp_ne _

lemma skein_zero : w.skein k e 0 = 1 := by simp [skein]

lemma skein_qexp (τ : ℂ) :
    qexp (τ / (e:ℕ)) * w.skein k e (qexp (τ / (e:ℕ))) =
      qexp ((w.short k).loc τ / (e:ℕ)) := by
  rw [(w.short k).qexp_loc_div, skein, ← qexp_nat_mul, mul_div_cancel₀ _
    (Nat.cast_ne_zero.mpr e.ne_zero)]

lemma skein_region {r : ℝ} (hr : 0 < r) :
    ∃ δ, 0 < δ ∧ ∀ (k) (e : ℕ+) z, ‖z‖ ^ (e:ℕ) < δ →
      AnalyticAt ℂ (w.skein k e) z ∧ ‖z * w.skein k e z‖^(e:ℕ) < r := by
  have near : ∀ᶠ x in 𝓝 (0:ℂ), ∀ k,
      AnalyticAt ℂ (w.short k).bend x ∧ w.clip k x ≠ 0 ∧ ‖x * w.clip k x‖ < r := by
    have h : ∀ᶠ y in 𝓝 (1:ℂ), ‖y‖ < 2 :=
      (isOpen_lt continuous_norm continuous_const).mem_nhds (by simp)
    filter_upwards [w.short_bend_analytic,w.clip_nhds (eventually_ne_nhds one_ne_zero),
      w.clip_nhds h,Metric.ball_mem_nhds (0:ℂ) (half_pos hr)]
      with x ha hn h hx k
    refine ⟨ha k,hn k, ?_⟩
    rw [norm_mul]
    exact (mul_lt_mul_of_nonneg
      (mem_ball_zero_iff.mp hx) (h k) (norm_nonneg _) (norm_nonneg _)).trans_eq
        (div_mul_cancel₀ _ (by norm_num))
  obtain ⟨δ,hd,h⟩ := Metric.eventually_nhds_iff.mp near
  refine ⟨δ,hd,fun k e z hz => ?_⟩
  obtain ⟨ha,hn,hb⟩ := h (y := z^(e:ℕ)) (by simpa) k
  constructor
  · exact (analyticAt_qexp _).comp
      ((ha.comp (f := fun z => z^(e:ℕ)) (analyticAt_id.pow _)).div_const
        (c := ((e:ℕ):ℂ)))
  · rw [← norm_pow,mul_pow,skein,rootUnit, ← qexp_nat_mul,
      mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr e.ne_zero), bend, short_unit, qexp_qlog hn]
    exact hb

private lemma skein_pow (m : ℤ) :
    (fun z => w.skein k e z ^ m) =ᶠ[𝓝[≠] 0]
      (fun z => w.clip k (z^(e:ℕ)) ^ ((m:ℂ)/(e:ℕ))) := by
  have h : ContinuousAt (fun z => w.clip k (z^(e:ℕ))) 0 :=
    (w.analyticAt_clip _ _).continuousAt.comp (by fun_prop)
  filter_upwards [(h.eventually_ne (by simp : w.clip k (0^(e:ℕ)) ≠ 0)).filter_mono nhdsWithin_le_nhds] with z hz
  rw [Complex.cpow_def_of_ne_zero hz, skein,rootUnit,bend,w.short_unit,
    ← qexp_int_mul,qexp,qlog,Function.Periodic.invQParam]
  rw [Complex.ofReal_one]; congr 1; field_simp

lemma coeff_clip (n : ℕ) :
    coeff n (w.clip k) = if n ≤ k then coeff n w.unit else 0 := by
  unfold clip; rw [coeff_fun_sum]
  simp_rw [coeff_series,mul_comm (coeff _ w.unit), ← zpow_natCast, coeff_term]
  simp

lemma hush_unit : ∀ᶠ σ in hush, Keeps σ w.unit := by
  obtain ⟨P,hP,h⟩ := w.plume_unit.lifts
  rw [eventually_hush]
  filter_upwards [hP.fixed] with g hg σ hc n
  by_cases hn : n < 0
  · rw [coeff_negative w.analytic_unit hn,map_zero]
  obtain ⟨n,rfl⟩ : ∃ i : ℕ, n = i := ⟨n.toNat,by omega⟩
  rw [← coeff_series, ← h, PowerSeries.coeff_map]
  exact (hc _).trans (congrArg _ (hg n))

lemma keeps_skein {σ} (hu : Keeps σ w.unit) (m : ℤ) :
    Keeps σ (fun z => w.skein k e z ^ m) := by
  have hc : Keeps σ (w.clip k) := by
    intro n
    by_cases hn : n < 0
    · rw [coeff_negative (w.analyticAt_clip ..) hn,map_zero]
    obtain ⟨n,rfl⟩ : ∃ i : ℕ, n = i := ⟨n.toNat,by omega⟩
    rw [w.coeff_clip]; split
    · exact hu _
    · exact map_zero _
  have a := w.analyticAt_clip k 0
  have z := w.clip_zero k
  exact ((hc.binomial a z m e).comp_pow (bin_analytic a z _).meromorphicAt e.pos).congr
    (w.skein_pow k e m).symm

private lemma clip_growth :
    ∃ C : ℝ, ∀ k : ℕ, ∃ b : Bill, 0 ≤ b ∧ fee b ≤ C * log (k+2)^2 ∧
      ∀ v g n, Tax v g (coeff n (w.clip k)) (b v * n) := by
  obtain ⟨P,hP,h⟩ := w.plume_unit.lifts
  obtain ⟨C,hC⟩ := hP.growth
  refine ⟨2*C,fun k => ?_⟩
  obtain ⟨b,hb,hfee,hcost⟩ := hC k
  refine ⟨(2:ℝ) • b,smul_nonneg (by norm_num) hb,?_,fun v g n => ?_⟩
  · rw [map_smul,fee_eq,smul_eq_mul,mul_assoc]
    gcongr
  · by_cases hn : n < 0
    · rw [coeff_negative (w.analyticAt_clip ..) hn]; exact Tax.zero
    by_cases hz : n = 0
    · subst n
      rw [coeff_zero (w.analyticAt_clip ..), w.clip_zero, Int.cast_zero,mul_zero]
      exact Tax.one
    obtain ⟨n,rfl⟩ : ∃ i : ℕ, n = i := ⟨n.toNat,by omega⟩
    rw [w.coeff_clip]
    split
    · rename_i hk
      rw [← coeff_series, ← h, PowerSeries.coeff_map]
      change cash v g (qbarComplex _) ≤ _
      rw [cash_qbar,ab_eq]
      refine (hcost n hk v g).trans (exp_le_exp.mpr ?_)
      rw [Finsupp.smul_apply,smul_eq_mul,Int.cast_natCast,mul_right_comm]
      refine mul_le_mul_of_nonneg_right ?_ (hb v)
      have : 1 ≤ (n:ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
      linarith
    · exact Tax.zero

lemma wind_skein :
    ∃ C : ℝ, ∀ k : ℕ, ∃ b : Bill, 0 ≤ b ∧ fee b ≤ C * log (k+2)^2 ∧
      ∀ e : ℕ+, ∀ a ≥ b + (4:ℝ) • spike + (2:ℝ) • duty e, Wind e a (w.skein k e) := by
  obtain ⟨C,hC⟩ := w.clip_growth
  refine ⟨C,fun k => ?_⟩
  obtain ⟨b,hb,hfee,h⟩ := hC k
  refine ⟨b,hb,hfee,fun e a ha v g m n => ?_⟩
  have hc := w.analyticAt_clip k 0
  have hz := w.clip_zero k
  have ht := bin_analytic hc hz ((m:ℂ)/(e:ℕ))
  rw [coeff_congr n (w.skein_pow k e m),coeff_pow ht.meromorphicAt e.pos]
  split
  · rename_i hd
    by_cases hn : n / (e:ℕ) < 0
    · rw [coeff_negative ht hn]; exact Tax.zero
    refine (tax_binomial hc hz (h v g) m e e.pos _).mono ?_
    have eq : ((n / (e:ℕ) : ℤ):ℝ) = n / (e:ℕ) := by
      rw [eq_div_iff (by positivity)]; exact_mod_cast Int.ediv_mul_cancel hd
    rw [← eq]
    have : 0 ≤ ((n / (e:ℕ) : ℤ):ℝ) := by exact_mod_cast le_of_not_gt hn
    have hav : b v + 4*spike v + 2*duty e v ≤ a v := ha v
    gcongr
    linarith
  · exact Tax.zero

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Door.Quill
