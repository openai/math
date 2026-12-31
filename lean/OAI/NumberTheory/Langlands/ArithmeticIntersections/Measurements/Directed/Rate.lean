module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.SafeBasic

/-!
# Energy rates and exponential estimates
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed

open Real Filter
open scoped Topology Ac

variable {I : Type}

section

/-- First-order energy increment. -/
def Rate (t : Timer I) (e : I → ℝ) (a : ℝ) : Prop :=
  Tendsto (fun i => e i / t.N i) t.fl (𝓝 a)

variable {t : Timer I} {e f g : I → ℝ} {a b : ℝ}

lemma Rate.unique (h : Rate t e a) (k : Rate t e b) : a = b :=
  tendsto_nhds_unique h k

lemma Rate.congr (h : Rate t e a) (he : e =ᶠ[t.fl] f) : Rate t f a :=
  Tendsto.congr' (he.div (EventuallyEq.refl ..)) h

lemma Rate.add (h : Rate t e a) (k : Rate t f b) : Rate t (e+f) (a+b) := by
  unfold Rate at *
  simpa only [Pi.add_apply, add_div] using h.add k

lemma Rate.neg (h : Rate t e a) : Rate t (-e) (-a) := by
  unfold Rate at *
  simpa only [Pi.neg_apply, neg_div] using h.neg

lemma Rate.sub (h : Rate t e a) (k : Rate t f b) : Rate t (e-f) (a-b) := by
  simpa only [sub_eq_add_neg] using h.add k.neg

lemma Rate.trans (h : Rate t (f-e) a) (k : Rate t (g-f) b) :
    Rate t (g-e) (a+b) := by
  rw [add_comm]
  simpa only [sub_add_sub_cancel] using k.add h

lemma Rate.symm (h : Rate t (f-e) a) : Rate t (e-f) (-a) := by
  simpa only [neg_sub] using h.neg

lemma rate_const (t : Timer I) (a : ℝ) : Rate t (fun _ => a) 0 :=
  tendsto_const_nhds.div_atTop t.N_top

lemma rate_zero (t : Timer I) : Rate t 0 0 := rate_const t 0

lemma rate_linear (t : Timer I) (a : ℝ) : Rate t (fun i => a * t.N i) a := by
  refine tendsto_const_nhds.congr ?_
  exact fun i => (mul_div_cancel_right₀ a (t.N_pos i).ne').symm

lemma rate_bdd {M} (h : ∀ᶠ i in t.fl, |e i| ≤ M) : Rate t e 0 :=
  tendsto_of_tendsto_of_tendsto_of_le_of_le' (rate_const t (-M)) (rate_const t M)
    (h.mono fun i hi => div_le_div_of_nonneg_right (abs_le.mp hi).1 (t.N_nonneg i))
    (h.mono fun i hi => div_le_div_of_nonneg_right (abs_le.mp hi).2 (t.N_nonneg i))

lemma Rate.upper (h : Rate t e a) (hab : a < b) :
    ∀ᶠ i in t.fl, e i ≤ b * t.N i :=
  (Tendsto.eventually h (gt_mem_nhds hab)).mono fun i hi =>
    (div_le_iff₀ (t.N_pos i)).mp (le_of_lt hi)

lemma Rate.linear (h : Rate t e a) : ∃ M, ∀ᶠ i in t.fl, |e i| ≤ M * t.N i := by
  refine ⟨|a|+1, ?_⟩
  filter_upwards [h.upper ((le_abs_self a).trans_lt (lt_add_one _)),
    h.neg.upper ((neg_le_abs a).trans_lt (lt_add_one _))] with i hi lo
  exact abs_le.mpr ⟨neg_le.mp lo,hi⟩

lemma exists_rate {M} (h : ∀ᶠ i in t.fl, |e i| ≤ M * t.N i) :
    ∃ a, Rate t e a := by
  obtain ⟨a,-,l⟩ := ultra_limit t.u (f := fun i => e i / t.N i) (a := -M) (b := M)
    (h.mono fun i hi => abs_le.mp (by
      rw [abs_div, abs_of_pos (t.N_pos i)]
      exact (div_le_iff₀ (t.N_pos i)).mpr hi))
  exact ⟨a,l⟩

lemma Rate.tiny (h : Rate t e a) : Tendsto (fun i => e i / t.N i ^ 2) t.fl (𝓝 0) := by
  simpa only [sq, div_div] using Tendsto.div_atTop h t.N_top

lemma Size.rate (h : Size t f e) : Rate t ((fun i => log (f i)) - e) 0 := by
  obtain ⟨_,h⟩ := size_iff_log.mp h
  exact rate_bdd (h.mono fun _ hi => hi.2)

lemma Size.of_bdd (h : Size t f e) {M} (hm : ∀ᶠ i in t.fl, |e i - g i| ≤ M) :
    Size t f g := by
  rw [size_iff_log] at h ⊢
  obtain ⟨c,h⟩ := h
  refine ⟨c+M, ?_⟩
  filter_upwards [h,hm] with i hi hm
  exact ⟨hi.1, (abs_sub_le ..).trans (add_le_add hi.2 hm)⟩

end

section

/-- Nonnegative and exponentially bounded relative to an energy. -/
structure ExpBound (t : Timer I) (f e : I → ℝ) (a : ℝ) : Prop where
  nonneg : ∀ᶠ i in t.fl, 0 ≤ f i
  upper {b} : a < b → ∀ᶠ i in t.fl, f i ≤ exp (e i + b * t.N i)

/-- Ordinary exponential bound. -/
abbrev ExpLE (t : Timer I) (f : I → ℝ) (a : ℝ) := ExpBound t f 0 a

variable {t : Timer I} {f g e d : I → ℝ} {a b : ℝ}

namespace ExpBound

lemma plain (h : ExpLE t f a) (hab : a < b) : ∀ᶠ i in t.fl, f i ≤ exp (b * t.N i) := by
  simpa only [Pi.zero_apply, zero_add] using h.upper hab

lemma of_plain (h : ∀ᶠ i in t.fl, f i ≤ exp (a * t.N i)) (hn : ∀ᶠ i in t.fl, 0 ≤ f i) :
    ExpLE t f a :=
  ⟨hn,fun {_} hab => h.mono fun i hi => hi.trans (exp_le_exp.mpr (by
    rw [Pi.zero_apply, zero_add]
    exact mul_le_mul_of_nonneg_right hab.le (t.N_nonneg i)))⟩

lemma mono (h : ExpBound t f e a) (hab : a ≤ b) : ExpBound t f e b :=
  ⟨h.nonneg,fun hc => h.upper (hab.trans_lt hc)⟩

lemma of_le (h : ExpBound t f e a)
    (hn : ∀ᶠ i in t.fl, 0 ≤ g i) (hle : ∀ᶠ i in t.fl, g i ≤ f i) :
    ExpBound t g e a :=
  ⟨hn,fun hb => (hle.and (h.upper hb)).mono fun _ hi => hi.1.trans hi.2⟩

lemma congr (h : ExpBound t f e a) (he : f =ᶠ[t.fl] g) : ExpBound t g e a :=
  h.of_le ((he.and h.nonneg).mono fun _ hi => hi.2.trans hi.1.le) he.symm.le

lemma mul (h : ExpBound t f e a) (k : ExpBound t g d b) :
    ExpBound t (fun i => f i * g i) (e+d) (a+b) := by
  refine ⟨(h.nonneg.and k.nonneg).mono fun _ hi => mul_nonneg hi.1 hi.2, ?_⟩
  intro c hc
  obtain ⟨p,hp,hq⟩ := exists_between (lt_sub_iff_add_lt.mpr hc)
  have hb : b < c-p := lt_sub_comm.mp hq
  filter_upwards [h.upper hp, k.upper hb, k.nonneg] with i hi ki nn
  refine (mul_le_mul hi ki nn (exp_nonneg _)).trans (le_of_eq ?_)
  rw [← exp_add, Pi.add_apply, add_add_add_comm, ← add_mul, add_sub_cancel]

lemma mul_plain (h : ExpLE t f a) (k : ExpLE t g b) :
    ExpLE t (fun i => f i * g i) (a+b) := by
  simpa only [add_zero] using h.mul k

lemma by_rate (h : ExpBound t f e a) (r : Rate t (e-d) b) :
    ExpBound t f d (a+b) := by
  refine ⟨h.nonneg,?_⟩
  intro c hc
  obtain ⟨p,hp,hq⟩ := exists_between (lt_sub_iff_add_lt.mpr hc)
  filter_upwards [h.upper hp, r.upper (lt_sub_comm.mp hq)] with i hi hr
  apply hi.trans
  apply exp_le_exp.mpr
  rw [Pi.sub_apply, sub_mul] at hr
  linarith

lemma vanishes (h : ExpBound t f e a) (ha : a < 0) :
    Tendsto (fun i => f i * exp (-e i)) t.fl (𝓝 0) := by
  obtain ⟨p,hp,hq⟩ := exists_between ha
  have l : Tendsto (fun i => exp (p*t.N i)) t.fl (𝓝 0) :=
    tendsto_exp_atBot.comp (t.N_top.const_mul_atTop_of_neg hq)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds l
    (h.nonneg.mono fun _ hi => mul_nonneg hi (exp_nonneg _)) ?_
  filter_upwards [h.upper hp] with i hi
  refine (mul_le_mul_of_nonneg_right hi (exp_nonneg _)).trans ?_
  rw [← exp_add, add_comm (e i), add_neg_cancel_right]

end ExpBound

lemma Size.expBound (h : Size t f e) : ExpBound t f e 0 where
  nonneg := h.pos.mono fun _ hi => hi.le
  upper hb := by
    filter_upwards [h.rate.upper hb, h.pos] with i hi hp
    rwa [Pi.sub_apply, sub_le_iff_le_add', log_le_iff_le_exp hp] at hi

lemma exp_linear (t : Timer I) (a) : ExpLE t (fun i => exp (a*t.N i)) a :=
  .of_plain (.of_forall fun _ => le_rfl) (.of_forall fun _ => exp_nonneg _)

end

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed
