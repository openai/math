module
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Law.SourceCarrier

/-!
# First readings from the log-periodic profile
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation

set_option autoImplicit false

public section
noncomputable section

section
namespace Law
open SmoothBranching

open Filter Set SmoothBranching.Graph
open scoped Topology ContDiff Matrix.Norms.Elementwise

open SmoothBranching.World

variable (σ : Option Bool)

lemma polarity_le (k : ℝ) : polarity σ k ≤ |k| := by
  rcases σ with _ | (_ | _)
  · exact le_rfl
  · exact neg_le_abs k
  · exact le_abs_self k

lemma polarity_mul {a : ℝ} (ha : 0 ≤ a) (k : ℝ) :
    polarity σ (a * k) = a * polarity σ k := by
  rcases σ with _ | (_ | _)
  · rw [polarity, polarity, abs_mul, abs_of_nonneg ha]
  · exact (mul_neg ..).symm
  · rfl

lemma polarity_dist (k k' : ℝ) : |polarity σ k - polarity σ k'| ≤ |k - k'| := by
  rcases σ with _ | (_ | _)
  · exact abs_abs_sub_abs_le_abs_sub ..
  · rw [polarity, polarity, neg_sub_neg, abs_sub_comm]
  · exact le_rfl

lemma continuous_polarity : Continuous (polarity σ) := by
  rcases σ with _ | (_ | _)
  · exact continuous_abs
  · exact continuous_neg
  · exact continuous_id

namespace Carrier.Good

variable {x : Carrier} {g : Lor (flat 4)} {ρ T d : ℝ} {massive : Bool}

private lemma again {P : ℝ} (hp : 0 < P) {F : ℝ → ℝ} (hf : Function.Periodic F P) (v : ℝ)
    {s : ℝ} (hs : s < 0) :
    ∃ t ∈ Icc (Real.exp P * s) s, F v = F (-Real.log (-t)) := by
  obtain ⟨u, ⟨h, h'⟩, he⟩ := hf.exists_mem_Ico hp v (-Real.log (-s) - P)
  refine ⟨-Real.exp (-u), ⟨?_, ?_⟩, by rwa [neg_neg, Real.log_exp, neg_neg]⟩
  · rw [le_neg, ← mul_neg, ← Real.le_log_iff_exp_le (mul_pos (Real.exp_pos P) (neg_pos.mpr hs)),
      Real.log_mul (Real.exp_pos _).ne' (neg_pos.mpr hs).ne', Real.log_exp]
    linarith
  · rw [neg_le, ← Real.log_le_iff_le_exp (neg_pos.mpr hs)]
    linarith

variable (hx : x.Good g ρ T d massive)
include hx

lemma crest (hp : 0 < d * T) (σ : Option Bool) :
    ∃ b > 0, ∀ᶠ s in 𝓝[<] (0 : ℝ), ∃ t ∈ Icc (Real.exp (d * T) * s) s,
      b ≤ (-t) ^ (4 * ρ / d) * polarity σ (x.k g t) := by
  obtain ⟨F, -, hf, ⟨u, hu⟩, ⟨v, hv⟩, he⟩ := hx.profile
  obtain ⟨w, hw⟩ : ∃ w, 0 < polarity σ (F w) := by
    rcases σ with _ | (_ | _)
    · exact ⟨_, hu.trans_le (le_abs_self _)⟩
    · exact ⟨_, neg_pos.mpr hv⟩
    · exact ⟨_, hu⟩
  have hu' := he.abs
  rw [abs_zero] at hu'
  have hb := half_pos hw
  obtain ⟨a, ha, happ⟩ := mem_nhdsLT_iff_exists_Ioo_subset.mp (hu'.eventually (ge_mem_nhds hb))
  refine ⟨_, hb, ?_⟩
  filter_upwards [Ioo_mem_nhdsLT (div_neg_of_neg_of_pos ha (Real.exp_pos (d * T)))] with s hs
  obtain ⟨t, ht, eq⟩ := again hp hf w hs.2
  have ht0 := ht.2.trans_lt hs.2
  have ht1 : a < t := ((div_lt_iff₀' (Real.exp_pos _)).mp hs.1).trans_le ht.1
  have hi := (polarity_dist σ _ _).trans (happ ⟨ht1, ht0⟩)
  rw [polarity_mul σ (Real.rpow_nonneg (neg_nonneg.mpr ht0.le) _), ← eq] at hi
  exact ⟨t, ht, by linarith [abs_le.mp hi]⟩

lemma ceiling (hp : 0 < d * T) :
    ∃ B : ℝ, ∀ᶠ s in 𝓝[<] 0, |(-s) ^ (4 * ρ / d) * x.k g s| ≤ B := by
  obtain ⟨F, hc, hf, -, -, he⟩ := hx.profile
  have hk : IsCompact (range F) := by
    rw [← hf.image_Icc hp 0]
    exact isCompact_Icc.image hc
  obtain ⟨B, hB⟩ := hk.isBounded.exists_norm_le
  have hu := he.abs
  rw [abs_zero] at hu
  exact ⟨1 + B, (hu.eventually (ge_mem_nhds zero_lt_one)).mono fun s hs =>
    (sub_le_iff_le_add.mp (abs_sub_abs_le_abs_sub _ _)).trans (add_le_add hs (hB _ (mem_range_self _)))⟩

private lemma lower (hp : 0 < d * T) (hq : 0 < 4 * ρ / d) (σ : Option Bool) :
    ∃ A : ℝ, ∀ᶠ s in 𝓝[<] (0 : ℝ), ∀ Y > (0 : ℝ),
      (∀ t ∈ Ioc x.a s, polarity σ (x.k g t) ≤ Y) →
        A ≤ (4 * ρ / d) * Real.log (-s) + Real.log Y := by
  obtain ⟨b, hb, hc⟩ := hx.crest hp σ
  refine ⟨Real.log b - (4 * ρ / d) * (d * T), ?_⟩
  have hw := Real.exp_pos (d * T)
  filter_upwards [Ioo_mem_nhdsLT (div_neg_of_neg_of_pos hx.emitter.neg hw), hc]
    with s hs hc Y hy hprev
  obtain ⟨t, ⟨hl, hu⟩, hcrest⟩ := hc
  have ht := hu.trans_lt hs.2
  have hat := ((div_lt_iff₀' hw).mp hs.1).trans_le hl
  rw [← neg_le_neg_iff, ← mul_neg] at hl
  have h := hcrest.trans <|
    mul_le_mul_of_nonneg (Real.rpow_le_rpow (neg_nonneg.mpr ht.le) hl hq.le)
      (hprev _ ⟨hat, hu⟩) (Real.rpow_nonneg (neg_nonneg.mpr ht.le) _) hy.le
  have e := Real.log_le_log hb h
  have hspos := neg_pos.mpr hs.2
  rw [Real.log_mul (by positivity) hy.ne', Real.log_rpow (by positivity),
    Real.log_mul hw.ne' hspos.ne', Real.log_exp, mul_add] at e
  exact sub_le_iff_le_add'.mpr (by rwa [← add_assoc])

private lemma reaches (hp : 0 < d * T) (hq : 0 < 4 * ρ / d)
    (σ : Option Bool) {Y : ℝ} (hy : 0 < Y) :
    ∃ s ∈ Ioo x.a 0, Y < polarity σ (x.k g s) := by
  obtain ⟨A, h⟩ := hx.lower hp hq σ
  have ht : Tendsto (fun s => Real.log (-s)) (𝓝[<] 0) atBot :=
    Real.tendsto_log_nhdsGT_zero.comp (by simpa using tendsto_neg_nhdsLT_neg (a := (0 : ℝ)))
  obtain ⟨s, hl, hs, hu⟩ := (h.and (Filter.Eventually.and (Ioo_mem_nhdsLT hx.emitter.neg :
      ∀ᶠ s in 𝓝[<] 0, s ∈ Ioo x.a 0)
        ((ht.const_mul_atBot hq).eventually (eventually_lt_atBot (A - Real.log Y))))).exists
  by_contra! h
  exact (lt_sub_iff_add_lt.mp hu).not_ge (hl Y hy (fun t h' => h _ ⟨h'.1, h'.2.trans_lt hs.2⟩))

lemma continuous_k [KAPI] (hg : g.Regular 2 (interior iCoords)) :
    ContinuousOn (x.k g) (Ioo x.a 0) :=
  fun s hs => (hg.kretsch_continuousAt (hx.emitter.mem s hs)).comp_continuousWithinAt (f := x.base)
    (hx.emitter.geo.hasVelWithinAt hs).1

omit hx in
private lemma earliest {a b c Y : ℝ} {f : ℝ → ℝ}
    (hf : ContinuousOn f (Ioo a 0))
    (hb : b ∈ Ioo a 0) (hc : c ∈ Ioo a 0)
    (hl : ∀ t ∈ Ioc a b, f t < Y) (hu : Y < f c) :
    let S := {s ∈ Ioo a 0 | f s = Y}
    IsLeast S (sInf S) ∧ ∀ t ∈ Ioc a (sInf S), f t ≤ Y := by
  have big {t : ℝ} (h : a < t) (h' : Y ≤ f t) : b < t :=
    not_le.mp fun ht => (hl t ⟨h, ht⟩).not_ge h'
  have reach {t} (ht : t ∈ Ioo a 0) (hy : Y ≤ f t) : Y ∈ f '' Icc b t :=
    intermediate_value_Icc (big ht.1 hy).le (hf.mono (ordConnected_Ioo.out hb ht))
      ⟨(hl b ⟨hb.1, le_rfl⟩).le, hy⟩
  have hK : IsCompact {t ∈ Icc b c | f t = Y} :=
    isCompact_Icc.of_isClosed_subset ((hf.mono (ordConnected_Ioo.out hb hc))
      |>.preimage_isClosed_of_isClosed isClosed_Icc isClosed_singleton) inter_subset_left
  obtain ⟨s, hs⟩ := hK.exists_isLeast (reach hc hu.le)
  intro S
  have hi := ordConnected_Ioo.out hb hc hs.1.1
  have hmin : IsLeast S s := by
    refine ⟨⟨hi, hs.1.2⟩, fun t ht => ?_⟩
    rcases le_total t c with h | h
    · exact hs.2 ⟨⟨(big ht.1.1 ht.2.ge).le, h⟩, ht.2⟩
    · exact hs.1.1.2.trans h
  rw [hmin.csInf_eq]
  refine ⟨hmin, fun t ht => ?_⟩
  rcases le_total (f t) Y with h | h
  · exact h
  have ht' : t ∈ Ioo a 0 := ⟨ht.1, ht.2.trans_lt hi.2⟩
  obtain ⟨r, hr, hr'⟩ := reach ht' h
  have hsr : s ≤ r := hmin.2 ⟨ordConnected_Ioo.out hb ht' hr, hr'⟩
  rw [← hr.2.antisymm (ht.2.trans hsr)]
  exact hr'.le

end Carrier.Good

theorem Carrier.levelAPI [KAPI] : Carrier.LevelAPI where
  levels {x} {g} {ρ} {T} {d} {_} hx hg hr ht hd σ := by
    let s := x.mark g σ
    let f := polarity σ ∘ x.k g
    let q := 4 * ρ / d
    have hq : 0 < q := by unfold q; positivity
    have hp := mul_pos hd ht
    have hf := (continuous_polarity σ).comp_continuousOn (hx.continuous_k hg)
    have low {b} (hb : b < 0) : ∀ᶠ Y in atTop, ∀ t ∈ Ioc x.a b, f t < Y := by
      obtain ⟨C, hC⟩ := hx.early b hb
      filter_upwards [eventually_gt_atTop C] with Y h t h' using
        (polarity_le _ _).trans_lt ((hC t h').trans_lt h)
    have first : ∀ᶠ Y in atTop,
        IsLeast {t ∈ Ioo x.a 0 | f t = Y} (s Y) ∧ ∀ t ∈ Ioc x.a (s Y), f t ≤ Y := by
      obtain ⟨b, hb⟩ := nonempty_Ioo.mpr hx.emitter.neg
      filter_upwards [low hb.2, eventually_gt_atTop 0] with Y h hy
      obtain ⟨c, hc, hu⟩ := hx.reaches hp hq σ hy
      exact Carrier.Good.earliest hf hb hc h hu
    have late : Tendsto s atTop (𝓝[<] 0) := by
      intro S hS
      obtain ⟨b, hb, hs⟩ := mem_nhdsLT_iff_exists_Ioo_subset.mp hS
      change ∀ᶠ Y in atTop, s Y ∈ S
      filter_upwards [low hb, first] with Y h he
      obtain ⟨hm, eq⟩ := he.1.1
      exact hs ⟨not_le.mp (fun le => (h _ ⟨hm.1, le⟩).ne eq), hm.2⟩
    obtain ⟨A, hl⟩ := hx.lower hp hq σ
    obtain ⟨B, hu⟩ := hx.ceiling hp
    obtain ⟨C, hc⟩ := hx.sharp
    refine ⟨late, max (q * C - A) (Real.log B + q * C), ?_⟩
    filter_upwards [first, eventually_gt_atTop 0,
      late.eventually hl, late.eventually hu, late.eventually hc] with Y he hy l u c
    specialize l Y hy he.2
    have hp := neg_pos.mpr he.1.1.1.2
    have pos := Real.rpow_pos_of_pos hp q
    have up : (-s Y) ^ q * Y ≤ B := by
      rw [abs_mul, abs_of_pos pos] at u
      exact (mul_le_mul_of_nonneg_left (he.1.1.2.ge.trans (polarity_le ..)) pos.le).trans u
    have h := Real.log_le_log (mul_pos pos hy) up
    rw [Real.log_mul pos.ne' hy.ne', Real.log_rpow hp] at h
    obtain ⟨c₁, c₂⟩ := abs_le.mp c
    have e : q * d = 4 * ρ := div_mul_cancel₀ _ hd.ne'
    change A ≤ q * _ + _ at l
    refine ⟨he.1, abs_sub_le_iff.mpr ⟨le_max_of_le_left ?_, le_max_of_le_right ?_⟩⟩ <;>
      rw [← e]
    · linear_combination q * c₂ + l
    · linear_combination q * c₁ + h

end Law
end

namespace Assembly.Main

attribute [scoped instance] BlackHoleFormation.Law.Carrier.levelAPI

end Assembly.Main

end
end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation
