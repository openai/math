module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Row.Exchange.Path
import Mathlib.Analysis.Convex.Continuous
import Mathlib.Analysis.Real.Cardinality
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Calls


noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Row.Exchange

open Real MeasureTheory Filter Set
open scoped Topology

private def rate (f : ℝ → ℝ) (x : ℝ) := derivWithin f (Ioi x) x

variable {f g : ℝ → ℝ}

private lemma lower (hf : ConvexOn ℝ univ f) (x y) :
    (y - x) * rate f x ≤ f y - f x := by
  have hx : x ∈ interior (univ : Set ℝ) := by simp
  rcases lt_trichotomy x y with h|rfl|h
  · have t := hf.rightDeriv_le_slope_of_mem_interior hx (mem_univ y) h
    rw [slope_def_field, le_div_iff₀ (by linarith), mul_comm] at t
    exact t
  · simp
  · have t := le_trans (hf.slope_le_leftDeriv_of_mem_interior (mem_univ y) hx h)
      (hf.leftDeriv_le_rightDeriv_of_mem_interior hx)
    rw [slope_def_field, div_le_iff₀ (by linarith)] at t
    unfold rate; linarith

private lemma speed (hf : ConvexOn ℝ univ f) : Monotone (rate f) :=
  fun _ _ h => hf.monotoneOn_rightDeriv (by simp) (by simp) h

private lemma along (hf : ConvexOn ℝ univ f) {x b} (h : ∀ y, x < y →
    (y-x)*b ≤ f y - f x) : b ≤ rate f x := by
  have hi : x ∈ interior (univ : Set ℝ) := by simp
  have s := hf.hasDerivWithinAt_rightDeriv_of_mem_interior hi
  rw [hasDerivWithinAt_iff_tendsto_slope' (by simp)] at s
  refine ge_of_tendsto s ?_
  filter_upwards [self_mem_nhdsWithin] with y (hy : x < y)
  rw [slope_def_field, le_div_iff₀ (sub_pos.mpr hy), mul_comm]
  exact h y hy

private lemma Profile.deriveLimit (hf : Profile f) (a : ℝ)
    {l : Filter ℝ} [l.NeBot] {d}
    (h : Tendsto id l (𝓝 a))
    (hd : Tendsto (rate f) l (𝓝 d)) (y) :
    (y-a)*d ≤ f y - f a :=
  le_of_tendsto_of_tendsto' ((h.const_sub y).mul hd)
    (((hf.continuous.tendsto _).comp h).const_sub _) (fun _ => lower hf.convex _ _)

private lemma Profile.right (hf : Profile f) (x) :
    Tendsto (rate f) (𝓝[>] x) (𝓝 (rate f x)) := by
  have h := (speed hf.convex).tendsto_rightLim x
  rwa [show Function.rightLim (rate f) x = rate f x from le_antisymm
    (along hf.convex fun y _ => hf.deriveLimit x
      (tendsto_nhdsWithin_of_tendsto_nhds tendsto_id) h y)
    (ge_of_tendsto h (mem_of_superset self_mem_nhdsWithin (fun _ h =>
      speed hf.convex (le_of_lt h))))] at h

public theorem Profile.law {f} (hf : Profile f)
    (he : Tendsto (fun c => f c - c) atTop (𝓝 0)) :
    ∃ μ, Law f μ := by
  let r x := 1-rate f x
  have anti : Antitone r := fun _ _ h => sub_le_sub_left (speed hf.convex h) _
  have hi : Tendsto r atTop (𝓝 0) := by
    refine squeeze_zero (fun x => ?_) (fun x => ?_)
      (he.comp (tendsto_atTop_add_const_right _ (-1) tendsto_id))
    · unfold r; linarith [hf.excess (show x ≤ x+1 by linarith), lower hf.convex x (x+1)]
    · change 1-rate f x ≤ f (x + -1) - (x + -1)
      linarith [hf.bound x, lower hf.convex x (x + -1)]
  have neg x (hx : x < 0) : r x = 1 := by
    have a : 0 ≤ rate f x := along hf.convex fun y hy => by simpa using hf.mono hy.le
    have b := lower hf.convex x 0
    rw [hf.clipped hx.le] at b
    unfold r; nlinarith
  have lo : Tendsto r atBot (𝓝 1) :=
    tendsto_const_nhds.congr' ((eventually_lt_atBot 0).mono fun x h => (neg x h).symm)
  let u x := Function.leftLim (rate f) x
  have hl x : Tendsto (rate f) (𝓝[<] x) (𝓝 (u x)) := (speed hf.convex).tendsto_leftLim x
  obtain ⟨μ,_,mass,cdf,-⟩ := P2.exists_law_of_tail anti hi lo
    (ge := fun x => 1 - u x) (fun x => (hl x).const_sub 1) (fun x => (hf.right x).const_sub 1)
  have : IsProbabilityMeasure μ := ⟨(ENNReal.toReal_eq_one_iff _).mp mass⟩
  have hn : ∀ᵐ w ∂μ, 0 ≤ w := by
    have h : 1 - u 0 = 1 := tendsto_nhds_unique ((hl 0).const_sub 1)
      (tendsto_const_nhds.congr' (mem_of_superset self_mem_nhdsWithin (fun _ hx => (neg _ hx).symm)))
    rw [ae_iff]; change μ (Ici 0)ᶜ = _
    rw [← measureReal_eq_zero_iff, measureReal_compl measurableSet_Ici, cdf, h, mass, sub_self]
  have k := P2.integral_call_eq (μ := μ) measurable_id'
    (fun x y => by
      change (y-x) * -μ.real (Ici x) ≤ _
      rw [cdf]
      linarith [hf.deriveLimit x (tendsto_nhdsWithin_of_tendsto_nhds tendsto_id) (hl x) y]) he
  refine ⟨μ, this, hn, (k 0).1.congr ?_, fun c => ?_⟩
  · filter_upwards [hn] with w h; simp [max_eq_left h]
  · simp_rw [show ∀ w, max w c = max (w-c) 0 + c from fun w => by grind]
    rw [integral_add (k c).1 (integrable_const c), (k c).2]; simp

private lemma clean (hf : Profile f) {x} (hx : ContinuousAt (rate f) x) :
    HasDerivAt f (rate f x) x := by
  rw [hasDerivAt_iff_tendsto_slope]
  let b := rate f x
  have t : Tendsto (rate f) (𝓝[≠] x) (𝓝 b) := hx.continuousWithinAt
  have d (y) (hne : y ≠ x) :
      min (rate f y) b ≤ slope f x y ∧ slope f x y ≤ max (rate f y) b := by
    rw [slope_def_field]
    dsimp [b]
    have p := lower hf.convex x y
    have q := lower hf.convex y x
    rcases lt_or_gt_of_ne hne with h|h
    · constructor
      · exact (min_le_left ..).trans ((le_div_iff_of_neg (sub_neg.mpr h)).mpr (by linarith))
      · exact le_trans ((div_le_iff_of_neg (sub_neg.mpr h)).mpr (by linarith)) (le_max_right ..)
    · constructor
      · exact (min_le_right ..).trans ((le_div_iff₀ (sub_pos.mpr h)).mpr (by linarith))
      · exact le_trans ((div_le_iff₀ (sub_pos.mpr h)).mpr (by linarith)) (le_max_left ..)
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' (g := fun y => min (rate f y) b)
    (h := fun y => max (rate f y) b)
  · simpa using t.min (tendsto_const_nhds (x := b))
  · simpa using t.max (tendsto_const_nhds (x := b))
  · exact mem_of_superset self_mem_nhdsWithin fun y h => (d y h).1
  · exact mem_of_superset self_mem_nhdsWithin fun y h => (d y h).2

variable {c : ℝ} {μ ν : Measure ℝ} {H : ℝ → ℝ → ℝ}

private lemma smooth (hf : Profile f) (hg : Profile g) (hc : 0 < c) (y : ℝ) :
    ∃ᶠ x in 𝓝[<] y, HasDerivAt f (rate f (c / x)) (c / x) ∧ HasDerivAt g (rate g x) x := by
  intro he
  obtain ⟨l,h,sub⟩ := mem_nhdsLT_iff_exists_Ioo_subset.mp he
  have inj : Function.Injective (fun x => c / x) := by
    simp only [div_eq_mul_inv]
    exact fun x y eq => inv_injective (mul_left_cancel₀ hc.ne' eq)
  apply not_le.mpr (show l < y from h)
  apply Cardinal.Real.Ioo_countable_iff.mp
  refine (((speed hf.convex).countable_not_continuousAt.preimage inj).union
    (speed hg.convex).countable_not_continuousAt).mono ?_
  intro x hx
  by_contra he'
  simp only [mem_union, mem_preimage, _root_.Set.mem_ofPred, not_or, not_not] at he'
  exact sub hx ⟨clean hf he'.1,clean hg he'.2⟩


private def light (v : ℝ) := (Iic v).indicator fun _ => (1 : ℝ)
private def heavy (v : ℝ) := (Ioi v).indicator fun w => w

private lemma parts (v w : ℝ) :
    max w v = heavy v w + v * light v w := by
  by_cases h : w ≤ v
  · simp [heavy,light,indicator,not_lt.mpr h,h]
  · simp [heavy,light,indicator,not_le.mp h,h,max_eq_left (not_le.mp h).le]

private lemma integrate (hμ : Law f μ) {v a} (h : HasDerivAt f a v) :
    (∫ w, light v w ∂μ) = a ∧ (∫ w, heavy v w ∂μ) = f v - v*a := by
  have := hμ.prob
  let p := ∫ w, light v w ∂μ
  let q := ∫ w, heavy v w ∂μ
  have ip : Integrable (light v) μ := (integrable_const 1).indicator measurableSet_Iic
  have iq : Integrable (heavy v) μ := hμ.mean.indicator measurableSet_Ioi
  have lin (x : ℝ) : q + x*p = ∫ w, heavy v w + x * light v w ∂μ := by
    symm
    rw [integral_add iq (ip.const_mul x),integral_const_mul]
  have hv : f v = q + v*p := by simp_rw [hμ.price,parts,lin]
  have lo : IsLocalMin (fun x => f x - x*p) v := by
    apply Eventually.of_forall
    intro x
    change f v - v*p ≤ _
    rw [hv,add_sub_cancel_right]
    rw [le_sub_iff_add_le,lin,hμ.price]
    refine integral_mono (iq.add (ip.const_mul x)) (hμ.mean.sup (integrable_const x)) ?_
    intro w; dsimp only
    by_cases h : w ≤ v
    · simp [heavy,light,indicator,h,not_lt.mpr h]
    · simp [heavy,light,indicator,h,not_le.mp h]
  have e := lo.hasDerivAt_eq_zero (h.sub ((hasDerivAt_id' v).mul_const p))
  change p = a ∧ q = _
  have : p = a := by linarith
  subst a; exact ⟨rfl, by linarith⟩

private def pay (c u v : ℝ) (z : ℝ × ℝ) : ℝ :=
  max (u*z.1) (max (v*z.2) (max (z.1*z.2) c))

/-- Integrate the independent payoff by mixing vertical fiber measures.
If the family of measures is not μ-a.e. measurable, the mixing measure
is zero. For a probability law ν this family is measurable. -/
private def model (μ ν : Measure ℝ) (c u v : ℝ) :=
  open scoped Classical in
  let F := fun x ↦ ν.map (Prod.mk x)
  ∫ z, pay c u v z ∂(Measure.join
    (if h : AEMeasurable F μ then Measure.mapₗ (h.mk F) μ else 0))

private lemma model_eq (hν : Law g ν) (c u v : ℝ) :
    model μ ν c u v = ∫ z, pay c u v z ∂μ.prod ν := by
  have := hν.prob
  have h : AEMeasurable (fun x ↦ ν.map (Prod.mk x)) μ :=
    Measurable.map_prodMk_left.aemeasurable
  simp only [model, dite_eq_left h,
    Measure.mapₗ_mk_apply_of_aemeasurable h, Measure.prod, Measure.bind]

private lemma ae_pos (hμ : Law f μ) (hν : Law g ν) :
    ∀ᵐ z ∂μ.prod ν, 0 ≤ z.1 ∧ 0 ≤ z.2 := by
  have := hν.prob
  exact (Measure.quasiMeasurePreserving_fst.ae hμ.nonneg).and
    (Measure.quasiMeasurePreserving_snd.ae hν.nonneg)

private lemma price (hμ : Law f μ) (hν : Law g ν) (c u v : ℝ) :
    Integrable (pay c u v) (μ.prod ν) := by
  have := hμ.prob; have := hν.prob
  exact ((hμ.mean.comp_fst ν).const_mul u).sup (((hν.mean.comp_snd μ).const_mul v).sup
    ((hμ.mean.mul_prod hν.mean).sup (integrable_const c)))

private lemma tidy (hμ : Law f μ) (hν : Law g ν) (c v : ℝ) :
    Continuous (model μ ν c · v) := by
  refine continuousOn_univ.mp (ConvexOn.continuousOn isOpen_univ ?_)
  refine ⟨convex_univ,fun x _ y _ a b ha hb h => ?_⟩
  simp only [smul_eq_mul, model_eq hν]
  have ix := (price hμ hν c x v).const_mul a
  have iy := (price hμ hν c y v).const_mul b
  rw [← integral_const_mul,← integral_const_mul,← integral_add ix iy]
  refine integral_mono (price hμ hν _ _ _) (ix.add iy) fun z => ?_
  unfold pay; dsimp only
  refine max_le ?_ ?_
  · rw [add_mul,mul_assoc,mul_assoc]
    gcongr <;> exact le_max_left ..
  · generalize max (v*z.2) _ = t
    exact le_trans (show t ≤ a*t+b*t by rw [← add_mul,h,one_mul]) (by
      gcongr <;> exact le_max_right ..)

private lemma tangent {x u v t} (ht : v ≤ t) (q : 0 < u)
    (e : u*t = c) (z : ℝ × ℝ) (h1 : 0 ≤ z.1) (h2 : 0 ≤ z.2) :
    (x-u)*(heavy t z.1 * light u z.2) ≤ pay c x v z - pay c u v z := by
  unfold pay heavy light
  let b := max (v*z.2) (max (z.1*z.2) c)
  by_cases hw : z.1 ∈ Ioi t
  · rw [indicator_of_mem hw]; change t < z.1 at hw
    by_cases hk : z.2 ∈ Iic u
    · rw [indicator_of_mem hk,mul_one]
      change z.2 ≤ u at hk
      have h : b ≤ u*z.1 := by
        rw [mul_comm u]
        exact max_le (mul_le_mul (ht.trans hw.le) hk h2 h1) (max_le
          (mul_le_mul_of_nonneg_left hk h1) (by nlinarith))
      change _ ≤ max _ b - max _ b
      rw [max_eq_left h, sub_mul]; exact sub_le_sub (le_max_left ..) le_rfl
    · rw [indicator_of_notMem hk,mul_zero,mul_zero]
      have h : u*z.1 ≤ b := by
        rw [mul_comm]
        exact le_max_of_le_right (le_max_of_le_left (mul_le_mul_of_nonneg_left
          (le_of_not_ge hk) h1))
      exact sub_nonneg.mpr ((max_eq_right h).le.trans (le_max_right ..))
  · rw [indicator_of_notMem hw,zero_mul,mul_zero]
    have h : u*z.1 ≤ b :=
      le_max_of_le_right (le_max_of_le_right ((mul_le_mul_of_nonneg_left
        (le_of_not_gt hw) q.le).trans_eq e))
    exact sub_nonneg.mpr ((max_eq_right h).le.trans (le_max_right ..))

private lemma smooth_step (hs : Slice f g c H) (hμ : Law f μ) (hν : Law g ν)
    {x u v t a b} (xu : x < u) (vt : v ≤ t) (p : 0 < t) (q : 0 < u) (e : u*t = c)
    (ha : HasDerivAt f a t) (hb : HasDerivAt g b u) :
    model μ ν c u v - model μ ν c x v ≤ (u-x)*rate (H · v) u := by
  let d := (f t - t*a)*b
  have dtop : rate (H · t) u = d :=
    (hs.partials q p e ha hb).1.hasDerivWithinAt.derivWithin (uniqueDiffWithinAt_Ioi u)
  have lo : d ≤ rate (H · v) u := by
    refine along (hs.convex_u v) fun y hy => ?_
    rw [← dtop]
    refine le_trans (lower (hs.convex_u t) u y) ?_
    linarith [hs.submod hy.le vt]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left lo (by linarith))
  rw [← neg_le_neg_iff,← neg_mul,neg_sub,neg_sub]
  have := hμ.prob; have := hν.prob
  have i : Integrable (light u) ν := (integrable_const 1).indicator measurableSet_Iic
  have j : Integrable (heavy t) μ := hμ.mean.indicator measurableSet_Ioi
  simp only [d, model_eq hν]
  rw [← (integrate hμ ha).2, ← (integrate hν hb).1,
    ← integral_prod_mul, ← integral_const_mul,
    ← integral_sub (price hμ hν ..) (price hμ hν ..)]
  exact integral_mono_ae ((j.mul_prod i).const_mul _) ((price hμ hν ..).sub (price hμ hν ..))
    ((ae_pos hμ hν).mono fun z h => tangent vt q e z h.1 h.2)

private lemma path (hs : Slice f g c H) (hc : 0 < c)
    (hf : Profile f) (hg : Profile g) (hμ : Law f μ) (hν : Law g ν)
    {w v} (hw : 0 ≤ w) (hv : 0 ≤ v) (h : w*v ≤ c) :
    model μ ν c w v - model μ ν c 0 v ≤ H w v - H 0 v := by
  refine P2.incr_le_incr (model μ ν c · v) (H · v) (rate (H · v)) hw ?_
  intro x y hx xy hy
  have hy' : Tendsto id (𝓝[<] y) (𝓝 y) := tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
  have s : model μ ν c y v - model μ ν c x v ≤ (y-x)*rate (H · v) y := by
    refine le_of_tendsto_of_tendsto_of_frequently (((tidy hμ hν c v).tendsto y).comp hy'
      |>.sub_const _) ((hy'.sub_const x).mul_const _) ?_
    refine ((smooth hf hg hc y).and_eventually (Ioo_mem_nhdsLT xy)).mono ?_
    rintro u ⟨⟨p,q⟩,xu,uy⟩
    have pos : 0 < u := hx.trans_lt xu
    refine (smooth_step hs hμ hν xu ((le_div_iff₀ pos).mpr ?_)
      (div_pos hc pos) pos (by field_simp) p q).trans (mul_le_mul_of_nonneg_left
        (speed (hs.convex_u v) uy.le) (by linarith))
    nlinarith
  linarith [lower (hs.convex_u v) x y]

public theorem Slice.compare {f g c H μ ν} (hs : Slice f g c H)
    (hc : 0 < c) (hf : Profile f) (hg : Profile g) (hμ : Law f μ) (hν : Law g ν) :
    H 0 0 ≤ ∫ z, max (z.1 * z.2) c ∂(μ.prod ν) := by
  have := hμ.prob; have := hν.prob
  have ht : Slice g f c (fun v u => H u v) :=
    ⟨hs.convex_v,hs.convex_u,
      fun p q => (hs.submod q p).trans_eq (add_comm ..),
      fun p q e => (hs.factor q p ((mul_comm ..).trans e)).trans (mul_comm ..),
      fun p q e a b => (hs.partials q p ((mul_comm ..).trans e) b a).symm⟩
  have swap (v u) : model ν μ c v u = model μ ν c u v := by
    rw [model_eq hμ, model_eq hν, ← integral_prod_swap]
    congr 1
    funext z; simp only [pay, Prod.fst_swap, Prod.snd_swap]
    ac_rfl
  have last : model μ ν c 1 c = H 1 c := by
    rw [model_eq hν, hs.factor one_pos hc (one_mul _), hμ.price, hν.price, ← integral_prod_mul]
    refine integral_congr_ae ?_
    filter_upwards [ae_pos hμ hν] with z h
    unfold pay
    rw [max_mul_of_nonneg _ _ (le_max_of_le_left h.2),
      mul_max_of_nonneg _ _ h.1, mul_max_of_nonneg _ _ hc.le]
    simp only [one_mul,mul_one]
    ac_rfl
  have first := path hs hc hf hg hμ hν zero_le_one le_rfl (by simpa using hc.le)
  have then' := path ht hc hg hf hν hμ hc.le zero_le_one (by simp)
  rw [swap,swap,last] at then'
  refine le_trans (show _ ≤ model μ ν c 0 0 by linarith) (le_of_eq ?_)
  rw [model_eq hν]
  congr 1; funext z
  unfold pay
  rw [zero_mul,zero_mul]
  have p : 0 ≤ max (z.1*z.2) c := le_max_of_le_right hc.le
  rw [max_eq_right p,max_eq_right p]

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Row.Exchange
