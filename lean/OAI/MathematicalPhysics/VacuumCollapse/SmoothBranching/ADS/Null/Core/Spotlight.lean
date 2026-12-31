module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Null.Core.Stereo

/-!
# Dispersion gain for core profiles and products

Consequences of incidence for inputs with the shard decomposition.

Here we pass from estimates with cost controlled by fare, to
discounted estimates on inputs with a spread-out profile.

* Discount for a square product via four-slot incidence.
* Discount at points or focused along a tube, using a small
  subsum of the decomposition.

This part takes place in the model on the torus.
Compare ADS Xflat on dispersion gain.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Null.Core

set_option autoImplicit false

@[expose] public section

noncomputable section
open scoped Ultra.Grow

open Micro Ultra RM Years Action MeasureTheory Front.Tcook
open scoped Real Matrix
open scoped FastInstances FastInstances.Normed
open scoped Years.TimePrice RM.BudgetPrice SessionPrice

variable [Request] [Design]

/-- Discount when a gain condition holds. -/
def rebate [Moment] (g : Prop) : ℝ := by
  classical
  exact if g then N ^ (-10 * nullGain) else 1

variable [Scene] {C : Hy Cell} {H : Hy Head} {g g' : Prop} {p q B : Hy ℝ}

theorem rebate_eq (hg : g) : Ev (rebate g = N ^ (-10 * nullGain)) :=
  .of_forall (ite_eq_left hg)

theorem rebate_one (hg : ¬g) : Ev (rebate g = 1) :=
  .of_forall (ite_eq_right hg)

theorem rebate_scale (g : Prop) :
    Ev (0 < rebate g) ∧
    (rebate g ≲[faint] 1) ∧
    (rebate g ≐[coarse] 1) := by
  by_cases h : g
  · price [rebate_eq h]
  · ugrow [rebate_one h]

theorem rebate_mono (h : g' → g) : rebate g ≲[faint] rebate g' := by
  by_cases hg : g'
  · ugrow [rebate_eq hg, rebate_eq (h hg)]
  · ugrow [rebate_one hg, rebate_scale g]

theorem cost_iff {x : Hy ℝ} :
    Cost g x B ↔ x ≲[faint] rebate g * B := by
  constructor
  · intro h
    by_cases hg : g
    · ugrow [rebate_eq hg, h.improved hg]
    · ugrow [rebate_one hg, h.bound]
  · intro h
    exact ⟨by ugrow [h, rebate_scale g], fun hg => by ugrow [h, rebate_eq hg]⟩

/-- An ordinary or correction display built from a single active
slot (others frozen), with estimates for arbitrary input to that
slot. It respects tag localization. -/
structure Spotlight (C : Hy Cell) (H : Hy Head) (p q : Hy ℝ)
    (m : Hy (Clip → PaneView)) (corr : Bool) : Prop where
  lin : Ev (Lin m)
  level (x : Hy Clip) : Level C H p (m x) corr (fare C.R q x)
  pin {x : Hy Clip} {a : Hy Tag} (hx : Pin C q a x) (X : Hy (V 4)) :
    Audible (Follows a (C.offset X)) (m x X)

/-- A display built this way, with input from our shard decomposition. -/
def LitDisplay (C : Hy Cell) (H : Hy Head) (p : Hy ℝ)
    (f : Hy PaneView) (corr : Bool) (g : Prop) : Prop :=
  ∃ (q : Hy ℝ) (x : Hy Clip) (m : Hy (Clip → PaneView)),
    Issued C q x g ∧ Spotlight C H p q m corr ∧ (@f = (m x : Hy PaneView))

variable {c : Bool} {f : Hy PaneView}

theorem Peak.mono {u : Hy (ℝ → V 3 → ℝ)} {A : Hy ℝ} (h : Peak u A)
    (hA : A ≲[faint] B) : Peak u B :=
  h.imp fun _ v => ⟨v.1, v.2.trans hA⟩

theorem Level.mono {A : Hy ℝ} (h : Level C H p f c A)
    (hA : A ≲[faint] B) : Level C H p f c B where
  color := h.color
  continuous := h.continuous
  per := h.per
  point X := by ugrow [hA, h.point X]
  slice t := by ugrow [hA, h.slice t]
  l2 hc := by ugrow [hA, h.l2 hc]
  endpoint := h.endpoint.mono (by ugrow [hA])
  rms hk hv := (h.rms hk hv).mono (by ugrow [hA])

theorem LitDisplay.level (h : LitDisplay C H p f c g) : Level C H p f c 1 := by
  obtain ⟨_, x, m, hx, hm, hf⟩ := h
  change @f = (m x : Hy PaneView) at hf
  subst f
  exact (hm.level _).mono hx.fare_bound

/-! ## Locally a tiny subsum -/

theorem Spotlight.omit_batch
    {m : Hy (Clip → PaneView)} (h : Spotlight C H p q m c)
    {S : Hy Shards} {x : Hy Clip} (hx : Painted C q x S)
    {s : Shards.Portion S} (hs : Ev (s ⊆ S.ids)) (X : Hy (V 4))
    (hr : ∀ i : Shards.Idx S, Ev (i ∈ S.ids) →
      Follows (S.tag i) (C.offset X) → Ev (i ∈ s)) :
    ‖m x X - m (S.batch s) X‖ ≺[coarse] 1 := by
  classical
  let : [UIdx] → Inhabited S.ι := S.inh
  obtain ⟨a, ha, ha₀, hall⟩ := coarse.uniform_little (fun i => i ∈ S.ids \ s)
    (fun i => ‖m (S.clip i) X‖) (fun _ => 1) (fun i hi => .inr (by
      have him : Ev (i ∈ S.ids) := hi.mono fun v => (Finset.mem_sdiff.mp v).1
      have hin : Ev (i ∉ s) := hi.mono fun v => (Finset.mem_sdiff.mp v).2
      exact (h.pin (hx.pin i him) X).quiet (fun h => ev_not.mp hin (hr i him h))))
  have hb : Ev (‖m x X - m (S.batch s) X‖ ≤ S.ids.card * a) := by
    filter_upwards [ha₀, hall, hx.total, h.lin, hs] with k ha' hv he hl hs'
    rw [he, Shards.batch, Shards.batch, hl.map_sum, hl.map_sum, Finset.sum_apply,
      Finset.sum_apply, ← Finset.sum_sdiff_eq_sub hs']
    refine (norm_sum_le_of_le _ (n := fun _ => a) ?_).trans ?_
    · simpa using hv
    · simp only [Finset.sum_const, nsmul_eq_mul]
      gcongr
      exact Finset.sdiff_subset
  ugrow [ha, hb, hx.card]

private theorem discount (hg : g) :
    N ^ (-cross₂ / 10 ^ 9) ≲[faint] rebate g ^ 2 := by
  price [rebate_eq hg]

/-- A cheap substitute on a test set: keep just the shards whose
tags could contribute there. -/
theorem LitDisplay.substitute (h : LitDisplay C H p f c g) (r : Hy (Tag → Prop))
    (hr : ∀ (S : Hy Shards) (_ : Spread C S) (s : Shards.Portion S),
      Ev (s ⊆ S.ids ∧ ∀ i ∈ s, r (S.tag i)) →
      S.massOn s ≲[faint] N ^ (-cross₂ / 10^9)) :
    ∃ f' : Hy PaneView, Level C H p f' c (rebate g) ∧
      ∀ X : Hy (V 4), (∀ a : Hy Tag, Follows a (C.offset X) → Ev (r a)) →
        ‖f X - f' X‖ ≺[coarse] 1 := by
  classical
  by_cases hg : ¬g
  · exact ⟨f, h.level.mono (by ugrow [rebate_one hg]), fun _ _ => by
      simp only [sub_self, norm_zero]; ugrow []⟩
  push Not at hg
  obtain ⟨q, x, m, ⟨S, hx, hs⟩, hm, hf⟩ := h
  change @f = (m x : Hy PaneView) at hf
  subst f
  let s : Shards.Portion S := S.ids.filter (fun i => r (S.tag i))
  have hsub : Ev (s ⊆ S.ids) := .of_forall (fun v => (Finset.mem_filter.mp v).1)
  have hqr : Ev (∀ i ∈ s, r (S.tag i)) :=
    .of_forall (fun i hi => (Finset.mem_filter.mp hi).2)
  have hc : fare C.R q (S.batch s) ≲[faint] rebate g := by
    ugrow [discount hg, hr S (hs hg) s (hsub.and hqr), hx.price s hsub]
  refine ⟨_, (hm.level _).mono hc, fun X ha => hm.omit_batch hx hsub X ?_⟩
  exact fun i hi hf => (hi.and (ha _ hf)).mono fun v => Finset.mem_filter.mpr v

private theorem follows_line {a : Hy Tag} {X : Hy (V 4)}
    (h : Follows a (C.offset X)) :
    Ev (a.line = true → a.gap (C.offset X) ≤ pitch ∧ |C.offset X 0| ≤ 0.00011) := by
  by_cases ha : Ev (a.line = true)
  · obtain ⟨t, ht, ht'⟩ := h.time ha
    have hn : Ev (a.gap (C.offset X) ≤ pitch) := by
      ugrow [pitch_scale, h.near (h.limited ha)]
    exact (hn.and ht').mono fun v _ => ⟨v.1, v.2.trans (by linarith only [ht])⟩
  · exact (ev_not.mpr ha).mono fun v hv => (v hv).elim

theorem LitDisplay.track (h : LitDisplay C H p f c g)
    {q : Hy (ℝ → S3)} (hq : Admits C q) :
    ∃ f' : Hy PaneView, Level C H p f' c (rebate g) ∧
      ∀ y : Hy ESU, Ev (OnPath C q y) →
        ‖f (C.chart.focus y) - f' (C.chart.focus y)‖ ≺[coarse] 1 := by
  obtain ⟨f', hf, hn⟩ := h.substitute (Tracks C q) (fun _ hs => hs.path q hq)
  refine ⟨_, hf, fun y hy => hn _ (fun a ha => ?_)⟩
  exact (hy.and (follows_line ha)).mono fun v hal => ⟨_, v.1, (v.2 hal).1⟩

theorem LitDisplay.point (h : LitDisplay C H p f c g)
    (hp : High C p) (X : Hy (V 4)) : ‖f X‖ ≲[faint] rebate g * p ^ 2 := by
  let test : Hy Tag := ⟨space (C.offset X), 0, 0, false⟩
  have ht : Ev test.sound := .of_forall (by simp [Tag.sound, test])
  obtain ⟨f', hf, hn⟩ := h.substitute (Crowds cross₂ test)
    (fun _ hs => hs.line cross₂ (.inr rfl) _ ht)
  have hpitch : Ev (pitch ≤ N ^ (-2 * cross₂)) := by price []
  have he : ‖f X - f' X‖ ≺[coarse] 1 := by
    refine hn _ (fun a ha => ?_)
    filter_upwards [hpitch, follows_line ha] with i hp' hv hal
    obtain ⟨hg, ht'⟩ := hv hal
    simp only [Tag.gap, hal, ite_true, add_zero] at hg
    refine ⟨_, ht', ?_⟩
    rw [dist_comm, show test.atTime (C.offset X 0) = space (C.offset X) by simp [test, Tag.atTime]]
    exact hg.trans hp'
  vgrow! [he, hp.one_le, rebate_scale g, hf.point X, faint_coarse]

/-! ## Gain for spacetime L² via squaring -/

variable {I : Type} [Fintype I]

/-- A bilinear display for which we want to estimate L². -/
structure BoxTest (C : Hy Cell) (p q B : Hy ℝ)
    (m : Hy (Clip → Clip → V 4 → I → ℂ)) : Prop where
  left : Ev (∀ y, Lin (m · y))
  right : Ev (∀ x, Lin (m x))
  lower : 1 ≲[coarse] B
  continuous (x y : Hy Clip) : Ev (Continuous (m x y))
  volume (x y : Hy Clip) :
    lpNorm (m x y) 2 tvol ≲[faint] B * fare C.R p x * fare C.R q y
  loc {x y : Hy Clip} {a b : Hy Tag}
    (hx : Pin C p a x) (hy : Pin C q b y) (X : Hy (V 4)) :
    Audible (Follows a (C.offset X) ∧ Follows b (C.offset X)) (m x y X)

section

omit [Request] [Design] [Scene]

private def testBoth (u v : V 4 → I → ℂ) : ℂ :=
  hintegral tvol fun X => u X ⬝ᵥ star (v X)

private theorem testBoth_eq {u v : V 4 → I → ℂ} (hu : Continuous u) (hv : Continuous v) :
    testBoth u v = ∫ X, u X ⬝ᵥ star (v X) ∂tvol :=
  hintegral_eq _ (integrable_tvol (hu.dotProduct hv.star))

private theorem testBoth_left (u u' v : V 4 → I → ℂ) :
    testBoth (u + u') v = testBoth u v + testBoth u' v := by
  simp only [testBoth, Pi.add_apply, add_dotProduct, ← Pi.add_def, map_add]

private theorem testBoth_right (u v v' : V 4 → I → ℂ) :
    testBoth u (v + v') = testBoth u v + testBoth u v' := by
  simp only [testBoth, Pi.add_apply, star_add, dotProduct_add, ← Pi.add_def, map_add]

private theorem testBoth_le {u v : V 4 → I → ℂ} (hu : Continuous u) (hv : Continuous v) :
    ‖testBoth u v‖ ≤ Fintype.card I * (lpNorm u 2 tvol * lpNorm v 2 tvol) := by
  rw [testBoth_eq hu hv]
  have hu' := memLp_tvol hu 2
  have hv' := memLp_tvol hv 2
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (lp_cs hu' hv') (Nat.cast_nonneg _))
  rw [← integral_const_mul]
  refine norm_integral_le_of_norm_le
    ((hu'.norm.integrable_mul hv'.norm).const_mul _) (Filter.Eventually.of_forall fun X => ?_)
  refine (norm_sum_le_of_le _ (n := fun _ => ‖u X‖ * ‖v X‖) ?_).trans ?_
  · intro i _
    simpa using mul_le_mul (norm_le_pi_norm (u X) i) (norm_le_pi_norm (v X) i)
      (norm_nonneg _) (norm_nonneg _)
  · simp

private theorem le_testBoth {u : V 4 → I → ℂ} (hu : Continuous u) :
    lpNorm u 2 tvol ^ 2 ≤ ‖testBoth u u‖ := by
  rw [lp_two_sq hu.aestronglyMeasurable, testBoth_eq hu hu]
  refine le_trans ?_ (Complex.re_le_norm _)
  have hi := integrable_tvol (hu.dotProduct hu.star)
  refine le_trans ?_ (integral_re hi).le
  refine integral_mono (integrable_tvol (hu.norm.pow _)) hi.re fun X => ?_
  change _ ≤ (u X ⬝ᵥ star (u X)).re
  simp only [dotProduct, Pi.star_apply, Complex.star_def, Complex.mul_conj, Complex.re_sum,
    Complex.ofReal_re, Complex.normSq_eq_norm_sq]
  rw [← rss_sq]
  exact pow_le_pow_left₀ (norm_nonneg _) ((pi_norm_le_iff_of_nonneg (rss_nonneg ..)).mpr
    fun i => le_rss (fun i => ‖u X i‖) (Finset.mem_univ i)) _

end

private theorem BoxTest.scoped {m : Hy (Clip → Clip → V 4 → I → ℂ)}
    (h : BoxTest C p q B m) :
    Scoped4 C p q p q (B ^ 2) (fun x y z w => testBoth (m x y) (m z w)) where
  add := by
    filter_upwards [h.left, h.right] with i hl hr
    exact {
      one := by intros; rw [(hl _).map_add, testBoth_left]
      two := by intros; rw [(hr _).map_add, testBoth_left]
      three := by intros; rw [(hl _).map_add, testBoth_right]
      four := by intros; rw [(hr _).map_add, testBoth_right] }
  lower := by ugrow [h.lower]
  bound x y z w := by
    have hb := ((h.continuous x y).and (h.continuous z w)).mono fun v => testBoth_le v.1 v.2
    ugrow [hb, h.volume x y, h.volume z w]
  region {a b c d x y z w} hx hy hz hw hn := by
    have ha : Audible (∃ u : Hy (V 4), Follows a u ∧ Follows b u ∧ Follows c u ∧ Follows d u)
        (testBoth (m x y) (m z w)) := by
      have he := ((h.continuous x y).and (h.continuous z w)).mono fun v => testBoth_eq v.1 v.2
      refine (Audible.integral (room_tvol _) (fun X => ?_)).congr he
      exact ((h.loc hx hy X).dot ((h.loc hz hw X).smaller (by simp only [norm_star]; ugrow []))).mono
        fun v => ⟨_, v.1.1, v.1.2, v.2⟩
    exact of_not_not (mt ha.quiet hn)

private theorem root_discount (hg : g) :
    N ^ (-100 * nullGain) ≲[faint] rebate g ^ 2 := by
  price [rebate_eq hg]

theorem BoxTest.bound [IncidenceAPI] {m : Hy (Clip → Clip → V 4 → I → ℂ)}
    (h : BoxTest C p q B m) {x y : Hy Clip} (hx : Issued C p x g) (hy : Issued C q y g') :
    lpNorm (m x y) 2 tvol ≲[faint] rebate (g ∨ g') * B := by
  by_cases hg : g ∨ g'
  · have hgg := IncidenceAPI.gain_four h.scoped hx hy hx hy (.inr (.inr hg))
    have he := (h.continuous x y).mono fun v => le_testBoth v
    ugrow [hgg, he, root_discount hg]
  · ugrow [rebate_one hg, hx.fare_bound, hy.fare_bound, h.volume x y]

/-! ## Products of displays -/

private def together (u v : Display) : DisplayIx × DisplayIx → ℂ :=
  fun i => u i.1 * v i.2

section
omit [Request] [Design] [Scene]

private theorem together_norm (u v : Display) :
    ‖together u v‖ = ‖u‖ * ‖v‖ := by
  apply le_antisymm
  · refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun i => ?_
    simpa [together] using mul_le_mul (norm_le_pi_norm u i.1) (norm_le_pi_norm v i.2)
      (norm_nonneg _) (norm_nonneg _)
  · cases isEmpty_or_nonempty DisplayIx
    · have hu : ‖u‖ ≤ 0 := (pi_norm_le_iff_of_nonneg le_rfl).mpr (fun i => isEmptyElim i)
      exact (mul_nonpos_of_nonpos_of_nonneg hu (norm_nonneg _)).trans (norm_nonneg _)
    · have hex (u : Display) : ∃ i, ‖u i‖ = ‖u‖ := by
        obtain ⟨i, -, hi⟩ := Finset.exists_max_image _ (fun j => ‖u j‖) Finset.univ_nonempty
        exact ⟨i, le_antisymm (norm_le_pi_norm _ _) ((pi_norm_le_iff_of_nonneg
          (norm_nonneg _)).mpr (fun j => hi j (Finset.mem_univ _)))⟩
      obtain ⟨i, hi⟩ := hex u
      obtain ⟨j, hj⟩ := hex v
      simpa [together, hi, hj] using norm_le_pi_norm (together u v) (i,j)

private theorem together_cont {u v : PaneView} (hu : Continuous u) (hv : Continuous v) :
    Continuous (fun X => together (u X) (v X)) :=
  continuous_pi fun _ => ((continuous_apply _).comp hu).mul ((continuous_apply _).comp hv)

theorem clock_le : clockVol ≤ twoTimes := by
  refine Measure.restrict_mono (Set.Icc_subset_Icc ?_ ?_) le_rfl
  all_goals norm_num
/-- On each slice multiply a sup bound and a spatial L² bound. -/
private theorem together_lp {u v : PaneView} (hu : Continuous u) (hv : Continuous v)
    {A : ℝ} {g : ℝ → ℝ} (hg : MemLp g 2 twoTimes)
    (ha : ∀ t, lpNorm (fun y => u (vecT t y)) 2 tvol ≤ A)
    (hb : ∀ t y, ‖v (vecT t y)‖ ≤ g t) :
    lpNorm (fun X => together (u X) (v X)) 2 tvol ≤ A * lpNorm g 2 twoTimes := by
  have hA : 0 ≤ A := lpNorm_nonneg.trans (ha 0)
  have ht (t : ℝ) : Continuous (vecT t : V 3 → V 4) :=
    (vecT_continuous.comp (continuous_const.prodMk continuous_id))
  have hc := together_cont hu hv
  apply le_of_sq_le_sq _ (mul_nonneg hA lpNorm_nonneg)
  rw [lp_slice_sq (memLp_tvol hc _) (fun t => (hc.comp (ht t)).aestronglyMeasurable),
    mul_pow, lp_two_sq hg.aestronglyMeasurable, ← integral_const_mul]
  refine le_trans ?_ (integral_mono_measure clock_le
    (Filter.Eventually.of_forall fun _ => by positivity) ((lp_sq_int hg).const_mul _))
  refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ => sq_nonneg _)
    (((lp_sq_int hg).const_mul _).mono_measure clock_le) (Filter.Eventually.of_forall fun t => ?_)
  dsimp only
  rw [← mul_pow, mul_comm A]
  refine pow_le_pow_left₀ lpNorm_nonneg (le_trans ?_
    (mul_le_mul_of_nonneg_left (ha t) (norm_nonneg _))) _
  refine lp_mono_mul (norm_nonneg _) (memLp_tvol (hu.comp (ht t)) _) fun y => ?_
  rw [together_norm, mul_comm]
  exact mul_le_mul_of_nonneg_right ((hb t y).trans (le_abs_self _)) (norm_nonneg _)

end

private theorem Level.product
    {p q A B : Hy ℝ} {u v : Hy PaneView} {c d : Bool}
    (hu : Level C H p u c A) (hv : Level C H q v d B) :
    lpNorm (fun X => together (u X) (v X)) 2 tvol ≲[faint]
      (A * √p) * (B * q * √(if d then C.P else q)) := by
  obtain ⟨g, hg, hb⟩ := hv.endpoint
  obtain ⟨D, hD, -, hall⟩ := faint.uniform (fun _ => True)
    (fun t => lpNorm (fun y => u (vecT t y)) 2 tvol) (fun _ => A * √p)
    (fun t _ => hu.slice t)
  have he : Ev (lpNorm (fun X => together (u X) (v X)) 2 tvol ≤
      D * |A * √p| * lpNorm g 2 twoTimes) := by
    filter_upwards [hu.continuous, hv.continuous, hg, hall] with i hu' hv' hg' hall'
    exact together_lp hu' hv' hg'.1
      (fun t => le_trans (le_abs_self _) (hall' t trivial)) hg'.2
  have he' : Ev (0 ≤ lpNorm (fun X => together (u X) (v X)) 2 tvol) := .of_forall lpNorm_nonneg
  ugrow [hb, faint.bound_one.mpr hD, he, he']

private theorem Spotlight.together
    {q r s : Hy ℝ} {m n : Hy (Clip → PaneView)} {d : Bool}
    (hm : Spotlight C H p r m c) (hn : Spotlight C H q s n d)
    (hc : BasicScale C) (hp : High C p) (hq : High C q) :
    BoxTest C r s (√p * q * √(if d then C.P else q))
      (fun x y X => Core.together (m x X) (n y X)) where
  left := hm.lin.mono fun h _ => .lam fun _ => .lam fun _ => ((h.eval _).eval _).mul_const _
  right := hn.lin.mono fun h _ => .lam fun _ => .lam fun _ => ((h.eval _).eval _).mul _
  lower := by
    cases d <;> simp only [Bool.false_eq_true, ↓reduceIte] <;>
      ugrow [hp.one_le, hq.one_le, hc.fast]
  continuous x y := ((hm.level x).continuous.and (hn.level y).continuous).mono fun v =>
    together_cont v.1 v.2
  volume x y := by ugrow [(hm.level x).product (hn.level y)]
  loc hx hy X := .pi fun i => ((hm.pin hx X).eval i.1).mul ((hn.pin hy X).eval i.2)

theorem LitDisplay.product [IncidenceAPI] {d : Bool} {f' : Hy PaneView}
    (h : LitDisplay C H p f c g) (h' : LitDisplay C H q f' d g')
    (hc : BasicScale C) (hp : High C p) (hq : High C q) :
    lpNorm (fun X => ‖f X‖ * ‖f' X‖) 2 tvol ≲[faint]
      rebate (g ∨ g') * (√p * q * √(if d then C.P else q)) := by
  obtain ⟨_, x, m, hx, hm, hf⟩ := h
  obtain ⟨_, y, n, hy, hn, hf'⟩ := h'
  change @f = (m x : Hy PaneView) at hf
  change @f' = (n y : Hy PaneView) at hf'
  subst f f'
  have ht := hm.together hn hc hp hq
  have he := (ht.continuous x y).mono fun v => lpNorm_norm (μ := tvol) v.aestronglyMeasurable 2
  simp only [together_norm] at he
  ugrow [ht.bound hx hy, he]

/-! ## Application to the model

We use a real input profile and its variants; a variant is obtained
by replacing the profile with a tagged localization. The localization
results needed here will come later, at the same time as comparison
between physical slots and model profiles.
-/

/-- A profile, possibly replaced by a localized profile. -/
inductive Variant (C : Hy Cell) (p : Hy ℝ) (x : Hy Clip) where
  | main
  | localized {a : Hy Tag} {y : Hy Clip} (h : Pin C p a y)

variable {x y z t : Hy Clip}

namespace Variant

def normal : Variant C p x → Prop
  | .main => True
  | .localized .. => False

def clip : Variant C p x → Hy Clip
  | .main => x
  | .localized (y := y) _ => y

def present : Variant C p x → Hy (V 4) → Prop
  | .main => fun _ => True
  | .localized (a := a) _ => fun X => Follows a (C.offset X)

theorem touch [LocalGeoAPI] (v : Variant C p x) {X Y : Hy (V 4)} (h : v.present X)
    (hc : Arena C) (ht : Touch C X Y) : v.present Y := by
  cases v with
  | main => trivial
  | localized hv => exact Follows.touch h hv.sound hc ht

end Variant

/-- Estimates for displays with possible discount. -/
structure LitLevel (C : Hy Cell) (H : Hy Head) (p : Hy ℝ)
    (f : Hy PaneView) (c : Bool) (g : Prop) : Prop where
  lit : LitDisplay C H p f c g
  volume (hc : c = true) : lpNorm f 2 tvol ≲[faint] rebate g * √(C.P / p)

theorem LitLevel.weaken (h : LitLevel C H p f c g) (hg : g' → g) :
    LitLevel C H p f c g' := by
  obtain ⟨⟨q, x, m, hx, hm, hf⟩, hvol⟩ := h
  exact ⟨⟨q, x, m, hx.weaken hg, hm, hf⟩, fun hv => by ugrow [hvol hv, rebate_mono hg]⟩

variable [KitSym] [TieSym] {r s : Hy ℝ} {e f : Hy Event} {w u : Hy Shade} {a b : Prop}

theorem Spectral.lit_single (h : Spectral C H)
    (hp : High C p) (hx : Issued C p x g)
    (hl : ∀ (v : Variant C p x) (X : Hy (V 4)), Audible (v.present X) (plain H p v.clip X)) :
    LitLevel C H p (plain H p x) false g where
  lit := ⟨_, _, plain H p, hx, {
    lin := .of_forall (plain_lin ..)
    level := h.single hp
    pin := fun hv => hl (.localized hv)
  }, rfl⟩
  volume := by simp

theorem Spectral.lit_tied [IncidenceAPI] (h : Spectral C H) (hc : BasicScale C)
    (he : Source C e w) (hp : High C p) (hq : High C q)
    (hx : Issued C p x g) (hy : Issued C q y g')
    (hl : ∀ (v : Variant C p x) (z : Variant C q y) (X : Hy (V 4)),
      Audible (v.present X ∧ z.present X)
        ((C.P⁻¹ • tied H e w p q v.clip z.clip) X)) :
    LitLevel C H e.k (C.P⁻¹ • tied H e w p q x y) true (g ∨ g') := by
  let m : Hy (Clip → Clip → PaneView) := fun a b => C.P⁻¹ • tied H e w p q a b
  have hm : BoxTest C p q (√(C.P / e.k)) m :=
    { left := .of_forall (fun _ => (tied_lin₁ ..).smul _)
      right := .of_forall (fun _ => (tied_lin₂ ..).smul _)
      lower := by ugrow [hc.fast, he.k.fast, faint_coarse]
      continuous := fun a b => (h.correction he hp hq a b).continuous
      volume := fun a b => ((h.correction he hp hq a b).l2 rfl).trans (by ugrow [])
      loc := fun ha hb => hl (.localized ha) (.localized hb) }
  refine ⟨?_, fun _ => hm.bound hx hy⟩
  by_cases hg : g
  · exact ⟨p, x, (m · y), hx.weaken (fun _ => hg), {
      lin := hm.left.mono fun v => v _
      level := fun a => (h.correction he hp hq a y).mono (by ugrow [hy.fare_bound])
      pin := fun ha X => (hl (.localized ha) .main X).mono And.left
    }, rfl⟩
  · exact ⟨q, y, m x, hy.weaken (fun ho => ho.resolve_left hg), {
      lin := hm.right.mono fun v => v _
      level := fun b => (h.correction he hp hq x b).mono (by ugrow [hx.fare_bound])
      pin := fun hb X => (hl .main (.localized hb) X).mono And.right
    }, rfl⟩

/-! ## Application to model interactions -/

variable [IncidenceAPI]

theorem Spectral.discountA (h : Spectral C H) (hc : BasicScale C)
    (he : Source C e w) (hp : High C p) (hq : High C q) (hw : Pairing e p q)
    (hx : Issued C e.k x g) (hy : Issued C p y g') (hz : Issued C q z a)
    (hl : ∀ (i : Variant C e.k x) (j : Variant C p y) (k : Variant C q z),
      Audible (∃ X : Hy (V 4), i.present X ∧ j.present X ∧ k.present X)
        (formA H e w p q i.clip j.clip k.clip)) :
    ‖formA H e w p q x y z‖ ≲[faint] rebate (g ∨ g' ∨ a) * C.P := by
  have hs : Scoped3 C e.k p q C.P (formA H e w p q) :=
    { add := .of_forall (add_formA ..)
      lower := by ugrow [hc.fast]
      bound := h.trilinear he hp hq hw
      region := fun h₁ h₂ h₃ hn => by
        refine ⟨?_, fun a₁ a₂ a₃ => h.resonance he hp hq hw (h₁.cap a₁) (h₂.cap a₂) (h₃.cap a₃)
          h₁.fare_bound h₂.fare_bound h₃.fare_bound hn⟩
        obtain ⟨X, hv⟩ := of_not_not (mt (hl (.localized h₁) (.localized h₂)
          (.localized h₃)).quiet hn)
        exact ⟨C.offset X, hv⟩ }
  by_cases hg : g ∨ g' ∨ a
  · ugrow [IncidenceAPI.gain_three hs hx hy hz hg, root_discount hg, rebate_scale (g ∨ g' ∨ a)]
  · ugrow [hs.bound x y z, rebate_one hg, hx.fare_bound, hy.fare_bound, hz.fare_bound]

/-- Localization condition on a quartic: all four profiles
present together somewhere, or the interaction is negligible. -/
def Loc4 (C : Hy Cell) (p q r s : Hy ℝ) (x y z t : Hy Clip)
    (F : Hy (Clip → Clip → Clip → Clip → ℂ)) : Prop :=
  ∀ (i : Variant C p x) (j : Variant C q y) (k : Variant C r z) (l : Variant C s t),
    Audible (∃ X : Hy (V 4), i.present X ∧ j.present X ∧ k.present X ∧ l.present X)
      (F i.clip j.clip k.clip l.clip)

omit [KitSym] [TieSym] in
private theorem Loc4.discount {F : Hy (Clip → Clip → Clip → Clip → ℂ)}
    (hl : Loc4 C p q r s x y z t F) (hc : BasicScale C)
    (ha : Ev (Add4 F))
    (hb : ∀ x y z t : Hy Clip,
      ‖F x y z t‖ ≲[faint] C.P ^ 2 * fare C.R p x * fare C.R q y * fare C.R r z * fare C.R s t)
    (hx : Issued C p x g) (hy : Issued C q y g') (hz : Issued C r z a) (ht : Issued C s t b) :
    ‖F x y z t‖ ≲[faint] rebate (g ∨ g' ∨ a ∨ b) * C.P ^ 2 := by
  have hs : Scoped4 C p q r s (C.P ^ 2) F :=
    ⟨ha, by ugrow [hc.fast], hb, fun h₁ h₂ h₃ h₄ hn => by
      obtain ⟨X, hv⟩ := of_not_not (mt (hl (.localized h₁) (.localized h₂)
        (.localized h₃) (.localized h₄)).quiet hn)
      exact ⟨C.offset X, hv⟩⟩
  by_cases hg : g ∨ g' ∨ a ∨ b
  · ugrow [IncidenceAPI.gain_four hs hx hy hz ht hg, root_discount hg,
      rebate_scale (g ∨ g' ∨ a ∨ b)]
  · ugrow [hb x y z t, rebate_one hg, hx.fare_bound, hy.fare_bound, hz.fare_bound, ht.fare_bound]

theorem Spectral.discountB (h : Spectral C H) (hc : BasicScale C)
    (hw : Window C w) (hf : Source C f u)
    (hp : High C p) (hq : High C q) (hr : High C r) (hs : High C s)
    (he : Ev (f.k ≤ min p q))
    (hx : Issued C p x g) (hy : Issued C q y g') (hz : Issued C r z a) (ht : Issued C s t b)
    (hl : Loc4 C p q r s x y z t (formB H w p q f u r s)) :
    ‖formB H w p q f u r s x y z t‖ ≲[faint] rebate (g ∨ g' ∨ a ∨ b) * C.P ^ 2 :=
  hl.discount hc (.of_forall (add_formB ..)) (h.quarticB hw hf hp hq hr hs he) hx hy hz ht

theorem Spectral.discountC (h : Spectral C H) (hc : BasicScale C)
    (hw : Source C e w) (hf : Source C f u)
    (hp : High C p) (hq : High C q) (hr : High C r) (hs : High C s)
    (he : e.k ≐[.base] f.k)
    (hx : Issued C p x g) (hy : Issued C q y g') (hz : Issued C r z a) (ht : Issued C s t b)
    (hl : Loc4 C p q r s x y z t (formC H e w p q f u r s)) :
    ‖formC H e w p q f u r s x y z t‖ ≲[faint] rebate (g ∨ g' ∨ a ∨ b) * C.P ^ 2 :=
  hl.discount hc (.of_forall (add_formC ..)) (h.quarticC hw hf hp hq hr hs he) hx hy hz ht

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Null.Core
