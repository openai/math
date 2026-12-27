module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Tape.K10.Far.Game
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.H.Measure
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Bundles.Strong
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.H.CompatTensor
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.H.GoodAccess
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.H.SlopeBasic
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.H.TensorCut
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.H.SubOpt
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.H.Saturation
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.LatticeComplete


@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open Filter Topology _root_.CategoryTheory CategoryTheory MonoidalCategory
open scoped NNReal

namespace BSD.P2.Tape.K10.Far
open _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.H SharedCat BSD.H.Bundles

variable {A : Arith} [Shifts A] [H.Good A] {X : A.C} [Bundle X]

open Arena

private lemma exchange {d : Arena X} {g₁ g₂ : Game X} {w₁ w₂ : ℝ}
    {x y} (hx : g₁.Wins d w₁ x) (hy : g₂.Wins d w₂ y)
    (h : Monotone fun x => g₂.score w₂ x - g₁.score w₁ x) :
    g₁.Wins d w₁ (x ⊓ y) ∧ g₂.Wins d w₂ (x ⊔ y) := by
  have i := h (le_sup_right (a := x) (b := y))
  have u := hx.toAllows.inf hy.toAllows
  have v := hx.toAllows.sup hy.toAllows
  refine ⟨g₁.wins u ?_, g₂.wins v ?_⟩ <;>
    linarith only [i, hx.eq, hy.eq, g₁.score_super w₁ hx.rat hy.rat,
      g₁.score_le u w₁, g₂.score_le v w₂]
private lemma force (g : Game X) (w : ℝ) (d e : Arena X)
    (p : Cut X → ℝ) (cp : Continuous p) (hp : ∀ x, 0 ≤ p x)
    (he : ∀ x, e.Allows x ↔ d.Allows x ∧ p x = 0)
    (q : ℝ≥0 → Game X) (v c : ℝ≥0 → ℝ)
    {x} (f : ℝ≥0 → Cut X)
    (hx : Tendsto f atTop (𝓝 x)) (hf : ∀ u, (q u).Wins d (v u) (f u))
    (hs : ∀ u x, (q u).score (v u) x - c u = g.score w x - u * p x) :
    Tendsto (fun u => (q u).value d (v u) - c u) atTop (𝓝 (g.value e w)) ∧
      g.Wins e w x := by
  have lo u : g.value e w ≤ (q u).value d (v u) - c u := by
    refine g.value_le fun y hy => ?_
    obtain ⟨hyd, eq⟩ := (he y).mp hy
    simpa only [hs, eq, mul_zero, sub_zero] using
      sub_le_sub ((q u).score_le hyd (v u)) (le_refl (c u))
  have px : p x = 0 := by
    by_contra ne
    have top : Tendsto (fun u : ℝ≥0 => (u : ℝ) * p (f u)) atTop atTop :=
      (NNReal.tendsto_coe_atTop.mpr tendsto_id).atTop_mul_pos
        ((hp x).lt_of_ne (Ne.symm ne)) ((cp.tendsto _).comp hx)
    obtain ⟨u, h⟩ := (top.eventually (eventually_gt_atTop (g.value d w - g.value e w))).exists
    change _ < (u : ℝ) * p (f u) at h
    linarith only [lo u, h, (hf u).eq, hs u (f u), g.score_le (hf u).toAllows w]
  have lim (t : ℝ) (ht : ∃ᶠ u in atTop, t ≤ (q u).value d (v u) - c u) :
      e.Allows x ∧ t ≤ g.score w x := by
    obtain ⟨ok, hi⟩ := g.score_lim (d := d) (w := w) hx (ht.mono fun u hu =>
      ⟨(hf u).toAllows, hu.trans (by
        rw [← (hf u).eq, hs]; exact sub_le_self _ (mul_nonneg u.2 (hp _)))⟩)
    exact ⟨(he x).mpr ⟨ok, px⟩, hi⟩
  obtain ⟨ok, hi⟩ := lim _ (Eventually.of_forall lo).frequently
  refine ⟨tendsto_order.mpr ⟨fun _ lt => .of_forall fun u => lt.trans_le (lo u),
    fun t lt => ?_⟩, g.wins ok hi⟩
  by_contra! h
  exact lt.not_ge ((lim t h).2.trans (g.score_le ok w))

/-- Force an upper constraint. -/
lemma force_cap (z : TimeAxis) (b : Tilt (Cut X)) (w : ℝ) (t : Cut X) :
    Tendsto (fun u => (offer z ((t,u)::b)).value ⊤ w) atTop
        (𝓝 ((offer z b).value (cap t) w)) ∧
    Tendsto (fun u => (offer z ((t,u)::b)).great ⊤ w) atTop
        (𝓝 ((offer z b).great (cap t) w)) := by
  let q u := offer z ((t,u)::b)
  let f u := (q u).great ⊤ w
  have hf u : (q u).Wins ⊤ w (f u) := (q u).wins_great ..
  have mono : Antitone f := by
    intro s r h
    refine le_sup_left.trans (exchange (hf r) (hf s) (fun x y xy => ?_)).2.le
    simp only [q, charge_score]
    linarith only [mul_le_mul_of_nonneg_left
      (dirDist_mono xy (le_refl t)) (sub_nonneg.mpr (NNReal.coe_le_coe.mpr h))]
  have lim := tendsto_atTop_iInf mono
  have fe x : (cap t).Allows x ↔ (⊤ : Arena X).Allows x ∧ dirDist x t = 0 := by
    rw [dirDist_eq_zero]
    exact ⟨fun h => ⟨allows_top h.rat, h.right⟩, fun h => allows_cap h.1.rat h.2⟩
  obtain ⟨h,wins⟩ := force (offer z b) w ⊤ (cap t) (dirDist · t)
    (continuous_dirDist.comp (continuous_id.prodMk continuous_const))
    (fun _ => dirDist_nonneg ..) fe q (fun _ => w) (fun _ => 0)
    f lim hf (by intros; rw [charge_score, sub_zero])
  simp only [sub_zero] at h
  refine ⟨h, ?_⟩
  let x := (offer z b).great (cap t) w
  have hx : (offer z b).Wins (cap t) w x := (offer z b).wins_great ..
  suffices h : x ≤ ⨅ u, f u by rwa [← wins.le.antisymm h]
  refine le_iInf fun u => le_sup_left.trans
    ((q u).wins (allows_top (hx.rat.sup (hf u).rat)) ?_).le
  have eq y (hy : (cap t).Allows y) : (q u).score w y = (offer z b).score w y := by
    rw [charge_score, ((fe y).mp hy).2, mul_zero, sub_zero]
  have l : (cap t).Allows (x ⊓ f u) :=
    allows_cap (hx.rat.inf (hf u).rat) (inf_le_left.trans hx.right)
  linarith only [hx.eq, (hf u).eq, (q u).score_super w hx.rat (hf u).rat,
    eq x hx.toAllows, eq _ l, (offer z b).score_le l w]

/-- Then force a lower constraint. -/
lemma force_lo (z : TimeAxis) (b : Tilt (Cut X)) (w : ℝ) (d : Arena X) :
    Tendsto (fun u => (offer z ((d.lo,u)::b)).value (cap d.hi) (w+u) - u * size d.lo)
        atTop (𝓝 ((offer z b).value d w)) ∧
    Tendsto (fun u => (offer z ((d.lo,u)::b)).least (cap d.hi) (w+u))
        atTop (𝓝 ((offer z b).least d w)) := by
  let q u := offer z ((d.lo,u)::b)
  let f u := (q u).least (cap d.hi) (w+u)
  have hf u : (q u).Wins (cap d.hi) (w+u) (f u) := (q u).wins_least ..
  have hs u x : (q u).score (w+u) x - u * size d.lo =
      (offer z b).score w x - u * dirDist d.lo x := by
    rw [charge_score, Game.score_add, dirDist, dirDist, inf_comm x]
    ring
  have mono : Monotone f := by
    intro s r h
    refine (exchange (hf s) (hf r) (fun x y xy => ?_)).1.ge.trans inf_le_right
    linarith only [hs s x, hs s y, hs r x, hs r y, mul_le_mul_of_nonneg_left
      (dirDist_mono (le_refl d.lo) xy) (sub_nonneg.mpr (NNReal.coe_le_coe.mpr h))]
  have lim := tendsto_atTop_iSup mono
  have fe x : d.Allows x ↔ (cap d.hi).Allows x ∧ dirDist d.lo x = 0 := by
    rw [dirDist_eq_zero]
    exact ⟨fun h => ⟨allows_cap h.rat h.right, h.left⟩, fun h => ⟨h.1.rat,h.2,h.1.right⟩⟩
  obtain ⟨h,wins⟩ := force (offer z b) w (cap d.hi) d (dirDist d.lo)
    (continuous_dirDist.comp (continuous_const.prodMk continuous_id))
    (fun _ => dirDist_nonneg ..) fe q (fun u => w+u) (fun u => u * size d.lo)
    f lim hf hs
  refine ⟨h, ?_⟩
  let x := (offer z b).least d w
  have hx : (offer z b).Wins d w x := (offer z b).wins_least ..
  suffices h : ⨆ u, f u ≤ x by rwa [wins.ge.antisymm h]
  refine iSup_le fun u =>
    ((q u).wins (((fe x).mp hx.toAllows).1.inf (hf u).toAllows) ?_).ge.trans inf_le_left
  have eq y (hy : d.Allows y) :
      (q u).score (w+u) y - u * size d.lo = (offer z b).score w y := by
    rw [hs, ((fe y).mp hy).2, mul_zero, sub_zero]
  have r : d.Allows (x ⊔ f u) := ⟨hx.rat.sup (hf u).rat, hx.left.trans le_sup_left,
    sup_le hx.right (hf u).right⟩
  linarith only [hx.eq, (hf u).eq, (q u).score_super (w+u) hx.rat (hf u).rat,
    eq x hx.toAllows, eq _ r, (offer z b).score_le r w]

/-! ## Ordinary degree -/

omit [Shifts A] [H.Good A] [Bundle X] in
lemma plain_score (z : TimeAxis) (x : Cut X) (w : ℝ) :
    (offer z []).score w x * z.R = cutChi x (z.R * w) := by
  rw [offer_score, toll_nil, sub_zero, add_mul, div_mul_cancel₀ _ z.R_pos.ne', cutChi]
  ring

lemma plain_value (z : TimeAxis) (d : Arena X) (w : ℝ) :
    (offer z []).value d w * z.R = betweenH d.lo d.hi (z.R*w) := by
  apply le_antisymm
  · rw [← ((offer z []).wins_great d w).eq, plain_score]
    have h := (offer z []).wins_great d w
    exact h.rat.le_betweenH h.left h.right _
  · refine csSup_le ⟨_, d.lo, d.rational, le_rfl, d.le, rfl⟩ ?_
    rintro _ ⟨x,hx,l,u,rfl⟩
    rw [← plain_score]
    exact mul_le_mul_of_nonneg_right ((offer z []).score_le ⟨hx,l,u⟩ _) z.R_pos.le

lemma plain_cap (t : Cut X) (w : ℝ) :
    (offer 1 []).value (cap t) w = Hcut t w := by
  simpa [TimeType.R, Hcut, Arena.cap] using plain_value 1 (cap t) w

private lemma plain_wins (z : TimeAxis) (d : Arena X) (s : ℝ) (x : Cut X) :
    (offer z []).Wins d (-s) x ↔ Rational x ∧ d.lo ≤ x ∧ x ≤ d.hi ∧
      cutChi x (-(z.R*s)) = betweenH d.lo d.hi (-(z.R*s)) := by
  rw [← mul_neg, ← plain_score, ← plain_value, mul_left_inj' z.R_pos.ne']
  grind [Game.Wins, Allows]

lemma plain_great (z : TimeAxis) (d : Arena X) (s : ℝ) :
    (offer z []).great d (-s) = betweenGE d.lo d.hi (z.R*s) :=
  le_antisymm
    (le_sSup ((plain_wins ..).mp ((offer z []).wins_great ..)))
    (sSup_le fun _ h => ((plain_wins ..).mpr h).le)

lemma plain_least (z : TimeAxis) (d : Arena X) (s : ℝ) :
    (offer z []).least d (-s) = betweenGT d.lo d.hi (z.R*s) :=
  le_antisymm
    (le_sInf fun _ h => ((plain_wins ..).mpr h).ge)
    (sInf_le ((plain_wins ..).mp ((offer z []).wins_least ..)))

/-! ## Cylinder estimates -/

variable (z : TimeAxis) (b : Tilt (Cut X))

private def scaled : Tilt (Cut X) :=
  b.map fun (t,r) => (t, z.R.toNNReal * r)

omit [Shifts A] [H.Good A] [Bundle X] in
private lemma scaled_score (x : Cut X) :
    Tilt.score (scaled z b) x = z.R * b.score x := by
  induction b with
  | nil => simp [scaled]
  | cons t _ ih =>
    rw [Tilt.score_cons, scaled, List.map_cons, Tilt.score_cons]
    rw [scaled] at ih
    rw [ih]
    simp [mul_add, mul_assoc, Real.coe_toNNReal _ z.R_pos.le]

omit [Shifts A] [H.Good A] in
private lemma tilted_score {x : Cut X} (hx : Rational x) (w : ℝ) :
    (offer z b).score w x * z.R =
      ((cutD X).tilt (scaled z b)).val x - z.R * (b.weight - w) * size x := by
  rw [offer_score, toll, Degree.tilt_val _ _ ((cutD_rat _).mpr hx), scaled_score,
    cutD_val hx, sub_mul, add_mul, div_mul_cancel₀ _ z.R_pos.ne']
  ring

private lemma tilted (w : ℝ) :
    (offer z b).value ⊤ w * z.R =
      ((cutD X).tilt (scaled z b)).call (z.R * (b.weight - w)) := by
  apply le_antisymm
  · have h := (offer z b).wins_great ⊤ w
    rw [← h.eq, tilted_score z b h.rat]
    exact Degree.le_call (((cutD_rat _).mpr h.rat).tilt _) _
  · refine Degree.call_le fun x hx => ?_
    rw [Degree.tilt_rat, cutD_rat] at hx
    rw [← tilted_score z b hx]
    exact mul_le_mul_of_nonneg_right ((offer z b).score_le (allows_top hx) _) z.R_pos.le

section
open MeasureTheory
variable (Y : A.C) [Bundle Y]

lemma value_lift (s : ℝ) :
    (offer z (b.via (cylR Y))).value ⊤ s =
      ∫ t, (offer z b).value ⊤ (t/z.R+s) ∂(sigma Y) := by
  apply mul_right_cancel₀ z.R_pos.ne'
  have e : scaled z (b.via (cylR Y)) = (scaled z b).via (cylR Y) := by
    simp [scaled, Tilt.via, Function.comp_def]
  rw [tilted, Tilt.weight_via, e, ← integral_mul_const]
  have := Good.frameCompat (A := A)
  have frame := (FrameCompat.frame Y X).tilt [] (scaled z b)
  rw [Tilt.via_nil, List.nil_append, Degree.tilt_nil] at frame
  rw [frame.call_eq, Degree.conv_comm, Degree.conv, law_cutD]
  apply integral_congr_ae (Eventually.of_forall fun t => ?_)
  rw [tilted]
  congr 1
  have := z.R_pos
  field_simp
  ring

lemma Game.lip (g : Game X) (d : Arena X) :
    LipschitzWith ⟨mass X, mass_nonneg X⟩ (g.value d) := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  wlog h : y ≤ x generalizing x y
  · rw [dist_comm, dist_comm x]; exact this _ _ (le_of_not_ge h)
  have p := g.value_bounds d y (sub_nonneg.mpr h)
  rw [add_sub_cancel] at p
  rw [Real.dist_eq, Real.dist_eq, abs_of_nonneg p.1, abs_of_nonneg (sub_nonneg.mpr h), mul_comm]
  exact p.2

private lemma lip_bound (g : Game X) (d : Arena X) (s t w : ℝ) :
    |g.value d (t/z.R+s) - g.value d (w+s)| ≤
      |t - z.R*w| / z.R * mass X := by
  rw [← Real.dist_eq, mul_comm]
  convert (g.lip d).dist_le_mul _ _ using 2
  · rfl
  rw [dist_add_right, Real.dist_eq, div_sub' z.R_pos.ne', abs_div, abs_of_pos z.R_pos]

omit [Bundle Y] in
private lemma integrable_value (g : Game X) (d : Arena X) (s : ℝ) :
    Integrable (fun t => g.value d (t/z.R+s)) (sigma Y) := by
  suffices h : Integrable (fun t => g.value d (t/z.R+s) - g.value d (0+s)) (sigma Y) by
    exact (h.add (integrable_const (g.value d (0+s)))).congr
      (.of_forall fun t => sub_add_cancel _ _)
  have ct : Continuous (fun t : ℝ => t/z.R+s) := by fun_prop
  refine (((integrable_sigma Y).abs.div_const z.R).mul_const (mass X)).mono'
    ((((g.lip d).continuous.comp ct).sub continuous_const).aestronglyMeasurable)
    (Eventually.of_forall fun t => ?_)
  simpa using lip_bound z g d s t 0

private lemma integral_bound (g : Game X) (d : Arena X) (w s : ℝ) :
    |(∫ t, g.value d (t/z.R+s) ∂(sigma Y)) - mass Y * g.value d (w+s)| ≤
      deviation Y (z.R*w) / z.R * mass X := by
  rw [← sigma_univ, ← smul_eq_mul, ← integral_const,
    ← integral_sub (integrable_value ..) (integrable_const _),
    deviation_eq_integral, ← integral_div, ← integral_mul_const, ← Real.norm_eq_abs]
  exact norm_integral_le_of_norm_le
    ((((integrable_sigma Y).sub (integrable_const _)).abs.div_const _).mul_const _)
    (.of_forall fun t => lip_bound ..)

lemma value_lift_bound (w s : ℝ) :
    |(offer z (b.via (cylR Y))).value ⊤ s -
      mass Y * (offer z b).value ⊤ (w+s)| ≤
      deviation Y (z.R*w) / z.R * mass X := by
  rw [value_lift]
  exact integral_bound ..

lemma lift_cap (x : Cut X) (s : ℝ) :
    (offer z (b.via (cylR Y))).value (cap (cylR Y x)) s =
      ∫ t, (offer z b).value (cap x) (t/z.R+s) ∂(sigma Y) := by
  apply tendsto_nhds_unique (force_cap ..).1
  let f (u : ℝ≥0) (t : ℝ) := (offer z ((x,u)::b)).value ⊤ (t/z.R+s)
  have eq u : (∫ t, f u t ∂(sigma Y)) =
      (offer z ((cylR Y x,u)::b.via (cylR Y))).value ⊤ s :=
    (value_lift z ((x,u)::b) Y s).symm
  refine Tendsto.congr eq (tendsto_integral_filter_of_dominated_convergence _
    (.of_forall fun _ => (integrable_value ..).aestronglyMeasurable)
    (.of_forall fun u => .of_forall fun t => ?_)
    (integrable_value z Y (offer z b) ⊤ s)
    (.of_forall fun t => (force_cap ..).1))
  have nn : 0 ≤ f u t :=
    le_trans (by simp [offer_score])
      (Game.score_le _ (allows_top (rational_bot _)) _)
  rw [Real.norm_of_nonneg nn]
  refine Game.value_le _ fun y hy => ?_
  rw [charge_score]
  exact (sub_le_self _ (mul_nonneg u.2 (dirDist_nonneg ..))).trans
    (Game.score_le _ hy _)

lemma cap_lift_bound (x : Cut X) (w s : ℝ) :
    |Hcut (cylR Y x) s - mass Y * Hcut x (w+s)| ≤ deviation Y w * mass X := by
  rw [← plain_cap, ← plain_cap]
  change |(offer 1 (Tilt.via [] (cylR Y))).value _ _ - _| ≤ _
  rw [lift_cap]
  exact (integral_bound ..).trans (by simp [TimeType.R])

omit [Shifts A] [H.Good A] [Bundle Y] [Bundle X] in
lemma toll_cyl (x : Cut X) :
    toll (b.via (cylR Y)) (cylR Y x) = mass Y * toll b x := by
  induction b with
  | nil => simp
  | cons t b ih =>
    rw [Tilt.via_cons, toll_cons, ih, toll_cons, cylR, cylR, dirDist_tensorCut_left, size_cut_top]
    ring

omit [Shifts A] [H.Good A] [Bundle X] in
lemma score_lift {x : Cut X} (hx : Rational x) (w s : ℝ) :
    |(offer z (b.via (cylR Y))).score s (cylR Y x) -
      mass Y * (offer z b).score (w+s) x| ≤ deviation Y (z.R*w) / z.R * mass X := by
  rw [offer_score, offer_score, toll_cyl, cylR, hx.cutDeg_top_tensor,
    size_tensorCut, size_cut_top]
  have hz := z.R_pos
  refine le_trans (b := |(deg Y - z.R*w*mass Y) / z.R * size x|) ?_ ?_
  · exact le_of_eq (congrArg _ (by field_simp; ring))
  rw [abs_mul, abs_div, abs_of_pos hz, abs_of_nonneg (size_nonneg x)]
  exact mul_le_mul
    (div_le_div_of_nonneg_right (abs_deg_sub_le_deviation ..) hz.le)
    (size_cut_le _) (size_nonneg _) (div_nonneg (deviation_nonneg ..) hz.le)

end

variable (Y : A.C) [Neutral Y]

omit [Shifts A] [H.Good A] [Bundle X] in
lemma score_cyl {x : Cut X} (hx : Rational x) (w : ℝ) :
    (offer z (b.via (cylR Y))).score w (cylR Y x) = mass Y * (offer z b).score w x := by
  rw [offer_score, offer_score, toll_cyl, cylR, hx.cutDeg_top_tensor,
    size_tensorCut, size_cut_top, deg_eq_zero]
  ring

lemma value_cyl (w : ℝ) :
    (offer z (b.via (cylR Y))).value ⊤ w = mass Y * (offer z b).value ⊤ w := by
  have hn : deviation Y 0 = 0 := (deviation_eq_zero_iff ..).mpr (semistable_zero Y)
  simpa [hn, sub_eq_zero] using value_lift_bound z b Y 0 w

end BSD.P2.Tape.K10.Far

end OAI.NumberTheory.BirchSwinnertonDyer
