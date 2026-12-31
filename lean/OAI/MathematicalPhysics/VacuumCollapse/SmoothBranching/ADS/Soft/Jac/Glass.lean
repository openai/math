module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Soft.Jac.Date
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Soft.Jac.Free
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Soft.CapsJacLantern
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Price

/-!
# Geometric probes

Construct the gauge-corrected centered columns; they have very small
linearized defects in the center windows. All estimates of this file
are uniform on the physical side.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Soft.Jac

set_option autoImplicit false

@[expose] public section
noncomputable section
open scoped VacuumCollapse.Extensions.Matrix

section

open Action Action.Adapter RM Years Wave.WStable WGeo Micro Ultra Set Filter
open scoped Topology ContDiff Matrix.Norms.Elementwise ComplexConjugate Real
open scoped FastInstances FastInstances.Elementwise FastInstances.Normed FastInstances.Euclidean
sb_fix_matrix

variable [Request] [Design] [Scene]

lemma mid_cost : mid ≲ M ^ (-0.000001 : ℝ) := by unfold mid chi; price []

lemma count_cal : Nat.cast (Fintype.card Cal) ≲ M ^ (-0.0001 : ℝ) := by
  have h : Ev ((Fintype.card Cal : ℝ) ≤ 2 * (mid + 5) ^ 3) :=
    .of_forall <| le_trans (by exact_mod_cast Cal.card_le :
      (Fintype.card Cal : ℝ) ≤ 2 * ((⌊mid⌋₊ : ℝ) + 5) ^ 3) (by gcongr; exact Nat.floor_le mid_pos.le)
  price [h, mid_cost]

section
variable [Dial] [Rack]

def arrow [UIdx] (s : ℝ) (i : Cal) := spool.rhs s (Tune.one i)

variable [Sparse] [Pace] [RackOK] {s : Hy ℝ}

omit [Dial] [Rack] [Pace] [RackOK] in
lemma limited_time (hs : Center s) : Ev (|(s : ℝ)| ≤ m⁻¹) := by
  unfold Center Geo.center at hs
  price [hs]

lemma timed (hs : Center s) : Ev (spool.FitsAt s) :=
  (RackOK.fits.and (limited_time hs)).mono fun h => h.1.point h.2

lemma arrow_cost (hs : Center s) (i : HCal) : ‖arrow s i‖ ≲ M ^ (0.99 : ℝ) :=
  Bound.of_le (.of_forall (norm_nonneg _)) ((timed hs).mono fun h => by
    rw [arrow, Spool.rhs, Tune.norm_J]
    exact ((spool.B s).le_opNorm _).trans (by simpa using h.norm_B))

lemma arrow_single (hs : Center s) (i j : HCal) {c : Hy ℂ} (hc : ‖(c : ℂ)‖ ≲ 1) :
    ‖arrow s i j * c‖ ≲ M ^ (0.99 : ℝ) := by
  have h : Ev (‖arrow s i j‖ ≤ ‖arrow s i‖) := .of_forall (PiLp.norm_apply_le _ _)
  simp only [norm_mul]
  price [h, hc, arrow_cost hs i]

end

attribute [local instance] cal_nonempty

/-- Parameters of a geometric column. -/
structure Aim (s : Hy ℝ) (i : HCal) (c : Hy ℂ) : Prop where
  time : Center s
  vol : Ev (i.vol ≤ mid / 2)
  size : ‖(c : ℂ)‖ ≲ 1

section
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {S : District}
  {p : Hy ESU} {k : ℕ} {f : Hy (ESU → E)} {a : ℝ}

omit [Request] [Design] [Scene] in
lemma word_cost (A : Hy ℝ)
    (h : ∀ w, Ev (‖Ederivs w f p‖ ≤ A)) : eNorm k f p ≲ A := by
  apply Bound.of_le (.of_forall frNorm_nonneg)
  filter_upwards [(eventually_all_finset (frameWords k)).mpr (fun w _ => h w)] with _ h
  exact frNorm_le_iff.mpr fun w hw => h w (mem_frameWords.mpr hw)

omit [Request] [Design] [Scene] in
lemma Street.shift (hp : Street S p) (t : ℝ) : Street S (ESU.shift t p) :=
  ⟨hp.1, S.plus hp.2 (by simpa [ESU.shift] using Bound.const t)⟩

lemma Silk.shift (h : Silk S k f a) (t : ℝ) : Silk S k (f ∘ ESU.shift t) a where
  smooth := h.smooth.mono fun h => h.comp (ESU.cd_shift _)
  cost hp := (Bound.of_ev_eq (.of_forall (eNorm_shift ..))).trans (h.cost (hp.shift _))

lemma Silk.upto (h : Silk city k f a) {b : ℝ} (hb : b < a) :
    Ev (∀ q ∈ ESU.half, eNorm k f q ≤ M ^ b) := by
  apply ev_forall'.mpr
  intro p
  rw [ev_imp]
  intro hp
  price [h.half hp trivial, hb]

end

abbrev lap := ESU.shift (2 * π)

variable [Stage] [StageOK] {S : District} {k : ℕ} {s t : Hy ℝ}

lemma backdrop : Silk S k pump 0.483 where
  smooth := StageOK.background.mono fun h => h.smooth
  cost _ := word_cost _ fun w => (StageOK.small w).mono fun h => h _

lemma backdrop0 : Silk S k pump 0 := backdrop.pay (by norm_num)

variable [Yard]

section
variable [Sparse] [Geo.Match]

lemma back_step (hs : Center s) : Silk (town s) k (pump ∘ lap - pump) 1.24 where
  smooth := ((backdrop (k := 1) (S := city) |>.shift _).sub backdrop).smooth
  cost hp := word_cost _ fun w =>
    ((Geo.Match.step w).and (in_margin hs hp.2)).mono fun h => h.1 _ h.2.le

lemma back_error (hs : Center s) : Silk (town s) k (residual pump) 2 where
  smooth := StageOK.background.mono fun h => residual_cm h.smooth
  cost hp := Bound.trans (word_cost (m ^ 1) fun w => by
    filter_upwards [Geo.Match.error w 1, hp.1, in_margin hs hp.2] with _ h v b
    exact h _ (physical v) b.le) (by price [])

end

omit [StageOK] in
lemma sky_germ [YardOK] [Geo.Match] [Sparse] (hs : Center s)
    {p : Hy ESU} (hp : Street (town s) p) :
    Ev (Yard.sky =ᶠ[𝓝 p] fun q => (pump q).metric) := by
  have g : Ev (Geo.margin ≤ Yard.span) := by unfold Geo.margin Yard.span; price []
  filter_upwards [YardOK.setup, Geo.Match.metric, hp.1, in_margin hs hp.2, g] with _ u v h x g
  filter_upwards [north_open.mem_nhds h, continuousAt_fst.abs.eventually (gt_mem_nhds x)] with q hq e
  rw [v, Yard.sky, WGeo.doubled, doubleAcross, ite_eq_left (show 0 ≤ ESU.z q from physical hq), framed, framed, u.agrees]
  exact e.le.trans g

/-! ## Raw columns -/

set_option linter.unusedSectionVars false -- keep fixed ambient hypotheses hereafter

variable [Dial] [Rack] [Lumen] [SecMetric] [Geo.FreeLift] [Geo.Lens] [HalfTheory]
  {i : HCal} {c : Hy ℂ}

lemma pre_price {a : ℝ} (i : HCal) (hc : ‖(c : ℂ)‖ ≲ M ^ a) :
    Silk S 80 (pre i.tone c) (-0.02 + a) where
  smooth := .of_forall (pre_cm _ _)
  cost hp := by
    have h : M ^ (-0.02 : ℝ) * ‖(c : ℂ)‖ ≲ M ^ (-0.02+a) := by price [hc]
    refine Bound.trans (Bound.of_le (.of_forall frNorm_nonneg) ?_) h
    filter_upwards [hp.1, Geo.Lens.free_bound] with _ hp h
    rw [eNorm, frNorm_congr (pre_germ _ _ hp)]
    exact frNorm_le_iff.mpr (h i c _ (physical hp))

lemma pre_norm (i : HCal) (hc : ‖(c : ℂ)‖ ≲ 1) : Silk S 80 (pre i.tone c) (-0.02) :=
  (pre_price (a := 0) i (by simpa using hc)).pay (by norm_num)

variable [Sparse] [StabilizerAPI] [EdgeAPI]

lemma trim_near {p : Hy ESU} (hp : Street (town s) p) (i : HCal) (c : Hy ℂ) :
    Ev (trim s i c =ᶠ[𝓝 p] Geo.column s i c) := by
  filter_upwards [hp.1, Sight.width hp.2, wide] with _ hp h w
  exact trim_germ w hp h _ _

namespace Aim
variable (h : Aim s i c)
include h

lemma focus : Ev (Geo.Focus s i) := by
  filter_upwards [Geo.Lens.focus, h.vol, h.time] with _ f x y
  exact f s y i x

lemma raw_day : Ev (∀ z, Day pump (trim s i z)) := by
  obtain ⟨_, g⟩ := trim_cost
  filter_upwards [wide, h.focus, StageOK.background] with _ w f b
  exact fun z => (g w f b z).1

lemma raw_cm : Ev (Cm ESU ∞ (trim s i c)) :=
  h.raw_day.mono fun h => (h c).smooth

lemma unit (a : ℝ) : M ^ a * ‖(c : ℂ)‖ ≲ M ^ a := by price [h.size]

lemma raw : Silk S 80 (trim s i c) (-0.02) where
  smooth := h.raw_cm
  cost hp := by
    obtain ⟨C, g⟩ := trim_cost
    refine Bound.trans (Bound.of_le (.of_forall frNorm_nonneg) ?_) ((h.unit _).const_mul C)
    filter_upwards [hp.1, wide, h.focus, StageOK.background] with _ hp w f b
    exact (g w f b c).2 _ hp

lemma raw_diff : Silk (town s) 80 (trim s i c - pre i.tone c) 0.455 where
  smooth := h.raw_cm.mono fun h => h.sub (pre_cm _ _)
  cost hp := by
    refine Bound.trans (Bound.of_le (.of_forall frNorm_nonneg) ?_) (h.unit _)
    filter_upwards [street_window hp, h.focus, trim_near hp i c, hp.1] with _ x f e hp
    rw [eNorm, frNorm_congr (e.sub (pre_germ _ _ hp))]
    exact frNorm_le_iff.mpr (f.diff c _ x)

lemma raw_step : Silk (town s) 80 (trim s i c ∘ lap - trim s i c) 0.88 where
  smooth := ((h.raw (S := city) |>.shift _).sub h.raw).smooth
  cost hp := by
    refine Bound.trans (Bound.of_le (.of_forall frNorm_nonneg) ?_) (h.unit _)
    filter_upwards [street_window hp, h.focus, trim_near hp i c,
      trim_near (hp.shift (2 * π)) i c] with _ x f e g
    rw [eNorm, frNorm_congr ((g.comp_tendsto
      (ESU.cd_shift (k := 0) _).continuous.continuousAt).sub e)]
    exact frNorm_le_iff.mpr (f.step c _ x)

lemma raw_gap : Silk (town s) 0 (fault pump (trim s i c)) 1.37 := by
  apply Silk.of_points
  · filter_upwards [StageOK.background, h.raw_cm] with _ b r
    exact fun q => fault_cmAt (b.smooth q) (r q)
  intro p hp
  refine Bound.trans (Bound.of_le (.of_forall (norm_nonneg _)) ?_) (h.unit _)
  filter_upwards [street_window hp, h.focus, trim_near hp i c] with _ x f e
  obtain ⟨_, v⟩ := f.variation c
  obtain ⟨_, r, g⟩ := v p x
  rwa [fault_germ e, fault_variation r]

end Aim

/-- Secular transition, on the raw free columns. -/
def segue [UIdx] (s t : ℝ) (i : Cal) (c : ℂ) : Thread :=
  (t-s) • ∑ j : Cal, pre j.tone (arrow s i j * c)

lemma Aim.segue_price [Pace] [RackOK] (h : Aim s i c) (g : Sight s t) :
    Silk S 80 (segue s t i c) 0.969 :=
  ((Silk.sum (fun j => pre_price j (arrow_single h.time i j h.size))
    count_cal).smul (g.cheap (show (-0.0001 : ℝ) < 0 by norm_num))).pay (by norm_num)

lemma segue_germ [UIdx] (s t : ℝ) (i : Cal) (c : ℂ) {p} (hp : p ∈ ESU.phys) :
    segue s t i c =ᶠ[𝓝 p] (t-s) • ∑ j : Cal, Geo.free j.tone (arrow s i j * c) := by
  filter_upwards [north_open.mem_nhds hp] with q hq
  simp only [segue, Pi.smul_apply, Finset.sum_apply]
  simp only [(pre_germ _ _ hq).self_of_nhds]

lemma Aim.raw_link [Pace] [RackOK] (h : Aim s i c) (l : Aim t i c) (g : Sight s t) :
    Silk (town s) 80 (trim s i c - trim t i c - segue s t i c) 1.36 where
  smooth := by
    filter_upwards [h.raw_cm, l.raw_cm, (h.segue_price (S := city) g).smooth] with _ a b c
    exact (a.sub b).sub c
  cost {p} hp := by
    have x : Street (town t) p := by rwa [← g.switch]
    refine Bound.trans (Bound.of_le (.of_forall frNorm_nonneg) ?_) (h.unit _)
    filter_upwards [hp.1, street_window hp, street_window x, h.focus, l.time,
      trim_near hp i c, trim_near x i c] with _ hp y z f v e d
    rw [eNorm, frNorm_congr ((e.sub d).sub (segue_germ _ _ _ _ hp))]
    exact frNorm_le_iff.mpr fun w hw => f.coherence c _ y w hw t v z

/-! ## Correction -/

variable [Primitive] [Kinematics]

def prism [UIdx] (s : ℝ) (i : Cal) (c : ℂ) : Thread :=
  lace pump (trim s i c) 3

def twine [UIdx] (s : ℝ) (i : Cal) (c : ℂ) : Knot :=
  weft pump (trim s i c) 3

/-- Secular transition, on the corrected free columns. -/
def gap [UIdx] (s t : ℝ) (i : Cal) (c : ℂ) : Thread :=
  lace 0 (segue s t i c) 3

attribute [local irreducible] lace weft stitch response fault

variable [PrimitivePhysical] [ReflectionAPI] [Recovery] [SplitAPI] [ChangeAPI]
  [Ray.GaugeTheory]

lemma overt_price (i : HCal) (hc : ‖(c : ℂ)‖ ≲ 1) :
    Silk S 74 (overt i.tone c) (-0.02) :=
  (Silk.pattern 3 Silk.zero (pre_norm i hc)).1

namespace Aim
variable (h : Aim s i c)
include h

lemma prism_day : Ev (Day pump (prism s i c)) :=
  (h.raw_day.and StageOK.background).mono fun h => (h.1 _).lace h.2 _

lemma day : Ev (Entry (prism s i c)) :=
  h.prism_day.mono fun h => h.entry

lemma hoop : Ev (Hoop (twine s i c)) :=
  (h.raw_day.and StageOK.background).mono fun h => (h.1 _).weft h.2 _

lemma stitch_eq : Ev (prism s i c = trim s i c + stitch pump (twine s i c)) :=
  (h.raw_cm.and StageOK.background).mono fun h => lace_eq h.2.smooth h.1 _

lemma linear : Ev (IsLinearMap ℝ (prism s i)) := by
  filter_upwards [h.focus, h.raw_day, wide, StageOK.background] with _ f d w b
  constructor
  · intro x y
    rw [prism, (trim_linear w f).map_add, lace_add b.smooth (d x).smooth (d y).smooth]
    rfl
  · intro x y
    rw [prism, (trim_linear w f).map_smul, lace_smul b.smooth (d y).smooth]
    rfl

lemma flip : Ev (∀ z, prism s i.flip z = prism s i (conj z)) := by
  filter_upwards [h.focus, wide] with _ f w z
  rw [prism, prism, trim_flip w f]

lemma prism_price : Silk S 74 (prism s i c) (-0.02) :=
  (Silk.pattern 3 backdrop0 h.raw).1

lemma twine_price : Silk S 74 (twine s i c) (-0.02) :=
  (Silk.pattern 3 backdrop0 h.raw).2

lemma prism_close : Silk (town s) 74 (prism s i c - overt i.tone c) 0.455 :=
  (Silk.couple 3 backdrop0 Silk.zero backdrop.sub_zero (pre_norm i h.size)
    h.raw_diff (by norm_num)).1

lemma gap_price [Pace] [RackOK] (g : Sight s t) :
    Silk S 74 (gap s t i c) 0.969 :=
  (Silk.pattern 3 Silk.zero (h.segue_price g)).1

lemma prism_link [Pace] [RackOK] (l : Aim t i c) (g : Sight s t) :
    Silk (town s) 74 (prism s i c - prism t i c - gap s t i c) 1.36 := by
  refine (Silk.couple 3 backdrop0 Silk.zero backdrop.sub_zero (h.segue_price g)
    (h.raw_link l g) (by norm_num)).1.congr ?_
  filter_upwards [h.raw_cm, l.raw_cm, StageOK.background] with _ x y b
  rw [lace_sub b.smooth x y]
  rfl

variable [Geo.Match]

lemma twine_step :
    Silk (town s) 74 (twine s i c ∘ lap - twine s i c) 0.88 := by
  refine (Silk.couple 3 (backdrop0.shift _) backdrop0 (back_step h.time)
    h.raw h.raw_step (by norm_num)).2.congr ?_
  filter_upwards [h.raw_cm, StageOK.background] with _ x b
  rw [weft_time b.smooth x]
  rfl

variable [RawAPI]

lemma prism_fault :
    Silk (town s) 0 (fault pump (prism s i c)) 1.37 := by
  refine (h.raw_gap.add ((Silk.blemish StageOK.background h.hoop (back_error h.time)
    (by norm_num) (h.twine_price.lower (by decide))).pay (by norm_num))).congr ?_
  filter_upwards [StageOK.background, h.raw_cm, h.hoop, h.stitch_eq] with _ b x y e
  rw [e]
  funext p
  exact (fault_add ((x p).of_le (by decide))
    ((stitch_cm b.smooth y.smooth p).of_le (by decide))).symm

lemma fees_small [CovarianceAPI] [GeoExterior] [PaneAPI] (j : HPane) (hj : Galaxy (paneAt s) j) :
    fees pump (prism s i c) j ≲ M ^ (1.37 : ℝ) := by
  refine Silk.fees_bound (h.day.mono fun h => h.smooth) ?_ h.prism_fault (mark_sight h.time hj)
  exact (Silk.gain 3 backdrop (by norm_num) (h.raw.lower (by decide))
    (StageOK.background.and (h.raw_day.mono fun h => h _))).pay (by norm_num)

end Aim

/-! ## Glow -/

namespace Aim

variable [Geo.Match] [YardOK] [RawAPI] [PairingAPI] (h : Aim s i c)

private lemma x_walk (x : Knot) :
    shiftX (walk x) = vel ∘ kσ x := funext (walk_vel x)

private lemma sold_add (e a b) :
    solderVar e (legPart (a+b)) = solderVar e (legPart a) + solderVar e (legPart b) := by
  rw [PairingAPI.legPart_lin.map_add]
  simp only [solderVar, Matrix.transpose_add, add_mul, mul_add]
  abel

include h

lemma x_price : Silk city 74 (shiftX (walk (twine s i c))) (-0.02) := by
  simp only [x_walk]
  exact h.twine_price.fst.map vel

lemma x_wall : Ev (∀ p, ESU.z p = 0 → shiftX (walk (twine s i c)) p = 0) := by
  filter_upwards [h.hoop] with _ h p hp
  rw [x_walk, Function.comp_apply, h.wall p hp, map_zero]

lemma x_step :
    Silk (town s) 74 (shiftX (walk (twine s i c)) ∘ lap - shiftX (walk (twine s i c))) 0.88 := by
  refine (h.twine_step.fst.map vel).congr (.of_forall ?_)
  intro
  funext p
  rw [x_walk]
  exact map_sub vel _ _

lemma step_range :
    Ev (∀ p ∈ ESU.half, |p.1-s| ≤ d⁻¹ →
      ‖shiftX (walk (twine s i c)) (lap p) - shiftX (walk (twine s i c)) p‖ ≤ M ^ (0.85 : ℝ)) := by
  apply ev_forall'.mpr
  intro p
  rw [ev_imp, ev_imp]
  intro hp hn
  have x := h.x_step.half hp (pocket hn)
  have y : Ev (eNorm 74 (shiftX (walk (twine s i c)) ∘ lap -
      shiftX (walk (twine s i c))) p ≤ M ^ (0.85 : ℝ)) := by price [x]
  exact y.mono fun y => (norm_le_frNorm ..).trans y

lemma metric :
    Ev (∀ p : ESU, 0 < ESU.z p → |p.1-s| ≤ d⁻¹ → ∃ a : ℝ,
      solderVar (pump p).solder (legPart (prism s i c p).a) =
        framed (loupe.jade s i c) p + shiftMetric Yard.sky (walk (twine s i c)) p +
          a • Yard.sky p) := by
  apply ev_forall'.mpr
  intro p
  rw [ev_imp, ev_imp]
  intro hp hn
  have v : Street (town s) p := ⟨hp, pocket hn⟩
  filter_upwards [StageOK.background, h.focus, h.hoop, h.stitch_eq, street_window v,
      trim_near v i c, sky_germ h.time v] with _ b f x e w near sky
  obtain ⟨a, j⟩ := stitch_metric b x.smooth sky
  refine ⟨a, ?_⟩
  rw [e, Pi.add_apply, near.self_of_nhds]
  change solderVar _ (legPart ((Geo.column s i c p).a + aw (stitch pump (twine s i c)) p)) = _
  rw [sold_add, f.metric c p w, j, ← add_assoc]

lemma glow : Ev (Glow s i c (prism s i c) (walk (twine s i c))) := by
  filter_upwards [h.day, h.prism_price.upto (b := -0.021) (by norm_num), h.hoop,
    h.x_price.smooth, h.x_wall, h.x_price.upto (b := -0.03) (by norm_num),
    h.step_range, h.metric] with _ day pc hoop sm w size step metric
  refine ⟨day, ?_, walk_cd hoop.smooth, walk_zero _, sm, w, ?_, step, metric⟩
  · exact fun p hp _ h => frNorm_le_iff.mp (pc p hp) _ (h.trans (by decide))
  · exact fun p hp _ _ h => frNorm_le_iff.mp (size p hp) _ (h.trans (by decide))

end Aim

end

section
open Action Action.Adapter RM Years Wave.WStable WGeo Micro Ultra Set Filter
open scoped Topology ContDiff Matrix.Norms.Elementwise ComplexConjugate Real
open scoped FastInstances FastInstances.Elementwise FastInstances.Normed FastInstances.Euclidean
sb_fix_matrix

/-! ## Complex columns in state coordinates

After transport to state coordinates we work over ℂ rather than ℝ.
-/

section
variable {X : Type} [AddCommGroup X] [Module ℂ X]

/-- f models z ↦ Re(z·v); tint f = v. -/
def tint (f : ℂ → X) := f 1 + Complex.I • f (-Complex.I)

lemma tint_sub (f g : ℂ → X) :
    tint (fun c => f c - g c) = tint f - tint g := by
  rw [tint, tint, tint, smul_sub]
  abel

lemma map_tint {Y : Type} [AddCommGroup Y] [Module ℂ Y] (L : X →ₗ[ℂ] Y) (f) :
    L (tint f) = tint (fun c => L (f c)) := by rw [tint, tint, map_add, map_smul]

lemma tint_sum {I : Type} [Fintype I] (f : I → ℂ → X) :
    tint (fun c => ∑ i, f i c) = ∑ i, tint (f i) := by
  simp [tint, Finset.smul_sum, Finset.sum_add_distrib]

lemma tint_smul (z : ℂ) (f : ℂ → X) : tint (fun c => z • f c) = z • tint f := by
  rw [tint, tint, smul_add, smul_comm z Complex.I]

lemma tint_restore (x y : X) (z : ℂ) :
    tint (fun c => (2 : ℂ)⁻¹ • ((z*c) • x + conj (z*c) • y)) = z • x := by
  simp only [tint, mul_one, map_mul, map_neg, Complex.conj_I]
  linear_combination (norm := module)
    Complex.I_sq • ((-z/2) • x + (conj z/2) • y)

variable [Module ℝ X] [IsScalarTower ℝ ℂ X]

lemma tint_extract (f : ℂ → X) (hf : IsLinearMap ℝ f) (c : ℂ) :
    (2 : ℂ)⁻¹ • (c • tint f + conj c • tint (fun z => f (conj z))) = f c := by
  rcases c with ⟨a, b⟩
  rw [show (⟨a, b⟩ : ℂ) = a • 1 + b • Complex.I by apply Complex.ext <;> simp]
  rw [hf.map_add, hf.map_smul, hf.map_smul]
  simp only [tint, map_one, map_neg, Complex.conj_I, neg_neg, hf.map_neg,
    ← Complex.coe_smul, smul_eq_mul, map_add, map_mul, Complex.conj_ofReal]
  linear_combination (norm := module) Complex.I_sq • ((- (b : ℂ)) • f Complex.I)

end

variable [Request] [Design] [Scene]

/-- Centered mode index. -/
structure At (s : Hy ℝ) (i : HCal) : Prop where
  time : Center s
  vol : Ev (i.vol ≤ mid / 2)

section
variable {s t : Hy ℝ} {i : HCal} {c : Hy ℂ}

lemma At.aim (h : At s i) (hc : ‖(c : ℂ)‖ ≲ 1) : Aim s i c := ⟨h.time, h.vol, hc⟩

lemma At.const (h : At s i) (z : ℂ) : Aim s i z := h.aim (.const _)

lemma At.move (h : At s i) (ht : Center t) : At t i := ⟨ht, h.vol⟩

lemma At.flip (h : At s i) : At s i.flip := ⟨h.time, h.vol⟩

end

section
variable [Dial] [Rack]

/-- Predictor of the secular transition in wave coordinates. -/
def interval [UIdx] (s t : ℝ) (i : Cal) := ((t-s : ℝ) : ℂ) • mix (arrow s i)

set_option genSizeOf false in
set_option genInjectivity false in
/-- Intermediate output: geometry has been packed into action
coordinates, the only remaining geometric datum is the identification
with Glow for the optics. -/
class Gem [Kit] [RawKit] [Vac] [Yard] [Stage] [Lumen] where
  gem [UIdx] : ℝ → Cal → StateField
  price {s : Hy ℝ} {i : HCal} (h : At s i) :
    Bay (paneAt s) (temp 64) (gem s i) (-0.02)
  smooth {s : Hy ℝ} {i : HCal} (h : At s i) :
    Ev (∀ r, Fits (temp r) (gem s i))
  mirror {s : Hy ℝ} {i : HCal} (h : At s i) :
    Ev (reflectState .wall (gem s i) = gem s i)
  real {s : Hy ℝ} {i : HCal} (h : At s i) :
    Ev (cbar (gem s i) = gem s i.flip)
  glow {s : Hy ℝ} {i : HCal} (h : At s i) {c : Hy ℂ} (hc : ‖(c : ℂ)‖ ≲ 1) :
    ∃ u : Hy Thread, Ev (∃ ψ, Glow s i c u ψ) ∧
      Ev ((2 : ℂ)⁻¹ • (c • gem s i + conj c • gem s i.flip) = entryData u)
  k {s : Hy ℝ} {i : HCal} (h : At s i) (j : HPane) (hj : Galaxy (paneAt s) j) :
    OBall puff 1 (tile j (opK (gem s i))) (M ^ (1.37 : ℝ))
  close {s : Hy ℝ} {i : HCal} (h : At s i) :
    ∃ v : Hy StateField, Ev (freeV† v = note i.tone) ∧
      Bay (paneAt s) (temp 64) (gem s i - v) 0.455
  link {s t : Hy ℝ} {i : HCal} (h : At s i) (l : At t i) (g : Sight s t) :
    ∃ v : Hy StateField, Ev (freeV† v = interval s t i) ∧
      Bay (paneAt s) (temp 64) v 0.969 ∧
      Bay (paneAt s) (temp 64) (gem s i - gem t i - v) 1.36

export Gem (gem)

end

set_option linter.unusedSectionVars false

/-! ### From Silk to Bay -/

variable {s t : Hy ℝ} {i : HCal} {c : Hy ℂ}

section
variable [FreightAPI] [PaneAPI] [GalaxyAPI] [Sparse]

lemma Silk.tile {u : Hy Thread} {a : ℝ} {S : District} (h : Silk S 74 u a)
    (e : Ev (Entry u)) (j : HPane) (hj : S.sees (mark j)) :
    OBall puff (temp 64) (tile j (entryData u)) (M ^ a) := by
  obtain ⟨C, _, v⟩ := FreightAPI.tile_bound 64
  have x := (h.lower (show 64 + 1 ≤ 74 by decide)).unroll_cost hj
  exact ⟨_, e.mono fun e => by simpa using! v e j, puff.of_bound (x.const_mul C)⟩

lemma Silk.world {u : Hy Thread} {a : ℝ} (h : Silk city 74 u a) (e : Ev (Entry u)) :
    OBall coarse (temp 64) (entryData u) 1 := by
  have b : OBall coarse (temp 64) (∑ j, RM.tile j (entryData u)) 1 :=
    ball_sum₁ (count_coarse _) fun j _ =>
      ((h.tile e j trivial).mono puff_coarse).trans (coarse_M _)
  simpa [← MatOp.sum_ap, sum_tile] using b

lemma Silk.bay {u : Hy Thread} {a b : ℝ} (h : Silk (town s) 74 u a)
    (hs : Center s) (g : Silk city 74 u b) (e : Ev (Entry u)) :
    Bay (paneAt s) (temp 64) (entryData u) a :=
  ⟨g.world e, fun j hj => h.tile e j (mark_sight hs hj)⟩

end

lemma Bay.unit {I : Type} {w : Hy (Wt (CIdx × I))} {j : HPane} {a : ℝ}
    {x : Hy (CField I)} (h : Bay j w x a) {z : Hy ℂ} (hz : ‖(z : ℂ)‖ ≲ 1) :
    Bay j w (z • x) a :=
  (h.smul (b := 0) (puff.of_bound (by simpa))).pay (by simp)

lemma tint_bay {a : ℝ} {f : Hy (ℂ → StateField)}
    (h : ∀ z : ℂ, Bay (paneAt s) (temp 64) (f z) a) :
    Bay (paneAt s) (temp 64) (tint f) a :=
  (h 1).add ((h _).unit (.const _))

/-! ### Constructing Gem -/

variable [Yard] [Stage] [Lumen] [Primitive] [Kinematics]

def paint [UIdx] (s : ℝ) (i : Cal) (z : ℂ) : StateField :=
  entryData (prism s i z)

def jewel [UIdx] (s : ℝ) (i : Cal) : StateField := tint (paint s i)

variable [Sparse] [Pace] [YardOK] [StageOK] [Geo.Match] [Kit]
  [Dial] [Rack] [RackOK] [SecMetric] [Geo.FreeLift] [Geo.Lens]
  [PaneAPI] [GalaxyAPI]
  [StabilizerAPI] [EdgeAPI] [PairingAPI] [ReflectionAPI] [CovarianceAPI]
  [Ray.GaugeTheory] [GeoExterior] [RawAPI] [SplitAPI] [ChangeAPI]
  [Recovery] [PrimitivePhysical] [HalfTheory] [Symphony] [FreeEye]
  [ModeAPI] [TT.Theory] [BaseAPI] [TimeAPI] [JointAPI] [WaveTTAPI]
  [RawKit] [EulerAPI] [ClipAPI]
  [FreightAPI] [RawBasic] [StationAPI] [RawStation] [MirrorOK]
  [ExtOpAPI] [Vac] [VacBasic] [VacStation] [Resonance] [KitCook]

attribute [local irreducible] entryData prism gap overt

lemma put_together : Ev Assembled :=
  (StageOK.background.and KitCook.k_eq).mono fun h => ⟨h.1, h.2⟩

lemma Aim.entries (h : Aim s i c) : Ev (∀ z, Entry (prism s i z)) := by
  filter_upwards [h.raw_day, StageOK.background] with _ d b z
  rw [prism]
  exact ((d z).lace b _).entry

lemma Aim.paint_wc (h : Aim s i c) :
    Ev (Fits (temp 0) (paint s i c) ∧
      reflectState .wall (paint s i c) = paint s i c ∧
      cbar (paint s i c) = paint s i c) := by
  filter_upwards [put_together, h.day] with _ b d
  exact ⟨entry_fits d _, (EulerAPI.onPaper b d).data_wall, (EulerAPI.onPaper b d).data_bar⟩

lemma Aim.paint_linear (h : Aim s i c) : Ev (IsLinearMap ℝ (paint s i)) := by
  filter_upwards [h.linear, h.entries] with _ l e
  constructor
  · intro x y
    rw [paint, l.map_add, FreightAPI.add (e x) (e y)]
    rfl
  · intro x y
    rw [paint, l.map_smul, FreightAPI.smul _ (e y)]
    rfl

lemma Aim.paint_flip (h : Aim s i c) :
    Ev (paint s i.flip = fun z => paint s i (conj z)) :=
  h.flip.mono fun f => funext fun z => congrArg _ (f z)

lemma Aim.paint_k (h : Aim s i c) (j : HPane) (hj : Galaxy (paneAt s) j) :
    OBall puff 1 (tile j (opK (paint s i c))) (M ^ (1.37 : ℝ)) := by
  obtain ⟨C, x⟩ := day_bound
  exact ⟨_, (put_together.and h.prism_day).mono fun v => x v.1 _ v.2 j,
    puff.of_bound ((h.fees_small j hj).const_mul C)⟩

section
variable [UIdx]

lemma pack_sub {u v} (hu : Entry u) (hv : Entry v) :
    entryData (u-v) = entryData u - entryData v := by
  rw [eq_sub_iff_add_eq, ← FreightAPI.add (hu.sub hv) hv, sub_add_cancel]

lemma gap_id (s t : ℝ) (i : Cal) (c : ℂ) :
    Entry (gap s t i c) ∧
    freeV† (entryData (gap s t i c)) =
      ((t-s : ℝ) : ℂ) • ∑ j : Cal, solo j.tone (arrow s i j * c) := by
  let z : Cal → ℂ := fun j => arrow s i j * c
  let u : Finset Cal → Thread := fun S => ∑ j ∈ S, pre j.tone (z j)
  have p (S) : Cm ESU ∞ (u S) ∧ Entry (lace 0 (u S) 3) ∧
      freeV† (entryData (lace 0 (u S) 3)) = ∑ j ∈ S, solo j.tone (z j) := by
    induction S using Finset.induction_on with
    | empty =>
      have e : entryData 0 = 0 := by simpa using FreightAPI.smul 0 Entry.zero
      rw [show u ∅ = 0 by simp [u], lace_zero, e, map_zero, Finset.sum_empty]
      exact ⟨cm_const, Entry.zero, rfl⟩
    | @insert j S hj ih =>
      have e := (overt_day j.tone (z j)).entry
      rw [show u (insert j S) = pre j.tone (z j) + u S from Finset.sum_insert hj,
        lace_add (P := 0) cm_const (pre_cm _ _) ih.1, ← overt, Finset.sum_insert hj,
        FreightAPI.add e ih.2.1, map_add, (overt_read _ _).1, ih.2.2]
      exact ⟨(pre_cm _ _).add ih.1, e.add ih.2.1, rfl⟩
  obtain ⟨a, b, d⟩ := p Finset.univ
  rw [gap, segue, lace_smul (P := 0) cm_const a]
  refine ⟨b.smul _, ?_⟩
  rw [FreightAPI.smul _ b, ← Complex.coe_smul, map_smul, d]

lemma tinted_note (i : Tone) :
    freeV† (tint (fun z => entryData (overt i z))) = note i := by
  rw [map_tint]
  simp only [(overt_read _ _).1, solo]
  simpa only [one_mul, one_smul] using tint_restore (note i) (note i.flip) 1

lemma tinted_gap (s t : ℝ) (i : Cal) :
    freeV† (tint (fun z => entryData (gap s t i z))) = interval s t i := by
  rw [map_tint]
  simp only [(gap_id _ _ _ _).2, tint_smul, tint_sum]
  simp only [solo, tint_restore]
  rfl

end

lemma Aim.paint_close (h : Aim s i c) :
    Bay (paneAt s) (temp 64) (paint s i c - entryData (overt i.tone c)) 0.455 := by
  refine (h.prism_close.bay h.time (h.prism_price.sub (overt_price i h.size))
    (h.day.mono fun d => d.sub (overt_day _ _).entry)).congr ?_
  exact h.day.mono fun d => pack_sub d (overt_day _ _).entry

lemma Aim.paint_link (h : Aim s i c) (l : Aim t i c) (g : Sight s t) :
    Bay (paneAt s) (temp 64)
      (paint s i c - paint t i c - entryData (gap s t i c)) 1.36 := by
  refine ((h.prism_link l g).bay h.time ((h.prism_price.sub l.prism_price).sub
    ((h.gap_price g).pay (by norm_num))) ?_).congr ?_
  · exact (h.day.and l.day).mono fun d => (d.1.sub d.2).sub (gap_id ..).1
  · filter_upwards [h.day, l.day] with _ x y
    rw [pack_sub (x.sub y) (gap_id ..).1, pack_sub x y]
    rfl

lemma At.back (h : At s i) : Ev (cbar (jewel s i) = jewel s i.flip) := by
  filter_upwards [(h.const 1).paint_wc, (h.const (-Complex.I)).paint_wc,
    (h.const 1).paint_flip, (h.const 1).paint_linear] with _ x y e l
  rw [jewel, jewel, tint, tint, e, map_add, map_smulₛₗ, x.2.2, y.2.2,
    Complex.conj_I]
  beta_reduce
  rw [map_one, map_neg, Complex.conj_I, neg_neg, l.map_neg, neg_smul_neg]

lemma At.rate (h : At s i) (j : HPane) (hj : Galaxy (paneAt s) j) :
    OBall puff 1 (tile j (opK (jewel s i))) (M ^ (1.37 : ℝ)) := by
  simp only [jewel, tint, map_add, map_smul]
  refine ((h.const _).paint_k j hj).add ?_
  simpa only [one_mul] using ((h.const (-Complex.I)).paint_k j hj).smul
    (puff.of_bound (.const ‖Complex.I‖))

@[instance_reducible] def mineral : Gem where
  gem := jewel
  price h := tint_bay fun z =>
    (h.const z).prism_price.bay h.time (h.const z).prism_price (h.const z).day
  smooth h := ((h.const 1).day.and (h.const (-Complex.I)).day).mono fun d r =>
    (entry_fits d.1 r).add ((entry_fits d.2 r).smul _)
  mirror h := by
    filter_upwards [(h.const 1).paint_wc, (h.const (-Complex.I)).paint_wc] with _ x y
    rw [jewel, tint, map_add, map_smul, x.2.1, y.2.1]
  real h := h.back
  glow h _ hc := by
    have a := h.aim hc
    refine ⟨_, a.glow.mono (fun g => ⟨_, g⟩), ?_⟩
    filter_upwards [a.paint_linear, a.paint_flip] with _ l e
    rw [jewel, jewel, e, tint_extract _ l]
    rfl
  k h := h.rate
  close {s i} h := by
    refine ⟨_, .of_forall (tinted_note i.tone), ?_⟩
    simp only [jewel, ← tint_sub]
    exact tint_bay fun z => (h.const z).paint_close
  link {s t i} h l g := by
    refine ⟨_, .of_forall (tinted_gap s t i), tint_bay fun z =>
      ((h.const z).gap_price g).bay h.time ((h.const z).gap_price g) (.of_forall (gap_id ..).1), ?_⟩
    simp only [jewel, ← tint_sub]
    exact tint_bay fun z => (h.const z).paint_link (l.const z) g

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Soft.Jac.mineral

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Soft.Jac
