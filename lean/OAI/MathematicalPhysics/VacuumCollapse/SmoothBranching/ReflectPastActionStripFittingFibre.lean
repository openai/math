module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Action.Strip.Fitting.Dye
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Soft.Geo.API
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Action.Strip.Loom
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Launch.Conormal
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Launch.Price
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Launch.WC.LightEuler
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Action.APIAlgebraSymmetry
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CEFEPolynomial
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.UltraChord
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.SatBound
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.UltraNear

/-!
# The input fibre

Local estimates for launch metrics in the yard, as needed in preparation
(ADS `xlocal`, strip). Estimates after taking the stand are in
ordinary jets except in a small ring, where we use conormal jets:
`Ruler` on the yard side, `Launch.Con` on the launch side.

`exists_bolt` is the geometric conclusion in this file: the identifications
including the wall, for the canonically lifted phase. We also work out the
estimates needed to compare that lift with an “erased” (pulse-smoothed-out)
one:

* At metric level: `Sample.delta_*`, `pale`, `full_fee`, `erased`, `odd_fee`.
* For applying ordinary lift costs: `price_lift` and `price_rem`.
* Ordinary prices via lift costs through the wall, also for the
  parity defect of the erased lift via the remainder pair estimate.
* Conormal prices in a ring (thus safely away from the wall)
  for the difference of the canonical lifts: solder and connection.
  Pointwise formulas are effective there.
* Patch part of this ring with the erased lift to make the soft version.
  Lock the exact lift to its soft version, giving `rich`.
  `Eye.parity`, `soft_fee`, `soft_res` and `duet` summarize
  the prices we were after.
-/

@[expose] public section

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching

set_option autoImplicit false
noncomputable section

namespace ADS.Action.Strip.Fitting
open scoped VacuumCollapse.Extensions.Matrix IsPolyMap Ultra.Auction

open Set Filter
open Ultra Years WGeo Canvas CEFE Align Launch Ruler Soft.Geo
open scoped Real Topology ContDiff Matrix Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Normed FastInstances.Elementwise
open scoped Launch.Price
sb_fix_matrix

section
open SmoothBranching.Extensions

abbrev FabricMetric := V 4 → Mat 4 4

/-! ## Gauge action as multiplier -/

def turn (a : Mat 4 4) : Mat 4 4 →L[ℝ] Mat 4 4 :=
  LinearMap.toContinuousLinearMap {
    toFun := (pull · a)
    map_add' := fun _ _ => by rw [pull, mul_add, add_mul]; rfl
    map_smul' := fun _ _ => by rw [pull, Matrix.mul_smul, Matrix.smul_mul]; rfl }

def actionPack (u : ℝ × Mat 4 4) : Mat 4 4 →L[ℝ] Mat 4 4 :=
  u.1^2 • turn u.2

def ink (f : Canvas.Gauge) (x : V 4) : Mat 4 4 →L[ℝ] Mat 4 4 :=
  actionPack (f.scale x, jacmat f.map x)

lemma action_eq (f : Canvas.Gauge) (g : FabricMetric) (x : V 4) :
    f.act g x = ink f x (g (f.map x)) := rfl

lemma action_sub (f : Canvas.Gauge) (g h : FabricMetric) :
    f.act g - f.act h = f.act (g - h) :=
  funext fun x => (map_sub (ink f x) _ _).symm

lemma action_smul (f : Canvas.Gauge) (g : FabricMetric) (s : ℝ) :
    f.act (s • g) = s • f.act g :=
  funext fun x => map_smul (ink f x) _ _

private lemma pack_poly : IsPolyMap actionPack :=
  IsPolyMap.clm fun a => show IsPolyMap (fun u : ℝ × Mat 4 4 => u.1^2 • pull a u.2)
    by poly_fam_map

private def jacL := (matCL 4 4).symm.toContinuousLinearMap

lemma ink_cd {f : Canvas.Gauge} {x : V 4}
    (hm : ContDiffAt ℝ ∞ f.map x) (hs : ContDiffAt ℝ ∞ f.scale x) :
    ContDiffAt ℝ ∞ (ink f) x :=
  pack_poly.contDiff.contDiffAt.comp x (hs.prodMk
    (jacL.contDiff.contDiffAt.comp x (hm.fderiv_right le_rfl)))

lemma ink_fee {b : Budget} {f : Hy Canvas.Gauge} {x : Hy (V 4)}
    (hm : AllJetAt b 1 f.map x) (hs : AllJetAt b 1 f.scale x) :
    AllJetAt b 1 (ink f) x :=
  fun k => ((hs k).prodMk (hm.fderiv.map jacL k)).polyMap pack_poly

lemma action_tends {X : Type} {l : Filter X}
    {f : Canvas.Gauge} {x : V 4} (hf : f.Good x)
    {g : X → FabricMetric} {h : FabricMetric} (hg : TendsCAt ∞ l g h (f.map x)) :
    TendsCAt ∞ l (fun i => f.act (g i)) (f.act h) x := by
  have ha : ContDiff ℝ ∞ (fun z : (Mat 4 4 →L[ℝ] Mat 4 4) × Mat 4 4 => z.1 z.2) := by
    fun_prop
  exact ((ink_cd hf.cd_map hf.cd_scale).tendsCAt.prodMk
    (hf.cd_map.tendsCAt.andThen hg)).andThen ha.contDiffAt.tendsCAt

section
variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  {b c : Budget} {A B : Hy ℝ} {f g t : Hy (E → F)} {x : Hy E}

lemma _root_.OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.AllJetAt.fitAll (hf : AllJetAt b A f x) (e : ∀ [UIdx], ∀ p, g p = f p) :
    AllJetAt b A g x :=
  hf.congr (.of_forall (Eventually.of_forall e))

lemma _root_.OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.AllJetAt.fitAfter (hg : AllJetAt b A g x) (hd : AllJetAt b A (f - g) x) :
    AllJetAt b A f x :=
  (hd.add hg).fitAll fun _ => (sub_add_cancel ..).symm

lemma _root_.OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.AllJetAt.fitLink (h : AllJetAt b A (f - g) x) (h' : AllJetAt b A (g - t) x) :
    AllJetAt b A (f - t) x :=
  (h.add h').fitAll fun _ => (sub_add_sub_cancel ..).symm

lemma _root_.OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.AllJetAt.fitSwap (h : AllJetAt b A (f - g) x) : AllJetAt b A (g - f) x :=
  h.neg.fitAll fun _ => (neg_sub ..).symm

lemma _root_.OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.AllJetAt.fitCash (hf : AllJetAt b A f x) (h : A ≺[b] B) : AllJetAt c B f x :=
  fun k => (hf k).cashAway h

lemma _root_.OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.AllJetAt.fitTouch (hf : AllJetAt b A f x)
    (hg : ∀ k : ℕ, Ev (ContDiffAt ℝ k g x)) (he : Ev (∃ᶠ y in 𝓝 x, g =ᶠ[𝓝 y] f)) :
    AllJetAt b A g x := by
  intro k
  refine ⟨hg k, .trans (.of_ev_eq ?_) (hf k).bound⟩
  filter_upwards [he, hg k, (hf k).cd] with i he hg hf
  exact tendsto_nhds_unique_of_frequently_eq hg.continuousAt_jnorm hf.continuousAt_jnorm
    (he.mono fun _ => jnorm_congr)

end

def turnBack (g : FabricMetric) (x : V 4) : Mat 4 4 :=
  turn (-eta 4) (g (Yard.flip x))

lemma flip_time (x : V 4) : Yard.flip x 0 = x 0 := tx_zero ..

lemma flip_rad (x : V 4) : ρ (Yard.flip x) = ρ x := by
  change rad (sp (tx _ _)) = rad (sp x)
  rw [sp_tx, rad_neg]

lemma flip_plate {x : V 4} {I} (hx : x ∈ plate I) : Yard.flip x ∈ plate I :=
  ⟨flip_time x ▸ hx.1, flip_rad x ▸ hx.2⟩

lemma flip_cd : ContDiff ℝ ∞ Yard.flip := by
  unfold Yard.flip
  apply contDiff_pi.mpr
  refine Fin.cases ?_ (fun i => ?_)
  · simp only [tx_zero]
    fun_prop
  · simp only [tx_succ, Pi.neg_apply, sp]
    fun_prop

lemma flip_fee {b : Budget} {A : Hy ℝ} {x : Hy (V 4)}
    {g : Hy FabricMetric}
    (hx : Ev (x ∈ dish)) (h : AllJetAt b A g (Yard.flip x)) :
    AllJetAt b A (turnBack g) x :=
  ((AllJetAt.of_compact compactDish (fun _ _ => flip_cd.contDiffAt) hx).comp_left h).map _

lemma turnBack_sub (g h : FabricMetric) : turnBack (g - h) = turnBack g - turnBack h :=
  funext fun _ => map_sub (turn _) _ _

/-! ## Sampling the slab -/

variable [Request] [Design]

section
variable [Moment]

def easel : Set ℝ := Ioo (time (-90)) (time 90)

lemma easel_fabric : fabric ⊆ easel :=
  Icc_subset_Ioo (time_mono (by norm_num)) (time_mono (by norm_num))

lemma easel_open : IsOpen easel := isOpen_Ioo

/-- Zone where the erase fraction may vary, with a generous margin. -/
def crest : ℝ := r1 ^ 3

lemma crest_pos : 0 < crest := pow_pos r1_pos _

end

variable [Scene] {x : Hy (V 4)}

def Sample (x : Hy (V 4)) : Prop :=
  Ev (x ∈ plate easel)

lemma Sample.mem (h : Sample x) : Ev (x ∈ plate easel) := h

lemma sample (h : Ev (x ∈ plate fabric)) : Sample x :=
  h.mono fun h => plate_mono easel_fabric h

lemma Sample.flip (h : Sample x) : Sample (Yard.flip x) :=
  h.mem.mono fun h => flip_plate h

lemma Sample.deck (h : Sample x) : Ev (x ∈ Launch.deck) :=
  h.mem.mono fun h => ⟨by
    have hm := h.1
    unfold easel time at hm
    rw [abs_le]
    constructor <;> linarith only [hm.1, hm.2, r2_pos], h.2⟩

section
variable [Sparse]

lemma deck_time (h : Ev (x ∈ Launch.deck)) : Ev (|x 0| ≤ 2*r0) :=
  (h.and Launch.deck_subset).mono fun z => by
    have ht := abs_le.mp (z.2 z.1).1
    rw [abs_le]
    constructor <;> linarith only [ht.1, ht.2, r0_pos]

lemma deck_light (h : Ev (x ∈ Launch.deck)) : Ev (x ∈ lightRegion) :=
  (h.and (deck_time h)).mono fun z =>
    ⟨z.2.trans (by linarith only [r0_pos]), z.1.2⟩

namespace Sample
variable (h : Sample x)
include h

lemma here : Ev (x ∈ dish) :=
  ((h.mem.and (deck_time h.deck)).and (show Ev (2*r0 ≤ 1) by price [])).mono fun z =>
    ⟨abs_le.mp (z.1.2.trans z.2), z.1.1.2⟩

lemma tube : Ev (x ∈ standsTube) :=
  (h.mem.and (deck_time h.deck)).mono fun z =>
    ⟨z.1.2, z.2.trans (by linarith only [r0_pos])⟩

lemma room : Ev (|x 0| ≤ margin) :=
  ((deck_time h.deck).and (show Ev (2*r0 ≤ margin) by unfold margin; price [])).mono fun z =>
    z.1.trans z.2

lemma bright : Ev (ESU.exp x ∈ lightSlab) :=
  (h.mem.and (deck_time h.deck)).mono fun z =>
    ⟨(mapsExp z.1).2, z.2.trans (by linarith only [r0_pos])⟩

variable [Yard] [Stage] [Match]

lemma yard_fit : Ev (∃ r, Skin.polar.Fits (Yard.polar Yard.g) r x) :=
  ((h.mem.and h.room).and Match.fits_polar).mono fun z => z.2 x (source z.1.1) z.1.2

lemma yard_canonical : Ev (pump (ESU.exp x) =
    Skin.polar.rep (Yard.polar Yard.g) (ESU.exp x)) :=
  ((h.mem.and h.room).and Match.polar).mono fun z => z.2 x (source z.1.1) z.1.2

end Sample
end

/-- Ordinary-jet baseline; paid with small slack. -/
def dew [UIdx] : ℝ := M ^ (0.4:ℝ)

attribute [local price_def] dew crest

section
variable [Sparse]

omit [Sparse] in
lemma dew_pos : Ev (0 < dew) := by price []
lemma dew_tiny : dew ≺[coin] 1 := by price [r2Pay, r2Fine]

lemma Sample.empty_fee [Canvas.EmptyAPI] (h : Sample x) {b : Budget} :
    AllJetAt b 1 emptyMetric x :=
  .of_compact compactDish (fun _ _ => Canvas.EmptyAPI.smooth.contDiffAt) h.here

lemma Sample.yard_fee [Canvas.EmptyAPI] [Yard] [Stage] [Match] (h : Sample x) :
    AllJetAt coin dew (Yard.polar Yard.g - Skin.polar.bg) x := by
  intro k
  obtain ⟨c, hc⟩ := Match.rate_polar k
  refine .of_bound (show √M * d^(-c) ≲[coin] dew by price []) ?_
  filter_upwards [h.mem, hc, h.yard_fit] with i hx hc hfit
  obtain ⟨r, hfit⟩ := hfit
  exact ⟨(hfit.smooth.sub Canvas.EmptyAPI.smooth.contDiffAt).of_le kInf, hc x hx.2⟩

end

/-! ## Control erasure -/

section
variable [Dial] {q : Hy Control}

section
omit [Request] [Design] [Scene]

def erase (q : Control) : Control :=
  (min q.1 (1/2), q.2)

lemma erase_maps : MapsTo erase controlSet controlSet :=
  fun _ h => ⟨⟨le_min h.1.1 (by norm_num), le_trans (min_le_left ..) h.1.2⟩, h.2⟩

lemma erase_small (q : Control) : (erase q).1 ≤ 0.6 :=
  (min_le_right ..).trans (by norm_num)

lemma erase_eq {q : Control} (h : q.1 ≤ 1/2) : erase q = q :=
  Prod.ext (min_eq_left h) rfl

lemma continuous_erase : Continuous erase := by unfold erase; fun_prop

def Playing (q : Hy Control) : Prop :=
  Ev (q ∈ controlSet)

lemma Playing.mem (h : Playing q) : Ev (q ∈ controlSet) := h

lemma Playing.half (h : Playing q) : Playing (erase q) :=
  h.mem.mono fun h => erase_maps h

end

/-- Light perturbation free of the stand action. -/
def nib [Motives] [UIdx] (q : Control) : FabricMetric := light (Launch.amp q)

omit [Dial] in
private lemma light_convex : Ev (Convex ℝ lightRegion) :=
  .of_forall (by
    intro
    have he : lightRegion = plate (Icc (-(100*r0)) (100*r0)) := by
      ext x
      exact and_congr abs_le Iff.rfl
    rw [he]
    exact convexPlate (convex_Icc ..))

variable [Sparse]

lemma nib_fee [Motives] [LightBase] (q : Hy Control) (hx : Ev (x ∈ lightRegion)) :
    AllJetAt coin ‖Launch.amp q‖ (nib q) x :=
  (LightBase.price _ hx).mono_budget b0_le_b1

lemma Sample.nib_fee [Motives] [LightBase] (h : Sample x) (q : Hy Control) :
    AllJetAt coin ‖Launch.amp q‖ (nib q) x :=
  Fitting.nib_fee q (deck_light h.deck)

lemma Playing.amp_fee (h : Playing q) : ‖Launch.amp q‖ ≲[rope] m := by
  price [h.mem.mono (fun h => Launch.amp_bound h), MPay]

omit [Sparse] in
lemma slack_prices (q : Hy Control) :
    Ev (0 < slack q) ∧ m ≲[coin] slack q ∧
    dew * ‖Launch.amp q‖ ≲[coin] slack q := by
  unfold slack
  price []

lemma Playing.slack_fee (h : Playing q) : slack q ≲[rope] m := by
  unfold slack
  price [h.amp_fee]

lemma Playing.slack_dew (h : Playing q) : slack q ≲[coin] dew := by
  price [h.slack_fee, MPay, mSmall]

end

variable [Stands]

/-- Core and outer zones. They overlap generously. -/
def NearCore (x : Hy (V 4)) : Prop :=
  Ev (|optic (stand.map x)| ≤ 3 * crest)

def Off (x : Hy (V 4)) : Prop :=
  Ev (crest ≤ |optic (stand.map x)|)

lemma core_of_not_off (h : ¬ Off x) : NearCore x :=
  (ev_not.mpr h).mono fun h => (le_of_not_ge h).trans (by linarith only [crest_pos])

variable [Arenas] [Wave.Puffer] [Yard] [StandsAPI] [Sparse]

namespace Sample

variable (h : Sample x)
include h

lemma good : Ev (stand.Good x) :=
  (h.tube.and StandsAPI.small.good).mono fun h => h.2 _ h.1

lemma map_fee : AllJetAt coin dew (stand.map - id) x :=
  (StandsAPI.small.map h.tube).mono_budget (Budget.base_le _)

lemma scale_fee : AllJetAt coin dew (fun y => stand.scale y - 1) x :=
  (StandsAPI.small.scale h.tube).mono_budget (Budget.base_le _)

lemma map_near : Ev (‖stand.map x - x‖ ≤ r2) := by
  have h' : ‖stand.map x - x‖ ≲[coin] dew := h.map_fee.val
  price [h', r2Pay, r2Fine]

lemma map_one : AllJetAt coin 1 stand.map x :=
  (AllJetAt.id (dishBound h.here)).fitAfter (h.map_fee.mono dew_tiny.bound)

lemma scale_one : AllJetAt coin 1 stand.scale x :=
  (AllJetAt.const (c := 1) (.const _)).fitAfter (h.scale_fee.mono dew_tiny.bound)

lemma ink_one : AllJetAt coin 1 (ink stand) x := ink_fee h.map_one h.scale_one

lemma action {A : Hy ℝ} {g : Hy FabricMetric}
    (hg : AllJetAt coin A g (stand.map x)) : AllJetAt coin A (stand.act g) x := by
  simpa only [one_mul] using! h.ink_one.clm_apply (h.map_one.comp_left hg)

lemma enter : Ev (stand.map x ∈ Launch.deck) := by
  filter_upwards [h.map_near, h.mem, h.good] with i hc hx hg
  refine ⟨?_, hg.target⟩
  have ht := abs_le.mp ((eye_le _).trans hc)
  rw [Pi.sub_apply] at ht
  have he := hx.1
  unfold easel time at he
  rw [abs_le]
  constructor <;> linarith only [he.1, he.2, ht.1, ht.2, r2_pos]

lemma post : Launch.Here coin (stand.map x) :=
  ⟨(h.enter.and Launch.deck_subset).mono (fun h => h.2 h.1), r0Pay⟩

lemma width_off (hoff : Off x) : Launch.w (stand.map x) ≐[coin] 1 := by
  by_cases hfr : Launch.Front (stand.map x)
  · refine ⟨h.post.w_bound, ?_⟩
    have he : Ev (crest ≤ |u (stand.map x)|) := by
      filter_upwards [hoff, h.post.front_radius hfr] with i ho hr
      rwa [optic, soft_eq ((show r0/4 ≤ r0/2 by linarith only [r0_pos]).trans hr.1)] at ho
    price [he, r1Pay]
  · exact h.post.w_away (away_of_not hfr)

lemma acuity (hn : NearCore x) : Ev (|u (stand.map x)| ≤ r1 ^ 2 ∧ r0/4 < ρ (stand.map x)) := by
  have hf : Ev (3*crest ≤ r1^2 ∧ 3*crest ≤ r0/10) := by price []
  filter_upwards [hn, h.post.slab, hf] with i hn hs hf
  rw [optic] at hn
  have hr : r0 / 4 < ρ (stand.map x) := lt_of_not_ge fun he => by
    linarith only [(abs_le.mp hs.1).1, (abs_le.mp hn).2, hf.2, soft_low he, r0_pos]
  rw [soft_eq hr.le] at hn
  exact ⟨hn.trans hf.1, hr⟩

lemma tiny_core (hn : NearCore x) : Ev (ρ x ≤ 3*r0) := by
  have hf : Ev (r1^2 ≤ r0/10 ∧ r2 ≤ r0/10) := by price []
  filter_upwards [h.map_near, h.post.slab, h.acuity hn, hf] with i hc hs hn hf
  have he : stand.map x 0 - ρ (stand.map x) ≥ -(r1^2) := (abs_le.mp hn.1).1
  linarith only [(abs_le.mp hs.1).2, hc, hf.1, hf.2, he, r0_pos,
    (abs_le.mp (ρ_sub (stand.map x) x)).1]

lemma optic_germ (hn : NearCore x) : Ev (optic =ᶠ[𝓝 (stand.map x)] u) :=
  (h.acuity hn).mono fun h =>
    (continuous_ρ.continuousAt.eventually (lt_mem_nhds h.2)).mono fun _ he =>
      congrArg (_ - ·) (soft_eq he.le)

end Sample

/-! ## Conormal transfer

The launch estimate is formulated by testing paths knowing the retarded
coordinate. Test with the stand image of an entire measurement box.
-/

structure Sight (a : Hy (V 4 → ℝ)) (x : Hy (V 4)) : Prop where
  cell : Cell a x
  germ : Ev (a =ᶠ[𝓝 x] (optic ∘ stand.map))

variable {a : Hy (V 4 → ℝ)}

lemma Sample.sight {φ : Hy (V 4 → V 4)}
    (h : Sample x) (hf : Ev (x ∈ plate fabric)) (he : Ev (φ =ᶠ[𝓝 x] stand.map)) :
    Sight (optic ∘ φ) x :=
  ⟨opticCell hf
    ((he.and h.good).mono fun z => z.2.cd_map.congr_of_eventuallyEq z.1)
    ((h.map_fee.mono (by price [])).congr
      (he.mono fun e => e.sub (.refl ..))),
    he.mono fun e => e.fun_comp _⟩

lemma Sample.by_box (h : Sample x) (hn : NearCore x)
    (hs : Sight a x)
    {g : Hy FabricMetric} {A : Hy ℝ}
    (hg : Launch.Con coin A g (stand.map x)) (k : ℕ) :
    Low coin k a r2 m x A (stand.act g) := by
  have he : Ev (a =ᶠ[𝓝 x] u ∘ stand.map) := by
    filter_upwards [hs.germ, h.optic_germ hn, h.good] with i h₁ h₂ h₃
    exact h₁.trans (h₂.comp_tendsto h₃.cd_map.continuousAt)
  have he' := he.mono fun e => show a x = u (stand.map x) from e.self_of_nhds
  have hp := hs.cell.spot sharpScales
  have hc : ‖a x‖ ≲[coin] w (stand.map x) := by price [he']
  have hw : waist a m x ≲[coin] w (stand.map x) := by
    price [he', hp.pos, show Ev (waist a m x ≤ m + |a x|) from .of_forall (min_le_right ..)]
  obtain ⟨v, τ, hb⟩ := hp.box
  apply hb.tight_iff.mpr
  let X : Hy (V 4 × ℝ → V 4) := box a v τ r2 (waist a m x) x
  have hX : AllJetAt coin 1 X 0 := fun j => hb.path (hb.probe j)
  have h0 := (hb.probe k).through
  have hu : AllJetAt coin (w (stand.map x)) (a ∘ X) 0 :=
    (.fitAfter (.const hc) (fun j => (hb.probe j).shift.mono hw))
  have hp := hg.comp (hX.comp_left (h.map_one.congr_point (h0.mono Eq.symm)))
    (h0.mono fun e => congrArg stand.map e)
    (fun _ => hu.congr ((he.and (hb.probe k).tends).mono fun z => z.1.symm.comp_tendsto z.2))
  simpa only [one_mul] using!
    (hX.comp_left (h.ink_one.congr_point (h0.mono Eq.symm))).clm_apply hp k

lemma Sample.distort [Gauge.API] (h : Sample x) {g : Hy FabricMetric} {A : Hy ℝ}
    (ha : Ev (0 < A))
    (hg : ∀ y : Hy (V 4), Ev (y ∈ lightRegion) → AllJetAt coin A g y) :
    AllJetAt coin (A * dew) (stand.act g - g) x := by
  have hs (y : Hy (V 4)) (hy : Ev (y ∈ segment ℝ x (stand.map x))) :
      AllJetAt coin 1 (A⁻¹ • g) y := by
    have hl : Ev (y ∈ lightRegion) := by
      filter_upwards [hy, deck_light h.deck, deck_light h.enter, light_convex] with i hy h₁ h₂ hv
      exact hv.segment_subset h₁ h₂ hy
    exact ((hg y hl).const_smul (.refl _)).mono (by price [ha])
  refine ((Gauge.API.jet_act_sub dew_tiny.bound h.map_fee h.scale_fee hs).const_smul
    (.refl A)).congr ?_
  filter_upwards [ha] with i ha
  rw [action_smul, ← smul_sub]
  exact Eventually.of_forall fun y => (smul_inv_smul₀ ha.ne' _).symm

/-! ## Erased and full metrics -/

variable [Dial] {q : Hy Control}

lemma Sample.nib_distortion [Motives] [LightBase] [Gauge.API]
    (h : Sample x) (q : Hy Control) :
    AllJetAt coin (slack q) (stand.act (nib q) - nib q) x :=
  (h.distort (A := m + ‖Launch.amp q‖) (by price [])
    (fun _ hy => (Fitting.nib_fee q hy).mono (by price []))).mono (by
    simp only [add_mul]
    price [slack_prices q, dew_tiny])

variable [Fleet] [Decks] [Voyage]

/-- Full metric. -/
def cloth [UIdx] (q : Control) : FabricMetric :=
  stand.act (launch q)

def ground [UIdx] : FabricMetric :=
  stand.act arena.fill

section
variable [Motives] [DeckPrice]

lemma Sample.letter [Gauge.API] [LightBase] (h : Sample x) (hq : Playing q) :
    AllJetAt coin (slack q) (cloth (erase q) - ground - nib q) x := by
  have he := h.action (DeckPrice.smooth (hq.half.mem.and
    (h.enter.and (.of_forall (erase_small q)))))
  simp only [← action_sub] at he
  exact he.fitLink (h.nib_distortion q)

lemma Sample.lift_difference (h : Sample x) (hq : Playing q) :
    Launch.Con coin (slack q) (launch q - launch (erase q)) (stand.map x) :=
  ((DeckPrice.price (hq.mem.and h.enter)).sub (DeckPrice.price (q := erase q)
    (hq.half.mem.and h.enter))).congr (.of_forall (Eventually.of_forall fun y => by
      simp only [Pi.sub_apply, show Launch.amp (erase q) = Launch.amp q from rfl]
      abel))

lemma Sample.small_difference (h : Sample x) (hq : Playing q) (hn : NearCore x) :
    Launch.Con coin m (launch q - launch (erase q)) (stand.map x) := by
  have hs := h.enter.and (h.acuity hn).left
  exact ((DeckPrice.strip (hq.mem.and hs)).sub (DeckPrice.strip (hq.half.mem.and hs))).congr
    (.of_forall (Eventually.of_forall fun _ => (sub_sub_sub_cancel_right ..).symm))

lemma Sample.delta_off (h : Sample x) (hq : Playing q) (hoff : Off x) :
    AllJetAt coin (slack q) (cloth q - cloth (erase q)) x := by
  simp only [cloth, action_sub]
  exact h.action ((h.lift_difference hq).ordinary h.post (h.width_off hoff))

lemma Sample.delta_collar (h : Sample x) (hq : Playing q)
    (hoff : Off x) (hn : NearCore x) :
    AllJetAt coin m (cloth q - cloth (erase q)) x := by
  simp only [cloth, action_sub]
  exact h.action ((h.small_difference hq hn).ordinary h.post (h.width_off hoff))

lemma Sample.delta_near (h : Sample x) (hq : Playing q)
    (hn : NearCore x) (hs : Sight a x) (k : ℕ) :
    Low coin k a r2 m x m (cloth q - cloth (erase q)) := by
  simp only [cloth, action_sub]
  exact h.by_box hn hs (h.small_difference hq hn) k

lemma Sample.delta_value (h : Sample x) (hq : Playing q) :
    ‖(cloth q - cloth (erase q)) x‖ ≲[coin] dew := by
  simp only [cloth, action_sub, action_eq]
  refine .trans (.of_le (.of_forall (norm_nonneg _))
    (.of_forall (ContinuousLinearMap.le_opNorm ..))) ?_
  simpa only [one_mul] using!
    h.ink_one.val.mul ((h.lift_difference hq).val.trans hq.slack_dew)

variable [Gauge.API] [LightBase]

lemma Sample.erased (h : Sample x) (hq : Playing q) :
    AllJetAt rope m (cloth (erase q) - Yard.polar Yard.g) x :=
  (((h.nib_fee q).mono_budget coinRope.le |>.mono hq.amp_fee).fitAfter
    ((h.letter hq).mono_budget coinRope.le |>.mono hq.slack_fee)).fitLink
    (StandsAPI.diff h.tube)

variable [Stage] [Match] [Canvas.EmptyAPI]

lemma Sample.pale (h : Sample x) (hq : Playing q) :
    AllJetAt coin dew (cloth (erase q) - Skin.polar.bg) x :=
  ((h.erased hq).fitCash (by price [MPay, mSmall])).fitLink h.yard_fee

lemma Sample.core_value (h : Sample x) (hq : Playing q) :
    ‖cloth q x - Skin.polar.bg x‖ ≲[coin] dew :=
  .trans (.of_le (.of_forall (norm_nonneg _))
    (.of_forall (norm_sub_le_norm_sub_add_norm_sub _ (cloth (erase q) x) _)))
    ((h.delta_value hq).add ((h.pale hq).val))

lemma Sample.full_fee (h : Sample x) (hq : Playing q) (hoff : Off x) :
    AllJetAt coin dew (cloth q - Skin.polar.bg) x :=
  ((h.delta_off hq hoff).mono hq.slack_dew).fitLink (h.pale hq)

lemma Sample.pale_one (h : Sample x) (hq : Playing q) :
    AllJetAt coin 1 (cloth (erase q)) x :=
  h.empty_fee.fitAfter ((h.pale hq).mono dew_tiny.bound)

lemma Sample.odd_fee (h : Sample x) (hq : Playing q) :
    AllJetAt coin (slack q)
      (cloth (erase q) - turnBack (cloth (erase q)) - (nib q - turnBack (nib q))) x := by
  refine ((h.letter hq).sub (flip_fee h.here (h.flip.letter hq))).fitTouch (fun k => ?_) ?_
  · filter_upwards [(h.pale_one hq k).cd,
      (flip_fee h.here (h.flip.pale_one hq) k).cd,
      (h.nib_fee q k).cd, (flip_fee h.here (h.flip.nib_fee q) k).cd] with i ha hb hc hd
    exact (ha.sub hb).sub (hc.sub hd)
  · filter_upwards [h.tube, StandsAPI.flip] with i hx hg
    simp only [turnBack_sub]
    have htime : -(10^4*r0) < 10^4*r0 := neg_lt_self (by have := r0_pos; positivity)
    apply freqPlate htime ⟨abs_le.mp hx.2, hx.1⟩
    refine Eventually.of_forall fun y hy => ?_
    have he : turnBack ground y = ground y := hg y ⟨hy.2, abs_le.mpr hy.1⟩
    simp only [Pi.sub_apply, he]
    abel

end

end

section
/-! ## Exact geometry -/

abbrev polarChart := Skin.polar

section
variable {x : V 4} {I : Set ℝ}

lemma altitude : polarChart.z x = Real.cos (ρ x) := by
  change Real.cos (1 * ρ x) = _
  rw [one_mul]

lemma high (hx : x ∈ plate I) : 0 ≤ polarChart.z x := by
  rw [altitude]
  exact Real.cos_nonneg_of_mem_Icc
    ⟨(neg_nonpos.mpr Real.pi_div_two_pos.le).trans (rad_nonneg _), hx.2⟩

lemma physical (hx : x ∈ polarChart.dom) (ht : x 0 ∈ I)
    (hz : 0 ≤ polarChart.z x) : x ∈ plate I := by
  rw [altitude] at hz
  exact ⟨ht, le_of_not_gt fun hh => hz.not_gt
    (Real.cos_neg_of_pi_div_two_lt_of_lt hh
      ((show ρ x < π from hx).trans (lt_add_of_pos_right _ Real.pi_div_two_pos)))⟩

lemma shore (hx : x ∈ plate I) : polarChart.z x = 0 ↔ ρ x = π / 2 :=
  ⟨fun hz => hx.2.eq_or_lt.resolve_right fun lt =>
     (factor_pos one_pos (by rwa [one_mul])).ne' hz,
   fun hr => factor_eq_zero (by rwa [one_mul])⟩

lemma stripe (hx : x ∈ plate I) : x ∈ polarChart.stripe :=
  ⟨source hx, le_trans (by norm_num : -(3/5 : ℝ) ≤ 0) (high hx)⟩

lemma plate_near (hx : x ∈ plate I) (hi : IsOpen I) :
    ∀ᶠ y in 𝓝 x, y ∈ polarChart.dom ∧ (0 ≤ polarChart.z y → y ∈ plate I) := by
  filter_upwards [ESU.logChart.open_target.mem_nhds (source hx),
    (hi.preimage (continuous_apply 0)).mem_nhds hx.1] with y hy ht
  exact ⟨hy, physical hy ht⟩

lemma wall_tangent (hh : ρ x = π / 2) {v : V 4} (hv : fderiv ℝ polarChart.z x v = 0) :
    sp x ⬝ᵥ sp v = 0 := by
  have hr : 0 < rad (side x) := Real.pi_div_two_pos.trans_eq hh.symm
  have hn := rad_pos_iff.mp hr
  have hd : DifferentiableAt ℝ rad (side x) :=
    (contDiffAt_rad (k := 1) hn).differentiableAt (by decide)
  rw [show polarChart.z = fun y => Real.cos ((rad ∘ side) y) from funext fun _ => altitude,
    fderiv_cos (hd.comp x side.differentiableAt),
    show (rad ∘ side) x = π / 2 from hh,
    Real.sin_pi_div_two, smul_apply, neg_smul, one_smul, neg_eq_zero,
    fderiv_comp x hd side.differentiableAt, side.fderiv, ContinuousLinearMap.comp_apply,
    fderiv_rad hn, dir, smul_dotProduct] at hv
  exact (smul_eq_zero.mp hv).resolve_left (inv_ne_zero hr.ne')

lemma fr_eq : fr x = polarChart.toCoord (ESU.exp x) := by
  rw [fr, frJac, Matrix.one_mul]
  rfl

end

lemma action_symm (f : Canvas.Gauge) (g : FabricMetric) (x : V 4)
    (hg : (g (f.map x)).IsSymm) : (f.act g x).IsSymm := by
  apply Matrix.IsSymm.smul
  rw [Matrix.IsSymm, Coord.pullback, pull, Matrix.transpose_mul, Matrix.transpose_mul,
    hg, Matrix.transpose_transpose, Matrix.mul_assoc]

lemma action_near {f : Canvas.Gauge} {g : FabricMetric} {x : V 4} (hf : f.Good x)
    (hg : Valid 1 ∞ g (f.map x)) : ∀ᶠ y in 𝓝 x, ContDiffAt ℝ ∞ (f.act g) y := by
  filter_upwards [hf.cd_map.continuousAt.eventually hg.near_cd,
    hf.near_map, hf.near_scale] with y hg hm hs
  exact (ink_cd hm hs).clm_apply (hg.comp y hm)

lemma action_euler [Gauge.API] {f : Canvas.Gauge} {g : FabricMetric} {x : V 4}
    (hf : ∀ᶠ y in 𝓝 x, f.Good y) (hx : ρ x < π / 2)
    (hg : Valid 1 ∞ g (f.map x)) : polarChart.Euler (f.act g) 0 x := by
  have h' := hf.self_of_nhds
  have hr : 1 * rad (sp (f.map x)) < π/2 := by rw [one_mul]; exact h'.interior_iff.mp hx
  rw [Skin.Euler, Pi.zero_apply, smul_zero]
  change Coord.ricci (phys 1 (f.act g)) x + (3:ℝ) • phys 1 (f.act g) x = _
  rw [Gauge.API.ricci_act hf hx hg.toBasic, Gauge.API.phys_act h',
    Coord.pullback, hg.ricci hr]
  change turn _ (_ • _) + _ = _
  rw [map_smul, one_pow, mul_one, neg_smul]
  exact neg_add_cancel _

variable [Request] [Design] [Scene] [Stage]
  [Dial] [Fleet] [Voyage] [Decks] [Stands] [Wave.Puffer] [Yard]

section
variable [UIdx]

/-- A single sample, all controls simultaneously. -/
structure Space (x : V 4) : Prop where
  enter : stand.map x ∈ Launch.deck
  good : stand.Good x
  mark : ρ x = π/2 → Canvas.mark 1 (stand.map x) = Yard.mark (Yard.toDisk x)
  valid : ∀ q ∈ controlSet, Valid 1 ∞ (launch q) (stand.map x)
  wall : ρ x = π/2 → ∀ q ∈ controlSet,
    polarChart.matchWall x (cloth q x) (Yard.polar Yard.g x)
  tends : ∀ q ∈ controlSet, TendsCAt ∞ (𝓝[controlSet] q) cloth (cloth q) x
  near : ∀ q ∈ controlSet, polarChart.Near x (cloth q x)
  yard : ∃ r, polarChart.Fits (Yard.polar Yard.g) r x
  pump_eq : pump (ESU.exp x) = polarChart.rep (Yard.polar Yard.g) (ESU.exp x)

/-- Input certificate on a slightly larger slab. -/
structure Room : Prop where
  pump_clear : Clear pump
  space : ∀ x ∈ plate easel, Space x

namespace Room
variable (h : Room)
include h
variable {q : Control} {x : V 4}

lemma symmetry (hx : x ∈ plate easel) (hq : q ∈ controlSet) :
    (cloth q x).IsSymm :=
  action_symm _ _ _ ((h.space x hx).valid q hq).sliced.isSymm

variable [Gauge.API]

lemma euler (hx : x ∈ plate easel) (hq : q ∈ controlSet)
    (hz : 0 < polarChart.z x) : polarChart.Euler (cloth q) 0 x := by
  have hi : x ∈ core easel :=
    ⟨hx.1, hx.2.lt_of_ne ((shore hx).not.mp hz.ne')⟩
  exact action_euler
    (((openCore easel_open).eventually_mem hi).mono fun _ hy =>
      (h.space _ ⟨hy.1, hy.2.le⟩).good)
    hi.2 ((h.space x hx).valid q hq)

variable [Theory]

lemma fits_near (hx : x ∈ plate easel) (hq : q ∈ controlSet) :
    ∀ᶠ y in 𝓝 x, polarChart.Fits (cloth q) 0 y := by
  have hs := h.space x hx
  have hc := action_near hs.good (hs.valid q hq)
  have ht : ContinuousAt (fun y => (y, cloth q y)) x :=
    continuousAt_id.prodMk hc.self_of_nhds.continuousAt
  filter_upwards [hc,
    ht.eventually (Theory.near_open (hs.near q hq) (source hx)),
    (plate_near hx easel_open).eventually_nhds] with y hc hn hp
  exact ⟨hp.self_of_nhds.1, hc, contDiffAt_const, hn,
    hp.mono fun _ hs hz => h.symmetry (hs.2 hz) hq,
    hp.mono fun _ hs hz => h.euler (hs.2 hz.le) hq hz⟩

lemma fits (hx : x ∈ plate easel) (hq : q ∈ controlSet) :
    polarChart.Fits (cloth q) 0 x :=
  (h.fits_near hx hq).self_of_nhds

lemma edge (hx : x ∈ plate easel) (hq : q ∈ controlSet) (hz : polarChart.z x = 0) :
    Edge (ESU.exp x) (polarChart.rep (cloth q) (ESU.exp x) - pump (ESU.exp x)) := by
  obtain ⟨_, hy⟩ := (h.space x hx).yard
  rw [(h.space x hx).pump_eq]
  refine ((h.fits hx hq).seat.wall hy.seat hz ?_).1
  filter_upwards [plate_near hx easel_open] with y hy hz
  have hh := hy.2 hz.ge
  exact (h.space y hh).wall ((shore hh).mp hz) q hq

lemma falls [Quantitative] (hx : x ∈ plate easel) (hq : q ∈ controlSet) :
    TendsCAt ∞ (𝓝[controlSet] q) (fun s => polarChart.repIn (cloth s))
      (polarChart.repIn (cloth q)) x := by
  apply Quantitative.tends (h.fits hx hq) ((h.space x hx).tends q hq)
  have ha : ∀ᶠ t in 𝓝[controlSet] q, t ∈ controlSet := self_mem_nhdsWithin
  exact (ha.prod_mk (plate_near hx easel_open)).mono fun _ hz he =>
    ⟨_, (h.fits (hz.2.2 he) hz.1).seat⟩

end Room

/-- The slab used for the final grade. -/
def cut : Window := ⟨plate fabric, fun _ => source⟩

end

/-- Smooth extensions of the lift and coordinate map. -/
structure Bolt where
  k : Control → ESU → Phase
  hatch : ESU → V 4

variable {b : Bolt}

section
variable [UIdx]

structure Grade (b : Bolt) : Prop extends Room where
  clear : ∀ q ∈ controlSet, Clear (b.k q)
  at_k : ∀ q ∈ controlSet, ∀ x ∈ plate fabric,
    b.k q =ᶠ[𝓝 (ESU.exp x)] polarChart.rep (cloth q)
  smooth : Cm ESU ∞ b.hatch
  at_hatch : ∀ x ∈ plate fabric, read b.hatch =ᶠ[𝓝 x] stand.map

namespace Room
variable (h : Room)
include h

lemma hatch :
    ∃ f, Cm ESU ∞ f ∧ ∀ x ∈ plate fabric, read f =ᶠ[𝓝 x] stand.map := by
  obtain ⟨f, hf, hf'⟩ := global_cm
    (compactISlab (I := fabric) isCompact_Icc) (g := stand.map ∘ ESU.log) (by
      intro p hp
      have hsrc := halfSrc hp.2
      have hg := (h.space _ (plate_mono easel_fabric (mapsLog hp))).good
      filter_upwards [(ESU.logChart.continuousAt hsrc).eventually hg.near_map,
        ESU.logChart.open_source.mem_nhds hsrc] with p hm hp
      exact (ESU.cdAt_log hp).cmAt.postcomp hm)
  refine ⟨f, hf, fun x hx => ?_⟩
  filter_upwards [tendsExp.eventually (hf' _ (mapsExp hx)),
    ESU.logChart.open_target.mem_nhds (source hx)] with y hy hs
  exact hy.trans (congrArg stand.map (ESU.log_exp hs))

variable [Gauge.API] [Theory]

lemma single {q : Control} (hq : q ∈ controlSet) :
    ∃ f, Clear f ∧ ∀ x ∈ plate fabric, f =ᶠ[𝓝 (ESU.exp x)] polarChart.rep (cloth q) := by
  obtain ⟨f, hf, hf'⟩ := global_clear
    (compactISlab (I := fabric) isCompact_Icc) h.pump_clear
    (g := polarChart.rep (cloth q)) (by
      intro p hp
      have hsrc := halfSrc hp.2
      have fit := h.fits_near (plate_mono easel_fabric (mapsLog hp)) hq
      filter_upwards [(ESU.logChart.continuousAt hsrc).eventually fit,
        ESU.logChart.open_source.mem_nhds hsrc] with p hy hp
      rw [← ESU.exp_log hp]
      exact ⟨Theory.cmAt_rep hy, hy.output.good, hy.output.c_zero⟩)
  exact ⟨f, hf, fun _ hx => hf' _ (mapsExp hx)⟩

lemma extensions : ∃ b, Grade b := by
  classical
  obtain ⟨f, hf, he⟩ := h.hatch
  choose! k hc hk using fun (q : Control) (hq : q ∈ controlSet) => h.single hq
  exact ⟨⟨k, f⟩, h, hc, hk, hf, he⟩

end Room

namespace Grade

variable (h : Grade b) {x : V 4} {q : Control}
include h
variable [Gauge.API] [Theory]

lemma weft [Quantitative] : Weft controlSet cut b.k :=
  .mk' (fun _ hq => (h.clear _ hq).cm) (fun q => polarChart.repIn (cloth q))
    fun q hq x hx =>
      ⟨(h.at_k q hq x hx).comp_tendsto tendsExp,
        h.falls (plate_mono easel_fabric hx) hq⟩

lemma cut_fits (hx : x ∈ plate fabric) (hq : q ∈ controlSet) :
    polarChart.Fits (cloth q) 0 x :=
  h.fits (plate_mono easel_fabric hx) hq

lemma vacuum (hx : x ∈ plate fabric) (hq : q ∈ controlSet) :
    residual (b.k q) (ESU.exp x) = 0 := by
  rw [residual_germ (h.at_k q hq x hx)]
  exact (h.cut_fits hx hq).seat.residual_zero (high hx) rfl

variable [Atlas]

lemma edge_k (hx : x ∈ plate fabric) (hq : q ∈ controlSet) (hz : ESU.z (ESU.exp x) = 0) :
    Edge (ESU.exp x) (b.k q (ESU.exp x) - pump (ESU.exp x)) := by
  rw [(h.at_k q hq x hx).self_of_nhds]
  exact h.edge (plate_mono easel_fabric hx) hq ((polarChart.at_showP (source hx)).z.trans hz)

omit [Atlas] in
lemma metric (hx : x ∈ plate fabric) (hq : q ∈ controlSet) :
    (b.k q (ESU.exp x)).metric = pull (cloth q x) (fr x) := by
  rw [(h.at_k q hq x hx).self_of_nhds, fr_eq]
  exact ((h.cut_fits hx hq).output.metric (high hx)).trans
    (congrArg (fun y => pull (cloth q y) _) (halfLE hx))

omit [Atlas] [Gauge.API] [Theory] in
lemma matrix_hatch (hx : x ∈ plate fabric) :
    (Matrix.of fun i j => Ederiv j b.hatch (ESU.exp x) i) =
      jacmat stand.map x * fr x := by
  ext i j
  have he := frame_read ((h.smooth _).of_le (by decide)) (source hx) j
  rw [(h.at_hatch _ hx).fderiv_eq, ←jacmat_mulVec] at he
  exact congr_fun he i

lemma dock (hx : x ∈ plate fabric) (hq : q ∈ controlSet) :
    let p := ESU.exp x
    b.hatch p ∈ Launch.deck ∧
    (factor 1 (b.hatch p) = 0 ↔ ESU.z p = 0) ∧
    (ESU.z p = 0 → Canvas.mark 1 (b.hatch p) = Yard.mark (ESU.stereo p)) ∧
    (ESU.z p ^ 2)⁻¹ • (b.k q p).metric =
      pull (phys 1 (launch q) (b.hatch p))
        (Matrix.of fun i j => Ederiv j b.hatch p i) := by
  have hz : polarChart.z x = ESU.z (ESU.exp x) :=
    (polarChart.at_showP (source hx)).z
  have hs := h.space _ (plate_mono easel_fabric hx)
  dsimp only
  rw [show b.hatch (ESU.exp x) = _ from (h.at_hatch _ hx).self_of_nhds,
    ←hz, h.matrix_hatch hx, h.metric hx hq]
  refine ⟨hs.enter, ?_, fun e => hs.mark ((shore hx).mp e), ?_⟩
  · change _ ↔ factor 1 x = _
    rw [hs.good.factor_eq, mul_eq_zero, or_iff_right hs.good.pos.ne']
  change _ • turn _ _ = _
  rw [← map_smul]
  change pull (phys 1 (stand.act (launch q)) x) _ = _
  rw [Gauge.API.phys_act hs.good]
  simp only [Coord.pullback, pull, Matrix.transpose_mul, Matrix.mul_assoc]

end Grade
end

/-! ## Calling in the launch hypotheses -/

variable [Arenas] [Motives] [StandsAPI] [DeckBase] [Sparse]

omit [Stage] [Motives] in
private lemma Sample.wall {x : Hy (V 4)} (h : Sample x) :
    Ev (ρ x = π/2 → ∀ q ∈ controlSet,
      polarChart.matchWall x (cloth q x) (Yard.polar Yard.g x)) := by
  filter_upwards [h.enter, h.tube, DeckBase.normalized, StandsAPI.induces] with i he ht hn hi
  exact fun hh q hq v w hv hw =>
    hi x ht hh _ (hn q hq _ he) v w (wall_tangent hh hv) (wall_tangent hh hw)

variable [DeckPrice] [LightBase] [Match] [Canvas.EmptyAPI] [Gauge.API] [Quantitative]

omit [DeckBase] in
private lemma Sample.near {x : Hy (V 4)} (h : Sample x) :
    Ev (∀ q ∈ controlSet, polarChart.Near x (cloth q x)) := by
  obtain ⟨δ, hδ, hc⟩ := Quantitative.near_uniform polarChart
  refine ev_forall.mpr fun q => ev_imp.mpr fun hq => ?_
  have hs : Ev (‖cloth q x - polarChart.bg x‖ ≤ δ) := by
    price [h.core_value hq, hδ, dew_tiny]
  exact (h.mem.and hs).mono fun z => hc (stripe z.1) z.2

lemma Sample.space {x : Hy (V 4)} (h : Sample x) : Ev (Space x) := by
  filter_upwards [h.enter, h.good, h.tube, StandsAPI.mark,
    DeckBase.valid, h.wall, DeckBase.tends, h.near,
    h.yard_fit, h.yard_canonical] with i he hg ht hm hv hw hd hn hy hp
  exact ⟨he, hg, hm x ht, fun q hq => hv q hq _ he, hw,
    fun q hq => action_tends hg (hd q hq _ he), hn, hy, hp⟩

/-- Graded smooth extensions for all launch pulses. -/
theorem exists_bolt [StageOK] [Theory] : ∃ b : Hy Bolt, Ev (Grade b) := by
  have h : Ev (∀ x ∈ plate easel, Space x) :=
    ev_forall.mpr fun _ => ev_imp.mpr Sample.space
  let : Nonempty Bolt := ⟨⟨0, 0⟩⟩
  exact ev_exists.mp ((StageOK.background.and h).mono fun z =>
    Room.extensions ⟨⟨⟨z.1.smooth, z.1.good⟩, z.1.c_zero⟩, z.2⟩)

end

/-! ## Using ordinary lift costs -/

section

variable {x y : Hy (V 4)}

def Check (x y : Hy (V 4)) : Prop :=
  Ev (y ∈ polarChart.checks x)

lemma Check.self (x : Hy (V 4)) : Check x x := Ev.of_forall (.inl rfl)

lemma Check.uniform {c : Budget} {A : Hy ℝ} {f : Hy (V 4 → ℝ)}
    (h : ∀ y : Hy (V 4), Check x y → f y ≲[c] A) :
    ∃ B : Hy ℝ, B ≲[c] A ∧ Ev (∀ y ∈ polarChart.checks x, f y ≤ B) := by
  obtain ⟨C, hC, _, hu⟩ := c.uniform (· ∈ polarChart.checks x) f (fun _ => A) h
  exact ⟨C * |A|, by aprice [c.bound_one.mpr hC],
    hu.mono fun g y hy => (le_abs_self _).trans (g y hy)⟩

lemma check_order {x y : V 4} {I} (hx : x ∈ plate I) (hy : y ∈ polarChart.checks x) :
    y ∈ plate I ∧ polarChart.z y ≤ polarChart.z x := by
  rcases hy with he|⟨_, hd, ht, hz⟩
  · rw [he]
    exact ⟨hx, le_rfl⟩
  rw [uIcc_of_ge (high hx)] at hz
  exact ⟨physical hd (by rw [ht]; exact hx.1) hz.1, hz.2⟩

lemma Check.fake {x : Hy (V 4)} (hy : Check x y)
    (hx : Ev (1/2 < polarChart.z x)) : Ev (y = x) :=
  (hx.and hy).mono fun z => z.2.resolve_right fun w => by
    linarith only [z.1, (abs_lt.mp w.1).2]

variable [Request] [Design] [Scene]

lemma Sample.check (h : Sample x) (hy : Check x y) : Sample y :=
  (h.mem.and hy).mono fun z => (check_order z.1 z.2).1

section
variable [Stands] [Arenas] [Wave.Puffer] [Yard] [StandsAPI] [Sparse]

lemma Sample.top (h : Sample x) (hn : NearCore x) :
    Ev (1/2 < polarChart.z x) :=
  ((h.tiny_core hn).and (show Ev (3*r0 < 1) by price [])).mono fun z => by
    rw [altitude]
    have hs : ρ x ^ 2 < 1 := pow_lt_one₀ (rad_nonneg _) (z.1.trans_lt z.2) (by decide)
    exact lt_of_lt_of_le (by linarith only [hs]) Real.one_sub_sq_div_two_le_cos

lemma Sample.check_off (h : Sample x) (hx : Off x) (hy : Check x y) : Off y := by
  by_contra h'
  have ht := (h.check hy).top (core_of_not_off h')
  have he := hy.fake (((h.mem.and hy).and ht).mono fun z =>
    z.2.trans_le (check_order z.1.1 z.1.2).2)
  exact h' ((he.and hx).mono fun z => by beta_reduce; rw [z.1]; exact z.2)

lemma Sample.check_near (h : Sample x) (hx : NearCore x) (hy : Check x y) : NearCore y :=
  ((hy.fake (h.top hx)).and hx).mono fun z => by beta_reduce; rw [z.1]; exact z.2

end

/-- Ordinary control, including the check points to the wall. -/
structure Tender (x : Hy (V 4)) (g : Hy FabricMetric) : Prop where
  at_check (y : Hy (V 4)) : Check x y →
    Ev (∃ r, polarChart.Fits g r y) ∧ AllJetAt coin dew (g - polarChart.bg) y

variable {g t : Hy FabricMetric} {c : Budget} {A : Hy ℝ}

lemma Sample.tender (h : Sample x)
    (hg : ∀ y : Hy (V 4), Sample y →
      Ev (∃ r, polarChart.Fits g r y) ∧ AllJetAt coin dew (g - polarChart.bg) y) :
    Tender x g :=
  ⟨fun y hy => hg y (h.check hy)⟩

lemma Tender.smooth [Theory] (h : Tender x g) :
    Ev (ContDiffAt ℝ ∞ (polarChart.repIn g) x) :=
  (h.at_check _ (.self _)).1.mono fun ⟨_, hy⟩ => cd_read (Theory.cmAt_rep hy)

variable [Sparse]

lemma Tender.small (h : Tender x g) (k : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    Ev (polarChart.Small k δ g x) := by
  refine ev_forall.mpr fun y => ev_imp.mpr fun hy => ?_
  obtain ⟨h₁, h₂⟩ := h.at_check y hy
  exact h₁.and (by price [(h₂ (k+5)).bound, hδ, dew_tiny])

variable [Theory] [Quantitative]

lemma Sample.price_lift (h : Sample x) (hg : Tender x g) (ht : Tender x t)
    (fee : ∀ y : Hy (V 4), Check x y → AllJetAt c A (g - t) y) :
    AllJetAt c A (polarChart.repIn g - polarChart.repIn t) x := by
  intro k
  obtain ⟨δ, C, hδ, _, hc⟩ := Quantitative.costs polarChart k
  obtain ⟨B, hB, hb⟩ := Check.uniform fun y hy => (fee y hy (k+5)).bound
  refine .of_bound (show C * B ≲[c] A by aprice [hB]) ?_
  filter_upwards [h.mem, hg.smooth, ht.smooth, hg.small k hδ, ht.small k hδ, hb]
    with i hx hg ht hs hs' hb
  exact ⟨(hg.sub ht).of_le kInf, hc.sub (stripe hx) hs hs' hb⟩

lemma Sample.price_rem (h : Sample x) (hg : Tender x g) (ht : Tender x t)
    {l n : Hy FabricMetric} {D : Hy ℝ}
    (pencils : ∀ y : Hy (V 4), Check x y →
      Ev ((∃ r, polarChart.Pencil polarChart.bg l r y) ∧
        (∃ r, polarChart.Pencil polarChart.bg n r y)))
    (light_fee : ∀ y : Hy (V 4), Check x y → AllJetAt coin D (l - n) y)
    (fee : ∀ y : Hy (V 4), Check x y → AllJetAt coin A (g - t - (l - n)) y)
    (hd : D * dew ≲[coin] A) :
    AllJetAt coin A (polarChart.repIn g - polarChart.repIn t -
      (polarChart.linIn polarChart.bg l - polarChart.linIn polarChart.bg n)) x := by
  intro k
  obtain ⟨δ, C, hδ, _, hc⟩ := Quantitative.costs polarChart k
  obtain ⟨B, hB, hb⟩ := Check.uniform
    (f := fun y => jnorm (k+5) (g - t - (l - n)) y +
      jnorm (k+5) (l - n) y * (jnorm (k+5) (g - polarChart.bg) y +
        jnorm (k+5) (t - polarChart.bg) y)) fun y hy =>
    (fee y hy (k+5)).bound.add
      (((light_fee y hy (k+5)).bound.mul
        (((hg.at_check y hy).2 (k+5)).bound.add
          ((ht.at_check y hy).2 (k+5)).bound)).trans hd)
  have hp : Ev (∀ y ∈ polarChart.checks x,
      (∃ r, polarChart.Pencil polarChart.bg l r y) ∧
      (∃ r, polarChart.Pencil polarChart.bg n r y)) :=
    ev_forall.mpr fun y => ev_imp.mpr (pencils y)
  refine .of_bound (show C * B ≲[coin] A by aprice [hB]) ?_
  filter_upwards [h.mem, hg.smooth, ht.smooth, hg.small k hδ, ht.small k hδ, hb, hp]
    with i hx hg ht hs hs' hb hp
  obtain ⟨⟨_, hl⟩, ⟨_, hn⟩⟩ := hp x (.inl rfl)
  exact ⟨((hg.sub ht).sub ((cd_read (Theory.cmAt_lin hl)).sub
      (cd_read (Theory.cmAt_lin hn)))).of_le kInf,
    hc.remainder_pair (stripe hx) hs hs'
      (fun y hy => (hp y hy).1) (fun y hy => (hp y hy).2) hb⟩

end

attribute [local price_def] dew crest

/-! ## Ordinary estimates -/

def even (f : ESU → Phase) : ESU → Phase :=
  (2:ℝ)⁻¹ • (f + pullPhase .inversion f)

private lemma pull_lin {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {T : S3 → E → E} (h : ∀ q, IsLinearMap ℝ (T q)) :
    IsLinearMap ℝ (Reflection.inversion.pull T) :=
  ⟨fun _ _ => funext fun p => (h p.2).map_add .., fun _ _ => funext fun p => (h p.2).map_smul ..⟩

section
variable [ReflectionAPI]

lemma pull_linear : IsLinearMap ℝ (pullPhase .inversion) :=
  pull_lin (ReflectionAPI.viaPhase_unit _).lin

lemma pull_even (f : ESU → Phase) : pullPhase .inversion (even f) = even f := by
  have hi : pullPhase .inversion (pullPhase .inversion f) = f :=
    ReflectionAPI.pull_inv (ReflectionAPI.viaPhase_unit .inversion).toTurns _ _
  rw [even, pull_linear.map_smul, pull_linear.map_add, hi, add_comm _ f]

lemma even_cm {f : ESU → Phase} {p} (hf : CmAt ESU ∞ f p)
    (hf' : CmAt ESU ∞ f (Reflection.inversion.map p)) :
    CmAt ESU ∞ (even f) p :=
  (cmAt_const (y := (2:ℝ)⁻¹)).smul (hf.add (ReflectionAPI.pull_smooth le_rfl
    (ReflectionAPI.viaPhase_unit .inversion).toTurns _ hf'))

end

section
variable [Request] [Design] [Scene] [Dial] [Fleet] [Stage]
  [Wave.Puffer] [Yard] [Decks] [Stands] [Motives]

def Bolt.candy [UIdx] (b : Bolt) (q : Control) : ESU → Phase :=
  b.k (erase q) - linLight (Launch.amp q)

/-- Even correction in parity calibration. -/
def Bolt.even [UIdx] (b : Bolt) (q : Control) : ESU → Phase :=
  Fitting.even (b.candy q) - pump

def OnCut (x : Hy (V 4)) : Prop :=
  Ev (x ∈ plate fabric)

variable [Voyage]

/-- Working situation: graded bolt, admissible control, reading on the fabric. -/
structure Eye (b : Hy Bolt) (q : Hy Control) (x : Hy (V 4)) : Prop where
  grade : Ev (Grade b)
  playing : Playing q
  at_cut : OnCut x

variable {b : Hy Bolt} {q : Hy Control} {x : Hy (V 4)}

section
omit [Motives]

lemma Eye.eraseEye (h : Eye b q x) : Eye b (erase q) x :=
  ⟨h.grade, h.playing.half, h.at_cut⟩

lemma Eye.look (h : Eye b q x) {y : Hy (V 4)} (hy : OnCut y) : Eye b q y :=
  ⟨h.grade, h.playing, hy⟩

lemma Eye.sample (h : Eye b q x) : Sample x :=
  Fitting.sample h.at_cut

lemma Eye.mem (h : Eye b q x) : Ev (x ∈ plate fabric) := h.at_cut

lemma Eye.clear (h : Eye b q x) : Ev (Clear (b.k q)) :=
  (h.grade.and h.playing.mem).mono fun z => z.1.clear q z.2

lemma Eye.forallCut (h : Eye b q x) {P : Hy (V 4 → Prop)}
    (he : ∀ y : Hy (V 4), Eye b q y → Ev (P y)) :
    Ev (∀ y ∈ plate fabric, P y) :=
  ev_forall.mpr fun y => ev_imp.mpr fun hy => he y (h.look hy)

lemma Eye.touch (h : Eye b q x)
    {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {c : Budget} {A : Hy ℝ} {f : Hy (ESU → F)} {g : Hy (V 4 → F)}
    (hf : Ev (CmAt ESU ∞ f (ESU.exp x))) (hg : AllJetAt c A g x)
    (he : ∀ y : Hy (V 4), Eye b q y → Ev (f (ESU.exp y) = g y)) :
    AllJetAt c A (read f) x :=
  hg.fitTouch (fun _ => hf.mono fun h => (cd_read h).of_le kInf)
    ((h.mem.and (h.forallCut he)).mono fun z =>
      freqPlate (time_mono (by norm_num)) z.1 (.of_forall z.2))

lemma Eye.at_k (h : Eye b q x) :
    Ev (read (b.k q) =ᶠ[𝓝 x] polarChart.repIn (cloth q)) :=
  ((h.grade.and h.playing.mem).and h.mem).mono fun z =>
    (z.1.1.at_k q z.1.2 x z.2).comp_tendsto tendsExp

end

-- Fixed working assumptions in these internal lemmas.

set_option linter.unusedSectionVars false

variable [Sparse] [StageOK] [Match] [Arenas] [StandsAPI]
  [Atlas] [Theory] [Quantitative]
  [LightBase] [WC.LightEuler] [DeckPrice] [Gauge.API] [Canvas.EmptyAPI]
  [ReflectionAPI]

namespace Sample
variable (h : Sample x)
include h

lemma tender_yard : Tender x (Yard.polar Yard.g) :=
  h.tender fun _ hy => ⟨hy.yard_fit, hy.yard_fee⟩

lemma in_fits (hr : Ev Room) (hq : Playing q) :
    Ev (polarChart.Fits (cloth q) 0 x) :=
  ((hr.and h.mem).and hq.mem).mono fun z => z.1.1.fits z.1.2 z.2

lemma pencil (q : Hy Control) :
    Ev (∃ r, polarChart.Pencil polarChart.bg (nib q) r x) := by
  filter_upwards [h.mem, deck_time h.deck, WC.LightEuler.euler] with i hx ht he
  obtain ⟨r, hr⟩ := he (Launch.amp q)
  exact ⟨_, (hr x (ht.trans (by linarith only [r0_pos])) hx.2).1.self_of_nhds⟩

lemma nib_twist (q : Hy Control) :
    Ev ((∃ r, polarChart.Pencil polarChart.bg (turnBack (nib q)) r x) ∧
      polarChart.linIn polarChart.bg (turnBack (nib q)) x =
        pullPhase .inversion (linLight (Launch.amp q)) (ESU.exp x)) := by
  filter_upwards [h.flip.pencil q, h.mem] with i hp hx
  obtain ⟨r, hp⟩ := hp
  have hn : polarChart.Near x (Skin.twisted polarChart.bg x) := by
    rw [Atlas.twisted_bg]
    exact Theory.near_bg _ (source hx)
  have ha := Theory.pencil_twisted hp hn
  have hb := Theory.lin_twisted hp hn
  rw [Atlas.twisted_bg] at ha hb
  exact ⟨⟨_, ha⟩, hb⟩

lemma tender_erased (hr : Ev Room) (hq : Playing q) :
    Tender x (cloth (erase q)) :=
  h.tender fun _ hy => ⟨(hy.in_fits hr hq.half).mono fun h => ⟨_, h⟩, hy.pale hq⟩

lemma tender_off (hr : Ev Room) (hq : Playing q) (hoff : Off x) :
    Tender x (cloth q) :=
  ⟨fun _ hy => ⟨((h.check hy).in_fits hr hq).mono fun h => ⟨_, h⟩,
    (h.check hy).full_fee hq (h.check_off hoff hy)⟩⟩

variable (hr : Ev Room) (hq : Playing q)

include hq in
lemma pale_back :
    AllJetAt coin dew (turnBack (cloth (erase q)) - polarChart.bg) x :=
  (flip_fee h.here (h.flip.pale hq)).fitAll fun _ => by
    rw [turnBack_sub, show turnBack polarChart.bg = _ from Atlas.twisted_bg _]

include hr hq

lemma twist :
    Ev ((∃ r, polarChart.Fits (turnBack (cloth (erase q))) r x) ∧
      polarChart.repIn (turnBack (cloth (erase q))) x =
        pullPhase .inversion (polarChart.rep (cloth (erase q))) (ESU.exp x)) := by
  obtain ⟨δ, hδ, hn⟩ := Quantitative.near_uniform polarChart
  have hb : Ev (‖(turnBack (cloth (erase q)) - polarChart.bg) x‖ ≤ δ) := by
    price [(h.pale_back hq).val, dew_tiny, hδ]
  filter_upwards [h.mem, hb, h.flip.in_fits hr hq.half] with i hx hb hf
  exact ⟨⟨_, Theory.fits_twisted hf (hn (stripe hx) hb)⟩,
    Theory.rep_twisted hf.seat (hn (stripe hx) hb)⟩

lemma tender_back : Tender x (turnBack (cloth (erase q))) :=
  h.tender fun _ hy => ⟨(hy.twist hr hq).left, hy.pale_back hq⟩

lemma rem :
    AllJetAt coin (slack q)
      (polarChart.repIn (cloth (erase q)) - polarChart.repIn (turnBack (cloth (erase q))) -
       (read (linLight (Launch.amp q)) - polarChart.linIn polarChart.bg (turnBack (nib q)))) x :=
  h.price_rem (h.tender_erased hr hq) (h.tender_back hr hq) (l := nib q)
    (fun _ hy => ((h.check hy).pencil q).and ((h.check hy).nib_twist q).left)
    (fun _ hy => ((h.check hy).nib_fee q).sub
      (flip_fee (h.check hy).here ((h.check hy).flip.nib_fee q)))
    (fun _ hy => (h.check hy).odd_fee hq) (by price [slack_prices q])

omit hr hq in
lemma bright_cm (q : Hy Control) :
    Ev (CmAt ESU ∞ (linLight (Launch.amp q)) (ESU.exp x)) :=
  (h.pencil q).mono fun ⟨_, hp⟩ => Theory.cmAt_lin hp

end Sample

namespace Eye
variable (h : Eye b q x)
include h

lemma room : Ev Room := h.grade.mono fun h => h.toRoom

lemma twist_k :
    Ev (pullPhase .inversion (b.k (erase q)) (ESU.exp x) =
      polarChart.repIn (turnBack (cloth (erase q))) x) := by
  have he : OnCut (Yard.flip x) := h.mem.mono fun h => flip_plate h
  filter_upwards [h.mem, (h.eraseEye.look he).at_k, (h.sample.twist h.room h.playing).right]
    with i hx hk ht
  rw [ht]
  have hm : Reflection.inversion.map (ESU.exp x) = ESU.exp (Yard.flip x) :=
    (polarChart.at_showP (source hx)).twisted.symm
  unfold pullPhase Reflection.pull
  rw [hm]
  exact congrArg (viaPhase _ _) hk.self_of_nhds

lemma candy_cm : Ev (CmAt ESU ∞ (b.candy q) (ESU.exp x)) :=
  (h.eraseEye.clear.and (h.sample.bright_cm q)).mono fun z => (z.1.cm _).sub z.2

lemma stripes :
    AllJetAt coin (slack q) (read (b.candy q - pullPhase .inversion (b.candy q))) x := by
  refine h.touch ?_ (h.sample.rem h.room h.playing) (fun y hy => ?_)
  · have he : OnCut (Yard.flip x) := h.mem.mono fun h => flip_plate h
    filter_upwards [h.mem, h.candy_cm, (h.look he).candy_cm] with i hx ha hb
    have hm : Reflection.inversion.map (ESU.exp x) = ESU.exp (Yard.flip x) :=
      (polarChart.at_showP (source hx)).twisted.symm
    exact ha.sub (ReflectionAPI.pull_smooth le_rfl
      (ReflectionAPI.viaPhase_unit _).toTurns _ (hm.symm ▸ hb))
  · filter_upwards [hy.twist_k, (hy.sample.nib_twist q).right, hy.eraseEye.at_k]
      with i hk hn he
    have he' : b.k (erase q) (ESU.exp y) = _ := he.self_of_nhds
    simp only [Bolt.candy, pull_linear.map_sub, Pi.sub_apply, read, Function.comp_apply,
      hk, hn, he']
    abel

lemma erase_parity :
    AllJetAt coin (slack q)
      (read (b.k (erase q) - pump - linLight (Launch.amp q) - b.even q)) x :=
  ((h.stripes.const_smul (c := (2:ℝ)⁻¹) (.const _)).mono
    (by simp only [one_mul]; exact .refl _)).fitAll fun _ => by
      simp only [read, Bolt.even, even, Bolt.candy, Function.comp_apply, Pi.sub_apply,
        Pi.add_apply, Pi.smul_apply]
      module

omit h in
lemma even_invariant (b : Hy Bolt) (q : Hy Control) :
    Ev (pullPhase .inversion (b.even q) = b.even q) :=
  StageOK.background.mono fun h => by
    rw [Bolt.even, pull_linear.map_sub, pull_even, h.inversion]

omit h in
lemma even_near [LightLift] (hg : Ev (Grade b)) (hq : Playing q) :
    Ev (∀ p ∈ lightSlab, ∀ᶠ t in 𝓝 p, CmAt ESU ∞ (b.even q) t) := by
  filter_upwards [hg, hq.half.mem, LightLift.smooth] with i hg he hs p hp
  have hc := (hg.clear _ he).cm
  have hr : Reflection.inversion.map p ∈ lightSlab :=
    ⟨show 0 ≤ ESU.z _ by rw [ReflectionAPI.map_z, connSign, one_mul]; exact hp.1, hp.2⟩
  filter_upwards [hs (Launch.amp q) p hp,
    ((ReflectionAPI.map_smooth _ p).continuousAt.eventually (hs (Launch.amp q) _ hr))]
    with t ht ht'
  exact (even_cm (f := b.candy q) ((hc _).sub ht) ((hc _).sub ht')).sub (hg.pump_clear.cm _)

/-- Erased versus pump. -/
lemma erase_k : AllJetAt rope m (read (b.k (erase q) - pump)) x :=
  h.touch ((h.eraseEye.clear.and h.room).mono fun z =>
    (z.1.cm _).sub (z.2.pump_clear.cm _))
    (h.sample.price_lift (h.sample.tender_erased h.room h.playing)
      h.sample.tender_yard (fun _ hy => (h.sample.check hy).erased h.playing))
    (fun _ hy =>
      (hy.eraseEye.at_k.and hy.sample.yard_canonical).mono fun z =>
        congrArg₂ (· - ·) z.1.self_of_nhds z.2)

lemma erase_cheap : AllJetAt coin 1 (read (b.k (erase q))) x :=
  ((pump_price h.sample.here).mono (by price [])).fitAfter (h.erase_k.fitCash (by
    price [MPay, mSmall]))

private lemma through {A : Hy ℝ} (ho : Off x)
    (hf : ∀ y : Hy (V 4), Check x y →
      AllJetAt coin A (cloth q - cloth (erase q)) y) :
    AllJetAt coin A (read (b.k q - b.k (erase q))) x :=
  (h.sample.price_lift (h.sample.tender_off h.room h.playing ho)
    (h.sample.tender_erased h.room h.playing) hf).congr
      ((h.at_k.and h.eraseEye.at_k).mono fun z => z.1.sub z.2)

lemma off_k (ho : Off x) :
    AllJetAt coin (slack q) (read (b.k q - b.k (erase q))) x :=
  h.through ho fun _ hy =>
    (h.sample.check hy).delta_off h.playing (h.sample.check_off ho hy)

lemma collar_k (ho : Off x) (hn : NearCore x) :
    AllJetAt coin m (read (b.k q - b.k (erase q))) x :=
  h.through ho fun _ hy => (h.sample.check hy).delta_collar h.playing
    (h.sample.check_off ho hy) (h.sample.check_near hn hy)

/-- Free residual price by touching. -/
lemma free {c : Budget} {A : Hy ℝ} {f : Hy (ESU → Phase)}
    (hs : Ev (Sound f))
    (he : Ev (∀ y ∈ plate fabric, residual f (ESU.exp y) = 0)) :
    AllJetAt c A (read (residual f)) x :=
  h.touch (hs.mono fun z => residual_cm z.cm _) AllJetAt.zero
    (fun _ hy => (he.and hy.mem).mono fun z => z.1 _ z.2)

lemma free_k {c : Budget} {A : Hy ℝ} :
    AllJetAt c A (read (residual (b.k q))) x :=
  h.free (h.clear.mono fun h => h.toSound)
    ((h.grade.and h.playing.mem).mono fun z _ hy => z.1.vacuum hy z.2)

end Eye
end

/-! ## Conormal estimate for the solder and connection in the core ring

Use as inputs to a fixed smooth map
`(x, g, width, width * dg)`. In particular, when comparing lifts
we needn't multiply an unbounded gradient by a coefficient error.
-/

section

abbrev Face := V 4 × Mat 4 4 × ℝ × Skin.Grad

def face (w : ℝ) (g : FabricMetric) (x : V 4) : Face :=
  (x, g x, w, w • fderiv ℝ g x)

def coinage (c : Skin.Forms polarChart) (u : Face) : Mat 4 4 × Frm TAlg :=
  (polarChart.solderAt u.1 u.2.1,
    (polarChart.z u.1 ^ 2)⁻¹ •
      (u.2.2.1 • c.conn0 (Skin.foot u.1, u.2.1) +
       c.connD (Skin.foot u.1, u.2.1) u.2.2.2))

def marks (w : ℝ) (p : Phase) :=
  (p.solder, w • p.a)

lemma coinage_eq [Theory] (c : Skin.Forms polarChart) (w : ℝ)
    {g r : FabricMetric} {x : V 4}
    (hg : polarChart.Seat g r x) (hz : polarChart.z x ≠ 0) :
    marks w (polarChart.repIn g x) = coinage c (face w g x) := by
  unfold marks coinage face
  refine Prod.ext hg.output.solder ?_
  dsimp only
  rw [map_smul, ← smul_add, ← c.conn_eq hg, smul_comm (_ ^ 2)⁻¹ w,
    inv_smul_smul₀ (pow_ne_zero _ hz)]
  rfl

lemma foot_cd : ContDiff ℝ ∞ Skin.foot := by
  unfold Skin.foot
  apply contDiff_pi.mpr
  refine Fin.cases ?_ (fun i => ?_)
  · simp only [tx_zero]
    exact contDiff_const
  · simp only [tx_succ, sp]
    fun_prop

private lemma chain {E F G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
    {f : E → F} {g : F → G} {x : E} (hf : ContDiffAt ℝ ∞ f x)
    (hg : ContDiffAt ℝ ∞ g (f x)) : ContDiffAt ℝ ∞ (g ∘ f) x := hg.comp x hf

lemma coinage_cd [Theory] [Atlas] [Quantitative] (c : Skin.Forms polarChart)
    {x : V 4} (hx : x ∈ polarChart.dom) (hz : polarChart.z x ≠ 0) :
    ContDiffAt ℝ ∞ (coinage c) (x, polarChart.bg x, 0, 0) := by
  have hg := Theory.near_bg polarChart hx
  have hg' : polarChart.Near (Skin.foot x) (polarChart.bg x) := by
    rw [(Quantitative.stationary polarChart hx).1]
    exact hg
  have hj : ContDiffAt ℝ ∞ (@id Face) (x, polarChart.bg x, 0, 0) := contDiffAt_id
  have hp := (foot_cd.contDiffAt.comp _ hj.fst).prodMk hj.snd.fst
  have hd := polarChart.foot_mem hx
  exact (chain (hj.fst.prodMk hj.snd.fst) (polarChart.cd_solder hx hg)).prodMk
    ((((polarChart.cd_z.contDiffAt.comp _ hj.fst).pow _).inv (pow_ne_zero _ hz)).smul
      ((hj.snd.snd.fst.smul (chain hp (c.cd_conn0 hd hg'))).add
        ((chain hp (c.cd_connD hd hg')).clm_apply hj.snd.snd.snd)))

section
variable {F G : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]
  {c : Budget} {k : ℕ} {a : Hy (V 4 → ℝ)} {x : Hy (V 4)}
  {l w A : Hy ℝ}

lemma tight_chain [CompleteSpace G] {f g : Hy (V 4 → F)} {t : F → G} {y : F}
    (hx : Spot c a l w x)
    (hd : Tight c k a l w x A (f - g)) (hg : Tight c k a l w x 1 g)
    (hy : Ultra.Near (𝓝 y) (g x))
    (ht : ContDiffAt ℝ ∞ t y) (ha : A ≺[c] 1) :
    Tight c k a l w x A (t ∘ f - t ∘ g) := by
  have hy' : Ultra.Near (𝓝 y) (f x) := hy.trans_dist (near_zero_iff.mpr (by
    have hv : ‖f x - g x‖ ≲[c] A := hx.val hd
    simp only [dist_eq_norm_sub']
    aprice [hv, ha]))
  have hf : Tight c k a l w x 1 f :=
    ((hd.mono ha.bound).add hg).congr (.of_forall (Eventually.of_forall fun _ =>
      (sub_add_cancel ..).symm))
  intro _ _ _ X hp
  exact (hd hp).comp_sub_of_near (hf hp) (hg hp) (ht.of_le kInf)
    (hy'.congr (hp.through.mono fun e => congrArg f e.symm))
    (hy.congr (hp.through.mono fun e => congrArg g e.symm))

lemma tight_gradient {f : Hy (V 4 → F)}
    (hx : Spot c a l w x) (hf : Tight c (k+1) a l w x A f) :
    Tight c k a l w x A (w • fderiv ℝ f) := by
  intro _ _ _ _ hp
  exact ((hx.diff hf hp).const_smul (.refl w)).mono (by aprice [hx.pos])

lemma tight_face {g t : Hy FabricMetric} (hx : Spot c a l w x)
    (hg : Ev (ContDiffAt ℝ ∞ g x)) (ht : Ev (ContDiffAt ℝ ∞ t x))
    (hd : Tight c (k+1) a l w x A (g - t)) :
    Tight c k a l w x A (face w g - face w t) := by
  refine (Tight.zero.prodMk ((hx.lower hd k.le_succ).prodMk
    (Tight.zero.prodMk (tight_gradient hx hd)))).congr ?_
  filter_upwards [hg, ht] with i hg ht
  have hi : (1 : ℕ∞ω) ≤ ∞ := by decide
  filter_upwards [(hg.of_le hi).eventually (by decide),
    (ht.of_le hi).eventually (by decide)] with y hg ht
  simp only [face, Pi.sub_apply, Prod.mk_sub_mk, sub_self, Pi.smul_apply,
    fderiv_sub (hg.differentiableAt one_ne_zero) (ht.differentiableAt one_ne_zero), smul_sub]

lemma cheap_face {g : Hy FabricMetric} (hx : Spot c a l w x)
    (hg : AllJetAt c 1 g x) : Tight c k a l w x 1 (face w g) := by
  have hw : ‖w‖ ≲[c] 1 := by aprice [hx.thin, hx.small]
  exact (hx.tight (.id (dishBound hx.here))).prodMk ((hx.tight (hg k)).prodMk
    ((hx.tight (.const hw)).prodMk (tight_gradient hx (hx.tight (hg _)))))

lemma near_face [Atlas] {g : Hy FabricMetric} (hx : Spot c a l w x)
    (hw : l ≺[c] 1) (hz : Ev (1/2 < polarChart.z x))
    (hg : AllJetAt c 1 g x)
    (hn : ‖g x - polarChart.bg x‖ ≺[c] 1) :
    ∃ y ∈ polarChart.dom, polarChart.z y ≠ 0 ∧
      Ultra.Near (𝓝 (y, polarChart.bg y, 0, 0)) (face w g x) := by
  obtain ⟨y, hy, hy'⟩ := near_of_isCompact compactDish hx.here
  have hz' : 1/2 ≤ polarChart.z y :=
    (Ultra.Near.const _).le (hy'.map_nhds polarChart.cd_z.continuous.continuousAt)
      (hz.mono fun e => e.le)
  refine ⟨y, source hy, (lt_of_lt_of_le (by norm_num) hz').ne', hy'.prodMk
    (Ultra.Near.prodMk ?_ (Ultra.Near.prodMk ?_ ?_))⟩
  · apply (hy'.map_nhds polarChart.cd_bg.continuous.continuousAt).trans_dist
    simp only [dist_eq_norm_sub', near_zero_iff]
    aprice [hn]
  · apply near_zero_iff.mpr
    aprice [hx.thin, hw]
  · apply near_nhds_iff.mpr
    simp only [dist_zero_right, norm_smul]
    aprice [hx.thin, hw, hg.fderiv.val]

end
end

section
variable [Request] [Design] [Scene] [Dial] [Fleet] [Stage]
  [Wave.Puffer] [Yard] [Decks] [Stands] [Motives]

variable [Voyage]
variable {b : Hy Bolt} {q : Hy Control} {x : Hy (V 4)}

namespace Eye

-- Fixed working assumptions in these internal lemmas.

set_option linter.unusedSectionVars false

variable [Sparse] [StageOK] [Match] [Arenas] [StandsAPI]
  [Atlas] [Theory] [Quantitative]
  [LightBase] [WC.LightEuler] [DeckPrice] [Gauge.API] [Canvas.EmptyAPI]
  [ReflectionAPI]

variable (h : Eye b q x) {a : Hy (V 4 → ℝ)}
include h

lemma sees : Sight (optic ∘ read b.hatch) x :=
  h.sample.sight h.mem ((h.grade.and h.mem).mono fun z => z.1.at_hatch _ z.2)

lemma minted (c : Skin.Forms polarChart) (w : Hy ℝ) (hn : NearCore x) :
    Ev ((marks w ∘ read (b.k q)) =ᶠ[𝓝 x] coinage c ∘ face w (cloth q)) := by
  filter_upwards [h.at_k, h.sample.in_fits h.room h.playing,
    h.sample.top hn] with i hk hf hz
  have hz' : polarChart.z x ≠ 0 := (lt_of_lt_of_le (by norm_num) hz.le).ne'
  filter_upwards [hk, Theory.seat_open hf.seat,
    polarChart.cd_z.continuous.continuousAt.eventually_ne hz'] with y he hs hz
  exact (congrArg (marks w) he).trans (coinage_eq _ _ hs hz)

lemma marks_near (hn : NearCore x) (hs : Sight a x) (k : ℕ) :
    Low coin k a r2 m x m
      (marks (waist a m x) ∘ read (b.k q) - marks (waist a m x) ∘ read (b.k (erase q))) := by
  have ht := hs.cell.spot sharpScales
  have hg := h.sample.pale_one h.playing
  have hn' : ‖cloth (erase q) x - polarChart.bg x‖ ≲[coin] dew :=
    (h.sample.pale h.playing).val
  obtain ⟨y, hy, hz, hf⟩ := near_face ht (by price [r2Fine])
    (h.sample.top hn) hg (by price [hn', dew_tiny])
  obtain ⟨c⟩ := Quantitative.forms polarChart
  have hd := tight_face ht
    ((h.sample.in_fits h.room h.playing).mono fun h => h.smooth)
    ((h.sample.in_fits h.room h.playing.half).mono fun h => h.smooth)
    (h.sample.delta_near h.playing hn hs (k+1))
  exact (tight_chain ht hd (cheap_face ht hg) hf (coinage_cd c hy hz)
    (by price [mSmall, MPay, r2Fine, r2Pay])).congr
      (((h.minted c _ hn).and (h.eraseEye.minted c _ hn)).mono fun z => z.1.sub z.2)

end Eye
end

/-! ## Patching, then locking

`soft` is the smoother phase. Outside the core it's the exact lift;
inside, it's replaced by the erased lift. For actual data, `rich`,
we want our exact lift but with connection part close to the soft one:
lock spin to it (change splitting). This preserves solder, hence
geometric docking, also on-shellness. See `Dye`.
-/

section

def band (t : ℝ) := Real.smoothTransition (t^2 - 1)

lemma band_cd : ContDiff ℝ ∞ band :=
  Real.smoothTransition.contDiff.comp (by fun_prop)

lemma band_zero {t : ℝ} (h : |t| ≤ 1) : band t = 0 := by
  apply Real.smoothTransition.zero_of_nonpos
  have : t^2 ≤ (1:ℝ)^2 := sq_le_sq.mpr (by simpa)
  linarith only [this]

lemma band_one {t : ℝ} (h : 2 ≤ |t|) : band t = 1 := by
  apply Real.smoothTransition.one_of_one_le
  have : (2:ℝ)^2 ≤ t^2 := sq_le_sq.mpr (by simpa)
  linarith only [this]

section
open scoped PolyFamily
variable {c : Patch} {A : Hy ℝ} {f g : Hy (ESU → Phase)}

lemma marks_poly : IsPolyMap (fun z : ℝ × Phase => marks z.1 z.2) := by poly_fam_map

lemma PairPay.marks (h : PairPay c A f g) :
    Pay c A (marks c.w ∘ g - marks c.w ∘ f) :=
  (((PairPay.refl c.width_pay).prod h).poly _ marks_poly).diff

lemma Pay.solder (h : Pay c A (marks c.w ∘ g - marks c.w ∘ f)) :
    Pay c A (Phase.solder ∘ g - Phase.solder ∘ f) :=
  h.fst

def spinPart (a : Frm TAlg) : Frm LorAlg := fun i => (a i).γ

lemma spinPart_linear : IsLinearMap ℝ spinPart := by poly_fam

lemma Pay.for_spin (h : Pay c A (marks c.w ∘ g - marks c.w ∘ f)) :
    Pay c (A/c.w) (spin ∘ g - spin ∘ f) := by
  apply Pay.unscale _ c.sp.pos
  refine (h.snd.linear spinPart_linear).at_all (fun p => ?_)
  change c.w • (spin (g p) - spin (f p)) = spinPart (c.w • (g p).a - c.w • (f p).a)
  rw [← smul_sub, spinPart_linear.map_smul, spinPart_linear.map_sub]
  rfl

end

/-- Smooth cut for changing splitting only well above the wall. -/
def pin1 (t : ℝ) := Real.smoothTransition (4*t-1) / t

lemma pin1_cd : ContDiff ℝ ∞ pin1 := by
  have hc : ContDiff ℝ ∞ (fun t => Real.smoothTransition (4*t-1)) :=
    Real.smoothTransition.contDiff.comp (by fun_prop)
  apply contDiff_iff_contDiffAt.mpr
  intro x
  rcases eq_or_ne x 0 with rfl|h
  · apply (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq
    filter_upwards [gt_mem_nhds (show (0:ℝ) < 1/4 by norm_num)] with t ht
    rw [pin1, Real.smoothTransition.zero_of_nonpos (by linarith only [ht]), zero_div]
  · exact hc.contDiffAt.div contDiffAt_id h

def pin : ESU → ℝ := pin1 ∘ ESU.z

lemma pin_cm : Cm ESU ∞ pin := fun p =>
  (ESU.cm_z p).postcomp pin1_cd.contDiffAt

lemma pin_on {p} (h : 1/2 < ESU.z p) :
    ∀ᶠ q in 𝓝 p, ESU.z q * pin q = 1 := by
  filter_upwards [((ESU.cm_z (k := ∞) p).continuousAt.eventually (lt_mem_nhds h))] with q hq
  have hz : ESU.z q ≠ 0 := by linarith only [hq]
  simp only [pin, Function.comp_apply, pin1,
    Real.smoothTransition.one_of_one_le (show 1 ≤ 4 * ESU.z q - 1 by linarith only [hq]),
    one_div, mul_inv_cancel₀ hz]

lemma dyed_germ {p} {f g : ESU → Phase} (w : ℝ) (e : g =ᶠ[𝓝 p] f) :
    dyed w g =ᶠ[𝓝 p] dyed w f :=
  e.mono fun _ he => congrArg (fun u : Phase => tint w (u.split _)) he

lemma residual_germs {p} {f g : ESU → Phase} (e : g =ᶠ[𝓝 p] f) :
    residual g =ᶠ[𝓝 p] residual f :=
  e.eventually_nhds.mono fun _ => residual_germ

open Adapter
variable [Request] [Design] [Scene] [Dial] [Fleet] [Stage]
  [Wave.Puffer] [Yard] [Decks] [Stands] [Voyage]

section
variable [UIdx]

def Bolt.offset (b : Bolt) (p : ESU) : ℝ :=
  crest⁻¹ * optic (b.hatch p)

def Bolt.band (b : Bolt) : ESU → ℝ :=
  Fitting.band ∘ b.offset

def Bolt.soft (b : Bolt) (q : Control) : ESU → Phase :=
  vat b.band (b.k (erase q)) (b.k q)

def Bolt.rich (b : Bolt) (q : Control) : ESU → Phase :=
  lock pin (b.soft q) (b.k q)

namespace Grade
variable {b : Bolt} (h : Grade b) {q : Control}
include h

lemma offset_cm : Cm ESU ∞ b.offset := fun p =>
  cmAt_const.mul ((h.smooth p).postcomp cd_optic.contDiffAt)

lemma band_cm : Cm ESU ∞ b.band := fun p =>
  (h.offset_cm p).postcomp band_cd.contDiffAt

lemma soft_clear (hq : q ∈ controlSet) : Clear (b.soft q) :=
  (h.clear _ (erase_maps hq)).vat (h.clear q hq) h.band_cm

variable {x : V 4}

lemma offset (hx : x ∈ plate fabric) :
    |b.offset (ESU.exp x)| = crest⁻¹ * |optic (stand.map x)| := by
  rw [Bolt.offset, abs_mul, abs_of_pos (inv_pos.mpr crest_pos),
    show b.hatch (ESU.exp x) = _ from (h.at_hatch _ hx).self_of_nhds]

lemma offset_cont : ContinuousAt (fun p => |b.offset p|) (ESU.exp x) :=
  (h.offset_cm _).continuousAt.abs

lemma bit_in (hx : x ∈ plate fabric) (hq : q ∈ controlSet)
    (he : |optic (stand.map x)| < crest) :
    b.soft q =ᶠ[𝓝 (ESU.exp x)] b.k (erase q) := by
  have hz : |b.offset (ESU.exp x)| < 1 := by
    rwa [h.offset hx, inv_mul_lt_iff₀ crest_pos, mul_one]
  exact (h.offset_cont.eventually (gt_mem_nhds hz)).mono fun p hp =>
    vat_zero (show b.band p = 0 from band_zero hp.le) ((h.clear _ (erase_maps hq)).good p)

lemma bit_out (hx : x ∈ plate fabric) (hq : q ∈ controlSet)
    (he : 3 * crest < |optic (stand.map x)|) :
    b.soft q =ᶠ[𝓝 (ESU.exp x)] b.k q := by
  have hz : 2 < |b.offset (ESU.exp x)| := by
    rw [h.offset hx, lt_inv_mul_iff₀ crest_pos]
    linarith only [he, crest_pos]
  exact (h.offset_cont.eventually (lt_mem_nhds hz)).mono fun p hp =>
    vat_one (show b.band p = 1 from band_one hp.le) ((h.clear _ hq).good p)

variable [SplitAPI]

lemma rich_pass {p} (hq : q ∈ controlSet) (e : b.soft q =ᶠ[𝓝 p] b.k q) :
    b.rich q =ᶠ[𝓝 p] b.k q :=
  e.eventually_nhds.mono fun _ => lock_same (h.clear _ hq)

lemma half (hq : q ∈ controlSet) (he : q.1 ≤ 1/2) :
    b.rich q = b.soft q := by
  have e : b.soft q = b.k q := by
    rw [Bolt.soft, erase_eq he]
    exact funext fun p => vat_same ((h.clear _ hq).good p)
  rw [e]
  exact funext fun _ => (h.rich_pass hq (EventuallyEq.of_eq e)).self_of_nhds

section
variable [RawAPI]

lemma rich_sound (hq : q ∈ controlSet) : Sound (b.rich q) :=
  (h.soft_clear hq).toSound.lock (h.clear _ hq).toSound pin_cm

omit h [Fleet] [Stage] [Wave.Puffer] [Yard] [Decks] [Stands] [Voyage] in
lemma rich_metric {p} : (b.rich q p).metric = (b.k q p).metric := by
  rw [Phase.metric, Phase.metric, Bolt.rich, lock_solder]

lemma rich_zero [Gauge.API] [Theory] (hx : x ∈ plate fabric) (hq : q ∈ controlSet) :
    residual (b.rich q) (ESU.exp x) = 0 :=
  lock_zero (h.soft_clear hq).toSound (h.clear _ hq).toSound pin_cm (h.vacuum hx hq)

end

variable [Gauge.API] [Theory] [Quantitative]

omit [SplitAPI] in
lemma soft_weft : Weft controlSet cut b.soft :=
  (h.weft.reindex continuous_erase.continuousOn erase_maps).vat h.weft h.band_cm

lemma rich_weft : Weft controlSet cut b.rich :=
  h.soft_weft.lock h.weft pin_cm

end Grade

/-- Additional property of a graded bolt: wall match of both patches. -/
def Rim (b : Bolt) : Prop :=
  ∀ q ∈ controlSet, ∀ p ∈ iSlab fabric, ESU.z p = 0 →
    Edge p (b.soft q p - pump p) ∧ Edge p (b.rich q p - pump p)

end

/-! ### Price the patches -/

variable [Motives]
variable {b : Hy Bolt} {q : Hy Control} {x : Hy (V 4)}

-- Fixed working assumptions in these internal lemmas.

set_option linter.unusedSectionVars false

variable [Sparse] [StageOK] [Match] [Arenas] [StandsAPI]
  [Atlas] [Theory] [Quantitative]
  [LightBase] [WC.LightEuler] [DeckPrice] [Gauge.API] [Canvas.EmptyAPI]
  [ReflectionAPI]

variable [SplitAPI] [RawAPI] [GeoExterior]

namespace Eye
variable (h : Eye b q x)
include h

lemma soft_clear : Ev (Clear (b.soft q)) :=
  (h.grade.and h.playing.mem).mono fun z => z.1.soft_clear z.2

lemma rich_sound : Ev (Sound (b.rich q)) :=
  (h.grade.and h.playing.mem).mono fun z => z.1.rich_sound z.2

lemma bit_in (ho : ¬ Off x) : Ev (b.soft q =ᶠ[𝓝 (ESU.exp x)] b.k (erase q)) :=
  (((h.grade.and h.playing.mem).and h.mem).and (ev_not.mpr ho)).mono fun ⟨⟨⟨hg, hq⟩, hx⟩, hn⟩ =>
    hg.bit_in hx hq (lt_of_not_ge hn)

lemma bit_out (hn : ¬ NearCore x) : Ev (b.soft q =ᶠ[𝓝 (ESU.exp x)] b.k q) :=
  (((h.grade.and h.playing.mem).and h.mem).and (ev_not.mpr hn)).mono fun ⟨⟨⟨hg, hq⟩, hx⟩, ho⟩ =>
    hg.bit_out hx hq (lt_of_not_ge ho)

lemma passthrough (hn : ¬ NearCore x) : Ev (b.rich q =ᶠ[𝓝 (ESU.exp x)] b.soft q) :=
  ((h.grade.and h.playing.mem).and (h.bit_out hn)).mono fun ⟨⟨hg, hq⟩, he⟩ =>
    (hg.rich_pass hq he).trans he.symm

lemma high (hn : NearCore x) : Ev (1/2 < ESU.z (ESU.exp x)) := by
  filter_upwards [h.mem, h.sample.top hn] with i hx hz
  exact hz.trans_eq (polarChart.at_showP (source hx)).z

lemma edge (hz : Ev (ESU.z (ESU.exp x) = 0)) :
    Ev (Edge (ESU.exp x) (b.soft q (ESU.exp x) - pump (ESU.exp x)) ∧
      Edge (ESU.exp x) (b.rich q (ESU.exp x) - pump (ESU.exp x))) := by
  have hn : ¬ NearCore x := fun hn => by
    obtain ⟨i, hz, ht⟩ := (hz.and (h.high hn)).exists
    linarith only [hz, ht]
  filter_upwards [hz, h.grade, h.playing.mem, h.mem, h.bit_out hn,
    h.passthrough hn] with i hz hg hq hx h₁ h₂
  rw [h₂.self_of_nhds, h₁.self_of_nhds]
  exact ⟨hg.edge_k hx hq hz, hg.edge_k hx hq hz⟩

omit h in
lemma rim (hg : Ev (Grade b)) : Ev (Rim b) := by
  refine ev_forall.mpr fun q => ev_imp.mpr fun hq => ev_forall.mpr fun p =>
    ev_imp.mpr fun hp => ev_imp.mpr fun hz => ?_
  have e : Eye b q (ESU.log p) := ⟨hg, hq, hp.mono fun h => mapsLog h⟩
  have he := hp.mono fun h => halfEL h.2
  have hs := e.edge ((he.and hz).mono fun h => (congrArg ESU.z h.1).trans h.2)
  filter_upwards [he, hs] with i he hs
  rwa [he] at hs

lemma hatch_quote : AllJetAt coin (M ^ (0.35:ℝ)) (read b.hatch - id) x :=
  (h.sample.map_fee.mono (by price [])).congr
    ((h.grade.and h.mem).mono fun z => (z.1.at_hatch _ z.2).sub .rfl)

lemma offset_fee : AllJetAt coin 1 (read b.offset) x :=
  ((h.sample.map_one.comp_left (opticJet h.sample.map_one.val)).const_smul
    (c := crest⁻¹) (B := 1) (by price [r1Pay]) |>.mono (by price [])).congr
      ((h.grade.and h.mem).mono fun z =>
        (z.1.at_hatch _ z.2).fun_comp (fun t => crest⁻¹ * optic t))

lemma band_fee (hn : NearCore x) : AllJetAt coin 1 (read b.band) x := by
  have hd : Ev (read b.offset x ∈ Icc (-3) 3) := by
    filter_upwards [hn, h.mem, h.grade] with i hn hx hg
    change b.offset (ESU.exp x) ∈ _
    rw [mem_Icc, ← abs_le, hg.offset hx, inv_mul_le_iff₀ crest_pos, mul_comm]
    exact hn
  exact h.offset_fee.comp_left
    (.of_compact isCompact_Icc (fun _ _ => band_cd.contDiffAt) hd)

/-- Plain patch for this eye. -/
abbrev flat (c : Budget) : Patch := plain c h.sample.here

lemma pay {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] {c : Budget}
    {A : Hy ℝ} {f : Hy (ESU → F)} (hf : AllJetAt c A (read f) x) :
    Pay (h.flat c) A f :=
  Patch.pay _ hf

lemma sound : Ev (Sound (b.k q)) := h.clear.mono fun h => h.toSound
lemma soft_sound : Ev (Sound (b.soft q)) := h.soft_clear.mono fun h => h.toSound

lemma inner_pair (hn : NearCore x) :
    PairPay (h.flat coin) m (b.k (erase q)) (b.soft q) := by
  by_cases ho : Off x
  · have hk : PairPay (h.flat coin) m (b.k (erase q)) (b.k q) :=
      .from_left (h.pay h.erase_cheap) (show m ≲[coin] 1 by price []) (h.pay (h.collar_k ho hn))
    exact hk.vat_one h.eraseEye.sound h.sound (h.pay (h.band_fee hn))
      (h.grade.mono fun g => g.band_cm)
  · exact (PairPay.refl (h.pay h.erase_cheap)).congr (.of_forall .rfl) (h.bit_in ho)

lemma erase_pair :
    PairPay (h.flat coin) (slack q) (b.k (erase q)) (b.soft q) := by
  by_cases hn : NearCore x
  · exact (h.inner_pair hn).mono (slack_prices q).2.1
  · have ho : Off x := by_contra fun ho => hn (core_of_not_off ho)
    exact (PairPay.from_left (h.pay h.erase_cheap) (h.playing.slack_dew.trans dew_tiny.bound)
      (h.pay (h.off_k ho))).congr (.of_forall .rfl) (h.bit_out hn)

lemma parity :
    AllJetAt coin (slack q)
      (read (b.soft q - pump - linLight (Launch.amp q) - b.even q)) x :=
  (h.erase_pair.diff.ordinary.add h.erase_parity).fitAll fun _ => by
    simp only [read, Function.comp_apply, Pi.sub_apply]
    abel

lemma soft_cheap : AllJetAt coin 1 (read (b.soft q)) x :=
  h.erase_pair.right.ordinary

lemma soft_fee : AllJetAt rope m (read (b.soft q - pump)) x :=
  (h.erase_pair.diff.ordinary.mono_budget coinRope.le |>.mono h.playing.slack_fee).fitLink
    h.erase_k

lemma soft_res :
    AllJetAt coin m (read (residual (b.soft q))) x := by
  by_cases hn : NearCore x
  · exact h.eraseEye.free_k.fitAfter
      ((h.inner_pair hn).residual_one h.eraseEye.sound h.soft_sound).diff.ordinary
  · exact h.free_k.congr ((h.bit_out hn).mono fun e =>
      (residual_germs e).comp_tendsto tendsExp)

lemma rich_res {c : Budget} {A : Hy ℝ} :
    AllJetAt c A (read (residual (b.rich q))) x :=
  h.free h.rich_sound ((h.grade.and h.playing.mem).mono fun z _ hy => z.1.rich_zero hy z.2)

/-- Conormal patch read with the hatch. -/
abbrev motif : Patch :=
  ⟨coin, x, _, _, _, h.sees.cell.spot sharpScales⟩

lemma ink_pay {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] {A : Hy ℝ}
    {f : Hy (ESU → F)} (hf : AllJetAt coin A (read f) x) :
    Pay h.motif A f :=
  Patch.pay _ hf

lemma ink_plain {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] {A : Hy ℝ}
    {f g : Hy (ESU → F)} (hf : PairPay (h.flat coin) A f g) :
    PairPay h.motif A f g :=
  ⟨h.ink_pay hf.left.ordinary, h.ink_pay hf.right.ordinary, h.ink_pay hf.diff.ordinary⟩

lemma ink_marks (hn : NearCore x) :
    Pay h.motif m (marks h.motif.w ∘ b.k q - marks h.motif.w ∘ b.soft q) := by
  apply Pay.link _ (h.ink_plain (h.inner_pair hn)).symm.marks
  exact h.marks_near hn h.sees

lemma duet :
    PairPay h.motif m (dyed h.motif.w (b.soft q)) (dyed h.motif.w (b.rich q)) := by
  by_cases hn : NearCore x
  · exact locked_price h.soft_clear h.clear pin_cm ((h.high hn).mono pin_on)
      (show m ≲[coin] 1 by price []) (h.ink_pay h.soft_cheap)
      (h.ink_pay h.soft_res) (h.ink_pay h.rich_res)
      (h.ink_marks hn).solder (h.ink_marks hn).for_spin
  · exact (PairPay.refl (h.ink_pay h.soft_cheap)).to_dyed.congr (.of_forall .rfl)
      ((h.passthrough hn).mono (dyed_germ _))

end Eye
end

end ADS.Action.Strip.Fitting

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching
