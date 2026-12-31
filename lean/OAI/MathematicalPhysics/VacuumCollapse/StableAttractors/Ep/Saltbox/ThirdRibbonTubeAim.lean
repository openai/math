module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Deck.ThirdRibbonTubeDelivery
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.ThirdRibbonTubeOpenSky
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.ThirdRibbonTubePhoto
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Saltbox.ThirdRibbonTubeSeason
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SpaceMemo

import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ribbon.ThirdLensTurn
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Gauge.Drift.GeoTensorJacSym
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcChord
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcDominance
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSymFamily
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ladder.EpochPrice
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSymExtras
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ribbon.Ixt
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcEstPi
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcCvLip
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcOnFiber
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcDirections

/-!
# The aiming chart

For the planner of ELens.1–5.
Fix a saltbox `P`, bundling host and bid plots, with assumptions
`Accept`. Centered clocks around this lens's bend.

* Take coordinates by varying ruling label and ray clock **with
  transverse tail label held fixed** at bid value (`P.y`).
  `(P.C q).endpoint`: the resulting map into master coordinates
  (at parameter `q`, e.g. `P.p`). We work on a power halo (`Zone`)
  around the nominal configuration. Recall `J` Jacobian of this map,
  `G` master metric along the map.
* Thus one aiming coordinate (`U`, first component plus translation)
  has level sets ruled by null generators. We'll see (`Spin`) how its
  differential is related to their momenta.
* This file: jet estimates, nondegeneracy, inversion, and the entrance
  position `start`. Also shutter precision comparisons (`Twin`)
  to the design coming from a trial leg (`Snap`).

`Spin` for aligning to the design frame; `Cruise` for the
trajectory in these coordinates (`posn`) and the seed it generates.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Saltbox

set_option autoImplicit false

public section
noncomputable section

open scoped Accelerate FastAdditive SpaceMemo
open StableAttractors.Extensions
open scoped Dominance Price

open Ribbon DraftPlan Deck Set _root_.Filter _root_.Function Topology

variable [Epoch] {n : ℕ} {P : Saltbox n}

/-! ## Setup -/

/-- Common background assumptions used throughout the geometry of planning.
`Ladder` for rates. `Steering`, `Salon` for tube estimates.
Also nominal rank and photo comparisons. -/
class Resources : Prop where
  rates : Ladder
  steering : Steering
  salon : Salon
  rank : WaistRank
  photos : Photos

attribute [scoped instance] Resources.rates Resources.steering Resources.photos

namespace Accept
variable (h : P.Accept)
include h

lemma pc_eq : Ev (∀ t, P.D.pc t = P.pc) := by
  evt [h.req.uniform] with he
  exact fun t => (he t).trans (he _).symm

lemma rate (t u : ℋ ℝ) : Weaker (spend P.D P.A t) (spend P.D P.A u) := by
  intro i
  refine Gauge.Dom.refl.congr_right ?_
  unfold spend
  evt [h.pc_eq] with he
  rw [he, he]

variable [Resources]

lemma trip : Moor.Journey P.i := Resources.salon.journey h.ok
lemma label : Labelled P.i := Resources.salon.per h.ok

lemma ready : Ready P.D P.A :=
  ⟨Resources.salon.good, Or.inl ⟨h.trip.pilot, h.req.toInner⟩, P.h, P.price, rfl⟩

lemma on_clock {t : ℋ ℝ} (ht : Fleck t 0) : P.T.At t := by
  have hi : Ev (0 < P.A.c.hi) := h.label.terminal.mono fun h => h.2
  have hb : ordinary.Dom (1 : ℋ ℝ) P.A.c.hi := h.label.buffer
  have hw : Ev (t ≤ P.A.c.hi - P.A.c.s.width) := by
    simp only [le_sub_iff_add_le]
    have hs : Fleck (t + P.A.c.s.width) 0 := by simpa using ht.add h.ready.width
    dominance only [hi, hb, Fleck.zero_iff.mp hs]
  refine ⟨0, ?_⟩
  simpa using! ((h.ready.bright_time ht).mono fun h => h.1).and hw

lemma Rpos : Ev (0 < P.R) := h.ready.R_pos
lemma unit : Ev (1 ≤ P.R) := h.ready.unit

lemma test : P.T.Shuttered where
  toValid := h.ready.test
  taper_eq := Ev.all rfl
  uniform := by intro t s _ _; exact h.rate t s
  waistTime := h.on_clock (.refl _)

end Accept

/-! ## Sky: estimates for normalized quantities

We fix the scope for composing normalized quantities.
High: isotropic cap c and rebate w (high-drift size 1/w). Low: unit
spatial costs through 140 and ordinary compact through 1. Parameter
prices held fixed at the "fare". For invariants (no spatial
dependence) we may evaluate at a dummy spatial input.
-/

section
variable {E F I : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [Axes E I]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  {f : ℋ (X n → E → F)} {x : ℋ E} {c w : ℋ ℝ}

@[expose] def fare (P : Saltbox n) : ℋ (X n) := Price P.D P.A 0 0.00005

@[expose] def sky (P : Saltbox n) (x : ℋ E) (c : ℋ ℝ) : Scope n E I :=
  ⟨P.p, x, P.fare, fun _ => c, 1, 140, 1⟩

/-- High cost `c`, saving factor `w` on positive orders. -/
abbrev Clear (P : Saltbox n) (x : ℋ E) (c w : ℋ ℝ) (f : ℋ (X n → E → F)) :=
  (P.sky x c).Glide w f 1

namespace Clear

lemma here (hf : P.Clear x c w f) : ordinary.Dom (f P.p x) 1 := hf.val

lemma id [Fintype I] (hc : K.g.Dom (1 : ℋ ℝ) c) (hx : ordinary.Dom x 1) :
    P.Clear x c c (fun _ y => y) :=
  (P.sky x c).path_id.to_glide hc hx

variable {G : Type} [NormedAddCommGroup G] [NormedSpace ℝ G] {p : ℋ (X n → E → F × G)}

lemma first (hp : P.Clear x c w p) : P.Clear x c w (fun q z => (p q z).1) :=
  ⟨hp.toSolid.fst, hp.glide.fst⟩

lemma second (hp : P.Clear x c w p) : P.Clear x c w (fun q z => (p q z).2) :=
  ⟨hp.toSolid.snd, hp.glide.snd⟩

end Clear

/-- Clear at `c = w = R` (slow cap). -/
abbrev Fine (P : Saltbox n) (x : ℋ E) :=
  P.Clear x P.R P.R (F := F)

/-- Invariants at rebate `R`. -/
abbrev Still (P : Saltbox n) (a : ℋ (X n → F)) :=
  P.Fine (0 : ℋ ℝ) (fun q _ => a q)

variable {a : ℋ (X n → F)}

lemma Still.sym (ha : P.Still a) :
    K.g.Sym ⊤ a P.p P.fare 1 Mask.simple :=
  ha.high.onBase

lemma Still.touch (ha : P.Still a) : Ev (ContinuousAt a P.p) :=
  ha.sym.uc.continuous

lemma Still.again (ha : P.Still a) : P.Clear x c P.R (fun q _ => a q) :=
  (show P.Clear x c P.R (fun _ _ => (0 : ℝ)) from .const .zero).next ha

end

/-! ## Shutter comparisons on compact quantities -/

lemma short_shutter : ¬ K.Lo 0 shutter := Fleck.zero_iff.mp Tariff.narrow

section
variable {E F : Type} [NormedAddCommGroup E] [NormedAddCommGroup F]
  {x y z : ℋ E}

/-- Shutter error up to `K` losses, with compact bounds on both sides.
Replacement and calculation rules below allow many comparisons
without further tracking these losses. -/
structure Twin (x y : ℋ E) : Prop where
  left : ordinary.Dom x 1
  diff : K.g.Dom (x - y) shutter

namespace Twin

lemma fleck (h : Twin x y) : Fleck x y :=
  Fleck.of_not_lo (by dominance only [h.diff, short_shutter])

lemma right (h : Twin x y) : ordinary.Dom y 1 := h.fleck.symm.bounded h.left

lemma symm (h : Twin x y) : Twin y x :=
  ⟨h.right, h.diff.neg.congr (Ev.all (neg_sub ..))⟩

lemma refl (hx : ordinary.Dom x 1) : Twin x x :=
  ⟨hx, by simp only [sub_self]; exact .zero⟩

lemma trans (h : Twin x y) (g : Twin y z) : Twin x z :=
  ⟨h.left, (h.diff.add g.diff).congr (by evt []; abel)⟩

lemma eq (h : Twin x y) (he : Ev (y = z)) : Twin x z :=
  ⟨h.left, h.diff.congr (by evt [he]; rw [he])⟩

lemma left_eq (h : Twin x y) (he : Ev (x = z)) : Twin z y :=
  (h.symm.eq he).symm

lemma of_right (hy : ordinary.Dom y 1) (hd : K.g.Dom (x - y) shutter) : Twin x y :=
  symm ⟨hy, hd.neg.congr (Ev.all (neg_sub ..))⟩

lemma pair {a b : ℋ F} (h : Twin x y) (g : Twin a b) :
    Twin (x, a) (y, b) :=
  ⟨h.left.prodMk g.left, h.diff.prodMk g.diff⟩

lemma fst {a b : ℋ (E × F)} (h : Twin a b) : Twin a.1 b.1 := ⟨h.left.fst, h.diff.fst⟩

lemma snd {a b : ℋ (E × F)} (h : Twin a b) : Twin a.2 b.2 := ⟨h.left.snd, h.diff.snd⟩

lemma pi {ι : Type} [Fintype ι] {u v : ℋ (ι → E)}
    (h : ∀ i, Twin (u i) (v i)) : Twin u v :=
  ⟨.pi fun i => (h i).left, .pi fun i => (h i).diff⟩

variable [NormedSpace ℝ E] [NormedSpace ℝ F]

lemma smooth [FiniteDimensional ℝ E] (h : Twin x y) (f : E → F)
    (hf : ∀ a : E, Cv x a → CAt 1 f a) :
    Twin (f x) (f y) := by
  obtain ⟨c, hc⟩ := h.left.exists_cv
  exact ⟨(hc.post (hf c hc).continuousAt).dom,
    h.diff.post_cv (hf c hc) hc (h.fleck.symm.cv_of hc)⟩

lemma post [FiniteDimensional ℝ E] (h : Twin x y) (f : E → F)
    (hf : ContDiff ℝ 1 f) : Twin (f x) (f y) :=
  h.smooth f fun _ _ => hf.contDiffAt

omit [Epoch] in
lemma slope {I : Type} [Axes E I] [Fintype I] (h : Fleck x y) {f : ℋ (E → F)}
    (hf : ∀ z : ℋ E, Fleck z y → ordinary.Sym 1 f z 1 1) :
    ordinary.Dom (f x - f y) ‖x - y‖ :=
  Gauge.Dom.self_norm.one_segment (fun z hz => (hf z (h.symm.seg hz)).drift)

lemma move {I : Type} [Axes E I] [Fintype I] (h : Twin x y) {f : ℋ (E → F)}
    (hf : ∀ z : ℋ E, Fleck z y → ordinary.Sym 1 f z 1 1) : Twin (f x) (f y) :=
  ⟨(hf x h.fleck).val, by dominance only [h.diff, slope h.fleck hf]⟩

variable {t : ℋ E} {a b : ℋ ℝ} {d s : ℕ}
  {M N : ℋ (Mat d s)} {v w : ℋ (X d)} {p q : ℋ (X s)}

lemma subtract [FiniteDimensional ℝ E] (h : Twin x y) (g : Twin z t) :
    Twin (x - z) (y - t) :=
  (h.pair g).post (fun z => z.1 - z.2) (by fun_prop)

lemma neg [FiniteDimensional ℝ E] (h : Twin x y) : Twin (-x) (-y) :=
  h.post _ (by fun_prop)

lemma smul [FiniteDimensional ℝ E] (h : Twin a b) (g : Twin x y) :
    Twin (a • x) (b • y) :=
  (h.pair g).post (fun z => z.1 • z.2) (by fun_prop)

lemma col (h : Twin M N) (i) : Twin (M.tp i) (N.tp i) :=
  h.post (fun z => z.tp i) (by unfold Mat.tp; fun_prop)

lemma mv (h : Twin M N) (g : Twin p q) : Twin (M.mv p) (N.mv q) :=
  (h.pair g).post _ (Mat.smooth_mv.of_le (by simp))

lemma bil (h : Twin M N) (g : Twin v w) (j : Twin p q) :
    Twin (M.bil v p) (N.bil w q) :=
  (h.pair (g.pair j)).post _ (Mat.smooth_bil.of_le (by simp))

lemma inv (h : Twin a b) (ha : ordinary.Dom (1 : ℋ ℝ) a) : Twin a⁻¹ b⁻¹ :=
  h.smooth _ (fun _ hc => contDiffAt_id.inv (cv_ne hc ha))

lemma fast (h : Twin a b) (hp : Ev (0 < b)) (hb : ordinary.Dom (1 : ℋ ℝ) b) :
    Ev (0 < a) ∧ ordinary.Dom (1 : ℋ ℝ) a := by
  have he : Ev (‖a - b‖ < b) := by dominance only [hp, hb, h.fleck.not_lo]
  exact ⟨he.mono (fun he => by price), by dominance only [h.fleck.not_lo, hb]⟩

end Twin
end

/-! ## Photos and halo -/

open Plate

/-- A reference leg and its photo, matching the bid to shutter error.
Such comparisons needn't themselves vary smoothly along the plot. -/
structure Snap (P : Saltbox n) where
  k : ℋ TxKnob
  w : ℋ Wind
  ρ : ℋ ℝ
  photo : Photo P.i k w ρ
  icon : Twin (P.b P.p).1 (sign P.i k)
  label : Twin (P.b P.p).2.1 (X.tail w.1)

lemma Accept.make [Resources] (h : P.Accept) {k : ℋ TxKnob}
    (hk : Ev (‖k‖ ≤ 1))
    (hb : K.g.Dom (P.b P.p - P.i.bid k (pose P.i k) (P.b P.p).2.2) (shutter ^ 10)) :
    ∃ s : Snap P, Eq (α := ℋ TxKnob) s.k k := by
  obtain ⟨w, ρ, hf⟩ := Photos.capture h.ok hk
  have hbr := hb.trans (show K.g.Dom (shutter ^ 10) shutter by
    dominance only [short_shutter])
  refine ⟨⟨k, w, ρ, hf, .of_right hf.size hbr.fst, .of_right ?_ ?_⟩, rfl⟩
  · exact (hf.near.bounded h.label.key.1).fst.tail
  · refine hbr.snd.fst.congr ?_
    evt [hf.key] with he
    rw [he.2]; rfl

lemma Accept.has [Resources] (h : P.Accept) : Nonempty (Snap P) := by
  obtain ⟨_, hk, hb⟩ := h.req.bid
  obtain ⟨s, _⟩ := h.make hk hb
  exact ⟨s⟩

@[expose] section

omit [Epoch] in
lemma slice_dial (w : Wind) (hw : w.2 0 = -1) :
    dial (X.tail w.1) (corner w) = (0, w) := by
  simp only [dial, corner, xx_ixt, ixt_zero, ixt_last]
  refine Prod.ext rfl (Prod.ext ?_ ?_)
  · exact X.cons_tail _
  · funext i
    cases i using Fin.cases <;> simp [X.tail, X.cons, hw]

/-- Nominal label, clock zero (in aiming coordinates). -/
def base (P : Saltbox n) : ℋ (X 4) := corner P.A.key

/-- Aiming regime. `Fleck` means power-close. -/
def Zone (P : Saltbox n) (x : ℋ (X 4)) := Fleck x P.base

/-- Bid transverse label. -/
def y (P : Saltbox n) : ℋ (X n → X 2) := fun q => (P.b q).2.1

end

omit [Epoch] in
lemma dial_near {x z : ℋ (X 4)} {a b : ℋ (X 2)}
    (hy : Fleck a b) (hx : Fleck x z) :
    Fleck (dial a x) (dial b z) :=
  (hx.coord 3).pair (((hx.coord 0).cons hy).pair
    ((Fleck.refl 1).cons (.pi fun i => hx.coord (tx i))).neg)

attribute [local fun_prop] ContDiff.xcons ContDiff.xtail contDiff_ixt

omit [Epoch] in
lemma corner_c : ContDiff ℝ 1 corner := by unfold corner; fun_prop

omit [Epoch] in
lemma dial_c {k : WithTop ℕ∞} : ContDiff ℝ k (uncurry dial) := by unfold dial uncurry xx; fun_prop

variable {x : ℋ (X 4)}

lemma zone_base : P.Zone P.base := Fleck.refl _

lemma Zone.time (hx : P.Zone x) : Fleck (x 3) 0 := hx.coord 3

lemma Zone.move {z : ℋ (X 4)} (hx : P.Zone x) (hz : Fleck z x) : P.Zone z :=
  hz.trans hx

namespace Accept
variable [Resources] (h : P.Accept)
include h

lemma bounded (hx : P.Zone x) : ordinary.Dom x 1 :=
  hx.bounded ((Twin.refl h.label.key.1).post _ corner_c).left

lemma corner_zone (s : Snap P) : P.Zone (corner s.w) := by
  obtain ⟨a, ha⟩ := h.label.key.1.exists_cv
  exact s.photo.near.dom (.of_ordinary (dom_post_cv corner_c.contDiffAt (s.photo.near.cv_of ha) ha))

lemma on_dial : Ev (dial (X.tail P.A.key.1) P.base = (0, P.A.key)) :=
  h.label.key.2.mono fun hk => slice_dial _ hk

/-- Near the bend in raw coordinates: full geometry available. -/
lemma sees {t : ℋ ℝ} {w : ℋ Wind} (ht : Fleck t 0) (hw : Fleck w P.A.key) :
    Sun P.D P.A t w :=
  ⟨⟨h.ready, ⟨0, h.ready.zero_time, ht⟩, hw⟩,
    (h.ready.bright_time ht).mono fun h => (le_add_of_nonneg_right zero_le_one).trans h.2.le⟩

lemma y : Fleck (P.y P.p) (X.tail P.A.key.1) := by
  obtain ⟨s⟩ := h.has
  exact s.label.fleck.trans s.photo.near.fst.tail

/-- On the zone, actual launch labels and ray clock are
near the nominal ones. -/
lemma near_dial (hx : P.Zone x) :
    Fleck (dial (P.y P.p) x) (0, P.A.key) :=
  (dial_near h.y hx).trans (.of_eq h.on_dial)

lemma sun (hx : P.Zone x) : Sun P.D P.A (x 3) ((P.C P.p).label x) :=
  h.sees hx.time (h.near_dial hx).snd

end Accept

/-! ## Staging endpoint estimates

We derive `Fine` bounds from the raw arc estimates, in particular
through the first derivative of `endpoint`.

* `loft`: like `Fine`, but still with the plot discount of the raw
  estimates. In `loft` plus an extra order in the finite tiers,
  `endpoint` has the saving (`Glide`).
* Thus after differentiation we have `Solid` at `loft` (`matrix`).
* `store`: from such estimates, get the saving by interpolation,
  using compact first spatial derivatives and spending some
  discount (`gap_glide`).
-/

@[expose] def loft (P : Saltbox n) (x : ℋ (X 4)) : Scope n (X 4) (Fin 4) :=
  { P.sky x P.R with pc := Price P.D P.A 0 eye }

namespace Accept
variable (h : P.Accept)
include h

lemma reserve : Weaker (salt • P.D.pc 0) (Price P.D P.A 0 1) := by
  intro i
  refine Gauge.Dom.refl.congr_right ?_
  unfold Price
  evt [h.pc_eq] with he
  rw [he, he, Real.rpow_one]

/-- Plot movements of the transverse label are especially slow (`ℓ`). -/
lemma label_fee {e : ℝ} (he : e ≤ 1) (t : ℋ ℝ) :
    K.g.Drift ⊤ P.y P.p (Price P.D P.A t e) P.ℓ Mask.simple :=
  h.req.label.cost (h.reserve.trans (weaker he (h.rate _ _)))

variable [Resources]

lemma budget : K.g.Dom (1 : ℋ ℝ) P.R := h.ready.coupon

lemma leverage : K.g.Dom P.ℓ P.R⁻¹ := by
  have hb : K.g.Dom P.R P.ℓ⁻¹ := h.ready.ℓ_budget
  dominance only [hb, h.Rpos]

lemma roof_dial (hx : P.Zone x) :
    (P.loft x).step.Glide P.R (fun q => dial (P.y q)) 1 := by
  have hy : ordinary.Dom (P.y P.p) 1 := h.y.bounded h.label.key.1.fst.tail
  have hp : (P.loft x).step.Glide P.R (fun q _ => P.y q) 1 :=
    Scope.Glide.fromBase h.budget ((h.label_fee (by norm_num [eye]) 0).mono h.leverage) hy
  have hi : (P.loft x).step.Glide P.R (fun _ z => z) 1 :=
    (Scope.path_id _).to_glide h.budget (h.bounded hx)
  exact (hp.pair hi).post _ dial_c

/-- The slice map. Overall good at cost `R` (`roof_dial`); we can even
feed it to **raw** estimates (more expensive for transverse label),
since in that slot it is invariant in aiming coordinates and has
the strong plot estimate. -/
lemma take (hx : P.Zone x) :
    (P.loft x).step.Path (fun q => dial (P.y q)) (meter P.D P.A) 1 := by
  have hp := h.roof_dial hx
  refine ⟨.of_coord ?_, hp.path.low, hp.path.compact⟩
  have hc : K.g.Dom (P.R * (1 * P.R⁻¹)) 1 := by dominance only
  rintro (i|i|i)
  · exact ⟨_, hp.glide.coord _, hc⟩
  · cases i using Fin.cases with
    | zero => exact ⟨_, hp.glide.coord _, hc⟩
    | succ i =>
      exact ⟨_, (h.label_fee (by norm_num [eye]) 0).liftLeft.apply i, by
        change K.g.Dom (P.ℓ⁻¹ * P.ℓ) 1
        dominance only⟩
  · exact ⟨_, hp.glide.coord _, hc⟩

omit [Resources] in
lemma raw_rate (t : ℋ ℝ) :
    Weaker (bill P.D P.A t) (P.loft x).step.pc :=
  weaker le_rfl (h.rate _ _)

variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]

lemma top (hx : P.Zone x) {f : ℋ (X n → Deck.Port → F)}
    (hf : (raw P.D P.A (x 3) ((P.C P.p).label x)).Solid f 1) :
    (P.loft x).Solid (fun q z => f q (dial (P.y q) z)) 1 :=
  ((h.take hx).read hf (h.raw_rate _)
    (show (141 : ℕ∞) ≤ 190 by decide) (show (2 : ℕ∞) ≤ 3 by decide)).down

lemma mapping (hx : P.Zone x) :
    (P.loft x).step.Glide P.R (fun q => (P.C q).endpoint) 1 :=
  ((h.take hx).glide ((h.sun hx).E.read (h.raw_rate _)
    (show (141 : ℕ∞) ≤ 190 by decide) (show (2 : ℕ∞) ≤ 3 by decide)) :)

lemma matrix (hx : P.Zone x) :
    (P.loft x).Solid (fun q => (P.C q).J) 1 :=
  .pi fun i => .pi fun j => ((h.mapping hx).pd_step j .refl .refl).apply i

lemma store (hx : P.Zone x) {f : ℋ (X n → X 4 → F)}
    (hf : ∀ z : ℋ (X 4), P.Zone z → (P.loft z).Solid f 1) : P.Fine x f := by
  have hg : Gap P.R (P.loft x).pc P.fare :=
    h.ready.gap (by norm_num [eye]) (h.rate 0 0)
  refine ⟨(hf x hx).weaken (hg.incl h.unit), gap_glide h.unit h.ready.cost hg ?_⟩
  intro z hz
  have hs := hf z (hx.move (h.ready.fleck_close hz))
  exact ⟨hs.high, hs.compact.of_ordinary.drift⟩

/-! ### Results at `Fine` scope -/

lemma endpoint (hx : P.Zone x) : P.Fine x (fun q => (P.C q).endpoint) :=
  h.store hx fun _ hz => (h.mapping hz).down

lemma jacobian (hx : P.Zone x) : P.Fine x (fun q => (P.C q).J) :=
  h.store hx fun _ hz => h.matrix hz

lemma G (hx : P.Zone x) : P.Fine x (fun q => (P.C q).G) :=
  h.store hx fun _ hz => (h.top hz (h.sun hz).g :)

lemma null (hx : P.Zone x) : P.Fine x (fun q => (P.C q).null) :=
  h.store hx fun _ hz => (h.top hz (h.sun hz).null :)

lemma raw (hx : P.Zone x) : P.Fine x (fun q => (P.C q).raw) :=
  h.store hx fun _ hz => (h.top hz (h.sun hz).spindle_solid :)

lemma ambient (hx : P.Zone x) :
    P.Fine x (fun q z => christ (P.C q).g ((P.C q).endpoint z)) :=
  h.store hx fun _ hz => (h.top hz (h.sun hz).christ :)

lemma dial_fine (hx : P.Zone x) : P.Fine x (fun q => dial (P.y q)) :=
  h.store hx fun _ hz => (h.roof_dial hz).down

lemma clock (hx : P.Zone x) :
    Ev ((P.C P.p).launch.T =ᶠ[𝓝 ((P.C P.p).endpoint x)] fun _ => dtCov) :=
  h.ready.cabin (h.sun hx).near h.ready.zero_time (Ev.all le_rfl) hx.time

lemma temporal (hx : P.Zone x) {a : Mat 4} (ha : Cv ((P.C P.p).G x) a) :
    Temporal a :=
  (h.sun hx).oriented ha (Cv.congr_ev cv_const ((h.clock hx).mono fun he => he.self_of_nhds.symm))

end Accept

/-! ## Comparison to the nominal chart

Using the nominal launch (station geometry).

1. With **same** transverse label and input: compare to shutter
   precision through first derivatives.
2. Thus the Jacobian determinant inherits the lower bound (`WaistRank`)
   at the nominal base. For this also estimate the nominal chart
   letting all the labels vary (`record_full`, `record_jac`).
-/

@[expose] def nominal (P : Saltbox n) : ℋ (X 2 → X 4 → X 4) :=
  fun a z => uncurry P.A.nominal.E (dial a z)

lemma faint [Ladder] : K.g.Dom mist shutter := by
  have hb : Ev (mist ≤ shutter) := by evt []; unfold mist salt; price +logs only [H.one_lt]
  have hp : Ev (0 < mist) := by evt []; unfold mist salt; price only [H.pos]
  dominance only [hb, hp]

variable [Resources]

namespace Accept
variable (h : P.Accept)
include h

open Ribbon.Launch

lemma compare {r : ℋ Deck.Port} (hr : Fleck r (0, P.A.key)) :
    NearArc K P.A.nominal r.1 r.2 (P.C P.p).launch mist :=
  let hs := h.sees hr.fst hr.snd
  (h.ready.eligible.arc hs.reach hs.late).recenter hr.snd

lemma record {r : ℋ Deck.Port} (hr : Fleck r (0, P.A.key)) :
    ordinary.Sym 3 (uncurry P.A.nominal.state) r 1 1 :=
  (h.compare hr).toArcRef.low.state3

lemma image {r : ℋ Deck.Port} (hr : Fleck r (0, P.A.key)) :
    Twin (uncurry (P.C P.p).launch.state r) (uncurry P.A.nominal.state r) :=
  .of_right (h.record hr).val ((h.compare hr).compare.val.trans faint)

lemma nominal_err (hx : P.Zone x) :
    K.g.Sym 1 ((P.C P.p).endpoint - P.nominal (P.y P.p)) x 1 shutter :=
  (((h.dial_fine hx).compact.of_ordinary.drift.fits_one.postSym
    (h.compare (h.near_dial hx)).compare).fst.mono faint :)

section
variable {a : ℋ (X 2)}

lemma record_full (hx : P.Zone x) (ha : Fleck a (X.tail P.A.key.1)) :
    ordinary.Sym 3 (uncurry P.nominal) (a, x) (Sum.elim 1 1) 1 (Mask.left ⊤) := by
  have ha' : ordinary.Dom a 1 := ha.bounded h.label.key.1.fst.tail
  obtain ⟨c, hc⟩ := (ha'.prodMk (h.bounded hx)).exists_cv
  have hf : ordinary.Sym 3 (uncurry dial) (a, x) 1 1 :=
    (CvJet.fixed dial_c.contDiffAt hc).sym
  have hr := h.record ((dial_near ha hx).trans (.of_eq h.on_dial))
  exact (hf.drift.fits_one.postSym hr).fst.cost (by rintro (_|_) <;> exact .refl)

lemma record_reg (hx : P.Zone x) (ha : Fleck a (X.tail P.A.key.1)) :
    UCAt 1 (P.nominal a) x :=
  (h.record_full hx ha).onFiber.uc.lower (by decide)

lemma record_jac (hx : P.Zone x) (ha : Fleck a (X.tail P.A.key.1)) :
    ordinary.Sym 1 (fun z => jac (P.nominal z.1) z.2) (a, x) 1 1 := by
  refine .pi fun i => .pi fun j => ?_
  have hg := ((h.record_full hx ha).pd_fiber j (l := 1) (by decide)).apply i
  simp only [Pi.one_apply, one_mul] at hg
  exact hg.cost (by rintro (_|_) <;> exact .refl)
end

/-- The sharp Jacobian comparison. -/
lemma jac_twin (hx : P.Zone x) :
    Twin ((P.C P.p).J x) (jac (P.nominal (P.y P.p)) x) :=
  ⟨(h.jacobian hx).here,
    ((h.nominal_err hx).drift.along_jac_sub (l := 0) (h.record_reg hx h.y) le_rfl).val⟩

lemma rank_near (hx : P.Zone x) :
    Fleck ((P.C P.p).J x) (jac (waistAim P.i) P.base) := by
  refine (h.jac_twin hx).fleck.trans ?_
  apply (h.y.pair hx).dom
  exact Gauge.Dom.of_ordinary (Twin.slope (h.y.pair hx)
    (f := fun z => jac (P.nominal z.1) z.2)
    (fun _ hz => h.record_jac hz.snd hz.fst))

/-- Chart nondegeneracy. -/
lemma det (hx : P.Zone x) :
    ordinary.Dom (1 : ℋ ℝ) ((P.C P.p).J x).det := by
  obtain ⟨a, ha⟩ := (h.jacobian hx).here.exists_cv
  have hh := (h.rank_near hx).symm.cv_of ha
  have hc := Mat.continuous_det.continuousAt (x := a)
  exact dom_ne (ha.post hc) (cv_ne (hh.post hc) (Resources.rank _ h.ok))

lemma jinv (hx : P.Zone x) :
    P.Fine x (fun q z => ((P.C q).J z).inv) :=
  (h.jacobian hx).inverse (h.det hx)

end Accept

/-! ## Inversion

Zone (aiming) ↔ Scene (master), with the chosen `solve` (nearest
preimage to `base`). The unit-cost chart bounds are sufficient to
quantitatively invert across the halos. For germs and estimates
including plot derivatives see `Passport`: to ensure the choice works,
test injection on a ball about `base` within the zone.
-/

variable {z v : ℋ (X 4)} {r : ℋ ℝ}

@[expose] def Scene (P : Saltbox n) (v : ℋ (X 4)) :=
  Fleck v ((P.C P.p).endpoint P.base)

omit [Resources] in
lemma Scene.move (hv : P.Scene v) (hz : Fleck z v) : P.Scene z :=
  hz.trans hv

omit [Resources] in
lemma margin (hz : Fleck z x) :
    ∃ r : ℋ ℝ, Ev (0 < r) ∧ Fleck r 0 ∧ Ev (dist z x < r) ∧ K.g.Dom (z - x) r := by
  have hp : Ev (0 < shutter) := Ev.all shutter_pos
  refine ⟨‖z - x‖ + shutter, ?_, ?_, ?_, ?_⟩
  · evt [hp]; positivity
  · exact Fleck.zero_iff.mpr (by dominance only [hz.not_lo, short_shutter])
  · evt [hp]; rw [dist_eq_norm]; exact lt_add_of_pos_right _ hp
  · dominance only [hp]

omit [Resources] in
lemma jac_aim [Cur] (c : Context) (v) : jac c.aim v = jac c.solve v := by
  unfold Context.aim jac
  rw [fderiv_sub_const]

namespace Accept
variable (h : P.Accept)
include h

lemma gentle (hx : P.Zone x) :
    Gentle 2 1 (P.C P.p).endpoint x where
  drift := by
    simpa only [inv_one] using!
      ((h.endpoint hx).base.lower (show (2 : ℕ∞) ≤ 140 by decide)).drift
  det := .of_ordinary (h.det hx)

lemma chart (hx : P.Zone x) (hr : Ev (0 < r)) (hs : Fleck r 0) :
    K.g.IsChart 2 (P.C P.p).endpoint x 1 r := by
  refine Gentle.chart le_rfl (Ev.all one_ne_zero) (hr.mono fun a => a.ne')
    (by dominance only [Fleck.zero_iff.mp hs]) (fun z hz => ?_)
  exact h.gentle (hx.move (.of_not_lo (by dominance only [hz, Fleck.zero_iff.mp hs])))

lemma lower (hx : P.Zone x) (hz : P.Zone z) :
    K.g.Dom (z - x) ‖(P.C P.p).endpoint z - (P.C P.p).endpoint x‖ := by
  obtain ⟨_, hr, hs, _, hd⟩ := margin (hz.trans hx.symm)
  exact (h.chart hx hr hs).lower hd (by simp only [sub_self]; exact .zero)

lemma on_stage (hx : P.Zone x) : P.Scene ((P.C P.p).endpoint x) :=
  hx.dom (.of_ordinary (Twin.slope hx fun _ hz => (h.endpoint hz).compact))

lemma solve (hv : P.Scene v) :
    P.Zone ((P.C P.p).solve v) ∧ Ev ((P.C P.p).endpoint ((P.C P.p).solve v) = v) := by
  obtain ⟨_, hr, hs, _, hd⟩ := margin hv
  obtain ⟨hb, he⟩ := (h.chart zone_base hr hs).right_near hd
  change K.g.Dom ((P.C P.p).solve v - P.base) _ at hb
  exact ⟨Fleck.of_not_lo (by dominance only [hb, Fleck.zero_iff.mp hs]), he⟩

lemma pass (hx : P.Zone x) :
    Pass (fun q => (P.C q).endpoint) (fun q => (P.C q).solve) P.p x := by
  obtain ⟨r, hr, hs, hb, _⟩ := margin hx
  have hc := h.chart zone_base hr hs
  have nearby (z : ℋ (X 4)) (hz : Ev (z ∈ Metric.closedBall P.base r)) :
      K.g.Dom (z - P.base) r := by
    simp only [Metric.mem_closedBall, dist_eq_norm] at hz
    dominance only [hz]
  refine .of_compact (U := Metric.closedBall P.base r) (Ev.all (fun [_] => isCompact_closedBall ..))
    (hb.mono fun a => Metric.closedBall_mem_nhds_of_mem a) ?_ ?_ ?_
  · intro z hz
    have hz' : P.Zone z :=
      Fleck.of_not_lo (by dominance only [nearby z hz, Fleck.zero_iff.mp hs])
    exact ⟨(h.endpoint hz').high.uc, (h.det hz').ne_of_ne (Ev.all one_ne_zero)⟩
  · exact fun _ _ hz hu => hc.inj (nearby _ hz) (nearby _ hu)
  · exact Ev.all (fun q hi z hz => localInv_eq (x := P.base) rfl
      (fun w he hd => hi (hd.trans hz) hz he))

lemma aim (hv : P.Scene v) :
    K.g.Drift 2 (P.C P.p).aim v 1 1 ∧ K.Mag 0 (jac (P.C P.p).aim v).det := by
  obtain ⟨hx, he⟩ := h.solve hv
  have hg := (h.pass hx).gentle (by decide) (Ev.all one_ne_zero) (h.gentle hx) he
  have hd : K.g.Drift 2 (P.C P.p).solve v 1 1 := by
    simpa only [inv_one] using! hg.drift
  refine ⟨hd.sub (.const _), ?_⟩
  simp only [jac_aim]
  exact hg.mag (by decide)

lemma solve_still {a : ℋ (X n → X 4)} (ha : P.Still a) (hv : P.Scene (a P.p)) :
    P.Still (fun q => (P.C q).solve (a q)) := by
  obtain ⟨hx, he⟩ := h.solve hv
  have hn := h.Rpos.mono fun h => h.ne'
  have hd := (h.pass hx).glide (a := P.fare) hn
    (h.endpoint hx).fast.glide (h.gentle hx).det he
  refine Scope.Glide.fromBase (a := fun q => (P.C q).solve (a q)) h.budget ?_ (h.bounded hx)
  exact ((hd.fiber (g := fun z : X n × ℝ => a z.1) ha.path.high).onBase :)

end Accept

/-! ## The entrance

Each snap suggests aiming coordinates `corner s.w`.
These give the entrance position to shutter precision (`corner_entry`),
by the nominal launch comparison and the photo.

So we can invert at true entrance position.
`start` is in the zone and agrees with the snap to shutter precision.
Get the momentum and metric comparison there (`N`, `g_snap`).
-/

namespace Snap
variable (s : Snap P)

@[expose] section
def leg : ℋ Leg := P.i.txLeg s.k
def pose : ℋ Wind := Plate.pose P.i s.k
def g : ℋ (Mat 4) := stationI (s.leg.event stationI)
def null : ℋ (X 4) := -s.ρ • s.leg.pole
def arrives : ℋ (X 4) := Ray.event 0 s.pose
end

omit [Resources]
lemma arrival : Twin (P.C P.p).entrance s.arrives :=
  s.icon.fst.post (Ray.event 0) (by unfold Ray.event; fun_prop)

lemma link (hc : Twin x (corner s.w)) :
    Twin (dial (P.y P.p) x) (0, s.w) :=
  ((s.label.pair hc).post _ dial_c).eq
    (s.photo.key.mono fun h => slice_dial _ h.1)

end Snap

namespace Accept
variable (h : P.Accept)
include h

variable (s : Snap P)

lemma match_entry (hc : Twin x (corner s.w)) :
    Twin (uncurry (P.C P.p).launch.state (dial (P.y P.p) x))
      (s.arrives, -s.ρ • s.g.mv s.leg.pole) :=
  let hw := (Fleck.refl 0).pair s.photo.near
  (h.image ((s.link hc).fleck.trans hw)).trans (((s.link hc).move
    (fun _ hz => (h.record (hz.trans hw)).lower (by decide))).eq s.photo.travel)

lemma corner_entry : Twin (P.C P.p).entrance ((P.C P.p).endpoint (corner s.w)) :=
  s.arrival.trans (h.match_entry s (.refl (h.bounded (h.corner_zone s)))).symm.fst

lemma scene : P.Scene (P.C P.p).entrance := by
  obtain ⟨s⟩ := h.has
  exact (h.on_stage (h.corner_zone s)).move (h.corner_entry s).fleck

lemma stationed : P.Zone (P.C P.p).start := (h.solve h.scene).1

lemma entrance : Ev ((P.C P.p).endpoint (P.C P.p).start = (P.C P.p).entrance) :=
  (h.solve h.scene).2

lemma near_corner : Twin (P.C P.p).start (corner s.w) := by
  have he := (h.corner_entry s).left_eq (h.entrance.mono fun he => he.symm)
  refine ⟨h.bounded h.stationed, ?_⟩
  dominance only [he.diff, h.lower (h.corner_zone s) h.stationed]

lemma N :
    Twin ((P.C P.p).launch.N ((P.C P.p).start 3) ((P.C P.p).label (P.C P.p).start))
      (-s.ρ • s.g.mv s.leg.pole) :=
  (h.match_entry s (h.near_corner s)).snd

lemma start_time : Ev ((P.C P.p).start 3 = 0) := by
  let hs := h.sun h.stationed
  evt [h.ready.clocked h.stationed.time hs.near, h.entrance] with ht he
  have hu : (P.C P.p).endpoint (P.C P.p).start 0 = (P.C P.p).start 3 := ht.self_of_nhds
  rw [← hu, he]
  rfl

lemma g_snap :
    Twin ((P.C P.p).G (P.C P.p).start) s.g := by
  have hc := h.compare ((Fleck.refl 0).pair s.photo.near)
  have hz : Ev (0 ∈ Icc P.A.nominal.mid (0 : ℝ)) := hc.time.mono fun h => ⟨h.2, le_rfl⟩
  have ha := (h.match_entry s (h.near_corner s)).fst
  have he : Fleck s.arrives (P.A.nominal.E 0 s.w) :=
    .of_eq (s.photo.travel.mono fun he => congrArg Prod.fst he.symm)
  -- Compare rescaled metrics via nominal one at actual position;
  -- then undo conformal factor.
  have hu := ha.move (fun _ hy => (hc.field 0 hz _ (hy.trans he)).2.1.lower
    (show (1 : ℕ∞) ≤ 4 by decide))
  have hd := (hc.geomet 0 hz _ (ha.fleck.trans he)).2.1.val.trans faint
  exact ((ha.pair ((Twin.of_right hu.left hd).trans hu)).post
    (fun z => Real.exp (-2 * z.1 0) • z.2) (by fun_prop)).eq s.photo.metric

/-! ### Plot estimates at entrance -/

lemma icon : P.Still (fun q => (P.b q).1) := by
  obtain ⟨s⟩ := h.has
  have hb : K.g.Sym ⊤ (fun q => (P.b q).1) P.p (Price P.D P.A 0 1) 1 Mask.simple :=
    h.req.icon.cost h.reserve
  refine Scope.Glide.fromBase h.budget ⟨hb.uc, fun w hw hl hm => ?_⟩ s.icon.left
  have hg : Gap P.R (Price P.D P.A 0 1) P.fare :=
    h.ready.gap (by norm_num) (.refl _)
  dsimp only [sky]
  dominance only [h.budget, hb.bound w hl hm, gap_prod h.unit hg w hw]

lemma door : P.Still (fun q => (P.C q).entrance) :=
  h.icon.first.post (Ray.event 0) (by unfold Ray.event; fun_prop)

lemma start : P.Still (fun q => (P.C q).start) :=
  h.solve_still h.door h.scene

end Accept

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Saltbox
