module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Null.Edge.Algebra
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Null.APIEdgeExterior
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Front.APIPathFrame
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Soft.Geo.Pump
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Null.APISite
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Null.Edge.APIEdgeRMS
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.RM.CapsLocalGeo
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Years.PastRootPrice
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WGeo.Ray.FlowAPI
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ReflectCommonEmptyAreaPolar
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.CommonEmptyDistance
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.VGrow
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.SatBound

/-!
# Exterior trilinear gain; RMS profile

Proof of `ExteriorAPI`. Exterior shells and high frequencies
(ADS Xray): polarized null form gains on the stripes; away
from them, the angularly regular field gains in localized L².
Using angular interpolation for the product we retain a positive
power. A no-gain version of the same pair estimate also gives
the requested bound for arbitrary band pairs.

Additionally supply prerequisites: ray calculus (`Trails`) for the
above sector estimate, and some exponent/frequency bookkeeping.

Then `RMSAPI`: scaling as required by the exterior profile
of the optical estimate. Use the ball estimate on one
angularly regular field. Local L² discounts where applicable
(outside stripes; on stripes, transversality defects) transfer
to an actual power gain in RMS after allowing an L²-time cost.
High-frequency corrections are negligible (inactive or remote).

* `Photo` version of a profile, suitable for summation: uses
  `Gauge` estimates on balls, and keeps track of a parameter
  (cost multiplier).
* `Camera` for sufficient a priori bounds in unscaled
  variables, giving a `Photo` even at a small cost multiplier.
* Covered separately: each band of a regular tested input
  (`Manifest.camera`); corrections (`Fleck`).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Null.Edge

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section
open scoped Extensions.Matrix FilterAll Ultra.Auction Ultra.Grow

section

open Filter Topology Ultra RM Action Front
open scoped Matrix Matrix.Norms.Elementwise ContDiff

sb_fix_matrix

open WGeo WGeo.Ray

/-! ### Label paths -/
lemma course {y : ℝ → ESU} {n : ℝ → V 4}
    (h : ∀ t, HasDerivAt (incl ∘ y) (boxFrame (y t) (n t)) t) : Course y n where
  cont := by
    have k : Continuous (incl ∘ y) := continuous_iff_continuousAt.mpr fun t => (h t).continuousAt
    exact k.fst.prodMk (k.snd.subtype_mk _)
  deriv t _ f := ESU.hasDerivAt_frameVelocity f (h t)

variable [Request] [Design] [Scene] [Stage] [StageDuo]

lemma solid : Ev (Ray.Good bothMetric) := by
  have k : Ev (∀ x, RootReg (bothMetric x)) :=
    ev_forall.mpr fun x => (cloth_near x).eventually metric_reg
  filter_upwards [k,StageDuo.cm] with _ r d
  exact ⟨r, fun x hx => cd_lift (d.cmAt.postcomp (metric_cd.of_le (by decide)).contDiffAt) hx⟩

lemma trails [Yard] [Kit] [Soft.Geo.Match] [FlowTheory]
    [RakeData] [LabelAPI] [RakeDynamics] : Trails where
  ok {p R} sc u s j := by
    have fr := LabelAPI.labels sc u
    constructor
    · filter_upwards [solid, Soft.Geo.Match.both, RakeDynamics.rays sc u, fr] with _ h e r k
      have : Yard.dome = bothMetric := (funext e).symm
      rw [this] at r
      apply course
      intro t
      have d := h.flow_base_deriv s 0 t
        (p := ((trail s j 0).2, stalk s j 0)) (k.freq_ne _ s j)
      simp only [stalk, r] at d
      exact d
    · intro t
      have h : Ev (‖(hereView s j t).n‖ = ‖velocity s j t‖) :=
        filter_all _ => congrArg norm (tip_ray s j t ((¡fr).freq_ne _ s j))
      have g : ‖(hereView s j t).n‖ ≲[faint] 1 :=
        glass_n.price (tip_along sc s j t).lucid
      ugrow [h,g]

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Null.Edge.trails

end
section

open Filter Topology Ultra RM Action Years
open scoped Matrix Matrix.Norms.Elementwise Real

/-! ### Scales -/

open scoped Years.TimePrice
attribute [local price_def] Bcore Cedge nullGain

section
variable [Request] [Design] [Scene] [Pace] [Span] [GoodSpan]

lemma permit [Timing] [Kit] [CutAPI] [BreachAPI] {p : Hy ℝ} {i : HPane} {x : Hy RunField}
    (h : Tested i x) (k : Ev (p ∈ allBands)) : Permit p (P (mark i)) x := by
  have sp := k.mono fun h => allBands_size h
  have oflo : Ev (m ^ (-10 : ℝ) < overflow ∧ overflow ≤ 2 * m ^ (-10 : ℝ)) :=
    .of_forall overflow_size
  refine ⟨⟨h.toAcceptable,h.bound⟩,BreachAPI.breach h _,sp.mono (·.1),?_,?_,?_⟩
  · price [Timing.P_lower (mark i)]
  · price [Timing.P_upper (mark i),oflo]
  · have bm : m⁻¹ ≲[coarse] 1 := hugeInv.same_poly.1
    price [sp,oflo,bm]

/-- Discount at exterior tiles. -/
def coin : Hy ℝ := N ^ (-Cedge / 80)
attribute [local price_def] coin thicken

variable [Mosaic] [SiteAPI] {i : HPane} {e : Hy Event}

lemma wide (he : Playing i e) (hex : Ev (¬ e.tile.Active e.k)) :
    Space e.center e.tile.R coin (P (mark i)) ∧ LitBand coin e.tile.R e.k := by
  obtain ⟨C,_,s⟩ := he.site
  have r := s.mono (·.pos)
  have g := s.mono (·.gear)
  have k := s.mono (·.one)
  unfold Tile.Active at hex
  push Not at hex
  refine ⟨⟨?_,.of_forall (P_pos _),by price [],by price [],?_⟩,?_⟩
  · have h : Ev (N / e.tile.G < e.tile.R / 4 ∧ N ^ thicken / e.k < e.tile.R / 4) := by
      price [hex,r,g,k]
    filter_upwards [s,h] with _ site low
    refine ⟨site.pos, site.hi, ?_,site.place⟩
    have f : floorRadius e.tile.G e.k < e.tile.R / 4 :=
      max_lt low.1 ((min_le_right _ _).trans_lt low.2)
    have a := site.annulus.resolve_left (by linarith)
    unfold Event.center Event.turn
    split
    · simpa [Leak.width, ESU.mirror, S3.xyz_mirror] using a
    · exact a
  · price [hex,r,g,he.gear]
  · unfold LitBand
    price [hex,r,k]
end

/-! ### Inside + outside estimates -/
section

variable [Request] [Design] [Scene] [KitSym] [Front.RakeData] [Stage] [Kit] [RawKit]

variable {c : Hy ESU} {R δ Q k p q : Hy ℝ} {x y z : Hy RunField}

lemma Manifest.cargo (hx : Manifest k Q x) (w : Hy ESU) :
    ‖shape k x w‖ ≲[faint] load k x w ∧ ‖coat k x w‖ ≲[faint] load k x w :=
  have e := hx.lower.mono fun h => load_eq (zero_le_one.trans h) x w
  ⟨by ugrow [e],by ugrow [e]⟩

variable [Front.RakeBasic] [Leak.Rays.RayShape] [Leak.Rays.Stripe] [Leak.Rays.Angular]
variable [Leak.ZAPI] [BaseAPI] [TimeAPI] [RoughAPI] [DemodAPI] [Front.RakePositive]

variable (hx : Manifest k Q x) (hy : Manifest p Q y) (hz : Manifest q Q z)
variable (lit : LitBand δ R k) (r : Fine Q x ∨ Fine Q y ∨ Fine Q z)
include hx hy hz lit r

lemma inactive_major (h : Space c R δ Q) :
    Major cylVol fun w t => Outside c R δ w →
      ‖cord k x w‖ * load p y w * load q z w ≲[faint] Q * N^21 * δ * t^2 := by
  have b := h.room
  have e := h.off
  have i := hx.taxi b
  have j := hy.fare b
  have l := hz.fare b
  have u : 1 ≲[faint] 1 := .refl _
  rcases id r with a | a | a
  · majorize [(hx.off_taxi b e lit a).triple j l h r h.le u u] with w t k
    exact fun d => by simpa only [mul_one] using k d d.1 d.1
  · majorize [i.triple (hy.off_fare b e a) l h r u h.le u] with w t k
    exact fun d => by simpa only [mul_one] using k d.1 d d.1
  · majorize [i.triple j (hz.off_fare b e a) h r u u h.le] with w t k
    exact fun d => by simpa only [mul_one] using k d.1 d.1 d

variable [TieSym] [Pencil.API] [KitSymOK] [Light] [StageDuo] [LabelAPI]
variable [Trails] [StageOK] [AlphaAPI] [TieSymOK]

lemma punch_major (h : Space c R δ Q) :
    Major cylVol fun w t => zone c R w →
      ‖punch (fieldCell w) (cord k x w) (coat p y w) (coat q z w)‖ ≲[faint] Q * N^21 * δ * t^2 := by
  have cap (a) (g : Compass c R δ Q) : Major cylVol fun w t => Inside c R δ a w →
      ‖punch (arrow a w).cell (cord k x w) (coat p y w) (coat q z w)‖ ≲[faint] Q * N^21 * δ * t^2 := by
    have i := hx.taxi h.room
    have j := hy.fare h.room
    have l := hz.fare h.room
    have u : 1 ≲[faint] 1 := .refl _
    majorize [(hx.glint g a lit).triple j l h r h.le u u,
      i.triple (hy.flaw g a .neg) l h r u h.le u,
      i.triple j (hz.flaw g a .pos) h r u u h.le] with w t aa bb dd
    simp only [mul_one] at aa bb dd
    intro hw
    exact (g.lucid (h.near hw.1) a).null_cost
      (hy.cargo w).1 (hz.cargo w).1 (hz.cargo w).2
      (bb hw.1 hw hw.1) (dd hw.1 hw.1 hw) (aa hw hw.1 hw.1)
  majorize [Major.all (fun a => Major.all (cap a)), inactive_major hx hy hz lit r h] with w t cap no
  intro hw
  rcases h.cover hw with d | ⟨a,g,d⟩
  · exact (punch_price (fieldCell_price w) (.refl _) (hy.cargo w).2 (hz.cargo w).2).trans (no d)
  · exact cap a g d

end

/-! ### Account a trilinear integral -/

open MeasureTheory Micro

lemma punch_cont : Continuous fun p : Tablet × Rind × Petal × Petal =>
    punch p.1 p.2.1 p.2.2.1 p.2.2.2 := by
  simp only [punch_eq]
  fun_prop

section
variable [Period] [StagePt]

def account (m : ESU → ℝ) (x : ESU → Rind) (y z : ESU → Petal) :=
  hintegral cylVol fun w => m w • punch (fieldCell w) (x w) (y w) (z w)

lemma account_sub (m n) (x y z) : account (m-n) x y z = account m x y z - account n x y z := by
  simp [account,sub_smul, hintegral_sub]

end

lemma z_cont : Continuous ESU.z := by
  unfold ESU.z S3.z reQ
  exact (continuous_apply _).comp continuous_snd.subtype_val

lemma side_meas : Measurable sideSign :=
  Measurable.ite (measurableSet_le measurable_const z_cont.measurable)
    measurable_const measurable_const

section
variable [Request] [Design] [Moment] [Horizon]

def ribbon (e : Event) (trim : Bool) (w : ESU) :=
  e.weight w * (if trim then smoothSign e.k w else sideSign w)

lemma account_ribbon [StagePt] [RawKit] [RawBasic] (e : Event) (trim : Bool) (x y z) :
    e.tri trim x y z =
      account (ribbon e trim) (toFn (projectConn x)) (realizePhase y) (realizePhase z) := by
  unfold Event.tri account
  congr 1
  funext w
  rw [tri_eq]
  rw [show triCell _ _ = fieldCell w from rfl]
  cases trim <;> simp [trimming,ribbon,smoothSign,Complex.real_smul] <;> ring

variable {C : ℝ} {e : Event}

lemma ribbon_meas (h : Site C e) (b : Bool) : Measurable (ribbon e b) := by
  cases b
  · exact h.smooth.continuous.measurable.mul side_meas
  · exact h.smooth.continuous.measurable.mul h.sign.smooth.continuous.measurable

lemma ribbon_one (h : Site C e) (b : Bool) (w) : |ribbon e b w| ≤ 1 := by
  unfold ribbon
  rw [abs_mul]
  apply (mul_le_of_le_one_left (abs_nonneg _) ((abs_of_nonneg (h.range w).1).trans_le (h.range w).2)).trans
  split
  · exact h.sign.le _
  · unfold sideSign
    split <;> simp

lemma ribbon_zone (h : Site C e) {b w} (k : ribbon e b w ≠ 0) :
    cdist w e.center ≤ 0.0002 * e.tile.R :=
  (h.support (left_ne_zero_of_mul k)).trans
    (mul_le_mul_of_nonneg_right (by norm_num) h.pos.le)

end
section

abbrev Scribed [Request] [Design] [Scene] {E : Type} [TopologicalSpace E] (f : Hy (ESU → E)) :=
  Ev (AEStronglyMeasurable f cylVol)

variable [Request] [Design] [Scene] [Stage] [StageDuo] [Pencil.API]

lemma porcelain : Ev (Continuous fieldCell) :=
  have k : Ev (∀ w, ContinuousAt fieldCell w) :=
    ev_forall.mpr fun w => (fieldCell_ink (B := faint) w).cm.mono (·.continuousAt)
  k.mono continuous_iff_continuousAt.mpr

attribute [local irreducible] punch

lemma account_price {m : Hy (ESU → ℝ)} {x : Hy (ESU → Rind)}
    {y z : Hy (ESU → Petal)} {a : Hy ℝ}
    (g : Scribed m) (hx : Scribed x) (hy : Scribed y) (hz : Scribed z)
    (h : Major cylVol fun w t => m w * ‖punch (fieldCell w) (x w) (y w) (z w)‖ ≲[faint] a * t^2) :
    ‖account m x y z‖ ≲[faint] a := by
  unfold account
  apply GBound.lhintegral
  · apply gbound_major_one.mpr
    majorize [h] with w t k
    simp only [norm_smul,Real.norm_eq_abs]
    ugrow [k]
  · filter_upwards [porcelain,g,hx,hy,hz] with _ c i j k l
    exact i.smul (punch_cont.comp_aestronglyMeasurable
      (c.aestronglyMeasurable.prodMk (j.prodMk (k.prodMk l))))

end
section

variable [Request] [Design] [Scene] [KitSym] [Front.RakeData] [Stage] [Kit] [RawKit]

lemma Manifest.cord_meas {k Q : Hy ℝ} {x : Hy RunField} (hx : Manifest k Q x) :
    Scribed (cord k x) := by
  filter_upwards [hx.phase.meas] with _ h
  have f : Continuous fun p : Petal => fun i => p (.inl i) := by fun_prop
  simpa [cord, coat, cord_eq] using f.comp_aestronglyMeasurable h
attribute [local price_def] coin

/-! ### Event estimates -/

variable {k p q Q : Hy ℝ} {x y z : Hy RunField} {e : Hy Event}

lemma pair [Leak.Rays.Angular] [Leak.Rays.Stripe] [Leak.ZAPI] [LocalGeoAPI]
    (hx : Manifest p Q x) (hy : Manifest q Q y) (r : Fine Q x ∨ Fine Q y)
    (h : Space e.center e.tile.R coin Q) :
    lpNorm (fun w => ‖cord p x w‖ * load q y w)
      2 (cylVol.restrict e.zone) ≲[faint] Q * N ^ (-10 * nullGain) := by
  have m : Ev (MeasurableSet e.zone) :=
    .of_forall (measurableSet_le
      ((continuous_cdist.comp (continuous_id.prodMk continuous_const)).measurable)
      measurable_const)
  apply GBound.llpNorm
  rw [gbound_major_two, Major.restrict_iff m]
  majorize [(hx.taxi h.room).pair (hy.fare h.room) h r (.refl _) (.refl _)] with w t s
  intro k
  have z : zone e.center e.tile.R w := by
    unfold zone
    filter_upwards [k,h.posR] with _ l r
    exact le_trans l (mul_le_mul_of_nonneg_right (by norm_num) r.le)
  have b : √(Q / e.tile.R) * N ^ 21 ≲[faint] Q * N ^ (-10 * nullGain) := by
    price [h.posQ,h.posR,h.gap]
  simp only [Real.norm_eq_abs]
  ugrow [s z z,b]

variable [Front.RakeBasic] [Leak.Rays.RayShape] [Leak.Rays.Stripe] [Leak.Rays.Angular]
variable [Leak.ZAPI] [BaseAPI] [TimeAPI] [RoughAPI] [DemodAPI] [Front.RakePositive]
variable [TieSym] [Pencil.API] [KitSymOK] [Light] [StageDuo] [LabelAPI]
variable [Trails] [StageOK] [AlphaAPI] [TieSymOK]
variable [RawBasic] [Span]

lemma tri (hx : Manifest k Q x) (hy : Manifest p Q y) (hz : Manifest q Q z)
    (h : Space e.center e.tile.R coin Q) (lit : LitBand coin e.tile.R k)
    (r : Fine Q x ∨ Fine Q y ∨ Fine Q z) {C : ℝ} (s : Ev (Site C e)) :
    ‖e.tri false (band k x) (band p y) (band q z)‖ ≲[faint] Q * N ^ (-10 * nullGain) := by
  have b : Q * N^21 * coin ≲[faint] Q * N ^ (-10 * nullGain) := by price []
  apply Budget.Bound.trans _ b
  simp only [account_ribbon]
  apply account_price (s.mono fun g => (ribbon_meas g _).aestronglyMeasurable)
    hx.cord_meas hy.phase.meas hz.phase.meas
  majorize [punch_major hx hy hz lit r h] with w t a
  by_cases k : Ev (ribbon e false w = 0)
  · ugrow [k]
  have l : Ev (ribbon e false w ≠ 0) := ev_not.mpr k
  have i : zone e.center e.tile.R w := filter_all _ => ribbon_zone ¡s ¡l
  ugrow [a i,s.mono fun g => ribbon_one g false w]

end

lemma triple {x y z : Hy ℂ} {a : Hy ℝ} {B : Budget}
    (h : ‖x‖ ≲[B] a) (k : ‖y‖ ≲[B] a) (l : ‖z‖ ≲[B] a) :
    ‖(x+y+z)/2‖ ≲[B] a := by
  simp only [norm_div, Complex.norm_ofNat]
  ugrow [(h.norm_add k).norm_add l]

variable [Request] [Design] [Scene] [KitSym] [Front.RakeData] [Stage] [Kit] [RawKit]
variable [Front.RakeBasic] [Leak.Rays.RayShape] [Leak.Rays.Stripe] [Leak.Rays.Angular]
variable [Leak.ZAPI] [BaseAPI] [TimeAPI] [RoughAPI] [DemodAPI] [Front.RakePositive]
variable [Pace] [Timing] [BreachAPI] [CutAPI] [RunAPI] [Leak.BandAPI]
variable [SpectralAPI] [StationAPI] [ExtractionBandsAPI] [SlotAPI] [ExposeAPI] [BandsAPI] [RawStation]

omit [Front.RakeBasic] [Leak.Rays.RayShape] [Front.RakePositive] in
lemma stamp [Span] [GoodSpan] {i : HPane} {p : Hy ℝ} {x : Hy RunField} (hx : Tested i x)
    (hp : Ev (p ∈ allBands)) : Manifest p (P (mark i)) x :=
  (permit hx hp).manifest

variable [TieSym] [Pencil.API] [KitSymOK] [Light] [StageDuo] [LabelAPI]
variable [Trails] [StageOK] [AlphaAPI] [TieSymOK]

variable [RawBasic] [LocalGeoAPI] [Mosaic] [SiteAPI]

lemma exterior : ExteriorAPI where
  pair := by
    intro _ _ i e he hex p q hpq x y hx hy r
    exact pair (stamp hx (hpq.mono (·.1))) (stamp hy (hpq.mono (·.2))) r (wide he hex).1
  vertex := by
    intro _ _ i e he hex p q hpq x y z hx hy hz r
    obtain ⟨h,lit⟩ := wide he hex
    obtain ⟨C,_,s⟩ := he.site
    have a := stamp hx he.band
    have b := stamp hy (hpq.mono (·.1))
    have d := stamp hz (hpq.mono (·.2.1))
    have pq := hpq.mono fun k => le_min_iff.mp k.2.2
    have lp : LitBand coin e.tile.R p := by
      unfold LitBand at *
      ugrow [pq,lit,a.lower]
    have lq : LitBand coin e.tile.R q := by
      unfold LitBand at *
      ugrow [pq,lit,a.lower]
    change Fine (P (mark i)) x ∨ Fine (P (mark i)) y ∨ Fine (P (mark i)) z at r
    unfold Event.cube triShuffle
    exact triple (tri a b d h lit r s)
      (tri b d a h lp ((or_assoc.symm.trans or_comm).symm.mp r) s)
      (tri d a b h lq ((or_assoc.symm.trans or_comm).mp r) s)

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Null.Edge.exterior

/-! ## Spatial RMS profile (the other exterior estimate) -/

section

open Filter MeasureTheory Ultra Gauge RM Action Years
open scoped Real Matrix Matrix.Norms.Elementwise

sb_fix_matrix

namespace Window

variable (w : Window)

def mass := w.h ^ (1.5 : ℝ)

def fee := w.R^2 * w.L ^ (-0.9 : ℝ)
def maxFee := w.mass * w.L ^ (0.005 : ℝ)
def pulseFee := √w.R * w.L ^ (-0.02 : ℝ)

def margin := w.L ^ (-0.001 : ℝ)

variable [Period] [StagePt]

structure Snapshot (v : RawField) (t : ℝ) (q : S3) (c e : ℝ) : Prop where
  full : cap q w.h (w.field v t) (w.maxFee * c)
  off (h : ∀ a, ¬ w.Stripe a (t,q)) : cap q w.h (w.field v t) (w.mass * e)
  on (a) (h : w.Stripe a (t,q)) (b i j) :
    cap q w.h (defect a (t,q) b i j ∘ w.field v t) (w.mass * e)

variable [RawKit]

def layer (v : RawField) := (w.R / w.L) • toFn (projectConn v)

structure Photo (v : RawField) (c : ℝ) : Prop where
  layer : L2 (cylVol.restrict w.zone) (w.layer v) (w.fee * c)
  roll : ∃ e : ℝ → ℝ, L2 volume e (w.pulseFee * c) ∧
    ∀ᵐ t ∂volume, |t-w.c.1| ≤ 0.0001*w.R → ∀ q, dist q w.c.2 ≤ 0.0001*w.R →
      w.Snapshot v t q c (e t)

variable {w} {v v' : RawField} {c c' : ℝ}

set_option backward.isDefEq.respectTransparency.types false in
lemma Photo.add (a : w.Photo v c) (b : w.Photo v' c') : w.Photo (v+v') (c+c') := by
  obtain ⟨e,g,r⟩ := a.roll
  obtain ⟨f,k,s⟩ := b.roll
  refine ⟨?_, e+f, by rw [mul_add]; exact g.ladd k, ?_⟩
  · unfold Window.layer
    rw [map_add, map_add, smul_add, mul_add]
    exact a.layer.ladd b.layer
  filter_upwards [r,s] with t i j
  intro h q d
  replace i := i h _ d
  replace j := j h _ d
  have x : w.field (v+v') t = w.field v t + w.field v' t := by
    funext z; simp [field,smul_add]
  constructor
  · rw [x,mul_add]
    exact i.full.ladd j.full
  · intro l
    rw [x,Pi.add_apply,mul_add]
    exact (i.off l).ladd (j.off l)
  · intro a l b p m
    rw [x,Pi.add_apply,mul_add]
    convert (i.on a l b p m).ladd (j.on a l b p m) using 1
    funext z
    simp [defect,dotProduct,mul_add,Finset.sum_add_distrib]

lemma Photo.zero : w.Photo 0 0 := by
  refine ⟨?_,0,?_,.of_forall ?_⟩
  · simp [Window.layer]
    exact ball.lzero
  · rw [mul_zero]
    exact ball.lzero
  · intro t _ q _
    have x : w.field 0 t = 0 := by funext z; simp [field]
    constructor
    · rw [x,mul_zero]; exact ball.lzero
    · intro; rw [x,Pi.zero_apply,mul_zero]; exact ball.lzero
    · intro a h b i j
      rw [x,Pi.zero_apply,mul_zero]
      have d : defect a (t,q) b i j ∘ (0 : S3 → Grain) = 0 := by
        funext z
        dsimp only [Function.comp_apply,defect]
        apply dotProduct_zero
      rw [d]
      exact ball.lzero

lemma Photo.sum {ι : Type} {f : ι → RawField} {S : Finset ι}
    (h : ∀ i ∈ S, w.Photo (f i) c) : w.Photo (∑ i ∈ S, f i) (S.card * c) := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa using (Photo.zero (w := w))
  | @insert i S k ih =>
    rw [Finset.sum_insert k,Finset.card_insert_of_notMem k, Nat.cast_add,
      Nat.cast_one,add_mul,one_mul, add_comm (_ * _)]
    exact (h _ (by simp)).add (ih fun j l => h j (by simp [l]))

omit [Period] [StagePt] [RawKit] in
lemma rms_of {E : Type} [NormedAddCommGroup E] {q} {f : S3 → E} {b : ℝ}
    (h : 0 < w.h) (k : cap q w.h f (w.mass*b)) : w.rms q f ≤ b := by
  rw [rms, Real.rpow_neg h.le, inv_mul_le_iff₀ (by positivity)]
  exact k.llpNorm

lemma Photo.fits (a : w.Photo v c) (r : 0 < w.R) (l : 0 < w.L) (k : c ≤ 1) :
    w.FitsProfile v := by
  obtain ⟨e,he,shot⟩ := a.roll
  have h : 0 < w.h := by unfold Window.h; positivity
  have bill (x : ℝ) (g : 0 ≤ x) : x*c ≤ x := mul_le_of_le_one_right g k
  refine ⟨a.layer.llpNorm.trans (bill w.fee (by unfold fee; positivity)), ?_⟩
  obtain ⟨j,g,m,d,i⟩ := he
  have capg : L2 volume (fun t => √(g t)) (w.pulseFee*c) := by
    refine ⟨j,g,m,?_,i⟩
    filter_upwards [d] with t b
    have u : 0 ≤ g t := (sq_nonneg _).trans b
    change ‖√(g t)‖^2 ≤ g t
    simp [u]
  refine ⟨_,fun _ => Real.sqrt_nonneg _, (L2_mem (Real.continuous_sqrt.comp_aestronglyMeasurable m.1)).mp ⟨_,capg⟩,
    capg.llpNorm.trans (bill w.pulseFee (by unfold pulseFee; positivity)), ?_⟩
  filter_upwards [d,shot] with t b s
  intro v q y
  replace s := s v q y
  have u : e t ≤ √(g t) := le_trans (le_abs_self _) (Real.le_sqrt_of_sq_le b)
  exact ⟨rms_of h (s.full.lmono (bill w.maxFee (by unfold maxFee mass; positivity))),
    fun k => (rms_of h (s.off k)).trans u, fun _ g _ _ _ => (rms_of h (s.on _ g ..)).trans u⟩

end Window

lemma recover {X : Type} [MeasurableSpace X] {μ : Hy (Measure X)}
    {P : Hy (X → ℝ → Prop)} {b : Hy ℝ} (hb : Ev (0 ≤ b))
    (h : Major μ (fun x t => Ev (P x (b*t)))) :
    Ev (∃ e, L2 μ e b ∧ ∀ᵐ x ∂μ, P x (e x)) := by
  obtain ⟨s,g,i,j,k⟩ := h
  have v : Ev (∀ x, s x → P x (b * √|g x|)) := by
    refine ev_forall.mpr fun x => ev_imp.mpr fun l => k x _ l
      (.of_forall (Real.sqrt_nonneg _)) ?_
    simp
    ugrow []
  filter_upwards [hb,i,j,v] with _ p l a d
  refine ⟨_,?_,l.mono d⟩
  have u : L2 μ (fun x => √|g x|) 1 := ball.lof_sq zero_le_one
    (by simpa using a.lnorm)
  simpa using u.lscale (g := fun x => b * √|g x|) p (fun _ => by simp [abs_of_nonneg p])

/-! ### Volume costs -/
section

variable [Request] [Design] [Scene] {R : Hy ℝ}

lemma cap_one (lo : Ev (0 ≤ R)) (hi : Ev (R ≤ 1)) (q : Hy S3) :
    (fun _ => (1 : ℝ)) ≲g[faint,cap q R] R ^ (1.5 : ℝ) := by
  apply (GBound.of_ball (.of_forall ball.lunit)).trans
  rw [show OneTwo.two.root = Real.sqrt from rfl]
  simp only [measureReal_restrict_apply MeasurableSet.univ, Set.univ_inter]
  have k := (lo.and hi).mono fun p => (S3.area_closedBall q p.1 p.2).2
  ugrow [lo,k]

omit [Request] [Design] [Scene] in
lemma ball_tensor {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y]
    {μ : Measure X} {ν : Measure Y} [SFinite μ] [SFinite ν]
    {f : X → ℝ} {g : Y → ℝ} {a b : ℝ} (i : L2 μ f a) (j : L2 ν g b)
    (hf : Measurable f) (hg : Measurable g) :
    L2 (μ.prod ν) (fun z => f z.1 * g z.2) (a*b) := by
  rw [mul_comm]
  apply ball.lunslice (i.lmul_norm j.lnonneg)
    ((hf.comp measurable_fst).mul (hg.comp measurable_snd)).aestronglyMeasurable
  apply Eventually.of_forall
  intro x
  refine (j.lscale (norm_nonneg (f x)) (fun _ => ?_)).lmono ?_
  · simp
  · simp [abs_of_nonneg j.lnonneg,mul_comm]

lemma prism {c : Hy ESU} (e : Ev (Leak.Rays.Edge c R)) :
    Major cylVol fun w t => zone c R w → 1 ≲[faint] R^2*t := by
  let f : Hy (ESU → ℝ) := fun z =>
    tick c.1 R z.1 * (Metric.closedBall c.2 R).indicator (fun _ => 1) z.2
  have p := e.mono (·.pos.le)
  have k : f ≲g[faint,L2 cylVol] R^2 := by
    obtain ⟨b,u,v⟩ := (cap_one p (e.mono (·.top)) c.2).lindicator
      (.of_forall measurableSet_closedBall)
    refine ⟨√(2*R)*b,?_,?_⟩
    · exact filter_all _ => ball_tensor (tick_l2 _ ¡p) ¡u
        (measurable_const.indicator (ear_ms ..))
        (measurable_const.indicator measurableSet_closedBall)
    · ugrow [p,v]
  majorize [k.major] with w t j
  intro hw
  refine .trans (.of_ev_eq ?_) j
  filter_upwards [hw,p] with _ h l
  have ⟨i,j⟩ := max_le_iff.mp (h.trans (by linarith : _ ≤ R))
  dsimp [f,tick]
  rw [Set.indicator_of_mem (show w.1 ∈ ear c.1 R from i),
    Set.indicator_of_mem (Metric.mem_closedBall.mpr j)]
  simp

end

/-! ### Window estimates

The shell samples on a spatial ball of radius `h`. If a stripe
is relevant, all these points lie in the doubled stripe. And
when testing defects we can move the center of the test to the
point itself, by Lipschitz regularity of the tooth.
-/

open scoped Years.TimePrice

attribute [local price_def] Window.h Window.mass Window.fee Window.pulseFee Window.maxFee
  Window.margin Bcore

def Window.discount (w : Window) := w.L ^ (-0.0125 : ℝ)

def Window.stripeWidth (w : Window) := w.R * w.L ^ (-0.1 : ℝ)

attribute [local price_def] Window.discount Window.stripeWidth

section lens
variable [Request] [Design] [Scene] [Pace] [Span] {i : HPane} {w : Hy Window}

lemma Valid.r (h : Valid i w) : Ev (0 < w.R) := h.shape.mono (·.pos)

lemma Valid.hpos (h : Valid i w) : Ev (0 < w.h) := by price [h.r,h.pos]

omit [Span] [Pace] in
lemma dear : 1 ≺[faint] N := scaleN.2.2 ▸ scaleN.1.one_strict

lemma Valid.bigL (h : Valid i w) : 1 ≺[faint] w.L := by price [h.big,dear]
lemma Valid.hsmall (h : Valid i w) : Ev (w.h ≤ 0.00001 * w.R) := by
  price [h.r,h.pos,h.bigL]

lemma Valid.htop (h : Valid i w) : Ev (w.h ≤ 1) := by
  price [h.hsmall, h.shape.mono (·.top)]

lemma Valid.wide (h : Valid i w) :
    Space w.c w.R w.discount (P (mark i)) where
  edge := h.shape
  posQ := .of_forall (P_pos _)
  pos := by price [h.pos]
  small := by price [h.pos,h.big]
  gap := by price [h.pos,h.r,h.size]

lemma Valid.pitch (h : Valid i w) : Ev (pitch w.R w.discount = w.stripeWidth) := by
  unfold Edge.pitch
  price [h.r,h.pos]

structure Bench (i : HPane) (w : Hy Window) (t : Hy ℝ) (q : Hy S3) : Prop extends Valid i w where
  time : Ev (|t-w.c.1| ≤ 0.0001*w.R)
  dist : Ev (dist q w.c.2 ≤ 0.0001*w.R)

namespace Bench
variable [LocalGeoAPI] {t : Hy ℝ} {q y : Hy S3}

omit [LocalGeoAPI] in
lemma timing (h : Bench i w t q) : Ev (|t-w.c.1| ≤ w.R) := by price [h.time,h.toValid.r]

lemma close (h : Bench i w t q) : Note.Covers (zone w.c w.R) t q w.h := by
  intro y d
  filter_upwards [d,h.time,h.dist,h.toValid.hsmall,h.toValid.r] with _ d s m l r
  exact (cdist_le_dist _ _).trans (max_le
    ((Real.dist_eq ..).trans_le (s.trans (by linarith only [r])))
    ((dist_triangle _ _ _).trans ((add_le_add ((Metric.mem_closedBall.mp d).trans l) m).trans
      (by linarith only [r]))))

omit [Pace] [Span] in
lemma gap {y q : Hy S3} {r : Hy ℝ} (t : Hy ℝ) (d : Ev (y ∈ Metric.closedBall q r)) :
    Ev (cdist (t,q) (t,y) ≤ r) := by
  filter_upwards [d] with _ l
  refine (cdist_le_dist _ _).trans ?_
  simpa [Prod.dist_eq,dist_comm q y] using Metric.mem_closedBall.mp l

open Leak.Rays
variable [Stripe] {a : Sense}

lemma reach (h : Bench i w t q) (d : Ev (y ∈ Metric.closedBall q w.h)) (a) :
    Ev (abs (|su a (t,q)| - |su a (t,y)|) ≤ 0.5 * w.stripeWidth) := by
  have l : Ev (10*w.h ≤ 0.5*w.stripeWidth) := by
    price [h.pos,h.toValid.r,h.toValid.bigL]
  exact filter_all _ => (abs_abs_sub_abs_le_abs_sub _ _).trans
    ((Stripe.su_dist _ _ _).trans
      ((mul_le_mul_of_nonneg_left ¡(gap t d) (by norm_num)).trans ¡l))

lemma dull (h : Bench i w t q) (k : Ev (∀ a, ¬ w.Stripe a (t,q))) :
    Note.Covers (Outside w.c w.R w.discount) t q w.h := by
  intro y d
  refine ⟨h.close _ d, fun p a => ?_⟩
  filter_upwards [k,p,h.reach d a,h.toValid.pitch] with _ k p b e
  rw [e]
  by_contra! l
  exact k a ⟨p,show _ ≤ w.stripeWidth by linarith only [l, le_trans (le_abs_self _) b]⟩

omit [LocalGeoAPI] [Stripe] in
lemma compass (h : Bench i w t q) (k : Ev (w.Stripe a (t,q))) :
    Compass w.c w.R w.discount (P (mark i)) := ⟨h.toValid.wide,k.mono (·.1)⟩

lemma vivid (h : Bench i w t q) (k : Ev (w.Stripe a (t,q))) :
    Note.Covers (Inside w.c w.R w.discount a) t q w.h := by
  intro y d
  refine ⟨h.close _ d, ?_⟩
  filter_upwards [k,h.reach d a,h.toValid.pitch] with _ k b e
  rw [e]
  have l : _ ≤ w.stripeWidth := k.2
  linarith only [abs_le.mp b,l]

variable [Stage] [StageDuo] [Pencil.API]

lemma tooth_move (h : Bench i w t q) (k : Ev (w.Stripe a (t,q)))
    (d : Ev (y ∈ Metric.closedBall q w.h)) (b j) :
    ‖(arrow a (t,q)).tooth b j - (arrow a (t,y)).tooth b j‖ ≲[faint] w.h / w.R := by
  have p := h.compass k
  have m := p.near (h.close _ (h.toValid.hpos.mono fun r => Metric.mem_closedBall_self r.le))
  apply ((glass_tooth b j).lip (p.lucid m a) (p.lucid (p.near (h.close _ d)) a)).trans
  have di : Ev (‖q.val-y.val‖ ≤ w.h) := d.mono fun l =>
    (dist_eq_norm ..).symm.trans_le ((dist_comm q y).trans_le l)
  have dj : Ev (Dist.dist ((t,q) : ESU) (t,y) ≤ w.h) :=
    d.mono fun l => by simpa [Prod.dist_eq,dist_comm q y] using Metric.mem_closedBall.mp l
  have e := ink_lip (b := faint) (fun _ => (cloth_ink _).lesser (by decide)) (t,q) (t,y)
  have n := (gap t d).mono fun l =>
    (Stripe.nun_dist a _ _).trans (mul_le_mul_of_nonneg_left l (by norm_num))
  simp only [View.lens,arrow,scope, Prod.norm_def, Prod.fst_sub,Prod.snd_sub]
  have dj' : Ev (0 ≤ Dist.dist ((t,q) : ESU) (t,y)) := .of_forall dist_nonneg
  exact .max (by ugrow [di,p.top,p.posR]) (.max (e.trans (by ugrow [dj,dj',p.top,p.posR]))
    (by ugrow [n,p.posR,p.axis_lo m]))

end Bench
end lens

section camera

variable [Request] [Design] [Scene]
/-- A camera can snapshot the field at the selected space-time scales.
Use the base budget for the whole patch, and a better one on sectors
(arising from a cheap local L² bill) with a generic L² spike in time.
For defects this request is on the *moving* test; we freeze the
test direction after applying `tooth_move`. -/
def cost (w : Hy Window) : Hy ℝ :=
  √(w.L / w.R) * (w.h / w.R * √tax)

def burst (w : Hy Window) (z : Hy ℝ) : Hy ℝ := cost w * (w.discount^2 * (√w.R*z))

def relief [Period] [StagePt] (v : RawField) (a b j l) (y : ESU) :=
  (arrow a y).dent b j l (toFn v y)

variable [Pace] [Span]

abbrev hood (w : Hy Window) : Region := zone w.c w.R

structure Camera [RawKit] [Stage] (i : HPane) (w : Hy Window) (v : Hy RawField) : Prop where
  layer : Major cylVol fun y z => hood w y →
    ‖toFn (projectConn v) y‖ ≲[faint] w.R * w.L ^ (0.04 : ℝ) * z
  sees : Major volume fun t z => ∀ q : Hy S3, Bench i w t q →
    row t (toFn v) ≲g[faint,cap q w.h] cost w ∧
    (Ev (∀ a, ¬ w.Stripe a (t,q)) → row t (toFn v) ≲g[faint,cap q w.h] burst w z) ∧
    ∀ a, Ev (w.Stripe a (t,q)) → ∀ b j l,
      row t (relief v a b j l) ≲g[faint,cap q w.h] burst w z

omit [Pace] [Span] in
lemma spend {X E : Type} [MeasurableSpace X] [NormedAddCommGroup E]
    {μ : Hy (Measure X)} {f : Hy (X → E)} {a b : Hy ℝ} (h : f ≲g[faint,L2 μ] a)
    (p : Ev (0 < b)) (k : a ≺[faint] b) : Ev (L2 μ f b) := by
  obtain ⟨c,g,l⟩ := h
  have cb : Ev (c ≤ b) := by ugrow [p,k,l]
  exact filter_all _ => (¡g).lmono ¡cb

omit [Request] [Design] [Scene] [Pace] [Span] in
lemma defect_scale [Period] [StagePt] (w : Window) (a) (t) (q) (b j l) (v) :
    Window.defect a (t,q) b j l ∘ w.field v t =
      (w.R^2 / w.L) • (fun y => (arrow a (t,q)).dent b j l (toFn v (t,y))) := by
  funext y
  let x := arrow a (t,q)
  let f := View.ribs j (toFn v (t,y))
  exact dotProduct_smul _ (x.tooth b l) f

variable {i : HPane} {w : Hy Window}

attribute [local price_def] burst cost tax

omit [Pace] [Span] in
lemma ribs_price (j) (f : Hy Grain) :
    ‖View.ribs j f‖ ≲[faint] ‖f‖ := by
  have : Ev (‖View.ribs j f‖ ≤ ‖f‖) :=
    .of_forall ((pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr
      fun i => norm_le_pi_norm f (.inr (j,i)))
  ugrow [this]

omit [Pace] [Span] in
lemma spend_scaled {q : Hy S3} {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : Hy (S3 → E)} {a b c : Hy ℝ}
    (h : f ≲g[faint,cap q w.h] a) (p : Ev (0 < b)) (k : c*a ≺[faint] b) :
    Ev (cap q w.h (c • f) b) :=
  spend (h.lscale (fun _ => by
    simp only [Pi.smul_apply,norm_smul,Real.norm_eq_abs]; ugrow [])) p k

variable [Stage] [StageDuo] [Pencil.API] [Leak.Rays.Stripe] [LocalGeoAPI]
variable {t z : Hy ℝ} {q : Hy S3} {v : Hy RawField}

lemma freeze (h : Bench i w t q) {a} (k : Ev (w.Stripe a (t,q))) (tick : 1 ≲[faint] √w.R*z)
    (f : row t (toFn v) ≲g[faint,cap q w.h] cost w)
    {b j l} (g : row t (relief v a b j l) ≲g[faint,cap q w.h] burst w z) :
    (fun y => (arrow a (t,q)).dent b j l (toFn v (t,y))) ≲g[faint,cap q w.h] burst w z := by
  suffices
      (fun y => (arrow a (t,q)).dent b j l (toFn v (t,y)) - relief v a b j l (t,y))
          ≲g[faint,cap q w.h] burst w z by
    simpa [row] using this.ladd g
  apply GBound.trans (f.lscaleOn (s := w.h/w.R) (· ∈ Metric.closedBall q w.h)
    (.of_forall (ae_restrict_mem measurableSet_closedBall)) _)
  · price [tick,h.toValid.r,h.toValid.bigL,h.pos]
  · intro y d
    simp only [relief,View.dent, ← sub_dotProduct]
    exact toll_dot (h.tooth_move k d b l) (ribs_price j _)

variable [RawKit]

lemma Camera.click (h : Valid i w) (d : Camera i w v) :
    Major volume fun t z => ∀ q : Hy S3, Bench i w t q →
      Ev (w.Snapshot v t q w.margin (w.pulseFee * w.margin * z)) := by
  majorize [d.sees,pulse h.shape,Major.nonneg] with t z g l zp q s
  obtain ⟨f,o,n⟩ := g q s
  have tick := l s.timing
  have zpos : Ev (0 < z) := by ugrow [zp,tick]
  have fcost : (w.R^2 / w.L)*cost w ≺[faint] w.maxFee*w.margin := by
    price [h.big,h.pos,h.r,dear]
  have ncost : (w.R^2 / w.L)*burst w z ≺[faint] w.mass * (w.pulseFee*w.margin*z) := by
    price [h.big,h.pos,h.r,dear,zpos]
  have nf : Ev (0 < w.maxFee*w.margin) := by price [h.pos,h.r]
  have nn : Ev (0 < w.mass * (w.pulseFee*w.margin*z)) := by price [h.pos,h.r,zpos]
  have off : Ev ((∀ a, ¬ w.Stripe a (t,q)) →
      cap q w.h (w.field v t) (w.mass * (w.pulseFee*w.margin*z))) :=
    ev_imp.mpr fun k => spend_scaled (o k) nn ncost
  have on : Ev (∀ a, w.Stripe a (t,q) → ∀ b j l,
      cap q w.h (Window.defect a (t,q) b j l ∘ w.field v t)
        (w.mass * (w.pulseFee*w.margin*z))) := by
    refine eventually_all.mpr fun a => ev_imp.mpr fun k => eventually_all.mpr fun b =>
      eventually_all.mpr fun j => eventually_all.mpr fun l => ?_
    filter_upwards [spend_scaled (freeze s k tick f (n _ k b j l)) nn ncost] with _ p
    rw [defect_scale]
    exact p
  exact filter_all _ => ⟨¡(spend_scaled f nf fcost),¡off,¡on⟩

lemma Camera.photo (h : Valid i w) (d : Camera i w v) : Ev (w.Photo v w.margin) := by
  have j : Ev (L2 (cylVol.restrict w.zone) (w.layer v) (w.fee*w.margin)) := by
    apply spend (a := w.R^2*w.L^(-0.96 : ℝ))
    · have m : Ev (MeasurableSet w.zone) :=
        .of_forall (measurableSet_le
          ((continuous_cdist.comp (continuous_id.prodMk continuous_const)).measurable)
          measurable_const)
      rw [gbound_major_two, Major.restrict_iff m]
      majorize [d.layer] with y z l e
      have k : hood w y :=
        filter_all _ => le_trans ¡e (mul_le_mul_of_nonneg_right (by norm_num) (¡h.r).le)
      simp only [Window.layer, Pi.smul_apply,norm_smul,Real.norm_eq_abs]
      price [h.r,h.pos,l k]
    · price [h.r,h.pos]
    · price [h.r,h.pos,h.bigL]
  let P : Hy (ℝ → ℝ → Prop) := fun t r =>
    |t-w.c.1| ≤ 0.0001*w.R → ∀ q, dist q w.c.2 ≤ 0.0001*w.R →
        w.Snapshot v t q w.margin r
  have k : Major volume (fun t z => Ev (P t (w.pulseFee*w.margin*z))) := by
    majorize [d.click h] with t z k
    exact ev_imp.mpr fun l => ev_forall.mpr fun q => ev_imp.mpr fun m => k q ⟨h,l,m⟩
  have l := recover (P := P) (b := w.pulseFee*w.margin) (by price [h.r,h.pos]) k
  exact filter_all _ => ⟨¡j,¡l⟩

end camera

section

variable [Request] [Design] [Scene] [Pace] [Span] {i : HPane} {w : Hy Window}
variable {p : Hy ℝ} {x : Hy RunField}
variable [Leak.Rays.Angular] [TimeAPI]
variable {E : Type} [NormedAddCommGroup E] {f : Bill} {W : Region}
variable {g : Hy (ESU → E)}

lemma Fare.look {d : Hy ℝ} (m : Fare w.c w.R (P (mark i)) x d W f)
    (h : Valid i w) (r : Fine (P (mark i)) x)
    (k : ∀ y : Hy ESU, ‖g y‖ ≲[faint] f y) :
    Major volume fun t z => ∀ q : Hy S3, Bench i w t q → Note.Covers W t q w.h →
      row t g ≲g[faint,cap q w.h] cost w ∧
      row t g ≲g[faint,cap q w.h] (cost w * (d^2 * (√w.R*z))) := by
  majorize [Note.ball m h.shape tax_pos r h.hpos] with t z a q b l
  replace a := a b.timing q l
  have c (y : Hy S3) :
      ‖row t g y‖ ≲[faint] √(w.L/w.R) * ‖(√(P (mark i)))⁻¹ * f (t,y)‖ := by
    simp only [row,Real.norm_eq_abs]
    price [k (t,y),h.r,h.pos,h.size]
  unfold cost
  exact ⟨(a _ (.inl (.refl _))).lscale c,
    ((a _ (.inr (.refl _))).lscale (s := √(w.L/w.R)) c).trans
      (.of_ev_eq (.of_forall (mul_assoc ..).symm))⟩

end
section

variable [Request] [Design] [Scene] [KitSym] [Front.RakeData] [Stage] [Kit] [RawKit]
variable [Front.RakeBasic] [Leak.Rays.RayShape] [Leak.Rays.Stripe] [Leak.Rays.Angular]
variable [Leak.ZAPI] [BaseAPI] [TimeAPI] [RoughAPI] [DemodAPI] [Front.RakePositive]
variable [TieSym] [Pencil.API] [KitSymOK] [Light] [StageDuo] [LabelAPI]
variable [Trails] [StageOK] [AlphaAPI]
variable [Pace] [Span] [LocalGeoAPI]

lemma Manifest.camera {i : HPane} {w : Hy Window} {p : Hy ℝ} {x : Hy RunField}
    (hx : Manifest p (P (mark i)) x) (h : Valid i w) (r : Fine (P (mark i)) x) :
    Camera i w (band p x) := by
  have k := h.wide
  constructor
  · majorize [Note.major_paid (hx.taxi k.room), prism h.shape] with y z m s j
    replace m := m j (s j)
    change ‖cord p x y‖ ≲[faint] _
    price [m,h.r,h.pos,h.bigL]
  · have c (y : Hy ESU) : ‖shape p x y‖ ≲[faint] load p x y := (hx.cargo _).1
    have m := (hx.fare k.room).look h r (g := shape p x) c
    have n := (hx.off_fare k.room k.off r).look h r (g := shape p x) c
    have d := Major.all fun (e : Compass w.c w.R w.discount (P (mark i))) =>
      Major.all fun a => Major.all fun b => Major.all fun j => Major.all fun l =>
        (hx.dent e a b j l).look h r (g := relief (band p x) a b j l) (fun _ => .refl _)
    majorize [m,n,d] with t z mf nf df q s
    exact ⟨(mf q s s.close).1,
      fun a => (nf q s (s.dull a)).2,
      fun a b _ _ _ => (df (s.compass b) a _ _ _ q s (s.vivid b)).2⟩

end

/-! ### RMS bound on corrections

High correction frequencies in relation to the shell are
negligible: either a sleeping event, or the tile must be much
smaller than the shell, so the correction is sampled remotely.
Lower frequency corrections are negligible for the target by
pure size.
-/

def Window.fleck (w : Window) := w.L ^ (0.03 : ℝ)

attribute [local price_def] Window.fleck burst cost tax Cedge

section

variable [Request] [Design] [Scene] [Pace] [Span] [LocalGeoAPI] [Leak.Rays.Stripe]
variable {w : Hy Window} {i : HPane}

/-- A term that is cheap even without looking in balls. -/
structure Fleck [RawKit] (w : Hy Window) (v : Hy RawField) : Prop where
  size (y : Hy ESU) (k : hood w y) : ‖toFn v y‖ ≲[faint] w.fleck / w.R^2
  layer (y : Hy ESU) (k : hood w y) : ‖toFn (projectConn v) y‖ ≲[faint] w.fleck / w.R

lemma remote [GoodSpan] [Mosaic] [SiteAPI] {e : Hy Event} {y : Hy ESU}
    (h : Valid i w) (k : hood w y) (u : Playing i e)
    (act : Ev (e.tile.Active e.k)) (hi : Ev (N ^ (2*Cedge) < e.k*w.R)) :
    Ev (0.000002*e.tile.R ≤ cdist y e.center) ∧ 1 ≺[faint] e.k * cdist y e.center := by
  obtain ⟨C,_,s⟩ := u.site
  have r := s.mono (·.pos)
  have g := s.mono (·.gear)
  have tiny : e.tile.R ≺[faint] w.R := by
    unfold Tile.Active at act
    rcases ev_or.mp act with l|l
    · price [r,g,h.r,h.pos,h.big,h.size,dear,l,u.gear]
    · price [r,h.r,dear,l,hi]
  have d : Ev (w.R ≤ 50 * (e.tile.R + cdist y e.center)) := by
    filter_upwards [h.shape,s,k] with _ a b c
    have g := abs_le.mp (Leak.Rays.Stripe.width_dist w.c e.center)
    linarith only [c, g, cdist_triangle w.c y e.center, cdist_comm w.c y, a.lo,b.place,
      b.pos,cdist_nonneg y e.center]
  price [d,h.r,r,tiny,hi,dear]

variable [RawKit]

lemma fleck [GoodSpan] [Mosaic] [SiteAPI] {e : Hy Event} {v : Hy RawField} {b : Hy ℝ}
    (h : Valid i w) (m : Ev (e ∈ events)) (mild : Score i e v)
    (hb : b ≲[faint] N) : Fleck w (b • v) := by
  obtain ⟨C,_,s⟩ := exists_site m
  have ep := s.mono (·.one)
  have tiny (y : Hy ESU) (k : hood w y) (hi : Ev (N ^ (2*Cedge) < e.k*w.R)) :
      Ev (fieldMag e.k v y ≤ 1) := by
    have l : fieldMag e.k v y ≺[coarse] 1 := by
      by_cases j : Playing i e ∧ Ev (e.tile.Active e.k ∧ e.k ≤ e.tile.G)
      · obtain ⟨r,p⟩ := remote h k j.1 (j.2.mono (·.1)) hi
        exact mild.remote _ r p
      · exact mild.sleep j y
    ugrow [l]
  have vcost (y : Hy ESU) (k : hood w y) :
      ‖toFn v y‖ ≲[faint] (N^(2*Cedge)/w.R)^2 ∧
      ‖toFn (projectConn v) y‖ ≲[faint] N^(2*Cedge)/w.R := by
    rcases ev_or.mp (.of_forall (lt_or_ge (N ^ (2*Cedge)) (e.k*w.R))) with p | p
    · have l := tiny y k p
      unfold fieldMag at l
      price [l,h.r,ep,h.shape.mono (·.top)]
    · have l := mild.point y
      unfold fieldMag at l
      price [l,h.r,ep,p]
  constructor <;> intro y k <;>
    simp only [LinearMap.map_smul_of_tower, Pi.smul_apply, norm_smul,Real.norm_eq_abs] <;>
    price [vcost y k,h.r,h.pos,h.big,hb]

variable [Stage] [StageDuo] [Pencil.API] {v : Hy RawField}

lemma Fleck.camera (f : Fleck w v) (h : Valid i w) : Camera i w v := by
  constructor
  · majorize [prism h.shape] with y z d k
    price [h.r,h.pos,h.bigL,d k,f.layer y k]
  majorize [pulse h.shape] with t z d q s
  have full : row t (toFn v) ≲g[faint,cap q w.h] (w.fleck/w.R^2 * w.mass) := by
    refine (cap_one (h.hpos.mono (·.le)) h.htop q).lscaleOn (· ∈ Metric.closedBall q w.h)
      (.of_forall (ae_restrict_mem measurableSet_closedBall)) ?_
    intro y l
    simpa using f.size _ (s.close y l)
  have cheap : row t (toFn v) ≲g[faint,cap q w.h] burst w z :=
    full.trans (by price [d s.timing,h.r,h.pos,h.bigL])
  refine ⟨full.trans (by price [h.r,h.pos,h.bigL]),fun _ => cheap,?_⟩
  intro a k b j l
  refine cheap.ldomOn (· ∈ Metric.closedBall q w.h)
    (.of_forall (ae_restrict_mem measurableSet_closedBall)) ?_
  intro y u
  exact (toll_dot ((glass_tooth b l).price ((s.compass k).lucid (h.wide.near (s.close y u)) a))
    (ribs_price j _)).trans (.of_ev_eq (.of_forall (one_mul _)))

end

/-! ### Collecting the profile -/
section

open Finset

variable [Request] [Design] [Scene]

lemma all_sum [CutAPI] [Kit] [UIdx] (x : RunField) :
    ∑ p ∈ allBands, band p x = injectPair x := by
  simp [band,← LinearMap.sum_apply, ← MatOp.run_sum, cutTop_sum]

variable [Mosaic]

lemma event_sum [UIdx] (f : Event → RawField) :
    ∑ e ∈ events, f e =
      ∑ k ∈ dyads, ∑ t ∈ tiles k, (f ⟨k,t,false⟩ + f ⟨k,t,true⟩) := by
  classical
  unfold events
  rw [sum_biUnion]
  · refine sum_congr rfl fun k _ => ?_
    rw [sum_image]
    · rw [sum_product]
      refine sum_congr rfl fun t _ => ?_
      rw [Fintype.sum_bool,add_comm]
    · rintro ⟨a,b⟩ _ ⟨c,d⟩ _ h
      exact Prod.ext (congrArg Event.tile h) (congrArg Event.flip h)
  · intro k _ l _ n
    apply disjoint_left.mpr
    intro e hk hl
    obtain ⟨_,_,rfl⟩ := mem_image.mp hk
    obtain ⟨_,_,h⟩ := mem_image.mp hl
    exact n (congrArg Event.k h).symm

variable [Pace] [Span] [Kit] [Stage] [TieSym] [Tie] [TieFormula]

omit [Pace] in
lemma tie_sum (x : Hy RunField) :
    Ev (tie (injectPair x) (injectPair x) =
      ∑ p ∈ dyads, ∑ q ∈ dyads, ∑ e ∈ events, e.correction p q x x) := by
  filter_upwards [TieFormula.tie_eq] with _ h
  rw [h,sum_comm]
  apply sum_congr rfl
  intro p hp
  rw [sum_comm]
  refine sum_congr rfl fun q hq => ?_
  rw [event_sum]
  refine sum_congr rfl fun k hk => sum_congr rfl fun t _ => ?_
  simp [Event.correction,hk,hp,hq,Event.turnRaw]

variable [RawKit] [SiteAPI] [GoodSpan] [ScoreAPI] [LocalGeoAPI] [Leak.Rays.Stripe]
variable [StageDuo] [Pencil.API]

lemma appendix {i : HPane} {w : Hy Window} (h : Valid i w) {x : Hy RunField}
    (hx : Tested i x) {θ : Hy ℝ} (ht : θ ≲[faint] N / P (mark i)) :
    Ev (w.Photo (θ • tie (injectPair x) (injectPair x))
      (dyads.card * (dyads.card * (events.card * w.margin)))) := by
  have all : Ev (∀ (p q : ℝ), ∀ e ∈ events, w.Photo (θ • e.correction p q x x) w.margin) := by
    refine ev_forall.mpr fun p => ev_forall.mpr fun q => ev_forall.mpr fun e =>
      ev_imp.mpr fun m => ?_
    have f := fleck h m (ScoreAPI.score hx hx m p q) (b := θ * P (mark i)) (by price [ht])
    filter_upwards [(f.camera h).photo h] with _ u
    simpa only [Event.token,smul_smul, mul_inv_cancel_right₀ (P_pos _).ne'] using u
  filter_upwards [tie_sum x, all] with _ e l
  simp only [e, Finset.smul_sum]
  exact .sum fun p _ => .sum fun q _ => .sum (l p q)

end

variable [Request] [Design] [Scene] [KitSym] [Front.RakeData] [Stage] [Kit] [RawKit]
variable [Front.RakeBasic] [Leak.Rays.RayShape] [Leak.Rays.Stripe] [Leak.Rays.Angular]
variable [Leak.ZAPI] [BaseAPI] [TimeAPI] [RoughAPI] [DemodAPI] [Front.RakePositive]
variable [Pace] [Timing] [BreachAPI] [CutAPI] [RunAPI] [Leak.BandAPI]
variable [SpectralAPI] [StationAPI] [ExtractionBandsAPI] [SlotAPI] [ExposeAPI] [BandsAPI] [RawStation]
variable [TieSym] [Pencil.API] [KitSymOK] [Light] [StageDuo] [LabelAPI]
variable [Trails] [StageOK] [AlphaAPI]
variable [Mosaic] [SiteAPI] [LocalGeoAPI] [DyadAPI] [ScoreAPI] [Tie] [TieFormula]

lemma rms : RMSAPI where
  profile := by
    intro _ _ i w h x hx kw θ ht
    have single : Ev (∀ p ∈ allBands, w.Photo (band p x) w.margin) :=
      ev_forall.mpr fun _ => ev_imp.mpr fun m => ((stamp hx m).camera h kw).photo h
    have inexpensive : Ev (allBands.card * w.margin +
        dyads.card * (dyads.card * (events.card * w.margin)) ≤ 1) := by
      price [h.bigL,h.pos,allBands_card,dyads_card,SiteAPI.card]
    filter_upwards [single, appendix h hx ht, h.r, h.pos, inexpensive] with _ a b r p k
    have u := Window.Photo.sum a
    rw [all_sum] at u
    exact (u.add b).fits r p k

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Null.Edge.rms

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Null.Edge
