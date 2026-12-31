module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Room.Zones.Spoke
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Room.Zones.Meridian
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseZPrice
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.Geo.Shore

/-!
# The transverse field on a shoulder

Under the sweep specification, we prove:
* stability of the regions for fine motions;
* analytic control of the conormal, and a bound relating it to
  radial;
* test paths by transverse depth correction;
* the short-strip requirements.

The longer radial transports for the solver are below.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Room.Zones

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

noncomputable section
open scoped D.Geo.Shore

section
namespace Face

open Ultra ZoomCalc

open Radial hiding Loc radius ray
open AxK
variable [Zoom]

/-! ## Two modes

For a motion allowed by the specifications, we will follow the
path either as a near (pace) motion or a palm (breeze) motion.
They admit much the same arguments; the flag here selects palm. -/

section
variable (F : Face)

def field (a : ℝ) : Bool → Set Pin
  | false => F.pocket a
  | true => F.pocket a ∩ F.roost

def broad : Bool → Pin → Pin → Prop
  | false => F.frame.pace
  | true => F.breeze.wind F.frame

def rate : Bool → ℝ
  | false => F.frame.T
  | true => max F.frame.T F.breeze.J

def follow (m : Bool) (x y : Pin) : Prop :=
  F.broad m x y ∧ (x ∈ F.exposure → F.relative x y)

def trails (a : ℝ) (m : Bool) : Roger :=
  travels (F.field a m) (F.follow m)

structure Level (a : ℝ) : Prop extends F.OK where
  lev : a ∈ levels

structure Spot (a : ℝ) (m : Bool) (x : Pin) : Prop extends F.Level a where
  mem : x ∈ F.field a m
  hot : x ∈ F.hot a

/-- Arc through a spot, in broad motion; it need not be staying in
the zone or following the depth (yet). -/
structure Braid (a : ℝ) (m : Bool) (p : K → Pin) : Prop extends F.Spot a m (p 0) where
  arc : Arc p
  move : ∀ t ∈ delta, F.broad m (p 0) (p t)

/-- Hot probe. -/
structure Trail (a : ℝ) (m : Bool) (p : K → Pin) : Prop extends F.Braid a m p where
  rel : ∀ t ∈ delta, F.relative (p 0) (p t)

end

variable {F : Face} {a : ℝ} {m : Bool} {x y z : Pin} {p : K → Pin}

theorem trail_probe (h : p ∈ F.trails a m) : p ∈ F.probes a := by
  cases m
  · exact .inl h
  · exact .inr h

theorem probe_trail (h : p ∈ F.probes a) : ∃ m, p ∈ F.trails a m :=
  h.elim (fun h => ⟨false, h⟩) fun h => ⟨true, h⟩

theorem field_pocket (h : x ∈ F.field a m) : x ∈ F.pocket a := by
  cases m; exact h; exact h.1

theorem trail_mem (h : F.Trail a m p) : p ∈ F.trails a m :=
  ⟨h.arc, h.mem, fun _ ht => ⟨h.move _ ht, fun _ => h.rel _ ht⟩⟩

theorem OK.rate_lb (h : F.OK) : 0 ≤ F.rate m := by
  have l := h.sp.trans h.pace
  cases m; exact l; exact le_max_of_le_left l

namespace broad

theorem refl (F : Face) (m : Bool) (x : Pin) : F.broad m x x := by
  cases m
  · exact Frame.pace.refl ..
  simp [broad, Breeze.wind, stride]

theorem symm (h : F.broad m x y) : F.broad m y x := by
  cases m
  · exact Frame.pace.symm h
  rcases h with ⟨a, b, c, d, e⟩
  refine ⟨high_rev a, ?_, high_rev c, high_rev d, ?_⟩
  · simpa only [← mul_neg, neg_sub] using b.neg
  · simpa only [stride, ← neg_div, neg_sub] using e.neg

theorem trans (h : F.broad m x y) (h' : F.broad m y z) : F.broad m x z := by
  cases m
  · exact Frame.pace.trans h h'
  rcases h with ⟨a, b, c, d, e⟩
  rcases h' with ⟨a', b', c', d', e'⟩
  refine ⟨high_follow a a', ?_, high_follow c c', high_follow d d', ?_⟩
  · simpa only [← mul_add, sub_add_sub_cancel] using b'.add b
  · simpa only [stride, ← add_div, sub_add_sub_cancel] using e'.add e

theorem rad (h : F.broad m x y) :
    High (F.rate m) ((srad y.2 - srad x.2) / F.frame.σ) := by
  cases m; exact h.2; exact h.2.2.2.2

theorem round (h : F.broad m x y) (o : F.OK) (hx : ExactPrice 0 (srad x.2)) :
    ExactPrice 0 (srad y.2) := by
  zprice [hx, h.rad, o.rate_lb (m := m), o.sigma_price, o.sp]

variable [ArcTheory] [AxK.Theory]

theorem fine (o : F.OK) (hx : Low 0 (srad x.2)) (hy : High F.width (y-x)) :
    F.broad m x y := by
  cases m
  · exact Frame.pace.fine o.sp o.sigma_price.low o.width hy
  have l : max F.frame.T F.breeze.J + F.sp ≤ F.width := by
    rw [← max_add_add_right]; exact max_le o.width o.J_width
  have w : F.breeze.J ≤ F.width := by linarith [o.J_width, o.sp]
  have d : High F.width (y.2 - x.2) := hy.snd
  have r := ray_high hx (o.J.trans w) d
  refine ⟨(hy.mono w).fst, ?_, r.mono w, (r.apply 3).mono (by linarith [o.sp]), ?_⟩
  · have t : High F.width (y.2 0 - x.2 0) := d.apply 0
    zprice [o.μ, w, t]
  change High _ ((srad y.2 - srad x.2) / _)
  zprice [rad_high d, l, o.sigma_price]

theorem slide (h : F.broad m x y) (o : F.OK) (hx : ExactPrice 0 (srad x.2))
    {r r' : K} (hr : High 0 r)
    (d : High (F.rate m) ((r'-r)/F.frame.σ)) :
    F.broad m (shifted x r) (shifted y r') := by
  have hi : High (F.rate m) (r'-r) := by zprice [d, o.sigma_price, o.sp]
  have hr' : High 0 r' := by zprice [hr, hi.mono o.rate_lb]
  have s := step_small hx.low hr
  have s' := step_small (h.round o hx).low hr'
  cases m
  · exact pace_slide (o.sp.trans o.pace) hx.low h hr.price s s' hi d
  change F.breeze.wind F.frame (x.1, slid x.2 r) (y.1, slid y.2 r')
  simp only [Breeze.wind, slid_time, s.points, s'.points]
  rcases h with ⟨a, b, c, e, f⟩
  refine ⟨a, b, c, e, ?_⟩
  change High _ ((srad _ - srad _) / _)
  rw [s'.rad, s.rad, add_sub_add_comm, add_div]
  exact f.add d

theorem step (h : F.broad m x y) (o : F.OK) (hx : ExactPrice 0 (srad x.2))
    {d : K} (hd : High (F.rate m) d) : F.broad m x (shifted y (F.frame.σ*d)) := by
  simpa only [shifted_zero] using h.slide o hx High.zero
    (r' := F.frame.σ*d) (by rw [sub_zero]; zprice [hd, o.sigma_price])

theorem wide (o : F.OK) (hx : ExactPrice 0 (srad x.2)) :
    WideZ {y | F.broad m x y} :=
  ⟨F.width, fun _ h _ hz =>
    trans h (fine o (round h o hx).low hz)⟩

end broad

/-! ## Relative depth -/

structure Drift (F : Face) (x y : Pin) : Prop where
  pos : 0 < F.retreat x
  slow : High 0 ((F.retreat y - F.retreat x) / F.retreat x)
  move : F.relative x y

namespace Drift
variable (h : F.Drift x y)
include h

theorem pos' : 0 < F.retreat y := by
  zprice +sign [h.pos, h.slow]

theorem high : High 0 ((F.depth y - F.depth x) / (|F.depth x| + F.retreat x)) := h.move

theorem ratio : ExactPrice 0 ((|F.depth y| + F.retreat y) / (|F.depth x| + F.retreat x)) := by
  zprice +sign [h.pos, h.slow, h.high]

theorem rev : F.relative y x := by
  unfold relative; zprice [h.ratio, h.high]

theorem trans (h' : F.relative y z) : F.relative x z := by
  unfold relative at *
  rw [← sub_add_sub_cancel (F.depth z) (F.depth y)]
  zprice [h.ratio, h.high, h']

theorem score_high (hx : F.Depth x) (hy : F.Depth y) (p : Price 0 (F.score x)) :
    High 0 (F.score y - F.score x) := by
  rw [hy.score, hx.score]
  rw [hx.score] at p
  have a := h.pos.ne'
  have b := h.pos'.ne'
  rw [show _ - _ =
      ((F.depth y - F.depth x) -
        F.depth x / F.retreat x * (F.retreat y - F.retreat x)) / F.retreat y by
      field_simp; ring]
  zprice +sign [h.high, h.slow, h.pos, p]

theorem heat {t : ℝ} (t0 : 0 < t)
    (hx : F.Depth x) (hy : F.Depth y)
    (g : ¬ capped (F.score x) t) : ¬ capped (F.score y) t := by
  by_cases p : Price 0 (F.score x)
  · rwa [← capped_high_iff (h.score_high hx hy p)]
  have l : 0 < F.score x := lt_of_not_ge fun le => g (capped.of_le (by kshore [le, t0]))
  intro no
  have r := no.strict (lt_add_one t)
  rw [hx.score] at p l
  rw [hy.score] at r
  zprice +sign [p, l, r, h.pos, h.slow, h.high]

end Drift

/-! ## Stability -/

omit [Zoom] in
theorem top_level : (10 : ℝ) ∈ levels := ⟨by norm_num, le_rfl⟩

namespace Level
variable (h : F.Level a)
include h

theorem zone_top : F.zone a ⊆ F.zone 10 := h.mono h.lev top_level h.lev.2

theorem pocket_top : F.pocket a ⊆ F.pocket 10 :=
  fun _ hx => ⟨h.zone_top hx.1, hx.2⟩

theorem hot_top : F.hot a ⊆ F.hot 10 :=
  fun _ hx => ⟨h.zone_top hx.1, hx.2⟩

theorem pocket_of_hot (hx : x ∈ F.hot a) : x ∈ F.pocket a ∩ F.exposure :=
  have g := h.contains_hot (h.hot_top hx)
  ⟨⟨hx.1, g.1⟩, g.2⟩

theorem small (hx : x ∈ F.pocket a) : |srad x.2 - 3| ≤ 0.30 :=
  h.pocket_small _ (h.pocket_top hx)

theorem belt (hx : x ∈ F.pocket a) : Belt x := by
  change 2.6 ≤ srad x.2 ∧ srad x.2 ≤ 3.4
  kshore [h.small hx]

theorem round (hx : x ∈ F.pocket a) : ExactPrice 0 (srad x.2) :=
  round_bounds (by kshore [h.small hx]) (by kshore [h.small hx])

theorem keep_field (hx : x ∈ F.field a m) (g : F.follow m x y) :
    y ∈ F.field a m ∧ (x ∈ F.exposure ↔ y ∈ F.exposure) := by
  cases m
  · exact h.keep _ h.lev _ hx _ g
  · exact h.keepPalm _ h.lev _ hx _ g

theorem depth_field (hx : x ∈ F.field a m) (e : x ∈ F.exposure) : F.Depth x :=
  h.depth _ ⟨h.pocket_top (field_pocket hx), e⟩

theorem patch_field (hx : x ∈ F.field a m) (e : x ∈ F.exposure) :
    F.Patch x {y | F.broad m x y} (F.rate m) := by
  cases m
  · exact (h.depth_field hx e).pace
  · exact (h.depth_field hx e).wind hx.2

theorem drift (hx : x ∈ F.field a m) (g : F.follow m x y) (e : x ∈ F.exposure) :
    F.Drift x y :=
  ⟨(h.depth_field hx e).retreat_pos, (h.patch_field hx e).slow y g.1, g.2 e⟩

theorem spot (hx : x ∈ F.hot a) : F.Spot a false x := ⟨h, (h.pocket_of_hot hx).1, hx⟩

variable [ArcTheory] [AxK.Theory]

theorem pack (m : Bool) : Pack (F.field a m) (F.follow m) F.width where
  stay hx g := (h.keep_field hx g).1
  symm hx g := ⟨g.1.symm, fun e => (h.drift hx g ((h.keep_field hx g).2.mpr e)).rev⟩
  trans hx g g' := ⟨g.1.trans g'.1, fun e =>
    (h.drift hx g e).trans (g'.2 ((h.keep_field hx g).2.mp e))⟩
  fine hx g :=
    ⟨broad.fine h.toOK (h.round (field_pocket hx)).low g,
      (h.fine _ (h.pocket_top (field_pocket hx)) _ g).2⟩

theorem stays (hp : p ∈ F.probes a) : Set.MapsTo p delta (F.pocket a) := by
  obtain ⟨m, g⟩ := probe_trail hp
  exact fun _ ht => field_pocket ((h.pack m).stays g ht)

theorem cap_iff {t : ℝ} (ht : 0.10 ≤ t) (hx : x ∈ F.field a m)
    (g : F.follow m x y) :
    capped (F.score x) t ↔ capped (F.score y) t := by
  have heat {x y} (hx : x ∈ F.field a m) (g : F.follow m x y)
      (n : ¬ capped (F.score x) t) : ¬ capped (F.score y) t :=
    have e := (h.pocket_of_hot ⟨(field_pocket hx).1, fun c => n (capped.mono c ht)⟩).2
    have r := h.keep_field hx g
    (h.drift hx g e).heat (by linarith) (h.depth_field hx e)
      (h.depth_field r.1 (r.2.mp e)) n
  exact not_iff_not.mp ⟨heat hx g, heat ((h.pack m).stay hx g) ((h.pack m).symm hx g)⟩

theorem heat (hx : x ∈ F.field a m) (g : F.follow m x y) (b : x ∈ F.hot a) :
    y ∈ F.hot a :=
  ⟨(field_pocket ((h.pack m).stay hx g)).1, mt (h.cap_iff le_rfl hx g).mpr b.2⟩

theorem hot_disc (b : x ∈ F.hot a) : disc F.width x ⊆ F.hot a :=
  have hx := (h.spot b).mem
  fun _ g => h.heat hx ((h.pack _).fine hx g) b

theorem cold_probe {t : ℝ} (ht : 0.10 ≤ t) (hp : p ∈ F.probes a) (cap : capped (F.score (p 0)) t) :
    Set.MapsTo p delta (F.cold a t) := by
  obtain ⟨m, g⟩ := probe_trail hp
  exact fun _ hu => ⟨(h.stays hp hu).1, (h.cap_iff ht g.2.1 (g.2.2 _ hu)).mp cap⟩

theorem cold_disc {t : ℝ} (ht : 0.10 ≤ t) (hx : x ∈ F.cold a t) :
    disc F.width x ⊆ F.cold a t := by
  intro y hy
  have z := h.stable _ h.lev _ hx.1 hy
  refine ⟨z, Classical.byContradiction (fun n => ?_)⟩
  have b := h.spot ⟨z, fun c => n (capped.mono c ht)⟩
  exact n ((h.cap_iff ht b.mem ((h.pack _).fine b.mem (high_rev hy))).mpr hx.2)

end Level

namespace Spot
variable (h : F.Spot a m x)
include h

theorem pocket : x ∈ F.pocket a := field_pocket h.mem
theorem shell : ExactPrice 0 (srad x.2) := h.round h.pocket
theorem loose (g : F.broad m x y) : ExactPrice 0 (srad y.2) := g.round h.toOK h.shell
theorem exposure : x ∈ F.exposure := (h.pocket_of_hot h.hot).2
theorem deep : F.Depth x := h.depth_field h.mem h.exposure

theorem patch : F.Patch x {y | F.broad m x y} (F.rate m) :=
  h.patch_field h.mem h.exposure

theorem warm : K.real 0.10 < F.score x :=
  lt_of_not_ge fun l => h.hot.2 (capped.of_le l)

theorem pos : 0 < F.depth x := by
  have l : 0 < F.score x := by kshore [h.warm]
  rwa [h.deep.score, div_pos_iff_of_pos_right h.deep.retreat_pos] at l

/-- The depth sets the scale here. -/
theorem relative_iff :
    F.relative x y ↔ High 0 ((F.depth y - F.depth x) / F.depth x) := by
  have l := h.warm
  rw [h.deep.score] at l
  unfold relative
  zprice +sign [l, h.deep.retreat_pos]

theorem stay [ArcTheory] [AxK.Theory] (g : F.follow m x y) : F.Spot a m y :=
  ⟨h.toLevel, (h.pack _).stay h.mem g, h.heat h.mem g h.hot⟩

end Spot

theorem Level.trail (h : F.Level a) (g : p ∈ F.trails a m) (b : p 0 ∈ F.hot a) :
    F.Trail a m p := by
  have s : F.Spot a m (p 0) := ⟨h, g.2.1, b⟩
  exact ⟨⟨s, g.1, fun _ ht => (g.2.2 _ ht).1⟩, fun _ ht => (g.2.2 _ ht).2 s.exposure⟩

theorem Level.get_trail (h : F.Level a) (hp : p ∈ F.probes a) (b : p 0 ∈ F.hot a) :
    ∃ m, F.Trail a m p := by
  obtain ⟨_, g⟩ := probe_trail hp
  exact ⟨_, h.trail g b⟩

theorem Spot.braid (h : F.Spot a m x) (ap : Arc p) (e : p 0 = x)
    (mv : ∀ t ∈ delta, F.broad m x (p t)) : F.Braid a m p := by
  subst x; exact ⟨h, ap, mv⟩

/-! ## Conormal

Work also off-region, by the formula in terms of depth. Along a
broad pace arc the radial derivative times σ holds steady, and the
normalized gradient differs from the ray by the σ price (by extra
test arcs). Therefore, the cost to differentiate the normalized
gradient **radially** is as good as tangential cost.
-/

/-- Radial transversality. -/
def n (F : Face) (y : Pin) : K := F.frame.σ * F.d y (ray y.2)

/-- Extension of the conormal. -/
def grad (F : Face) (y : Pin) (i : Fin 4) : K :=
  F.d y (Pi.single i 1) / F.d y (ray y.2)

theorem Spot.grad_eq (h : F.Spot a m x) : F.normal x = F.grad x :=
  funext (h.conormal x (h.hot_top h.hot))

variable [ArcTheory] [AxK.Theory]
variable {t : K}

namespace Spot
variable (h : F.Spot a m x)
include h

theorem wide : WideZ {y | F.broad m x y} := broad.wide h.toOK h.shell

theorem at_depth (g : F.broad m x y) : HolAt (slice F.depth y.1) y.2 := by
  obtain ⟨w, sub⟩ := h.wide.near g
  exact ⟨w, fun _ ha hm =>
    h.patch.depth ((Arc.const _).pair ha) fun _ ht => sub (high_pin (hm ht) _)⟩

theorem arc_d {v : K → Point} (ap : Arc p) (av : Arc v)
    (g : ∀ t ∈ delta, F.broad m x (p t)) :
    Arc (fun t => F.d (p t) (v t)) :=
  (h.patch.depth.arc_difZ h.wide ap ((Arc.const 0).pair av) (fun _ ht => g _ ht)).congr
    fun _ _ => dif_fixed ..

end Spot

omit [AxK.Theory] in
theorem test_price {B : Type}
    [AddCommGroup B] [Module K B] [Prices B] [Arcs B] [Cart B]
    {f : Point → B} {z v : Point} {p : ℝ} {q : K → Point} (atZ : HolAt f z)
    (base : q 0 = z) {c} (arc : Arc (fun t => f (q t)))
    (hp : ∀ t ∈ delta, Price p (f (q t) - c)) {u : K}
    (d : HasDifZ q 0 1 (u • v)) :
    Price p (u • difZ f z v) := by
  subst z
  have l := (arc.sub (.const c)).price_difZ hp High.zero Price.one
  have D := (atZ.hasDifZ_comp d).sub (.const c)
  rwa [add_zero, D.difZ, sub_zero, atZ.difZ_dir_smul] at l

omit [AxK.Theory] [ArcTheory] in
theorem dif_slid (z : Point) {u : K → K} {v} (d : HasDifZ u t 1 v) :
    HasDifZ (fun t => slid z (u t)) t 1 (v • ray z) := by
  simpa only [smul_zero, add_zero, zero_add] using!
    (HasDifZ.const z).add (d.smul (.const (ray z)))

namespace Spot
variable (h : F.Spot a m x)
include h

theorem test {q : K → Point} {v : Point}
    (b : q 0 = y.2) (aq : Arc q)
    (g : ∀ t ∈ delta, F.broad m x (y.1, q t))
    (d : HasDifZ q 0 1 (mon (F.rate m) • v)) :
    Price 0 (F.d y v) := by
  have xy : F.broad m x y := by simpa only [b] using g 0 High.zero
  have l : Price (F.rate m) (mon (F.rate m) • F.d y v) :=
    test_price (h.at_depth xy) b
      (h.patch.depth ((Arc.const _).pair aq) (fun _ ht => g _ ht))
      (fun _ ht => (h.patch.high _ (g _ ht)).price) d
  zprice [l]

theorem wire (g : F.broad m x y) :
    ∃ q : K → Point, q 0 = y.2 ∧ Arc q ∧
      (∀ t ∈ delta, F.broad m x (y.1, q t)) ∧
      HasDifZ q 0 1 (mon (F.rate m) • (F.frame.σ • ray y.2)) := by
  let u t := F.frame.σ * (t * mon (F.rate m))
  have au : Arc u := (Arc.const _).mul (Arc.id.mul (.const _))
  refine ⟨fun t => slid y.2 (u t), by simp [u, slid_zero],
    (Arc.const y.2).add (au.smul (.const _)),
    fun t ht => g.step h.toOK h.shell (by zprice [ht]), ?_⟩
  rw [← mul_smul, mul_comm]
  apply dif_slid
  simpa using
    (HasDifZ.const F.frame.σ).mul
      ((HasDifZ.id (x := (0:K)) (v := 1)).mul (.const (mon (F.rate m))))

theorem n_price (g : F.broad m x y) : Price 0 (F.n y) := by
  obtain ⟨q, b, aq, c, d⟩ := h.wire g
  have l := h.test b aq c d
  rwa [Face.d, (h.at_depth g).difZ_dir_smul] at l

end Spot

namespace Braid
variable (h : F.Braid a m p)
include h

omit [ArcTheory] [AxK.Theory] in
theorem shell_at (t) (ht : t ∈ delta) : ExactPrice 0 (srad (p t).2) :=
  h.loose (h.move _ ht)

theorem ray_arc : Arc (fun t => ray (p t).2) := (arc_round h.arc.snd h.shell_at).2

theorem n_high (ht : t ∈ delta) : High 0 (F.n (p t) - F.n (p 0)) :=
  have an : Arc (fun t => F.n (p t)) :=
    (Arc.const _).mul (h.arc_d h.arc h.ray_arc h.move)
  an.high_sub (fun _ hu => h.n_price (h.move _ hu)) ht High.zero

theorem n_exact (ht : t ∈ delta) : ExactPrice 0 (F.n (p t)) := by
  have l : Low 0 (F.n (p 0)) := h.deep.transv
  zprice [h.n_high ht, l, h.n_price (h.move _ ht)]

theorem d_exact (ht : t ∈ delta) :
    ExactPrice (-F.sp) (F.d (p t) (ray (p t).2)) := by
  have l := h.n_exact ht
  unfold n at l
  zprice [l, h.sigma_price]

theorem grad_arc : Arc (fun t => F.grad (p t)) :=
  arc_pi_iff.mpr fun _ =>
    (h.arc_d h.arc (.const _) h.move).div (h.arc_d h.arc h.ray_arc h.move)
      (fun _ ht => (h.d_exact ht).price) (h.d_exact High.zero).low

end Braid

namespace Trail
variable (h : F.Trail a m p)
include h

theorem at_spot (ht : t ∈ delta) : F.Spot a m (p t) :=
  h.stay ((trail_mem h).2.2 _ ht)

theorem normal_arc : Arc (fun t => F.normal (p t)) :=
  h.grad_arc.congr fun _ ht => (h.at_spot ht).grad_eq.symm

end Trail

theorem Braid.grad_price (h : F.Braid a false p) (ht : t ∈ delta) :
    Price F.sp (F.grad (p t) - ray (p t).2) := by
  apply price_pi_iff.mpr; intro i
  have g := h.move _ ht
  obtain ⟨q, b, aq, c, d⟩ := sphere_test (h.shell_at _ ht).low i
    (h.sp.trans h.pace)
  have mv u (hu : u ∈ delta) : F.broad false (p 0) ((p t).1, q u) := by
    apply Frame.pace.trans g
    apply Frame.pace.pin _ (c u hu).1
    rw [(c u hu).2, sub_self, zero_div]; exact High.zero
  rw [dotProduct_single, mul_one] at d
  have l := h.test b aq mv d
  have r := h.at_depth g
  rw [Pi.sub_apply, grad, div_sub' (h.d_exact ht).low.ne_zero, mul_comm]
  apply (Price.div (p := 0) _ (h.d_exact ht).low).mono (by linarith)
  rwa [Face.d, r.difZ_dir_sub, r.difZ_dir_smul] at l

namespace Spot
variable (h : F.Spot a false x)
include h

omit [ArcTheory] [AxK.Theory] in
theorem fixed : F.Braid a false (fun _ => x) :=
  ⟨h, .const _, fun _ _ => .refl ..⟩

theorem normal_delta : Price F.sp (F.normal x - ray x.2) :=
  h.grad_eq.symm ▸ h.fixed.grad_price High.zero

theorem normal_price : Price 0 (F.normal x) := by
  zprice [h.normal_delta, h.sp, price_ray x.2]

theorem radial_ne : F.d x (ray x.2) ≠ 0 :=
  (h.fixed.d_exact High.zero).low.ne_zero

theorem dot_vec (v : Point) :
    F.normal x ⬝ᵥ v = F.d x v / F.d x (ray x.2) := by
  have e : ∑ i, v i • (Pi.single i 1 : Point) = v := by
    ext j; simp [Finset.sum_apply, Pi.single_apply]
  have r := h.at_depth (.refl ..)
  rw [h.grad_eq, dotProduct_comm, dotProduct]
  conv_rhs =>
    lhs
    rw [← e]
  simp only [grad, d, r.difZ_dir_sum, r.difZ_dir_smul, smul_eq_mul,
    Finset.sum_div, mul_div_assoc]

theorem dot : F.normal x ⬝ᵥ ray x.2 = 1 := (h.dot_vec _).trans (div_self h.radial_ne)

theorem box_trail {q : K → Point} (aq : Arc q)
    (g : ∀ t ∈ delta, F.near x (x.1, q t)) :
    F.Trail a false (fun t => (x.1, q t)) :=
  h.trail ((h.pack _).cell h.mem ((Arc.const _).pair aq) g)
    (h.stay (g _ High.zero)).hot

theorem grad_local :
    HolAt (slice F.grad x.1) x.2 ∧
      Filter.EventuallyEq (nhdsZ x.2) (slice F.normal x.1) (slice F.grad x.1) := by
  have d {y} (hy : y ∈ disc F.width x.2) : F.near x (x.1, y) :=
    (h.pack _).fine h.mem (high_pin hy _)
  exact ⟨⟨F.width, fun _ aq hm => (h.box_trail aq (fun _ ht => d (hm ht))).grad_arc⟩,
    ⟨F.width, fun _ hy => (h.stay (d hy)).grad_eq⟩⟩

theorem normal_dn : Price (-F.frame.T)
    (difZ (slice F.normal x.1) x.2 (ray x.2)) := by
  obtain ⟨q, b, aq, g, d⟩ := h.wire (.refl ..)
  have T := h.braid ((Arc.const _).pair aq) (Prod.ext rfl b) g
  have mv t (ht : t ∈ delta) : Price F.sp (F.grad (x.1, q t) - ray x.2) :=
    have r : High F.frame.T (ray (q t) - ray x.2) :=
      ray_high h.shell.low (h.sp.trans h.pace) (g t ht).1.snd
    (T.grad_price ht).sub_trans (r.mono h.pace).price
  obtain ⟨atZ, e⟩ := h.grad_local
  rw [← mul_smul] at d
  have l := test_price atZ b T.grad_arc mv d
  rw [rate] at l
  rw [difZ_congr e]
  zprice [l, h.sigma_price]

end Spot

/-! ## Depth correction

Use a transverse correction on an arc in broad motion to hold
depth constant. The correction is itself analytic, and small
even on the broad-motion scale.
-/

def correct (F : Face) (x : Pin) (d : K) : Pin := shifted x (F.frame.σ*d)

omit [ArcTheory] [AxK.Theory] in
theorem correct_zero (F : Face) (x : Pin) : F.correct x 0 = x := by
  rw [correct, mul_zero, shifted_zero]

def residual (F : Face) (p : K → Pin) (t d : K) : K :=
  F.depth (F.correct (p t) d) - F.depth (p 0)

structure Adjustment (F : Face) (m : Bool) (p : K → Pin) (β : K → K) : Prop where
  arc : Arc β
  zero : β 0 = 0
  small : ∀ t ∈ delta, High (F.rate m) (β t)
  depth : ∀ t ∈ delta, F.depth (F.correct (p t) (β t)) = F.depth (p 0)

omit [ArcTheory] [AxK.Theory] in
theorem shift_arc (hp : Arc p) (hr : Arc (fun t => ray (p t).2))
    {d : K → K} (ad : Arc d) :
    Arc (fun t => shifted (p t) (d t)) :=
  hp.fst.pair (hp.snd.add (ad.smul hr))

namespace Braid
variable (h : F.Braid a m p)
include h

theorem adjust_move (ht : t ∈ delta) {d} (hd : High (F.rate m) d) :
    F.broad m (p 0) (F.correct (p t) d) :=
  (h.move _ ht).step h.toOK h.shell hd

theorem derivative : difZ (F.residual p 0) 0 1 = F.n (p 0) := by
  let z := p 0
  let q d := slid z.2 (F.frame.σ * d)
  have q0 : q 0 = z.2 := by simp [q, slid_zero]
  have d : HasDifZ q 0 1 (F.frame.σ • ray z.2) :=
    dif_slid _ (by simpa using
      (HasDifZ.const F.frame.σ).mul (HasDifZ.id (x := (0:K)) (v := 1)))
  have r : HolAt (slice F.depth z.1) (q 0) := by rw [q0]; exact h.at_depth (.refl ..)
  have l := (r.hasDifZ_comp d).sub (.const (F.depth z))
  rw [sub_zero, r.difZ_dir_smul, q0] at l
  exact l.difZ

theorem transverse : Transverse (F.residual p) (F.rate m) 0 where
  hol _ aq hm := by
    have l := fun t ht => (hm (x := t) ht).1
    exact (h.patch.depth
      (shift_arc (h.arc.hol aq.fst (fun _ ht => l _ ht))
        (h.ray_arc.hol aq.fst (fun _ ht => l _ ht))
        ((Arc.const _).mul aq.snd)) (fun _ ht =>
          h.adjust_move (hm ht).1 (by zprice [(hm ht).2]))).sub (.const _)
  high _ ht _ hd := h.patch.high _ (h.adjust_move ht (by zprice [hd]))
  low := by rw [h.derivative]; exact h.deep.transv

theorem adjustment [IntegrationTheory] : ∃ β, F.Adjustment m p β := by
  obtain ⟨β, ab, g⟩ := h.transverse.solve
  have l := g 0 High.zero
  refine ⟨β, ab, h.transverse.inj High.zero l.1 mem_disc_self ?_,
    fun t ht => by zprice [(g t ht).1],
    fun t ht => sub_eq_zero.mp (g t ht).2⟩
  rw [l.2, residual, correct_zero, sub_self]

theorem adjust_follow {β} (b : F.Adjustment m p β) (ht : t ∈ delta) :
    F.follow m (p 0) (F.correct (p t) (β t)) :=
  ⟨h.adjust_move ht (b.small t ht), fun _ => by
    rw [relative, b.depth t ht, sub_self, zero_div]; exact High.zero⟩

end Braid

namespace Spot
variable (h : F.Spot a false x)
include h

theorem tangent {q : K → Point} (b : q 0 = x.2)
    (f : ∀ t ∈ delta, F.depth (x.1, q t) = F.depth x)
    {v : Point} (d : HasDifZ q 0 1 v) : F.normal x ⬝ᵥ v = 0 := by
  have r : HolAt (slice F.depth x.1) (q 0) := by rw [b]; exact h.at_depth (.refl ..)
  have e : Filter.EventuallyEq (nhdsZ 0)
      (fun t => slice F.depth x.1 (q t)) (fun _ => F.depth x) :=
    ⟨0, fun _ ht => f _ (by zprice [ht])⟩
  have t := difZ_congr e 1
  rw [(r.hasDifZ_comp d).difZ, difZ_const, b] at t
  rw [h.dot_vec, Face.d, t, zero_div]

theorem tangent_eq {v : Point} {A B C : K}
    (t : F.normal x ⬝ᵥ (A • (v - B • ray x.2) + C • ray x.2) = 0) :
    A • (v - B • ray x.2) + C • ray x.2 =
    A • (v - (F.normal x ⬝ᵥ v) • ray x.2) := by
  simp only [dotProduct_add, dotProduct_smul, dotProduct_sub, h.dot, smul_eq_mul,
    mul_one] at t
  rw [show C = A * (B - F.normal x ⬝ᵥ v) by linear_combination t, mul_smul, sub_smul,
    ← smul_add]
  congr 1
  abel

theorem tangent_test [IntegrationTheory] (i : Fin 4) :
    ∃ q : K → Point, q 0 = x.2 ∧ Arc q ∧
      (∀ t ∈ delta, F.near x (x.1, q t)) ∧
      HasDifZ q 0 1 (mon F.frame.T •
        (Pi.single i 1 - (F.normal x ⬝ᵥ Pi.single i 1) • ray x.2)) := by
  obtain ⟨p, b, ap, mv, dp⟩ := sphere_test h.shell.low i (h.sp.trans h.pace)
  have g := h.braid ((Arc.const _).pair ap) (Prod.ext rfl b) (fun t ht =>
    Frame.pace.pin _ (mv t ht).1 (by rw [(mv t ht).2, sub_self, zero_div]; exact High.zero))
  have ar : Arc (fun t => ray (p t)) := g.ray_arc
  obtain ⟨β, adj⟩ := g.adjustment
  let u t := F.frame.σ * β t
  have u0 : u 0 = 0 := by simp [u, adj.zero]
  have au : Arc u := (Arc.const _).mul adj.arc
  let q t := slid (p t) (u t)
  have q0 : q 0 = x.2 := by simp only [q, b, u0, slid_zero]
  refine ⟨q, q0, ap.add (au.smul ar), fun t ht => ?_, ?_⟩
  · simpa only [b] using! g.adjust_follow adj ht
  have dq := dp.add ((au.hasDifZ High.zero 1).smul (ar.hasDifZ High.zero 1))
  rw [u0, zero_smul, add_zero, b] at dq
  have tan := h.tangent q0 (fun t ht => by simpa only [b] using! adj.depth t ht) dq
  exact h.tangent_eq tan ▸ dq

end Spot

/-! ## Consequences for the strips -/

namespace Level
variable (h : F.Level a)
include h

theorem valid : F.Valid a where
  pocket _ := h.pocket_of_hot
  test := (h.pack false).test.union (h.pack true).test
  testBase := (h.pack false).test
  stays _ := h.stays
  pocketDisc _ := (h.pack false).stable
  hotDisc _ := h.hot_disc
  coldDisc _ ht _ := h.cold_disc (le_trans (by norm_num) ht.1)
  split t ht x hx := by
    by_cases c : capped (F.score x) 0.10
    · exact .inl ⟨hx, c.mono (le_trans (by norm_num) ht.1)⟩
    · exact .inr ⟨hx, c⟩
  normal _ hx := (h.spot hx).normal_delta
  discProbe _ hx _ := (h.pack false).broad hx

variable {fee : ℝ}

theorem for_strip [IntegrationTheory] (hf : F.pays fee) (v : K) :
    ForStrip (F.baseProbes a) v (F.strip a fee v) := by
  let U (x : Point) := {y | F.near (v, x) (v, y)}
  have f : ∀ x ∈ (F.strip a fee v).zone, F.Spot a false (v, x) :=
    fun _ hx => h.spot hx
  have r : Rib (F.strip a fee v) U := {
    n := rfl
    rate := fun _ => rfl
    base := h.sp.trans h.pace
    fee := hf.1
    len := hf.2
    inlet := fun _ hx => hx.1
    round := fun _ hx => (f _ hx).shell
    boxes := rfl
    stay := fun _ hx _ g => ((f _ hx).stay g).hot
    chord := fun x hx => by
      obtain ⟨r, pr, -, c, path⟩ := h.chord a h.lev (v,x) hx
      have start := (path 1 span_one).1
      rw [one_mul] at start
      exact ⟨r, pr, ⟨start, c⟩, fun t ht => (path t ht).1⟩
    stable := fun _ hx _ g _ hz =>
      (h.pack _).trans (f _ hx).mem g
        ((h.pack _).fine ((f _ hx).stay g).mem (high_pin hz v))
  }
  have m : Rib.More (F.strip a fee v) U := {
    hol := fun _ hx _ ap hm => ((f _ hx).box_trail ap (fun _ ht => hm ht)).normal_arc
    lift := h.normal_lifts.comp ((LiftsOn.const v).pair .id) (fun _ hx => h.hot_top hx)
    dot := fun _ hx => (f _ hx).dot
    pay := fun _ hx => (f _ hx).normal_price
    dn := fun _ hx => (f _ hx).normal_dn
    test := fun _ hx => (f _ hx).tangent_test
  }
  refine ⟨r.short m, ?_⟩
  rintro _ ⟨x, hx, rfl⟩ _ ap hm
  exact trail_mem ((f x hx).box_trail ap (fun _ ht => hm ht))

theorem for_skein {s} (suit : Skein.Fits s F a fee) (v : K) :
    ForStrip (F.baseProbes a) v (s.strip F fee v) := by
  let U (x : Point) := {y | F.frame.pace (v,x) (v,y)}
  have r : Rib (s.strip F fee v) U := {
    n := rfl
    rate := fun _ => rfl
    base := h.sp.trans h.pace
    fee := suit.pos
    len := suit.length
    inlet := fun _ hx => hx.1
    round := fun _ hx => h.round (suit.pocket hx)
    boxes := rfl
    stay := fun _ hx _ hy => suit.stable _ hx _ hy
    chord := fun x hx => by
      obtain ⟨r, pr, e, path⟩ := suit.chord (v,x) hx
      have start := path 1 span_one
      rw [one_mul] at start
      exact ⟨r, pr, ⟨start, e⟩, path⟩
    stable := fun _ _ _ hy _ hz =>
      Frame.pace.trans hy (Frame.pace.fine h.sp h.sigma_price.low h.width (high_pin hz v))
  }
  refine ⟨r.simple rfl (fun _ _ _ d e =>
    Frame.pace.pin _ d (by rw [e, sub_self, zero_div]; exact High.zero)), ?_⟩
  have near {x y} (hx : x ∈ s.core) (g : F.frame.pace x y) : F.near x y := by
    refine ⟨g, fun e => ?_⟩
    have d := h.depth_field (m := false) (suit.pocket hx) e
    unfold relative
    zprice +sign [d.pace.high y g, d.retreat_pos, suit.thick x ⟨hx, e⟩]
  rintro _ ⟨x, hx, rfl⟩ _ ap hm
  exact (h.pack false).cell (suit.pocket hx) ((Arc.const _).pair ap)
    fun _ ht => near hx (hm ht)

end Level

end Face
end

/-!
# Sweep across a shoulder

We finish the shoulder geometry required by the sweep argument in ADS.
In particular, to obtain regularity of the correction along the test
paths, we move a chord with the path. Correct its inlet by
transversality to keep depth fixed there; the motion interpolated over
the rest of the chord automatically respects *relative* depth, by
comparing radial derivatives.

See also `Face`.

-/

section

open Ultra ZoomCalc

open Radial hiding Loc radius ray Spot
open AxK
variable [Zoom]

namespace Face

/-! ## Depth control on two chords

`D` and `E` are depths along chords parameterized from 0 (output)
to 1 (inlet). The radial derivatives match at leading order; however
the chords may have different lengths, so the `t` derivatives have
different factors. The first depth is positive and decreasing.
Assume the depth is preserved at the inlet and preserved to leading
order at output. Then it's preserved to leading order along the
entire chord. -/

structure Pair (D E n v : K → K) (r s : K) : Prop where
  l : LiftsOn D spanZ
  l' : LiftsOn E spanZ
  d : ∀ t ∈ spanZ, HasDifZ D t 1 (r * n t)
  d' : ∀ t ∈ spanZ, HasDifZ E t 1 (s * v t)
  sign : ∀ t ∈ spanZ, r * n t ≤ 0
  pos : ∀ t ∈ spanZ, 0 < D t
  slope : ∀ t ∈ spanZ, ExactPrice 0 (n t)
  matchSlope : ∀ t ∈ spanZ, High 0 (v t - n t)
  inlet : E 1 = D 1
  output : High 0 ((E 0 - D 0) / D 0)

namespace Pair
variable [IntegrationTheory] {D E n v : K → K} {r s t : K} (h : Pair D E n v r s)
include h

theorem prices (ht : t ∈ spanZ) :
    Price 0 (r * (t-1) / D t) ∧ Price 0 (D 1 / D t) := by
  obtain ⟨z, hz, e⟩ := mvt Set.ordConnected_Icc h.l _ h.d span_one ht
  have l : D 1 ≤ D t := sub_nonneg.mp
    (e.symm ▸ mul_nonneg_of_nonpos_of_nonpos (h.sign z hz) (sub_nonpos.mpr ht.2))
  zprice +sign [l, h.pos 1 span_one, e, h.slope z hz]

theorem price_out (ht : t ∈ spanZ) : Price 0 (D 0 * (t-1) / D t) := by
  obtain ⟨z, hz, e⟩ := mvt Set.ordConnected_Icc h.l _ h.d span_one span_zero
  zprice [span_price ht, h.prices ht, h.slope z hz, h.pos t ht, e]

theorem iff_gap (ht : t ∈ spanZ) :
    High 0 ((E t - D t) / D t) ↔ High 0 ((s-r) * (t-1) / D t) := by
  obtain ⟨z, hz, e⟩ := mvt Set.ordConnected_Icc (h.l'.sub h.l)
    (fun z => s * v z - r * n z) (fun z hz => (h.d' z hz).sub (h.d z hz)) span_one ht
  rw [h.inlet, sub_self, sub_zero] at e
  rw [e, show s * v z - r * n z = (s-r) * v z + r * (v z - n z) by ring]
  zprice [h.prices ht, h.slope z hz, h.matchSlope z hz]

theorem depth (ht : t ∈ spanZ) : High 0 ((E t - D t) / D t) := by
  rw [h.iff_gap ht]
  zprice [(h.iff_gap span_zero).mp h.output, h.price_out ht, h.pos _ span_zero]

end Pair

/-! ## Moving a chord -/

section

def sled (x : Pin) (r t : K) : Pin := shifted x (t*r)

theorem sled_zero (x r) : sled x r 0 = x := by rw [sled, zero_mul, shifted_zero]
theorem sled_one (x r) : sled x r 1 = shifted x r := by rw [sled, one_mul]

def along (p : K → Pin) (r : K → K) (t u : K) : Pin := sled (p u) (r u) t

/-- In the parameter `u`, try following a chord with the
probe. We ask that the motion be broad along each cross-section
(fixed `t`), and that it already keep depth at the inlet.
-/
structure Attempt (F : Face) (a : ℝ) (m : Bool) (p : K → Pin) (r : K → K) : Prop
    extends F.Trail a m p where
  small : ∀ u ∈ delta, High 0 (r u)
  orientation : 0 ≤ side F.upper * r 0
  across : ∀ t ∈ spanZ, F.Braid a m (along p r t)
  inlet : ∀ u ∈ delta, F.depth (along p r 1 u) = F.depth (along p r 1 0)

variable {F : Face} {a : ℝ} {m : Bool} {p : K → Pin} {r : K → K}

theorem sled_lifts (o : F.OK) (x r) :
    LiftsOn (fun t => F.depth (sled x r t)) spanZ :=
  o.depth_lifts.comp ((LiftsOn.const _).pair ((LiftsOn.const _).add
    ((LiftsOn.id.mul (.const _)).smul (.const _)))) fun _ _ => trivial

theorem ratio_n (o : F.OK) (r : K) (x : Pin) :
    r / F.frame.σ * F.n x = r * F.d x (ray x.2) := by
  rw [n, ← mul_assoc, div_mul_cancel₀ _ o.sigma.ne']

theorem Spot.sign_n {x} (s : F.Spot a m x) {r} (hr : 0 ≤ side F.upper * r) :
    r / F.frame.σ * F.n x ≤ 0 := by
  rw [ratio_n s.toOK]
  have l := s.deep.sign
  cases h : F.upper <;> simp [h, side] at l hr
  · exact mul_nonpos_of_nonpos_of_nonneg hr l.le
  · exact mul_nonpos_of_nonneg_of_nonpos hr l.le

variable [ArcTheory] [AxK.Theory]

namespace Attempt
variable (h : F.Attempt a m p r) {t u : K}
include h

theorem dif (hu : u ∈ delta) (ht : t ∈ spanZ) :
    HasDifZ (fun t => F.depth (along p r t u)) t 1
      (r u / F.frame.σ * F.n (along p r t u)) := by
  let q t := slid (p u).2 (t*r u)
  have d : HasDifZ q t 1 (r u • ray (q t)) := by
    have hi : High 0 (t*r u) := by zprice [span_price ht, h.small u hu]
    rw [(step_small (h.shell_at _ hu).low hi).points]
    exact dif_slid _ (by simpa using (HasDifZ.id (x := t) (v := 1)).mul (.const (r u)))
  have b := h.across t ht
  have z : HolAt (slice F.depth (p u).1) (q t) :=
    b.at_depth (y := along p r t u) (b.move u hu)
  have l := z.hasDifZ_comp d
  rw [ratio_n h.toOK]
  rw [z.difZ_dir_smul] at l
  exact l

theorem good [IntegrationTheory] (ht : t ∈ spanZ) :
    F.Trail a m (along p r t) := by
  refine ⟨h.across t ht, fun u hu => (h.across t ht).relative_iff.mpr ?_⟩
  have pair : Pair
      (fun t => F.depth (along p r t 0)) (fun t => F.depth (along p r t u))
      (fun t => F.n (along p r t 0)) (fun t => F.n (along p r t u))
      (r 0 / F.frame.σ) (r u / F.frame.σ) := {
    l := sled_lifts h.toOK _ _
    l' := sled_lifts h.toOK _ _
    d := fun _ => h.dif High.zero
    d' := fun _ => h.dif hu
    sign := fun _ ht => (h.across _ ht).sign_n h.orientation
    pos := fun _ ht => (h.across _ ht).pos
    slope := fun _ ht => (h.across _ ht).n_exact High.zero
    matchSlope := fun _ ht => (h.across _ ht).n_high hu
    inlet := h.inlet u hu
    output := by
      simp only [along, sled_zero]
      exact h.relative_iff.mp (h.rel _ hu)
  }
  exact pair.depth ht

end Attempt

/-! We produce an attempt, taking a chord on the central ray and
adjusting at the inlet. -/

theorem Braid.slide (h : F.Braid a m p) {d} (ad : Arc d)
    (hi : High 0 (d 0)) (spot : F.Spot a m (shifted (p 0) (d 0)))
    (g : ∀ u ∈ delta, High (F.rate m) ((d u - d 0) / F.frame.σ)) :
    F.Braid a m (fun u => shifted (p u) (d u)) :=
  ⟨spot, shift_arc h.arc h.ray_arc ad,
    fun _ hu => (h.move _ hu).slide h.toOK h.shell hi (g _ hu)⟩

omit [ArcTheory] [AxK.Theory] in
theorem Spot.chords {x} (h : F.Spot a m x) :
    ∃ r : K, High 0 r ∧ 0 ≤ side F.upper * r ∧ shifted x r ∈ F.cold a 0.15 ∧
      ∀ t ∈ spanZ, F.Spot a m (shifted x (t*r)) := by
  obtain ⟨r, pr, sign, cold, path⟩ := h.chord _ h.lev _ h.hot
  refine ⟨r, pr.high ((h.sp.trans h.pace).trans_lt h.length), sign, cold, fun t ht => ?_⟩
  obtain ⟨b, g⟩ := path t ht
  cases m
  · exact h.spot b
  · exact ⟨h.toLevel, ⟨(h.spot b).pocket, g h.mem.2⟩, b⟩

variable [IntegrationTheory]

theorem Trail.chords (h : F.Trail a m p) :
    ∃ r, Arc r ∧ F.Attempt a m p r ∧ shifted (p 0) (r 0) ∈ F.cold a 0.15 := by
  obtain ⟨l, hi, sign, cold, path⟩ := h.toSpot.chords
  have inlet := h.slide (.const l) hi (by simpa using path 1 span_one) (by simp)
  obtain ⟨β, adj⟩ := inlet.adjustment
  let r u := l + F.frame.σ * β u
  have r0 : r 0 = l := by simp [r, adj.zero]
  have ar : Arc r := (Arc.const _).add ((Arc.const _).mul adj.arc)
  refine ⟨r, ar, ⟨h, ?_, r0.symm ▸ sign, ?_, ?_⟩, by rwa [r0]⟩
  · intro u hu
    unfold r
    zprice [hi, h.sp, h.sigma_price, (adj.small u hu).mono h.rate_lb]
  · intro t ht
    apply h.slide ((Arc.const t).mul ar)
    · rw [r0]; zprice [span_price ht, hi]
    · rw [r0]; exact path t ht
    · intro u hu
      rw [← mul_sub, r0, show r u - l = _ from add_sub_cancel_left ..]
      zprice [span_price ht, adj.small u hu, h.sigma_price]
  · intro u hu
    rw [along, sled_one, along, sled_one, r0]
    have e : F.correct (shifted (p u) l) (β u) = shifted (p u) (r u) :=
      Prod.ext rfl ((step_small (h.shell_at _ hu).low hi).twice _)
    rw [← e]
    exact adj.depth u hu

end

end Face

/-! ## Masks -/

variable {i j : Tick}

namespace Step
variable (h : Step i j)
include h

omit [Zoom] in
theorem low : 0.15 ≤ j.t := le_trans (by norm_num) h.lo

omit [Zoom] in
theorem floor : 0.10 ≤ j.t := le_trans (by norm_num) h.low

omit [Zoom] in
theorem threshold : j.t ∈ thresholds := ⟨h.low, h.retreat.le.trans h.hi⟩

theorem pos : 0 < K.real i.t - K.real j.t := by kshore [h.retreat]

theorem price : ExactPrice 0 (K.real i.t - K.real j.t) := by
  rw [← map_sub]; exact ExactPrice.real (sub_pos.mpr h.retreat).ne'

theorem ramp_zero {z} (hc : capped z j.t) : ramp i j z = 0 := by
  have l : (z - K.real j.t) / (K.real i.t - K.real j.t) ≤ 1/4 :=
    (div_le_iff₀ h.pos).mpr (by kshore [hc.lap, h.retreat])
  exact K.smoothTransition.zero_of_nonpos (by kshore [l])

theorem ramp_one {z} (hc : ¬ capped z i.t) : ramp i j z = 1 := by
  rw [capped.lap_iff] at hc
  have l : 1 ≤ (z - K.real j.t) / (K.real i.t - K.real j.t) :=
    (le_div_iff₀ h.pos).mpr (by kshore [hc])
  exact K.smoothTransition.one_of_one_le (by kshore [l])

end Step

namespace Face
variable {F : Face}

theorem prints [AxK.Theory] (o : F.OK) {v : K} {s : Hy (Stencil ℝ)} {m : Pin → K}
    {r : Hy (Loc ℝ → ℝ)} (h : F.Link v s) (k : Step i j)
    (a : ModelsOn (slice m v) r Set.univ) :
    ModelsOn (slice (F.pattern i j m).take v) (s.pattern i j r).take Set.univ ∧
    ModelsOn (slice (F.pattern i j m).put v) (s.pattern i j r).put Set.univ ∧
    ModelsOn (slice (F.pattern i j m).conormal v) (s.pattern i j r).conormal
      {x | (v,x) ∈ F.hot i.a} := by
  have b : F.Level i.a := ⟨o, k.old⟩
  refine ⟨?_, model_shutter, h.normal.mono (fun _ hx => b.hot_top hx)⟩
  intro x hx y hy
  have d := ((h.score hx hy).sub (.real j.t)).div
    ((Reads.real i.t).sub (.real j.t)) k.pos.ne'
  exact (a hx hy).mul
    (((Reads.ofNat 2).mul d).sub (Reads.one.div (.ofNat 2) (by norm_num))).smoothTransition

theorem put_time (F : Face) (i j : Tick) m x (h : Turn) (e : h.O = 1) :
    (F.pattern i j m).put (h.act x) = (F.pattern i j m).put x := by
  have g : radius (h.act x).2 = radius x.2 := by
    simp [radius, Turn.act, e]
  change shutter _ = shutter _
  rw [shutter, g]; rfl

section
variable [ArcTheory] [AxK.Theory] {a : ℝ} {w : Bool} {p : K → Pin}
    (h : F.Trail a w p)
include h

theorem Trail.score_arc : Arc (fun t => F.score (p t)) := by
  obtain ⟨n, hn⟩ := exists_exact h.deep.retreat_pos.ne'
  refine ((h.patch.depth h.arc (fun _ ht => h.move _ ht)).div
    (h.patch.retreat h.arc (fun _ ht => h.move _ ht)) ?_ hn.low).congr
    (fun _ ht => (h.at_spot ht).deep.score.symm)
  intro t ht; zprice [hn, h.patch.slow _ (h.move _ ht)]

theorem Trail.ramp_arc [ElemTheory] (k : Step i j) :
    Arc (fun t => ramp i j (F.score (p t))) := by
  have cap t ht := h.cap_iff (k.floor.trans k.retreat.le) h.mem ((trail_mem h).2.2 t ht)
  by_cases b : capped (F.score (p 0)) i.t
  · refine transition
      (((Arc.const _).mul ((h.score_arc.sub (.const _)).div (.const _)
        (fun _ _ => k.price.price) k.price.low)).sub (.const _)) ?_
    intro t ht
    have r := ((cap t ht).mp b).strict (lt_add_one _)
    zprice +sign [k.price, r, (h.at_spot ht).warm]
  · exact (Arc.const 1).congr fun _ ht => (k.ramp_one (mt (cap _ ht).mpr b)).symm

end

/-- Context for layouts. -/
structure Passage (F : Face) (i j : Tick) (m : Pin → K) : Prop extends F.OK where
  step : Step i j
  muf : F.Muffles i.a j.a m

def awake (F : Face) (a : ℝ) : Roger := F.probes a ∩ {p | p 0 ∈ F.hot a}

namespace Passage
variable {m} (h : Passage F i j m) {x : Pin}
include h

theorem old : F.Level i.a := ⟨h.toOK, h.step.old⟩
theorem new : F.Level j.a := ⟨h.toOK, h.step.new⟩

theorem zones : F.zone j.a ⊆ F.zone i.a :=
  h.mono h.step.new h.step.old h.step.level.le

theorem hot : F.hot j.a ⊆ F.hot i.a :=
  fun _ hx => ⟨h.zones hx.1, hx.2⟩

theorem cold : F.cold j.a j.t ⊆ F.cold i.a i.t :=
  fun _ hx => ⟨h.zones hx.1, capped.mono hx.2 h.step.retreat.le⟩

theorem probes : F.probes j.a ⊆ F.probes i.a :=
  probes_mono h.toOK h.step.new h.step.old h.step.level.le

theorem paths : F.awake j.a ⊆ F.awake i.a :=
  fun _ hp => ⟨h.probes hp.1, h.hot hp.2⟩

theorem take_zero (hc : capped (F.score x) j.t) : (F.pattern i j m).take x = 0 :=
  mul_eq_zero_of_right _ (h.step.ramp_zero hc)

theorem take_hot (hx : (F.pattern i j m).take x ≠ 0) : x ∈ F.hot i.a :=
  ⟨h.muf.support _ (left_ne_zero_of_mul hx),
    fun c => hx (h.take_zero (capped.mono c h.step.floor))⟩

theorem take_or (hx : x ∈ F.zone j.a) :
    (F.pattern i j m).take x = 1 ∨ x ∈ F.cold i.a i.t := by
  by_cases c : capped (F.score x) i.t
  · exact .inr ⟨h.zones hx, c⟩
  · left; change m x * _ = 1; rw [h.muf.one x hx, one_mul, h.step.ramp_one c]

theorem clears (hx : x ∈ F.cold j.a j.t) (b : Belt x) :
    cleared F.upper (F.pattern i j m) x := by
  intro t ht; by_contra n
  have c := h.clear j.t h.step.threshold x ⟨h.new.zone_top hx.1, hx.2⟩ b t ht
    (h.old.zone_top (h.take_hot n).1)
  exact n (h.take_zero c.2)

theorem sleeps (hx : x ∈ F.cold j.a j.t) :
    x ∈ dormant F.upper (F.pattern i j m) :=
  (em _).imp_right fun n => h.clears hx (shutter_belt n)

theorem put_one (hx : x ∈ F.pocket i.a) : (F.pattern i j m).put x = 1 :=
  shutter_one (h.old.small hx)

theorem take_lifts : Lifts (F.pattern i j m).take :=
  h.muf.broad.lifts.mul
    ((((LiftsOn.const _).mul ((h.score_lifts.sub (.const _)).div (.const _)
      (fun _ _ => h.step.pos.ne'))).sub (.const _)).smoothTransition)

variable [ArcTheory] [AxK.Theory] {p : K → Pin}

theorem sleeps_near (v x) (hx : (v,x) ∈ F.cold j.a j.t) :
    NearZ x {y | (v,y) ∈ dormant F.upper (F.pattern i j m)} :=
  ⟨_, fun _ hy => h.sleeps (h.new.cold_disc h.step.floor hx (high_pin hy _))⟩

theorem hot_disc (hx : x ∈ F.hot i.a) (ap : Arc p)
    (hm : Set.MapsTo p delta (disc F.width x)) : p ∈ F.awake i.a :=
  ⟨trail_probe ((h.old.pack false).broad (h.old.spot hx).mem ap hm),
    h.old.hot_disc hx (hm High.zero)⟩

theorem hot_stays (hp : p ∈ F.awake i.a) : Set.MapsTo p delta (F.hot i.a) := by
  obtain ⟨_, t⟩ := h.old.get_trail hp.1 hp.2
  exact fun _ hu => (t.at_spot hu).hot

theorem hot_test : Test (F.awake i.a) where
  arc _ hp := h.old.valid.test.arc _ hp.1
  fat _ hp := by
    obtain ⟨w, g⟩ := h.old.valid.test.fat _ hp.1
    refine ⟨max w F.width, fun z hz =>
      ⟨g z (hz.mono (le_max_left ..)), h.old.hot_disc hp.2 (add_mem_disc
        (hz.mono (le_max_right ..)))⟩⟩

variable [ElemTheory]

theorem take_broad : UniformZ F.width (F.pattern i j m).take := by
  refine support_broad h.take_lifts (fun _ hx _ ap hm => ?_)
  have hp := h.hot_disc (h.take_hot hx) ap hm
  obtain ⟨_, t⟩ := h.old.get_trail hp.1 hp.2
  exact (h.muf.broad.hol _ ap hm).mul (t.ramp_arc h.step)

theorem put_broad : UniformZ F.width (F.pattern i j m).put where
  lifts := shutter_broad.lifts.comp LiftsOn.id.snd fun _ _ => trivial
  hol x _ ap hm :=
    have w : 0 ≤ F.width := by linarith [h.width, h.sp, h.pace]
    shutter_broad.hol x.2 ap.snd fun _ ht => ((mem_disc.mp (hm ht)).mono w).snd

theorem take_arc (hp : p ∈ F.awake j.a) :
    Arc (fun u => (F.pattern i j m).take (p u)) := by
  obtain ⟨_, t⟩ := h.new.get_trail hp.1 hp.2
  refine (t.ramp_arc h.step).congr fun u hu => ?_
  change _ = m (p u) * _
  rw [h.muf.one _ (t.at_spot hu).hot.1, one_mul]

variable [IntegrationTheory]

/-- Every next probe is either dormant or lifts across the hot sleeve. -/
theorem reaches (hp : p ∈ F.probes j.a) :
    reach F.upper (F.pattern i j m) (F.awake i.a) p := by
  by_cases c : capped (F.score (p 0)) j.t
  · exact .inl (fun _ hu => h.sleeps (h.new.cold_probe h.step.floor hp c hu))
  have b : p 0 ∈ F.hot j.a := ⟨(h.new.stays hp High.zero).1,
    fun l => c (capped.mono l h.step.floor)⟩
  obtain ⟨_, g⟩ := h.new.get_trail hp b
  obtain ⟨r, ar, a, e⟩ := g.chords
  have path t (ht : t ∈ spanZ) : along p r t ∈ F.awake j.a :=
    ⟨trail_probe (trail_mem (a.good ht)), (a.good ht).hot⟩
  refine reach_chord r
    (fun _ hp _ hu => h.old.belt (h.old.stays hp.1 hu))
    ((Arc.const 1).congr (fun _ hu => (h.put_one (h.old.stays (h.probes hp) hu)).symm))
    ar a.small (fun t ht => ⟨h.paths (path _ ht), h.take_arc (path _ ht)⟩) ?_
  have inlet : (fun u => shifted (p u) (r u)) ∈ F.awake j.a := by
    convert path 1 span_one using 1; funext; exact (sled_one ..).symm
  exact fun _ hu => h.clears
    (h.new.cold_probe h.step.floor inlet.1 (capped.mono e.2 h.step.low) hu)
    (h.new.belt (h.new.stays inlet.1 hu))

variable {σ : Scale} {target : Set Pin}

theorem fits (hf : F.pays σ.fee) (v : K) :
    StripFits σ (F.stage i target) (F.sleeve i j σ.fee) F.upper
      (F.pattern i j m) v (F.strip j.a σ.fee v) := by
  have r := h.new.for_strip hf v
  have l := h.step.low
  exact {
    short := r.short
    fee := rfl
    hot := fun _ hx => h.hot hx
    puts := fun _ hx => h.put_one (h.old.spot (h.hot hx)).pocket
    n := fun _ _ => rfl
    c := fun _ _ => rfl
    takes := fun _ hx => h.take_or hx.1
    cold := fun _ hx => h.cold (F.cold_mono _ l hx.2)
    quiet := fun _ hx => h.sleeps_near _ _ (F.cold_mono _ l hx.2)
    path := by
      rintro _ ⟨x, hx, rfl⟩ _ ap hm
      have g := (h.new.spot hx).box_trail ap (fun _ ht => hm ht)
      exact h.paths ⟨trail_probe (trail_mem g), g.hot⟩
    reachable := fun hu _ ap hm => h.reaches (F.base_subset _ (r.paths _ hu _ ap hm))
  }

theorem layout (w : σ.width = F.width) (hf : F.pays σ.fee)
    (tar : F.pocket i.a ⊆ target) :
    Layout σ (F.stage i target) (F.stage j target) (F.sleeve i j σ.fee)
      F.upper (F.pattern i j m) where
  hotZone _ hx := ⟨hx.1, tar (h.old.spot hx).pocket⟩
  belt _ hx := h.old.belt (h.old.spot hx).pocket
  stable _ hx := by rw [w]; exact h.old.hot_disc hx
  old _ hp := hp.1
  inHot _ := h.hot_stays
  arc := h.hot_test.arc
  fat := h.hot_test.fat
  broad hx _ ap hm := h.hot_disc hx ap (w ▸ hm)
  take := by rw [w]; exact h.take_broad
  put := by rw [w]; exact h.put_broad
  takePrice _ := price_mul (h.muf.price _) (.smoothTransition _)
  putPrice _ := price_shutter _
  takeSupp _ := h.take_hot
  putSupp _ := shutter_belt
  conormalLift := h.normal_lifts.mono h.old.hot_top
  conormalArc _ hp := by
    obtain ⟨_, g⟩ := h.old.get_trail hp.1 hp.2
    exact g.normal_arc
  conormalPrice _ hx := (h.old.spot hx).normal_price
  shrinks := h.probes
  moves _ hp := .inl (h.reaches hp)
  retreat := h.cold
  dormantNext := h.sleeps_near
  fits := by
    rintro v s (e : s = _); subst s; exact h.fits hf v
  cover _ _ hx :=
    (h.new.valid.split _ h.step.threshold hx.1).imp_right fun g => ⟨_, rfl, g⟩

end Passage

end Face

end

/-! ## Assembly -/

public section

section
open ZoomCalc AxK

theorem faceTheory [ArcTheory] [ElemTheory] [AxK.Theory] [IntegrationTheory] :
    FaceTheory where
  valid := fun h _ ha => Face.Level.valid ⟨h, ha⟩
  strip := fun h _ ha _ hf => Face.Level.for_strip ⟨h, ha⟩ hf
  skein := fun h _ ha _ _ hs => Face.Level.for_skein ⟨h, ha⟩ hs
  layout := fun h k l => Face.Passage.layout ⟨h, k, l⟩
  prints := fun h => Face.prints h
  put := fun _ _ _ _ x hx => by
    change 0.38 ≤ |srad x.2 - 3| at hx
    by_contra n; kshore [shutter_supp n, hx]
  put_time := Face.put_time

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance]
  SmoothBranching.ADS.Ext.Room.Zones.faceTheory

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Room.Zones
