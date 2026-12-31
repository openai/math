module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Room.MailContracts
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Room.RoomMuffle
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseIntegrationGenericAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Room.Brief
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Stage.StageContrib
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Silo.Warden.Now
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseArcBasic
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.RSiloTick
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.MenuPrice

/-!
# Posting and delivery

Out of agreement of the zones with the two special geometries,
use agreement of nominations to prove agreement again for the new
year.

* `Layout`, `Migration`: geometric inputs. Here we use these results,
  not prove them.
* On ingress (noninitial), the real message from the last year will
  give the required agreement and a condition on the incoming
  masks. Hence by the method of patching the nomination, that
  agrees too.
* Make markers.
* For next nominations, agreement is thus available on ample
  curves of the zones. We recover agreement for the next scores in
  turn (up to clipping).
* Satisfy the message obligation; this uses rendering for the new
  year's special geometries.

This is part of securing agreement of wave plans in the comparison
calculations for ADS `rattach`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Room.Mail

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section

noncomputable section

/-!
## A message securing the renewal zones

The through-wall and sweeping constructions use geometries prepared
with special nominations. Where we pay for renewal, the actual
nomination has to coincide with the appropriate special one; and we
have to know the zones of coincidence themselves consistently. See
ADS `rattach`.

Here is a checkpoint mechanism. At departure we have agreement of
the new year's scores, clipped, and a marker that (by the advance of
the zone) is pure throughout. Save these guarantees on real decodings
with margins, on a sufficiently large box. Then, up to the needed
range, we still have agreement of zones in an incoming ultralimit,
and can use the same marker.
-/

section

open Ultra ZoomCalc

open Zones (capped)

/-- One-side data including two markers (one positive and one negative). -/
structure Note (R : Type) where
  actual : (Fin 4 → R) → R
  special : (Fin 4 → R) → R
  onMark : (Fin 4 → R) → R
  offMark : (Fin 4 → R) → R

/-- Test in a box including the region in which we do the renewals,
through a whole time period. Outside, use periodicity or fake exterior. -/
def Note.Mailed (n : Note ℝ) (f ε : ℝ) : Prop :=
  ∀ x, (∀ i, |x i| ≤ 8 + Real.pi / f) →
    |clip (n.actual x) - clip (n.special x)| ≤ ε ∧
    (n.actual x ≤ 15 / 2 → 9 / 10 ≤ n.onMark x ∧ n.offMark x ≤ 1 / 10)

variable [Zoom]

def Ticks (f : K) (g : KV 4 → K) : Prop :=
  ∀ {t}, IntK (f * t / (2 * K.pi)) → ∀ x, g (AxK.shiftT t x) = g x

namespace Note

structure Timed (n : Note K) (f : K) : Prop where
  actual : Ticks f n.actual
  special : Ticks f n.special
  onMark : Ticks f n.onMark
  offMark : Ticks f n.offMark

structure Link (n : Note K) (r : Hy (Note ℝ)) : Prop where
  actual : Models n.actual r.actual
  special : Models n.special r.special
  onMark : Models n.onMark r.onMark
  offMark : Models n.offMark r.offMark

/-- Guarantee at origin, in a zoom. -/
structure Message (n : Note K) : Prop where
  clip_eq (x) : clip (n.actual x) = clip (n.special x)
  clear {x} (hx : n.actual x ≤ 15 / 2) : n.onMark x = 1 ∧ n.offMark x = 0

/-- What we recover at destination (inside a fixed spatial radius). -/
structure Delivered (n : Note K) (x : KV 4) : Prop where
  zone {a : ℝ} (ha : a ∈ Set.Icc (-10) 7) :
    capped (n.actual x) a ↔ capped (n.special x) a
  clear (h : capped (n.actual x) 7) : 9 / 10 ≤ n.onMark x ∧ n.offMark x ≤ 1 / 10

variable {n : Note K} {r : Hy (Note ℝ)} {f ε : K} {p e : Hy ℝ}

private theorem clip_reads {a : K} {x : Hy ℝ} (h : Reads a x) :
    Reads (clip a) (clip x) :=
  (Reads.ofNat 10).neg.max ((Reads.ofNat 8).min h)

private theorem mark_thres : Reads (15 / 2 : K) (15 / 2) :=
  (Reads.ofNat 15).div (Reads.ofNat 2) (by norm_num)

private theorem mark_high : Reads (9 / 10 : K) (9 / 10) :=
  (Reads.ofNat 9).div (Reads.ofNat 10) (by norm_num)

private theorem mark_low : Reads (1 / 10 : K) (1 / 10) :=
  Reads.one.div (Reads.ofNat 10) (by norm_num)

private theorem window_reads (fp : Reads f p) (hf : 0 < f) :
    Reads (8 + K.pi / f) (8 + Real.pi / p) :=
  (Reads.ofNat 8).add (Reads.pi_const.div fp hf.ne')

private theorem window_lift {x : Hy (Fin 4 → ℝ)} (fp : Reads f p) (hf : 0 < f)
    (h : Ev (∀ i, |x i| ≤ 8 + Real.pi / p)) : ∃ a : KV 4, Reads a x := by
  refine ⟨fun i => K.of (x i), fun i => Moderate.reads ?_⟩
  apply (window_reads fp hf).moderate.of_bound
  exact .of_abs_le (h.mono (fun hx => (hx i).trans (le_abs_self _)))

theorem Message.send (h : n.Message) (link : n.Link r) (fp : Reads f p) (hf : 0 < f)
    (rε : Reads ε e) (hε : 0 < ε) : Ev (r.Mailed p e) := by
  apply ev_forall.mpr
  intro x
  apply ev_imp.mpr
  intro hx
  obtain ⟨a, ha⟩ := window_lift fp hf hx
  have act := link.actual trivial ha
  refine ev_and.mpr ⟨?_, ev_imp.mpr fun le => ?_⟩
  · have rc := ((clip_reads act).sub (clip_reads (link.special trivial ha))).abs
    have lt : |clip (n.actual a) - clip (n.special a)| < ε := by
      rwa [h.clip_eq, sub_self, abs_zero]
    exact (rc.ev_lt rε lt).mono (fun h => h.le)
  · obtain ⟨u,v⟩ := h.clear (act.le mark_thres le)
    exact ev_and.mpr ⟨(mark_high.ev_lt (link.onMark trivial ha) (by rw [u]; norm_num)).mono (fun h => h.le),
      ((link.offMark trivial ha).ev_lt mark_low (by rw [v]; norm_num)).mono (fun h => h.le)⟩

private theorem atMost {u : K} {a : ℝ} (ha : a ∈ Set.Icc (-10) 7)
    (hu : capped u a) {b : ℝ} (hb : a < b) :
    clip u ≤ K.real b := by
  refine max_le ?_ (min_le_of_right_le (hu _ hb))
  have := K.real_strictMono (lt_of_le_of_lt ha.1 hb)
  simpa only [map_neg, map_ofNat] using this.le

private theorem clip_one {u v : K} {a : ℝ} (ha : a ∈ Set.Icc (-10) 7)
    (small : ∀ b : ℝ, 0 < b → ε ≤ K.real b)
    (diff : clip v - clip u ≤ ε) (hu : capped u a) : capped v a := by
  intro b hb
  obtain ⟨c, hac, hc⟩ := exists_between (lt_min hb (ha.2.trans_lt (by norm_num : (7 : ℝ) < 8)))
  obtain ⟨d, had, hdc⟩ := exists_between hac
  have lt : min 8 v ≤ K.real c :=
    calc _ ≤ clip v := le_max_right ..
         _ ≤ ε + clip u := sub_le_iff_le_add.mp diff
         _ ≤ K.real (c-d) + K.real d := add_le_add (small _ (by linarith only [hdc]))
              (atMost ha hu had)
         _ = K.real c := by rw [map_sub, sub_add_cancel]
  have cv : K.real c < 8 := by simpa only [map_ofNat] using K.real_strictMono (lt_min_iff.mp hc).2
  exact ((min_le_iff.mp lt).resolve_left cv.not_ge).trans (K.real_strictMono (lt_min_iff.mp hc).1).le

private theorem inside (link : n.Link r) (fp : Reads f p) (hf : 0 < f)
    (rε : Reads ε e) (small : ∀ b : ℝ, 0 < b → ε ≤ K.real b)
    (h : Ev (r.Mailed p e)) {a : KV 4} (ha : ∀ i, |a i| < 8 + K.pi / f) :
    n.Delivered a := by
  obtain ⟨x,hx⟩ := exists_reads a
  have bound : Ev (∀ i, |x i| ≤ 8 + Real.pi / p) := Filter.eventually_all.mpr
    (fun i => ((hx i).abs.ev_lt (window_reads fp hf) (ha i)).mono (fun h => h.le))
  have act := link.actual trivial hx
  have rc := ((clip_reads act).sub (clip_reads (link.special trivial hx))).abs
  have le : |clip (n.actual a) - clip (n.special a)| ≤ ε :=
    rc.le rε (by
      filter_upwards [h, bound] with u h b
      exact (h _ b).1)
  constructor
  · intro t ht
    exact ⟨clip_one ht small (le_of_abs_le (by rwa [abs_sub_comm])),
      clip_one ht small (le_of_abs_le le)⟩
  · intro h7
    have gap : n.actual a < 15 / 2 := by
      refine (h7 (29 / 4) (by norm_num)).trans_lt ?_
      rw [map_div₀, map_ofNat, map_ofNat]; norm_num
    have raw : Ev (9/10 ≤ r.onMark x ∧ r.offMark x ≤ 1/10) := by
      filter_upwards [h, bound, act.ev_lt mark_thres gap] with u h b g
      exact (h _ b).2 g.le
    exact ⟨mark_high.le (link.onMark trivial hx) (ev_and.mp raw).1,
      (link.offMark trivial hx).le mark_low (ev_and.mp raw).2⟩

theorem arrive (link : n.Link r) (ticks : n.Timed f) (fp : Reads f p) (hf : 0 < f)
    (rε : Reads ε e) (small : ∀ b : ℝ, 0 < b → ε ≤ K.real b)
    (h : Ev (r.Mailed p e)) (a : KV 4) (ha : ∀ i : Fin 3, |a i.succ| ≤ 6) :
    n.Delivered a := by
  obtain ⟨_,t,rd,_,ht⟩ := Round.reduce hf 0 0 (a 0)
  have fe := rd.neg.fast
  let a' := AxK.shiftT (-(a 0 - t)) a
  have cube : ∀ i, |a' i| < 8 + K.pi / f := by
    intro i
    cases i using Fin.cases with
    | zero =>
      change |a 0 + -(a 0 - t)| < _
      rw [neg_sub, add_sub_cancel]
      exact ht.trans_lt (lt_add_of_pos_left _ (by norm_num))
    | succ j =>
      change |a j.succ| < _
      exact ((ha j).trans (by norm_num : (6 : K) ≤ 8)).trans_lt
        (lt_add_of_pos_right _ (div_pos K.pi_pos hf))
  have d := inside link fp hf rε small h cube
  constructor
  · intro b hb
    simpa only [a', ticks.actual fe, ticks.special fe] using d.zone hb
  · simpa only [a', ticks.actual fe, ticks.onMark fe, ticks.offMark fe] using d.clear

end Note
end

/-! ## Checkpoint contribution

Message test on both sides, on raw archive renderings.
-/

section

open Ultra ZoomCalc Stage Silo

variable [Request] [Design] [Forecast] [Block] [Bell] [Aperture] [Vista]
variable [AlmanacTables] [RSky.Lamp] [Warden.Archive] [Brief] [Relay.Loom]

abbrev specialLedger (u : Bool) (p : Input) (t s : Bus) : Relay.Ledger ℝ :=
  if u then Brief.hiLedger p t s else Brief.loLedger p t s

abbrev tag (u : Bool) (p : Input) (s : Bus) : (Fin 4 → ℝ) → ℝ :=
  if u then Warden.Archive.upper p s else Warden.Archive.lower p s

def note (u : Bool) (p : Input) (t s : Bus) : Note ℝ where
  actual := costFn u (Relay.Loom.atlasRaw (imprint p) (paper p s))
  special := costFn u (Relay.Loom.atlasRaw (imprint p) (specialLedger u p t s))
  onMark := tag u p s
  offMark := tag (!u) p s

def check : CheckTest := fun p t s =>
  p.lane = .main →
    ∀ u, (note u p t s).Mailed p.almanac.time.inherited p.almanac.X⁻¹

stage_check check

end

/-!
## Making markers

For each side we can use its special geometry (with angle frozen),
given agreement of zones. We only need width and a few symmetries
and plateaus. Mollify as for ADS rell.
-/

section

open Ultra ZoomCalc

open Silo Stage Stage.Scenario
open Zones (capped)

section
variable [Zoom]

/-- Ink given by a clipped score.

* Axial on the thickening of the required set.
* Zones unaffected at mollification scale.
-/
structure Ink (w : ℝ) (f : K) (D : Set (KV 4)) (g : KV 4 → K) : Prop where
  lifts : Lifts g
  timed : Ticks f g
  rotate {x y} : x ∈ D → Price w (y - x) → ∀ φ, clip (g (AxK.rot φ y)) = clip (g y)
  clear {x y} : Price w (y - x) →
    ∀ a ∈ Set.Icc (-9 : ℝ) 6, (capped (g x) a ↔ capped (g y) a)

/-- For an inner threshold `t`, a ramp traveling from one to zero
during the next score unit (with some margin). -/
def ramp (t : ℝ) (x : K) : K :=
  min 1 (max 0 (2 * (K.real (t + 3/4) - clip x)))

def stencil (g : KV 4 → K) (t : ℝ) : Pin → K :=
  fun a => ramp t (g a.2)

/-- Muffle with transition near score `t + 1/2`. -/
def cut (w : ℝ) (g : KV 4 → K) (t : ℝ) : KV 4 → K :=
  fun x => muffleK (mon w) (stencil g t) (0, x)

private theorem ramp_one {t : ℝ} (ht : -9 ≤ t) {x : K} (hx : capped x t) :
    ramp t x = 1 := by
  have c : clip x ≤ K.real (t + 1/4) := by
    refine max_le ?_ (min_le_of_right_le (hx _ (by linarith only)))
    simpa only [map_neg, map_ofNat] using K.real_strictMono.monotone
      (by linarith : (-10 : ℝ) ≤ t + 1/4)
  unfold ramp
  rw [map_add, map_div₀, map_one, map_ofNat] at c
  rw [map_add, map_div₀, map_ofNat, map_ofNat]
  exact min_eq_left (le_max_of_le_right (by linarith only [c]))

private theorem ramp_zero {t : ℝ} (ht : t + 0.9 ≤ 6) {x : K} (hx : ¬ capped x (t + 0.9)) :
    ramp t x = 0 := by
  have c : K.real (t + 3/4) ≤ clip x := by
    refine le_max_of_le_right (le_min ?_ ?_)
    · simpa only [map_neg, map_ofNat] using K.real_strictMono.monotone
        (by linarith : t + 3/4 ≤ (8 : ℝ))
    · exact le_of_not_gt fun h => hx (fun b hb => h.le.trans
        (K.real_strictMono.monotone (by linarith only [hb])))
  unfold ramp
  rw [max_eq_left (mul_nonpos_of_nonneg_of_nonpos (by norm_num) (sub_nonpos.mpr c))]
  norm_num

private theorem shift_add (t : K) (x y : KV 4) :
    AxK.shiftT t (x+y) = AxK.shiftT t x + y := by
  ext i
  cases i using Fin.cases with
  | zero => exact add_right_comm ..
  | succ j => rfl

private theorem rot_add (φ : K) (x y : KV 4) :
    AxK.rot φ (x+y) = AxK.rot φ x + AxK.rot φ y := by
  ext i
  fin_cases i
  · rfl
  · change _ * (x 1 + y 1) - _ * (x 2 + y 2) =
      (_ * _ - _ * _) + (_ * _ - _ * _)
    rw [mul_add, mul_add, add_sub_add_comm]
  · change _ * (x 1 + y 1) + _ * (x 2 + y 2) =
      (_ * _ + _ * _) + (_ * _ + _ * _)
    rw [mul_add, mul_add, add_add_add_comm]
  · rfl

private theorem pin_price [GenericAPI.SizeTheory] {p : Pin} {w : ℝ} (h : Cart.size p ≤ mon w) :
    Price w p.2 :=
  (Cart.price_size.mp ((Price.mon w).of_le (Cart.size_nonneg p) h)).snd

namespace Ink

variable {w t : ℝ} {f : K} {D : Set (KV 4)} {g : KV 4 → K} {x : KV 4}

private theorem stencil_lifts (h : Ink w f D g) (t : ℝ) : Lifts (stencil g t) :=
  (LiftsOn.const _).min ((LiftsOn.const _).max
    ((LiftsOn.const _).mul ((LiftsOn.const _).sub
      ((LiftsOn.const _).max ((LiftsOn.const _).min (LiftsOn.id.snd.post h.lifts))))))

variable [Muffle.Theory]

private theorem laws (h : Ink w f D g) (t : ℝ) : Muffle.Laws (mon w) (stencil g t) :=
  Muffle.laws (mon_pos _) (h.stencil_lifts t)

theorem fit (h : Ink w f D g) (t : ℝ) : Shade.Fit w f (cut w g t) where
  bounds x := (h.laws t).range _
  width := by
    have hm := (h.laws t).regular (ExactPrice.mon w).low
    refine ⟨((LiftsOn.const (0 : K)).pair LiftsOn.id).post hm.lifts, ?_⟩
    intro x
    apply (hm.hol (0, x)).comp ((Hol.const (0 : K)).pair Hol.id)
    intro y hy
    change High w ((0 : K) - 0, y - x)
    rw [sub_zero]
    exact High.pair .zero hy
  time ht x := (h.laws t).shift (h.stencil_lifts t) (by
    intro u _
    show ramp _ (g (AxK.shiftT _ x + _)) = _
    rw [← shift_add, h.timed ht]
    rfl)

variable [GenericAPI.SizeTheory]

theorem cut_rotate (h : Ink w f D g) (t : ℝ) (hx : x ∈ D) (φ : K) :
    cut w g t (AxK.rot φ x) = cut w g t x := by
  symm
  apply (h.laws t).rotate φ (h.stencil_lifts t)
  intro u hu
  have hp : Price w (x + u.2 - x) := by
    rw [add_sub_cancel_left]; exact pin_price hu
  show ramp t (g (x + u.2)) = ramp t (g (AxK.rot φ x + AxK.rot φ u.2))
  unfold ramp
  rw [← rot_add, h.rotate hx hp]

theorem one (h : Ink w f D g) (ht : t ∈ Set.Icc (-9) 6) (hx : capped (g x) t) :
    cut w g t x = 1 := by
  apply (h.laws t).constant ⟨zero_le_one, le_rfl⟩
  intro u hu
  exact ramp_one ht.1 ((h.clear (x := x) (pin_price hu) t ht).mp hx)

theorem zero (h : Ink w f D g) (ht : t + 0.9 ∈ Set.Icc (-9) 6) (hx : ¬ capped (g x) (t+0.9)) :
    cut w g t x = 0 := by
  apply (h.laws t).constant ⟨le_rfl, zero_le_one⟩
  intro u hu
  exact ramp_zero ht.2 (((h.clear (x := x) (pin_price hu) (t+0.9) ht).not).mp hx)

end Ink

/-! ## Pair of inks -/

private theorem interlock {w : ℝ} {f : K} {g h : KV 4 → K}
    (G : Shade.Fit w f g) (H : Shade.Fit w f h) :
    Shade.Fit w f (fun x => (1 - g x) * (1 - h x)) where
  bounds x :=
    have hx := sub_nonneg.mpr (H.bounds x).2
    ⟨mul_nonneg (sub_nonneg.mpr (G.bounds x).2) hx,
      (mul_le_of_le_one_left hx (sub_le_self _ (G.bounds x).1)).trans (sub_le_self _ (H.bounds x).1)⟩
  width :=
    ⟨((LiftsOn.const _).sub G.width.lifts).mul ((LiftsOn.const _).sub H.width.lifts),
      fun x => ((Hol.const _).sub (G.width.hol x)).mul ((Hol.const _).sub (H.width.hol x))⟩
  time ht x := by rw [G.time ht, H.time ht]

section Pair

variable [Request] [Design] [Forecast] [Relay.Loom]

abbrev width (b : Brochure) : ℝ := b.slip.x * c 92

abbrev inkCost (o : Office) (u : Bool) : KV 4 → K := cost u (special u o) 0

structure Colors (b : Brochure) (o : Office) : Prop where
  ink (u) : Ink (width b) b.slip.time.inherited {x | b.hall.R x ≤ 0.111} (inkCost o u)
  frozen (u v) : cost u (special u o) v = inkCost o u

def marker (b : Brochure) (o : Office) (u : Bool) : KV 4 → K :=
  cut (width b) (inkCost o u) 4

variable {b : Brochure} {o : Office} [Muffle.Theory]

theorem Colors.fit (h : Colors b o) (u : Bool) :
    Shade.Fit (width b) b.slip.time.inherited (marker b o u) :=
  (h.ink u).fit 4

variable [GenericAPI.SizeTheory]

theorem Colors.ready (h : Colors b o) (r : Address b o) : Ready b o (marker b o) := by
  have iff (u v x a) (ha : a ∈ Set.Icc (-10 : ℝ) 7) :
      x ∈ zone u b v a ↔ capped (inkCost o u x) a := by
    rw [r.match_zone u v ha, ← h.frozen u v]; rfl
  refine ⟨r, ⟨?_, ?_, ?_⟩, ?_⟩
  · intro u v x hx
    exact (h.ink u).one (by constructor <;> norm_num)
      ((iff u v x _ (by constructor <;> norm_num)).mp hx)
  · intro u v x hx
    apply (h.ink u).zero (by constructor <;> norm_num)
    intro hu
    exact hx ((iff u v x _ (by constructor <;> norm_num)).mpr (hu.mono (by norm_num)))
  · exact fun u _ hx => (h.ink u).cut_rotate _ hx
  · refine ⟨_, interlock ((h.ink true).fit (-9)) ((h.ink false).fit (-9)), ?_, ?_, ?_⟩
    · intro u v x hx
      have hu := (iff u v x (-9) (by constructor <;> norm_num)).mp hx
      have hu := (h.ink u).one (by constructor <;> norm_num) hu
      cases u
      · rw [hu, sub_self, mul_zero]
      · rw [hu, sub_self, zero_mul]
    · intro v x hx
      have zero (u : Bool) : cut (width b) (inkCost o u) (-9) x = 0 := by
        apply (h.ink u).zero (by constructor <;> norm_num)
        rw [show (-9 : ℝ) + 0.9 = -8.1 by norm_num]
        exact ((iff u v x _ (by constructor <;> norm_num)).not).mp (hx u)
      rw [zero, zero, sub_zero, mul_one]
    · intro x hx φ
      rw [(h.ink true).cut_rotate _ hx, (h.ink false).cut_rotate _ hx]

end Pair

end

/-! ## Minting the markers -/

variable [Request] [Design] [Forecast] [Block] [Bell] [Aperture] [Vista] [T.Glide.Early]
variable [AlmanacTables] [RSky.Lamp] [Harbor.Morn] [Harbor.Shed]
variable [Station.Backdrop] [Station.DawnStock] [Ell.KRespond]
variable [Script] [Cast] [Relay.Loom] [NomNow]

/-- Guarantee that the coordinates (including our marker colors) are
ready for use. -/
class Printshop : Prop where
  address [Zoom] [Desk] [Desk.Compact] [Scenario] [Hand] :
    lane = .main → Address current nowOffice
  colors [Zoom] [Desk] [Desk.Compact] [Scenario] [Hand] :
    lane = .main → Colors current nowOffice

def stamp [Zoom] [Desk] [Desk.Compact] [Scenario] [Hand]
    (u : Bool) : KV 4 → K :=
  if lane = .main then marker current nowOffice u else 0

@[instance_reducible]
def makeShade : Shade where
  upper := stamp true
  lower := stamp false

variable [Muffle.Theory] [Printshop]

private theorem stamp_fit [Zoom] [Desk] [Desk.Compact] [Scenario] [Hand] (u : Bool) :
    Shade.Fit (width current) current.slip.time.inherited (stamp u) := by
  unfold stamp
  split
  · next h => exact (Printshop.colors h).fit u
  · exact ⟨fun _ => ⟨le_rfl, zero_le_one⟩, ⟨.const _, fun _ => .const _⟩, fun _ _ => rfl⟩

attribute [local instance] makeShade

theorem makeStamp : Stamp where
  upper := stamp_fit true
  lower := stamp_fit false

theorem makePostage [GenericAPI.SizeTheory] : Postage where
  now h := by
    show Ready current nowOffice Shade.marker
    have e : Shade.marker = marker current nowOffice := by
      funext u
      rw [← show stamp u = marker current nowOffice u from ite_eq_left h]
      cases u <;> rfl
    rw [e]
    exact (Printshop.colors h).ready (Printshop.address h)

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance]
  SmoothBranching.ADS.Ext.Room.Mail.makeShade
  SmoothBranching.ADS.Ext.Room.Mail.makeStamp
  SmoothBranching.ADS.Ext.Room.Mail.makePostage

open Ultra ZoomCalc

open Zones (capped)
open Stage Stage.Scenario Silo
open AxK (srad)
attribute [local instance] Scenario.calendar
local notation "y₀" => Calendar.slip 0
local notation "y₁" => Calendar.slip 1

variable [Request] [Design] [Forecast] [Block]

section
variable [Relay.Loom]

/-! ## Geometric inputs -/

section

variable [Zoom]

/-- Rendering (here for a fixed ticket with its printer). -/
def Emits (u : Bool) (b : Brochure) : Prop :=
  ∀ v (r : Hy (Relay.Ledger ℝ)), (b.ledger v).Link r →
    Models (cost u b v) (costFn u (Relay.Loom.atlasRaw b.print r))

structure Layout (b : Brochure) (o : Office) : Prop where
  emits (u) : Emits u b
  prints (u) : Emits u (special u o)
  timed (u v) : Ticks b.slip.time.inherited (cost u b v)
  ink (u) : Ink (width b) b.slip.time.inherited {x | b.hall.R x ≤ 0.111} (inkCost o u)
  exterior_zone (u v) {a} (ha : a ∈ Set.Icc (-10) 7) {x} (hx : 6 < srad x) :
    x ∈ zone u b v a ↔ x ∈ zone u (special u o) v a
  exterior_side (v) {x} : 6 < srad x → x ∉ zone false b v 7
  deep {u v x} : x ∈ zone u b v 7 → 0.75 * b.hall.d ^ s 630 ≤ b.hall.level x
  apart {u v x} : x ∈ zone u b v 4 → x ∉ zone (!u) b v 6

structure Migration (b : Brochure) (o : Office) (b' : Brochure) (o' : Office) : Prop where
  emits (u) : Emits u b'
  prints (u) : Emits u (special u o')
  advance (u v) : zone u b' v 8 ⊆ zone u b v 4
  recover : Address b o →
    (∀ u v, Set.EqOn (b'.nom v) ((special u o').nom v) (zone u b v 4)) →
    Return b b' o'

end

/-! ## Message calculations -/

omit [Block] in
def letter [Zoom] (b : Brochure) (o : Office) (m : Bool → KV 4 → K) (u : Bool) (v : K) :
    Note K where
  actual := cost u b v
  special := cost u (special u o) v
  onMark := m u
  offMark := m (!u)

variable [Bell] [Aperture] [Vista] [AlmanacTables] [RSky.Lamp]

private theorem link [Warden.Archive] [Brief] [Zoom]
    (b : Brochure) (o : Office) (m : Bool → KV 4 → K) (u : Bool) (v : K)
    (p : Hy Input) (t s : Hy Bus)
    (be : Emits u b) (se : Emits u (special u o))
    (bp : ∀ [UIdx], b.print = imprint p)
    (op : ∀ [UIdx], o.print = imprint p)
    (lb : (b.ledger v).Link (paper p s))
    (lo : ((special u o).ledger v).Link (specialLedger u p t s))
    (lm : ∀ i, Models (m i) (tag i p s)) :
    (letter b o m u v).Link (note u p t s) := by
  refine ⟨?_, ?_, lm _, lm _⟩
  · intro x hx r hr
    apply (be v _ lb hx hr).congr
    exact .of_forall (by intro _; dsimp only; rw [bp]; rfl)
  · intro x hx r hr
    have pe : ∀ [UIdx], (special u o).print = imprint p := by
      intro _
      unfold special
      split <;> exact op
    apply (se v _ lo hx hr).congr
    exact .of_forall (by intro _; dsimp only; rw [pe]; rfl)

variable [Script] [Cast] [Warden.Archive] [Brief]

section

variable [Zoom] [Desk] [Desk.Compact] [Scenario] [Hand]

private theorem receipt [check.Read] [Forecast.Ready]
    (hl : lane = .main) (ha : (y₀).age ≠ 0)
    (n : Note K) (u : Bool)
    (hn : n.Link (note u point Cast.token Hand.old))
    (ht : n.Timed (y₀).time.inherited)
    (x : KV 4) (hx : srad x ≤ 6) :
    n.Delivered x := by
  have hp : 0 < (y₀).X := mon_pos _
  apply Note.arrive hn ht link_here.time.inherited
    (Calendar.train Calendar.today).inherited_pos (link_here.X.inv hp.ne')
  · intro b hb
    have pos := K.real_strictMono hb
    rw [map_zero] at pos
    change (mon (-(Desk.xw 0)))⁻¹ ≤ K.real b
    rw [mon_neg, inv_inv, ← abs_of_pos pos]
    exact ((ExactPrice.real hb.ne').low.mon_lt_abs (Desk.xw_pos _)).le
  · filter_upwards [Hand.checkpoint, Calendar.age_eq 0] with i h hi
    have ne : Desk.here.i ≠ 0 := by omega
    exact check.Read.get _ _ _ (h ne) hl u
  · intro i
    refine LE.le.trans ?_ hx
    apply le_of_sq_le_sq _ (K.sqrt_nonneg _)
    have hn : 0 ≤ ksp x ⬝ᵥ ksp x := Finset.sum_nonneg (fun _ _ => mul_self_nonneg _)
    rw [K.sq_sqrt hn, sq_abs, pow_two]
    exact Finset.single_le_sum (f := fun j => ksp x j * ksp x j)
      (fun _ _ => mul_self_nonneg _) (Finset.mem_univ i)

omit [Cast] [Hand] in
private theorem send [Forecast.Ready] (n : Note K) (u : Bool)
    (t s : Hy Bus)
    (hn : n.Link (note u point.next t s))
    (h : n.Message) :
    Ev ((note u point.next t s).Mailed
        point.next.almanac.time.inherited point.next.almanac.X⁻¹) := by
  have hp : 0 < (y₁).X := mon_pos _
  exact h.send hn (Calendar.link 1).time.inherited
    (Calendar.train (Calendar.run (by norm_num))).inherited_pos
    ((Calendar.link 1).X.inv hp.ne') (inv_pos_of_pos hp)

end

end

/-! ## Depth margin for patching -/

open Calendar in
private theorem margin [Zoom] [Desk] [Calendar] [Desk.Compact] [Bell] [AlmanacTables]
    [Forecast.Ready]
    (h : Calendar.lane = .main) {i : ℤ} (hi : Run i) {d : K} (hd : Calendar.Stamp dw d) :
    20000 * ((slip i).X ^ 10)⁻¹ ≤ 0.75 * d ^ s 630 := by
  have h1 : Calendar.Stamp 0 20000 := Tag.of_exact
    (by simpa only [map_ofNat] using ExactPrice.real (by norm_num : (20000 : ℝ) ≠ 0)) (by norm_num)
  have h2 : Calendar.Stamp 0 0.75 := Tag.of_exact
    (by
      rw [show (0.75 : K) = 3 / 4 by norm_num]
      simpa only [map_div₀, map_ofNat] using ExactPrice.real (by norm_num : (3/4 : ℝ) ≠ 0))
    (by norm_num)
  have hx : Calendar.Stamp (-(slip i).x) (slip i).X := Tag.mon _
  have le : dw * s 630 ≤ (slip i).x := calc
    _ ≤ dw * Calendar.lane.startWt := by
      apply mul_le_mul_of_nonneg_left _ dw_nonneg
      rw [h, Lane.startWt]
      eprice []
    _ ≤ _ := x_ge hi
  have hp : 0 < (slip i).x := Desk.xw_pos _
  exact ((h1.mul (hx.pow 10).inv).lt (h2.mul (hd.pow _)) (by
    rw [Nat.cast_ofNat]; linarith only [le, hp])).le

variable [Bell] [Aperture] [Vista] [T.Glide.Early]
variable [AlmanacTables] [RSky.Lamp] [Harbor.Morn] [Harbor.Shed]
variable [Station.Backdrop] [Station.DawnStock] [Ell.KRespond]
variable [Script] [Cast] [Relay.Loom] [NomNow]

class MapTheory : Prop where
  layout [Zoom] [Desk] [Desk.Compact] [Scenario] [Hand] :
    lane = .main → Layout current nowOffice

class MigrationTheory [NomNext] : Prop where
  migration [Zoom] [Desk] [Desk.Compact] [Scenario] [Hand] :
    lane = .main → Migration current nowOffice ahead nextOffice

/-! ## Ingress -/

section

variable [Warden.Archive] [MapTheory]
variable [Zoom] [Desk] [Desk.Compact] [Scenario] [Hand]

omit [Relay.Loom] [MapTheory] in
/-- The special geometry isn't changing in the spectator. -/
theorem special_frozen [Warden.Now] (u v) :
    (special u nowOffice).ledger v = (special u nowOffice).ledger 0 := by
  have c : current.ledger v = current.ledger 0 := by
    dsimp only [current]
    rw [Warden.Now.const v]
  by_cases ha : (y₀).age = 0
  · rw [nowOffice_first ha]
    cases u <;> exact c
  cases u
  · change nowOffice.loLedger v = nowOffice.loLedger 0
    dsimp only [nowOffice]
    rw [ite_eq_right ha, ite_eq_right ha]
  · change nowOffice.hiLedger v = nowOffice.hiLedger 0
    dsimp only [nowOffice]
    rw [ite_eq_right ha, ite_eq_right ha, sun_later ha v, c]

theorem colors_now [Warden.Now] (hl : lane = .main) : Colors current nowOffice where
  ink := (MapTheory.layout hl).ink
  frozen u v := by
    dsimp only [inkCost, cost]
    rw [special_frozen u v]

abbrev oldMarker (u : Bool) : KV 4 → K :=
  if u then Warden.upperK else Warden.lowerK

variable [Brief]

/-- Rendering of the special ledgers. -/
def Arrivals : Prop :=
  (y₀).age ≠ 0 → ∀ u, ((special u nowOffice).ledger 0).Link
    (specialLedger u point Cast.token Hand.old)

/-- Inherited patch agreement at clear markers. -/
def Dock : Prop :=
  (y₀).age ≠ 0 → ∀ x, 20000 * ((y₀).oldX ^ 10)⁻¹ ≤ hall.level x →
    (9 / 10 ≤ Warden.upperK x → NomNow.g 0 x = sun 0 x) ∧
    (Warden.upperK x ≤ 1 / 10 → 9 / 10 ≤ Warden.lowerK x → NomNow.g 0 x = baseMist x)

variable [Warden.Now] [NowTheory] [Forecast.Ready] [check.Read]

private theorem delivered (hl : lane = .main) (hr : Arrivals)
    (ha : (y₀).age ≠ 0) (u : Bool) (v : K)
    (x : KV 4) (hx : srad x ≤ 6) :
    (letter current nowOffice oldMarker u v).Delivered x := by
  have mask (u : Bool) :
      Warden.Masked y₀ (oldMarker u) (tag u point Hand.old) := by
    cases u
    · exact Warden.Now.lower ha hl
    · exact Warden.Now.upper ha hl
  have l := MapTheory.layout hl
  refine receipt hl ha _ u ?_ ?_ x hx
  · exact link _ _ _ _ _ _ _ _ (l.emits u) (l.prints u)
      (nowTicket_print ha) (nowTicket_print ha)
      (NowTheory.ledger ha v) (by rw [special_frozen u v]; exact hr ha u)
      (fun i => (mask i).models)
  · refine ⟨l.timed u v, ?_, (mask u).time, (mask (!u)).time⟩
    show Ticks _ (cost u (special u nowOffice) v)
    rw [(colors_now hl).frozen]
    exact (l.ink u).timed

variable [FrontTheory]

theorem address_now (hl : lane = .main) (hr : Arrivals) (hd : Dock) :
    Address current nowOffice := by
  by_cases ha : (y₀).age = 0
  · rw [nowOffice_first ha]
    constructor
    · intro u; cases u <;> intros <;> rfl
    · intro u v x _; cases u <;> rfl
  have l := MapTheory.layout hl
  constructor
  · intro u v a ht
    ext x
    rcases le_or_gt (srad x) 6 with hx | hx
    · exact (delivered hl hr ha u v x hx).zone ht
    · exact l.exterior_zone _ _ ht hx
  intro u v x hx
  have dh : Calendar.Stamp Calendar.dw hall.d := FrontTheory.conditions.coins.d
  have ineq : 0.75 * hall.d ^ s 630 ≤ hall.level x := l.deep hx
  have m := hd ha x ((margin hl (Calendar.today.prev ha) dh).trans ineq)
  cases u
  · change NomNow.g v x = (nowOffice.loLedger v).nom x
    dsimp only [nowOffice]
    rw [ite_eq_right ha, inkpatch.outer _ _ dh.pos ineq, Warden.Now.const v]
    have he := le_of_not_gt (fun e => l.exterior_side v e hx)
    obtain ⟨a, b⟩ := (delivered hl hr ha false v x he).clear hx
    exact m.2 b a
  · change NomNow.g v x = (nowOffice.hiLedger v).nom x
    dsimp only [nowOffice]
    rw [ite_eq_right ha, inkpatch.outer _ _ dh.pos ineq]
    rcases le_or_gt (srad x) 6 with he | he
    · rw [sun_later ha v, Warden.Now.const v]
      exact m.1 ((delivered hl hr ha true v x he).clear hx).1
    · have hb : 5 - (y₀).X⁻¹ ≤ srad x := by
        have : 0 < (y₀).X := mon_pos _
        linarith only [inv_pos.mpr this, he]
      have ho : 0.38 ≤ |srad x - 3| :=
        (show 0.38 ≤ srad x - 3 by linarith only [he]).trans (le_abs_self _)
      rw [Warden.Now.paid.fake v x hb, sun_out v x ho]

end

/-! ## Moving into the next year -/

variable [Shade] [NomNext] [MapTheory] [MigrationTheory] [Postage]
variable [Zoom] [Desk] [Desk.Compact] [Scenario] [Hand]

/-- Patch agreement now. -/
def Dispatch : Prop :=
  ∀ v x, 20000 * ((y₀).X ^ 10)⁻¹ ≤ hall.level x →
    (Shade.upper x = 1 → NomNext.g v x = sun v x) ∧
    (Shade.upper x = 0 → Shade.lower x = 1 → NomNext.g v x = twinMist x)

theorem ahead_return [FrontTheory] [Forecast.Ready]
    (hl : lane = .main) (hd : Dispatch) : Return current ahead nextOffice := by
  have r := Postage.now hl
  have l := MapTheory.layout hl
  apply (MigrationTheory.migration hl).recover r.toAddress
  intro u v x hx
  have hz : x ∈ zone u current v 7 := Zones.capped.mono hx (by norm_num)
  have dh : Calendar.Stamp Calendar.dw hall.d := FrontTheory.conditions.coins.d
  have ineq : 0.75 * hall.d ^ s 630 ≤ hall.level x := l.deep hz
  have m := hd v x ((margin hl Calendar.today dh).trans ineq)
  cases u
  · change NomNext.g v x = (nextOffice.loLedger v).nom x
    dsimp only [nextOffice]
    rw [inkpatch.outer _ _ dh.pos ineq]
    exact m.2 (r.zero (l.apart hx)) (r.one hx)
  · change NomNext.g v x = (nextOffice.hiLedger v).nom x
    dsimp only [nextOffice]
    rw [inkpatch.outer _ _ dh.pos ineq]
    exact m.1 (r.one hx)

variable [Circle]

private theorem message (hl : lane = .main) (u : Bool) :
    (letter ahead nextOffice Shade.marker u 0).Message where
  clip_eq := (Circle.next hl).clip_eq u 0
  clear := by
    intro x hx
    have hz : x ∈ zone u ahead 0 8 := by
      intro b hb
      have lt : (8 : K) < K.real b := by simpa only [map_ofNat] using K.real_strictMono hb
      exact hx.trans ((by norm_num : (15 : K) / 2 ≤ 8).trans lt.le)
    have hy := (MigrationTheory.migration hl).advance u 0 hz
    have r := Postage.now hl
    exact ⟨r.one hy, r.zero ((MapTheory.layout hl).apart hy)⟩

variable [Warden.Archive] [Brief] [Written]

theorem mailed [Forecast.Ready] (hl : lane = .main)
    (be : (ahead.ledger 0).Link (paper point.next Written.new))
    (oe : ∀ u, ((special u nextOffice).ledger 0).Link
      (specialLedger u point.next Hand.incoming Written.new))
    (me : ∀ u, Models (Shade.marker u) (tag u point.next Written.new)) :
    Ev (check point.next Hand.incoming Written.new) := by
  apply ev_imp.mpr
  intro _
  apply Filter.eventually_all.mpr
  intro u
  refine send _ _ _ _ ?_ (message hl u)
  have g := MigrationTheory.migration hl
  exact link _ _ _ _ _ _ _ _ (g.emits u) (g.prints u)
    (by intro _; rfl) (by intro _; rfl) be (oe u) me

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Room.Mail
