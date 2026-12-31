module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Wall.Address.Scale
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Wall.Merlin.Merlin
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.KArith

/-!
# Calibration at the trench

Combine lookup and first-order matching with the meridian estimates.
In the cloud limit the normal in cap coordinates simply tends to lateral
radial displacement; this normal can be differentiated uniformly in
our estimates. Indeed we use the trajectory yaw (rotation), date,
and speed directions to build it. These are special among the first
derivatives of the trajectories in enjoying one more derivative of
control, and thanks to the accurate yaw and date transport the
corresponding tiny components of the normal are still accurate to
powers of the photon width through one derivative.

Here the itinerary through estimates is:

* K-level reduction to targets (`Survey`) at arbitrary probes —
  including the passage from the accuracy targets to bounds on drift;
* meridian analysis in a cloud to attain the targets;
* provide the address book.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Wall.Address

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

section
open scoped ZoomCalc.Cloud.RGrow KArith

open Ultra ZoomCalc
open Pole ZoomCalc.Cart ZoomCalc.BigZ AxK
open Set

open Course (sheet)
open Filter ZoomCalc.Cloud

attribute [-instance] SmoothBranching.ADS.Block.zoom

/-! ## Targets in one zoom -/

section

variable [Zoom]

structure Clock (p : K) (H : K → K) : Prop where
  fine : Fine p
  page : Merlin.Page p (p ^ 500) H

structure Season (p : K) (H : K → K) (s : K) (w : Copy) (c : Course K) : Prop
    extends Clock p H where
  fit : Fit p s w c

variable {p : K} {H : K → K} {s : K} {w : Copy} {c : Course K}
variable {z : Param K} {b : Pt K}

theorem Fine.ratio (hp : Fine p) (hb : b ∈ yard) :
    |Merlin.ratio p (level p b) - a b| ≤ 1e-8 := by
  let d := sec p (y b)
  have dg : 1 ≤ d := sec_ge ..
  have dp : 0 < d := sec_pos ..
  have ap : 0 < a b := by karith [hb.2.1]
  have r : 0 < p * a b := mul_pos hp.pos ap
  have t : d ≤ 1 + 1e-9 := by
    apply le_of_sq_le_sq _ (by karith)
    have k : p * a b ≤ 1e-9 := by karith [hp.pos * hb.2.2, hp.small]
    karith [sec_a p b, k * r, k]
  have e : 1 - d⁻¹ ^ 2 = (p * a b / d) ^ 2 := by
    rw [div_pow, inv_pow, ← one_div, sub_eq_iff_eq_add, ← add_div,
      eq_div_iff (pow_ne_zero _ dp.ne')]
    karith [sec_a p b]
  unfold Merlin.ratio
  rw [level_last, e, K.sqrt_sq (div_nonneg r.le dp.le), mul_comm p, mul_div_right_comm,
    mul_div_cancel_right₀ _ hp.pos.ne']
  apply abs_sub_le_iff.mpr
  constructor
  · karith [div_le_self ap.le dg]
  · rw [sub_le_comm, le_div_iff₀ dp]
    karith [t * ap, dg, hb.2.2]

theorem Fine.portal (hp : Fine p) (hb : b ∈ yard) :
    Merlin.ratio p (level p b) ∈ Icc 0.12 0.8 ∧
      |(level p b).2.2 - 0.116| ≤ 2 * Merlin.ep p := by
  have q := abs_le.mp (hp.ratio hb)
  refine ⟨⟨by karith [q.1, hb.2.1], by karith [q.2, hb.2.2]⟩, ?_⟩
  rw [level_R, show (rp : K) = 0.116 by rfl, add_sub_cancel_left, abs_mul, abs_of_pos hp.height_pos]
  change _ ≤ 2 * height p
  karith [hp.height_pos * hb.1, hp.height_pos]

namespace Season

variable (h : Season p H s w c)
include h

theorem chart : Merlin.FitChart p (p ^ 500) w c := by
  obtain ⟨err, tiny, r, e, _⟩ := h.fit.2.2
  exact ⟨err, tiny, by rw [← pow_add]; exact e, r⟩

theorem atlas : Merlin.Atlas p (p ^ 500) H w c := h.page.atlas h.chart

theorem plumb [GenericTheory] : Plumb p s c where
  fine := h.fine
  fit := ⟨_, h.fit⟩
  radial hz := by
    have r := (h.atlas.read hz).radial
    exact ⟨by karith [h.fit.1 * r.1, h.fit.1], by karith [h.fit.1 * r.2, h.fit.2.1]⟩
  sound := h.atlas.sound h.fit.1 h.fit.2.1
  upper hz v := h.fine.inverse_price (price_size.mp (Price.one.of_abs_le (by
    rw [abs_one, abs_of_nonneg (size_nonneg _)]
    exact v))) ((h.atlas.read hz).dual _).upper
  lips hz := (h.atlas.read hz).lips
  inverse hz := (h.atlas.read hz).inverse

theorem align (hb : b ∈ yard) (m : Meets p c b z) :
    Merlin.Alignment p z (level p b) (c.speed z) := by
  have a := (h.atlas.read m.1).alignment
  rw [m.2] at a
  exact a (h.fine.portal hb).1.2 (h.fine.portal hb).2

theorem close (hb : b ∈ yard) (m : Meets p c b z) :
    |z.1 1 / p - a b| ≤ 0.00001 := by
  apply abs_le.mpr
  constructor <;> karith [abs_le.mp (h.align hb m).aperture, abs_le.mp (h.fine.ratio hb)]

theorem inner (hb : b ∈ yard) (m : Meets p c b z) : z ∈ inset p := by
  have k := abs_le.mp (h.close hb m)
  refine ⟨⟨(le_div_iff₀ h.fine.pos).mp ?_, (div_le_iff₀ h.fine.pos).mp ?_⟩,
    (h.align hb m).time.trans ?_⟩
  · karith [k.1, hb.2.1]
  · karith [k.2, hb.2.2]
  · change _ * height p ≤ _
    karith [h.fine.small, h.fine.height_le]

theorem enter (hb : b ∈ yard) : ∃ z, Meets p c b z :=
  h.atlas.trench (level_spherical ..)
    (by rw [level_last]; exact (inv_pos.mpr (sec_pos ..)).le)
    (h.fine.portal hb).1 (h.fine.portal hb).2

theorem columns [GenericTheory] (hz : z ∈ sheet p) :
    size (c.speed z) ≤ 10 ∧
    size (difZ c z (axis 0)) ≤ 10 ∧ size (difZ c z (axis 2)) ≤ 10 := by
  obtain ⟨err, tiny, r, _, t⟩ := h.fit.2.2
  have t1 : tiny ≤ 1 := t.2.trans ((mul_le_of_le_one_left (pow_nonneg h.fit.1.le _)
    (pow_le_one₀ h.fine.pos.le h.fine.one)).trans
    (pow_le_one₀ h.fit.1.le h.fit.2.1))
  have k (u v : State K) (e : size (u - v) ≤ tiny) (a : size v ≤ 1) :
      size u ≤ 10 := by
    rw [← sub_add_cancel u v]
    exact (size_add_le ..).trans (by karith [t1, e, a])
  have hb := h.fine.sheet_band hz
  have n (i) := (abs_apply_le_size _ i).trans (h.plumb.spherical hb).le
  refine ⟨(h.atlas.read hz).wing.speed, k _ _ (r.yaw z hb) ?_, k _ _ (r.time z hb) ?_⟩
  · refine size_prod_le (by rw [size_zero]; exact zero_le_one)
      (size_prod_le (size_vector_le zero_le_one ?_) (by rw [size_zero]; exact zero_le_one))
    intro i; fin_cases i
    · exact (abs_neg _).le.trans (n 1)
    · exact n 0
    · exact (abs_zero (α := K)).le.trans zero_le_one
  · refine size_prod_le ?_ ?_
    · rw [size_k, abs_one]
    · change size 0 ≤ _
      rw [size_zero]; exact zero_le_one

theorem trace [ArcTheory] [GenericTheory] [ElemTheory]
    (hb : b ∈ yard) (m : Meets p c b z) : ∃ g, Trace p c b g ∧ g b = z :=
  Trace.at_meet h.plumb hb (h.fine.inset_core (h.inner hb m)) m.2

end Season

abbrev outward : Pt K := Pi.single 1 1

/-- The zoom estimates we'll need at any probe: calibration targets for
the jet, and the small but strict outward slope when on the
corresponding side. The slope is too small to detect from the calibration
precision alone. -/
structure Survey (p : K) : Prop where
  focus {H s w c b g v} :
    Season p H s w c → b ∈ yard → Trace p c b g → size v ≤ 1 →
    Focus p s w c (g b) b v
  slope {H s w c b g} :
    Season p H s w c → b ∈ yard → Trace p c b g →
    w.sign * b 1 ≤ -0.2 →
    8 * p ^ 2 ≤ w.sign * difZ (depth p w c) b outward

theorem zero_le_unit [GenericTheory] : size (0 : Pt K) ≤ 1 := size_zero.le.trans zero_le_one

theorem error [GenericTheory] {X : Type} [AddCommGroup X] [Module K X]
    [Prices X] [Arcs X] [Cart X] {f g : Pt K → X} {d δ : K}
    (h : ∀ v, size v ≤ 1 → Sharp f g b v d) (k : d ≤ δ) :
    Error f g b δ :=
  ⟨(h 0 zero_le_unit).1.trans k, fun v hv => (h v hv).2.trans k⟩

namespace Survey

variable [ArcTheory] [GenericTheory] [ElemTheory]
variable (q : Survey p)
include q
section

variable (h : Season p H s w c)
include h

theorem at_meet (hb : b ∈ yard) (m : Meets p c b z) {v} (hv : size v ≤ 1) :
    Focus p s w c z b v := by
  obtain ⟨g, t, rfl⟩ := h.trace hb m
  exact q.focus h hb t hv

theorem deep : Deep p s c where
  toPlumb := h.plumb
  enter hb := (h.enter hb).imp fun _ m => ⟨h.inner hb m, m.2⟩
  len hb m := (q.at_meet h hb m zero_le_unit).len

theorem durable : Durable p s w c where
  toDeep := q.deep h
  cols _ m := h.columns m.1
  small hb := by
    obtain ⟨_, m⟩ := h.enter (belt_yard hb)
    exact (q.at_meet h (belt_yard hb) m zero_le_unit).small
  dif hb _ hv := by
    obtain ⟨_, m⟩ := h.enter (belt_yard hb)
    exact (q.at_meet h (belt_yard hb) m hv).dif

omit q [ElemTheory] in
theorem head (m : Meets p c b z) :
    headAt p w c b = heading p (y b) (c.speed z) :=
  congrArg (fun x => x.2.2) (flare_meet h.plumb m w)

theorem transmit [TransferTheory] [FilterTheory] [Theory] (e : Bool) :
    Transmission printer p s e w c where
  render hd width link p' t ex :=
    (flare_model (q.deep h) link hd width t ex p' w).mono trench_yard
  enter hb := by
    obtain ⟨z, m⟩ := h.enter (trench_yard hb)
    exact ⟨z, h.inner (trench_yard hb) m, (h.plumb.inlet_iff m.1 (trench_yard hb)).mpr m.2⟩
  through {b z} bt hz pose := by
    have hb := trench_yard bt
    have m : Meets p c b z := ⟨hz, (h.plumb.inlet_iff hz hb).mp pose⟩
    have l := (q.deep h).len hb m
    have R := (h.align hb m).speed
    refine {
      state := m.2
      inset := h.inner hb m
      close := h.close hb m
      depth := congrArg Prod.fst (flare_meet h.plumb m w)
      F := congrArg (fun x => x.2.1) (flare_meet h.plumb m w)
      H := head h m
      R := ⟨by karith [R.1], by karith [R.2]⟩
      cap := h.plumb.inlet_dif hz hb pose
      aim := ?_
      date := ?_
    }
    · have d := abs_le.mp ((h.atlas.read hz).wing.time.trans (h.fine.tiny_pow (by decide)))
      have sq : K.sqrt 27 ^ 2 = 27 := K.sq_sqrt (by karith)
      have a : 5 ≤ K.sqrt 27 := le_of_sq_le_sq (by karith [sq]) (K.sqrt_nonneg _)
      have b' : K.sqrt 27 ≤ 5.5 := le_of_sq_le_sq (by karith [sq]) (by karith)
      exact ⟨by karith [a, d.1, h.fine.small], by karith [b', d.2, h.fine.small]⟩
    · have i : aim p (y b) (c.speed z) = _ • (printer.sparks p w c b).2.2 :=
        (aim_eq (by karith [l.1])).trans (congrArg (_ • ·) (head h m).symm)
      exact ⟨_, l, i, by rw [← i]; exact h.plumb.inlet_velocity hz hb pose⟩

end

/-! Ownership contrasts. -/

variable {C : Copy → Course K} (h : ∀ w, Season p H s w (C w))
include h

omit [ElemTheory] q in
theorem win (i : Bool) (hb : b ∈ yard) (o : owns i b) :
    depth p (copy !i) (C (copy !i)) b + p ^ 20 ≤ depth p (copy i) (C (copy i)) b := by
  obtain ⟨z, m⟩ := (h .plus).enter hb
  obtain ⟨x, n⟩ := (h .minus).enter hb
  have hp := (h .plus).fine
  have a := ((h .plus).page.touch (h .plus).chart (h .minus).chart m.1 n.1
    (by rw [m.2, n.2, sub_self, size_zero]; exact (hp.pow_pos _).le)).waist
  rw [m.2] at a
  have k := a (hp.portal hb).1.2 (hp.portal hb).2
  rw [level_R] at k
  have plus : depth p .plus (C .plus) b = Merlin.gap p .plus z / p :=
    congrArg Prod.fst (flare_meet (h .plus).plumb m .plus)
  have minus : depth p .minus (C .minus) b = Merlin.gap p .minus x / p :=
    congrArg Prod.fst (flare_meet (h .minus).plumb n .minus)
  rw [show (rp : K) = 0.116 by rfl] at k
  have shift (x y : K) (g : x + p ^ 20 ≤ y) : x / p + p ^ 20 ≤ y / p := by
    rw [le_div_iff₀ hp.pos, add_mul, div_mul_cancel₀ _ hp.pos.ne']
    exact (add_le_add le_rfl (mul_le_of_le_one_right (hp.pow_pos _).le hp.one)).trans g
  cases i <;> simp only [Bool.not_true, Bool.not_false,
    show copy true = .minus by rfl, show copy false = .plus by rfl, plus, minus]
  · change 1 * b 1 ≤ _ at o
    apply shift _ _ (k.left _)
    have j := mul_pos (hp.pow_pos 9) hp.sqrt_pos
    karith [hp.height_pos * o, hp.height_pos, j]
  · change -1 * b 1 ≤ _ at o
    apply shift _ _ (k.right _)
    change _ + _ * height p ≤ _
    karith [hp.height_pos * o, hp.height_pos]

theorem cable [TransferTheory] [FilterTheory] (e : Bool) :
    (printer.cable p C).Good (cape p s e) := by
  have lifts (i : Bool) :=
    (flare_lifts (q.deep (h (copy i))) (copy i)).mono trench_yard
  refine ⟨fun i => (lifts i).fst, fun i => (lifts i).snd.fst, fun i => (lifts i).snd.snd, ?_⟩
  intro i b bt
  let w := copy i
  have si : (bitSign i : K) = w.sign := by cases i <;> rfl
  have hb := trench_yard bt
  have pl := h w
  obtain ⟨z, m⟩ := pl.enter hb
  obtain ⟨g, t, rfl⟩ := pl.trace hb m
  have f := fun v hv => q.focus pl hb t (v := v) hv
  obtain ⟨d, r, k⟩ := correction_factor t pl.plumb hb w f
  have wet := flare_hol (q.deep pl) (trench_belt bt) w
  refine {
    hol_w := wet.fst
    hol_F := wet.snd.fst
    hol_H := wet.snd.snd
    depth := error (fun v hv => (f v hv).depth) (by karith)
    normal := ⟨d, r, k⟩
    field := error (fun v hv => (f v hv).normal) (by karith)
    unit := ?_
    heading := ?_
    win := win h i hb
    slope := ?_
    time := error (fun v hv => (f v hv).time) le_rfl
    compass := error (fun v hv => (f v hv).yaw) le_rfl
  }
  · change headAt p w (C w) b ⬝ᵥ headAt p w (C w) b = 1
    rw [head pl m]
    exact heading_unit (by karith [(f 0 zero_le_unit).len.1])
  · rw [si]
    exact error (fun v hv => (f v hv).heading) (by karith)
  · unfold owns
    rw [si]
    intro o
    change p ^ 2 ≤ w.sign * field p w (C w) b 1
    apply le_of_mul_le_mul_left _ (one_pos.trans_le r.1)
    have l := q.slope pl hb t o
    rw [k, outward, dotProduct_single_one] at l
    karith [l, r.2 * sq_nonneg p]

omit h in
theorem page [Theory] [TransferTheory] [FilterTheory] [IntegrationTheory]
    (clock : Clock p H) : Page printer p := by
  have st {s w c} (a : Fit p s w c) : Season p H s w c := ⟨clock, a⟩
  exact {
    core_sheet := clock.fine.core_sheet
    inset_core := clock.fine.inset_core
    span a := span (st a).plumb
    sweep a := sweep (fun v => (st (a v)).plumb)
    cable a := q.cable (fun w => st (a w))
    transmit a := q.transmit (st a)
    current a _ := Durable.active (fun v => q.durable (st (a v)))
    drift a a' _ := (q.durable (st a)).drift (q.durable (st a'))
    level_frame lo hi hb e := cape_level ⟨lo, hi⟩
      (lt_of_lt_of_le (by karith) (cape_radius clock.fine ⟨lo, hi⟩ e (trench_yard hb)).1)
  }

end Survey

end

/-! ## Tangents and errors at meetings -/

section

variable [Zoom]

/-- A label tangent and the corresponding state tangent, viewed from
a trench tangent of size at most one. -/
structure Row (p : K) (w : Copy) (z r : Param K) (k : State K) (v : Pt K) : Prop where
  dual : Merlin.Dual p (p ^ 500) w (z.1 1) z.2 r k
  small : size k ≤ 1
  x : k.2.2 = v 1 * height p
  vertical : |k.2.1 2| ≤ 4 * p ^ 2 * size (y v)

variable [GenericTheory]
variable {p s : K} {H : K → K} {b v : Pt K} {z : Param K} {c : Course K}
variable {g : Pt K → Param K} {w : Copy}

private theorem row_bounds (hp : Fine p) (hb : b ∈ yard) (hv : size v ≤ 1)
    (k : State K) (t : (level p b).2.1 ⬝ᵥ k.2.1 = 0) (e : express p (y b) k = v) :
    size k ≤ 1 ∧ k.2.2 = v 1 * height p ∧ |k.2.1 2| ≤ 4 * p ^ 2 * size (y v) := by
  have x := (div_eq_iff hp.height_pos.ne').mp ((express_x ..).symm.trans (congrFun e 1))
  let v' := flat k.2.1
  let r := k.2.1 2
  have root := sec_pos p (y b)
  have tilt : |r| ≤ 2 * p * size v' := by
    rw [dot_flat, level_flat, level_last, smul_dotProduct, smul_dotProduct, smul_eq_mul,
      smul_eq_mul, ← mul_add] at t
    have t' : r = -(p * (y b ⬝ᵥ v')) := neg_eq_of_add_eq_zero_right
      ((mul_eq_zero.mp t).resolve_left (inv_ne_zero root.ne')) |>.symm
    rw [t', abs_neg, abs_mul, abs_of_pos hp.pos]
    have n : |y b ⬝ᵥ v'| ≤ 2 * size v' := (dot_bound ..).trans <|
      (mul_le_of_le_one_left (norm_nn _) (show a b ≤ 1 by karith [hb.2.2])).trans (norm_size v')
    karith [hp.pos * n]
  have diff : size (v' - (r * p) • y b) ≤ p * size (y v) := by
    rw [← e, express_y, size_smul, abs_of_pos (div_pos root hp.pos),
      ← mul_assoc, mul_div_cancel₀ _ hp.pos.ne']
    exact le_mul_of_one_le_left (size_nonneg _) (sec_ge ..)
  have off : size v' ≤ p * size (y v) + |r| * p := by
    nth_rw 1 [← sub_add_cancel v' ((r * p) • y b)]
    refine (size_add_le ..).trans (add_le_add diff ?_)
    rw [size_smul, abs_mul, abs_of_pos hp.pos]
    exact mul_le_of_le_one_right (mul_nonneg (abs_nonneg _) hp.pos.le) (yard_y hb)
  have xy : size v' ≤ 2 * p * size (y v) := by
    have a : 2 * p ^ 2 ≤ 1 / 2 := by karith [hp.tiny_pow (n := 2) (by decide), hp.small]
    karith [off, tilt * hp.pos, a * size_nonneg v']
  refine ⟨size_prod_le ?_ (size_prod_le ?_ ?_), x, by karith [tilt, hp.pos * xy]⟩
  · rw [← express_first p (y b), e]
    exact (size_apply_le _ _).trans hv
  · have l : size v' ≤ 1 := by karith [xy, hp.pos * ((y_le _).trans hv), hp.small]
    apply size_vector_le zero_le_one
    intro i; fin_cases i
    · exact (abs_apply_le_size v' 0).trans l
    · exact (abs_apply_le_size v' 1).trans l
    · exact tilt.trans (by karith [hp.pos * l, hp.small])
  · rw [x, size_k, abs_mul, abs_of_pos hp.height_pos]
    exact (mul_le_of_le_one_left hp.height_pos.le ((abs_apply_le_size _ _).trans hv)).trans
      (hp.height_le.trans hp.one)

abbrev stateVec (c : Course K) (g : Pt K → Param K) (b v : Pt K) : State K :=
  difZ c (g b) (difZ g b v)

variable [ArcTheory] [ElemTheory]
theorem Trace.row (t : Trace p c b g) (h : Season p H s w c) (hb : b ∈ yard)
    (hv : size v ≤ 1) :
    Row p w (g b) (difZ g b v) (stateVec c g b v) v := by
  have l := h.atlas.read t.center.1
  have o := l.tangent (difZ g b v)
  rw [t.center.2] at o
  obtain ⟨a, b', d⟩ := row_bounds h.fine hb hv _ o (t.inverse h.plumb hb v)
  exact ⟨l.dual _, a, b', d⟩

def Hushed (f : Pt K → State K) (b v : Pt K) (d : K) : Prop :=
  HasDifZ f b v (difZ f b v) ∧ size (f b) ≤ d ∧ size (difZ f b v) ≤ d

omit [ArcTheory] [ElemTheory] in
theorem hush (hp : Fine p) {f : Pt K → State K} {k : State K} {d e : K}
    (j : HasDifZ f b (p ^ 6 • v) k) (x : size (f b) ≤ e) (y : size k ≤ e) (z : e ≤ d) :
    Hushed f b v (d / p ^ 6) := by
  have r := hp.pow_pos 6
  have l := j.dir_smul (p ^ 6)⁻¹
  rw [inv_smul_smul₀ r.ne'] at l
  unfold Hushed
  rw [l.difZ, size_smul, abs_inv, abs_of_pos r, inv_mul_eq_div]
  exact ⟨l, (le_div_iff₀ r).mpr ((mul_le_of_le_one_right (size_nonneg _)
    (pow_le_one₀ hp.pos.le hp.one)).trans (x.trans z)),
    div_le_div_of_nonneg_right (y.trans z) r.le⟩

theorem Trace.hushed (t : Trace p c b g) (h : Season p H s w c) (hb : b ∈ yard)
    (hv : size v ≤ 1) (e : ExpOK (g b).2) (e' : ExpOK (-(g b).2)) :
    Hushed (fun x => c (g x) - orbit p w (g x)) b v (p ^ 1000 / p ^ 6) ∧
    Hushed (fun x => c.speed (g x) - orbitDot p w (g x)) b v (p ^ 1000 / p ^ 6) ∧
    Hushed (fun x => c.yawError (g x)) b v (p ^ 1000 * s ^ 10 / p ^ 6) ∧
    Hushed (fun x => c.timeError (g x)) b v (p ^ 1000 * s ^ 10 / p ^ 6) := by
  obtain ⟨err, tiny, r, err', tiny'⟩ := h.fit.2.2
  have row := t.row h hb hv
  have j := (t.hol.hasDifZ v).dir_smul (p ^ 6)
  have hj : size (p ^ 6 • difZ g b v) ≤ 1 := by
    rw [size_smul, abs_of_pos (h.fine.pow_pos _), mul_comm]
    exact ((le_div_iff₀ (h.fine.pow_pos _)).mp row.dual.lower).trans row.small
  have m := t.center.1
  have l := h.fine.sheet_band m
  have hc := h.plumb.hol m
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact hush h.fine ((j.comp hc).sub (dif_orbit p w j e e'))
      (r.pos _ l) (r.var _ _ l hj) err'.2
  · have u : HolAt c.speed (g b) := hc.holAt_difZ_const _
    refine hush h.fine ((j.comp u).sub (dif_orbitDot p w j e e')) ?_
      (r.varDot _ _ l hj) err'.2
    rw [← (dif_orbit_time p w _ e e').difZ,
      (dif_orbit p w HasDifZ.id e e').difZ]
    exact r.var _ _ l (size_prod_le (size_zero.le.trans zero_le_one) (by rw [size_k, abs_one]))
  · have u : HolAt c.yawError (g b) := by
      have k := hc.snd.fst
      refine (hc.holAt_difZ_const _).sub ((HolAt.const _).pair (HolAt.pair ?_ (HolAt.const _)))
      unfold spin
      apply holAt_pi_iff.mpr
      intro i; fin_cases i
      · exact (k.apply 1).neg
      · exact k.apply 0
      · exact HolAt.const _
    exact hush h.fine (j.comp u) (r.yaw _ l) (r.d_yaw _ _ l hj) tiny'.2
  · have u : HolAt c.timeError (g b) := (hc.holAt_difZ_const _).sub (HolAt.const _)
    exact hush h.fine (j.comp u) (r.time _ l) (r.d_time _ _ l hj) tiny'.2

omit [ArcTheory] [ElemTheory] in
theorem outward_small : size outward ≤ 1 :=
  size_vector_le zero_le_one fun i => by
    by_cases k : i = 1
    · rw [k, outward, Pi.single_eq_same, abs_one]
    · rw [outward, Pi.single_eq_of_ne k, abs_zero]; exact zero_le_one

omit [ArcTheory] [ElemTheory] [GenericTheory] in
theorem sign_flip (w : Copy) {x y : K} (h : |x| ≤ y) : |w.sign * x| ≤ y := by
  have si : |(w.sign : K)| = 1 := by cases w <;> simp [Copy.sign]
  rwa [abs_mul, si, one_mul]

omit [ArcTheory] [ElemTheory] [GenericTheory] in
theorem signed_sine (h : Season p H s w c) (hb : b ∈ yard) (m : Meets p c b z)
    (o : w.sign * b 1 ≤ -0.2) (sine : |K.sin z.2 - z.2| ≤ height p) :
    100 * height p ≤ -(w.sign * K.sin z.2) := by
  have k := (h.align hb m).radial
  rw [level_R, show (rp : K) = 0.116 by rfl, add_sub_cancel_left] at k
  change _ ≤ 1e-8 * height p at k
  karith [abs_le.mp (sign_flip w k), abs_le.mp (sign_flip w sine),
    o * h.fine.height_pos, h.fine.height_pos]

theorem Trace.slope (t : Trace p c b g) (h : Season p H s w c) (hb : b ∈ yard)
    (o : w.sign * b 1 ≤ -0.2)
    (sine : |K.sin (g b).2 - (g b).2| ≤ height p)
    (cos : 0.5 ≤ K.cos ((g b).1 1))
    (det : meridianDet p w ((g b).1 1) (g b).2 ≤ 1) :
    8 * p ^ 2 ≤ w.sign * difZ (depth p w c) b outward := by
  rw [depth_dif t h.plumb, ← mul_div_assoc, le_div_iff₀ h.fine.pos]
  have row := t.row h hb outward_small
  have vert := row.vertical
  have y0 : y (outward : Pt K) = 0 := by funext i; fin_cases i <;> rfl
  rw [y0, size_zero, mul_zero, abs_nonpos_iff] at vert
  have δ := row.dual.aperture.trans (mul_le_of_le_one_right (h.fine.pow_pos _).le row.small)
  rw [vert, neg_zero, mul_zero, row.x, show outward 1 = (1 : K) by rfl, one_mul] at δ
  have det_pos := (h.fine.pow_pos 2).trans_le (h.atlas.read t.center.1).meridian.1
  have low : 50 * p ^ 3 ≤ w.sign * ((0 - K.cos ((g b).1 1) * K.sin (g b).2 * height p) /
      meridianDet p w ((g b).1 1) (g b).2) := by
    rw [← mul_div_assoc, le_div_iff₀ det_pos]
    have l := signed_sine h hb t.center o sine
    have hp := h.fine.height_pos
    have e : height p ^ 2 = p ^ 3 := by rw [height, mul_pow, h.fine.sqrt_sq]; karith
    have m := mul_le_mul cos l (by karith [hp]) (by karith [cos])
    karith [e, m * hp, det * h.fine.pow_pos 3]
  have tiny : p ^ 500 ≤ p ^ 3 := h.fine.pow_le (by decide)
  karith [(abs_le.mp (sign_flip w δ)).1, low, tiny, h.fine.pow_pos 3]

end

/-! ## Cloud meridian -/

section

variable [Overcast]
variable {t : Probe} {p : HK}

theorem Dust.lower_height (d : Dust p) : height p ≺ᶜ p := by
  unfold height
  rgrow [d.tiny, d.pos]

theorem hush_quiet [GenericTheory] {f : StateFn} {d r : HK}
    (h : Fell (Hushed f t.b t.v d)) (c : d ≺ᶜ r) :
    Quiet t f r := by
  have a : Fell (|size (f t.b)| ≤ d) :=
    h.mono fun i => (abs_of_nonneg (size_nonneg _)).le.trans i.2.1
  have b : Fell (|size (difZ f t.b t.v)| ≤ d) :=
    h.mono fun i => (abs_of_nonneg (size_nonneg _)).le.trans i.2.2
  exact ⟨_, h.mono fun i => i.1, by rgrow [a, c], by rgrow [b, c]⟩

/-- The sharp (meridian only) tangent estimates. -/
theorem Meridian.dual_rates [GenericTheory] [ElemTheory]
    {w : Side} {z r : [Drop] → Param K} {k : [Drop] → State K}
    (m : Meridian p (z.1 1) z.2) (pad : Pad t)
    (h : Fell (Row p w z r k t.v)) :
    (r.1 1 ≲ᶜ p) ∧ (r.2 ≺ᶜ p) := by
  have i := h.and pad.direction
  have R : k.2.2 ≺ᶜ p := by
    have e : Fell (|k.2.2| ≤ |height p|) := i.mono fun ⟨row, hv⟩ => by
      rw [row.x, abs_mul]
      exact mul_le_of_le_one_left (abs_nonneg _) ((abs_apply_le_size ..).trans hv)
    rgrow [e, m.dust.lower_height]
  have n : k.2.1 2 ≲ᶜ p ^ 2 := by
    have e : Fell (|k.2.1 2| ≤ 4 * p ^ 2) := i.mono fun ⟨row, hv⟩ =>
      row.vertical.trans (mul_le_of_le_one_right
        (by karith [sq_nonneg (p : K)]) ((y_le _).trans hv))
    rgrow [e]
  have err : p ^ 500 * size k ≺ᶜ p := by
    have e : Fell (|size k| ≤ 1) :=
      h.mono fun row => (abs_of_nonneg (size_nonneg _)).le.trans row.small
    rgrow [e, m.dust.tiny, m.dust.pos]
  have det := m.det w
  constructor
  · have e := h.mono fun row => row.dual.aperture
    rgrow [e, n, R, m.speed w, m.sin_time, err, det, m.dust.pos]
  · have e := h.mono fun row => row.dual.time
    rgrow [e, n, R, m.slope_small w, m.sin_aperture, err, det, m.dust.pos]

abbrev MapFn := [Drop] → K → K

structure Chamber (t : Probe) (p : HK) (H : MapFn) (s : HK)
    (w : Side) (c : Route) (g : Path) : Prop where
  pad : Pad t
  dust : Dust p
  season : Fell (Season p H s w c)
  trace : Fell (Trace p c t.b g)

namespace Chamber

variable {H : MapFn} {s : HK} {w : Side} {c : Route} {g : Path}
variable (h : Chamber t p H s w c g)
include h

theorem time : (g t.b).2 ≲ᶜ height p := by
  have e : Fell (|(g t.b).2| ≤ 1e5 * height p) :=
    (h.season.and (h.trace.and h.pad.at_yard)).mono fun ⟨s', tr, b⟩ =>
      (s'.align b tr.center).time
  rgrow [e]

theorem meridian : Meridian p ((g t.b).1 1) (g t.b).2 := by
  have i := (h.season.and (h.trace.and h.pad.at_yard)).mono fun ⟨s', tr, b⟩ =>
    s'.inner b tr.center
  have l := i.mono fun z => z.1.1
  have r := i.mono fun z => z.1.2
  exact ⟨h.dust, by rgrow [l, r, h.dust.pos], by rgrow [h.time, h.dust.lower_height]⟩

theorem small : (g t.b).2 ≺ᶜ 1 := by rgrow [h.meridian.time, h.dust.tiny]
theorem short : (g t.b).1 1 ≺ᶜ 1 := by rgrow [h.meridian.aperture, h.dust.tiny]
theorem sharp : s ^ 10 ≲ᶜ 1 := by
  have l := h.season.mono fun a => a.fit.1
  have r := h.season.mono fun a => a.fit.2.1
  rgrow [l, r]

variable [GenericTheory] [ElemTheory] [ArcTheory]

theorem loop : Loop t p (s ^ 10) w c g := by
  have i := h.trace.and (h.season.and (h.pad.at_yard.and h.pad.direction))
  have j := h.trace.mono fun tr => tr.hol.hasDifZ t.v
  have m := h.meridian
  obtain ⟨ap, tm⟩ := m.dual_rates h.pad (i.mono fun ⟨tr, a, b, v⟩ => tr.row a b v)
  have en : Fell (ExpOK (-(g t.b).2)) := exp_ok (by rgrow [h.small])
  have q := (i.and ((exp_ok h.small).and en)).mono fun ⟨⟨tr, a, b, v⟩, e, e'⟩ =>
    tr.hushed a b v e e'
  have pt := h.dust.tiny
  have pos := h.dust.pos
  have fee : p ^ 1000 / p ^ 6 ≺ᶜ p := by rgrow [pt, pos]
  have fee' : p ^ 1000 * s ^ 10 / p ^ 6 ≺ᶜ s ^ 10 * (K.sqrt p * p) := by
    have sl := h.season.mono fun a => a.fit.1
    rgrow [pt, pos, sl]
  refine {
    dust := h.dust
    pad := h.pad
    meets := h.trace.mono fun tr => tr.meets
    sharp := h.sharp
    aperture := ⟨_, pt, m.aperture.1, ap, j.mono fun u => u.fst.apply 1⟩
    time := ⟨(difZ g t.b t.v).2, pt, by rgrow [m.time], by rgrow [tm], j.mono fun u => u.snd⟩
    quick := Twin.little (j.mono fun u => div_jet u.snd p) ?_ ?_
    pos_err := hush_quiet (q.mono fun k => k.1) fee
    speed_err := hush_quiet (q.mono fun k => k.2.1) (by rgrow [fee, pt])
    yaw_err := hush_quiet (q.mono fun k => k.2.2.1) fee'
    time_err := hush_quiet (q.mono fun k => k.2.2.2) fee'
  }
  · rgrow [m.time, pos]
  · rgrow [tm, pos]

theorem focus : Fell (Focus p s w c (g t.b) t.b t.v) :=
  h.loop.focus h.trace (h.season.mono fun a => a.plumb)

theorem slope (o : Fell (w.sign * t.b 1 ≤ -0.2)) :
    Fell (8 * p ^ 2 ≤ w.sign * difZ (depth p w c) t.b outward) := by
  have pos := h.dust.fine.mono fun u => u.height_pos
  have tiny : height p ≺ᶜ 1 := by rgrow [h.dust.lower_height, h.dust.tiny]
  have sine : Fell (|K.sin (g t.b).2 - (g t.b).2| ≤ height p) := by
    rgrow [(sin_near tiny h.time).tiny, pos]
  have cos : Fell (0.5 ≤ K.cos ((g t.b).1 1)) := by rgrow [(cos_near h.short).tiny]
  have det : Fell (meridianDet p w ((g t.b).1 1) (g t.b).2 ≤ 1) := by
    rgrow [h.meridian.det w, h.dust.tiny]
  have i := h.trace.and (h.season.and h.pad.at_yard)
  exact (i.and (o.and (sine.and (cos.and det)))).mono fun ⟨⟨tr, a, b⟩, l, f, k, d⟩ =>
    tr.slope a b l f k d

end Chamber

variable [GenericTheory] [ElemTheory] [ArcTheory]

theorem survey (d : Dust p) : Fell (Survey p) := by
  have f : Fell (∀ H s w c b g v,
      Season p H s w c → b ∈ yard → Trace p c b g → size v ≤ 1 →
      Focus p s w c (g b) b v) := by
    drip H s w c b g v season pad trace sizeV
    have ch : Chamber ⟨b, v⟩ p H s w c g := ⟨⟨pad, sizeV⟩, d, season, trace⟩
    exact ch.focus
  have l : Fell (∀ H s w c b g,
      Season p H s w c → b ∈ yard → Trace p c b g →
      w.sign * b 1 ≤ -0.2 → 8 * p ^ 2 ≤ w.sign * difZ (depth p w c) b outward) := by
    drip H s w c b g season pad trace owns
    have ch : Chamber ⟨b, 0⟩ p H s w c g :=
      ⟨⟨pad, .of_forall fun {_} => zero_le_unit⟩, d, season, trace⟩
    exact ch.slope owns
  exact (f.and l).mono fun ⟨u, v⟩ => ⟨u _ _ _ _ _ _ _, v _ _ _ _ _ _⟩

end

/-! ## All sufficiently small grains -/

variable [GenericTheory] [ElemTheory] [ArcTheory]

theorem supply :
    ∃ a : ℝ, 0 < a ∧ ∀ [Zoom] (p : K), 0 < p → p ≤ K.real a → ExactPrice 0 p →
      Fine p ∧ Survey p := by
  apply Cloud.uniform (p := fun p => ExactPrice 0 p → Fine p ∧ Survey p)
  intro _ p pos tiny
  drip exactCost
  have small : Fell (p ≤ 1e-120) := by rgrow [tiny]
  have fine : Fell (Fine p) := (pos.and (small.and exactCost)).mono fun ⟨x, y, e⟩ => ⟨x, y, e⟩
  exact fine.and (survey ⟨fine, tiny⟩)

@[instance_reducible]
def addressBook [Theory] [TransferTheory] [FilterTheory] [IntegrationTheory]
    [Merlin.Table] : AddressBook where
  print := printer
  uniform := by
    obtain ⟨a, pa, x⟩ := supply
    obtain ⟨b, pb, y⟩ := Merlin.Table.uniform
    refine ⟨min a b, lt_min pa pb, ?_⟩
    intro _ p pos small
    obtain ⟨l, r⟩ := le_min_iff.mp small
    obtain ⟨fine, survey'⟩ := x (K.real p) (by simpa using K.real_strictMono pos)
      (K.real_strictMono.monotone l) (ExactPrice.real pos.ne')
    exact survey'.page ⟨fine, (y p pos r).page (fine.pow_pos _) le_rfl⟩

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Ext.Relay.Wall.Address.addressBook

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Wall.Address
