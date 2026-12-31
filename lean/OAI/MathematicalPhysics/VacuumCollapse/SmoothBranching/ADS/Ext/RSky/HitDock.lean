module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.RSky.HitWindow
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.RSky.HitCourse
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorRSiloIncidenceFrame
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.AxK.ExteriorEllAxialKAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseFixedWeak
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.KArith

/-!
# Phase-space tube estimates

For use through the legacy lens. We work close to the foot in polar
coordinates; the lens is defined (with estimates) on a wider tube.
Inside our tube we will have:
* Lipschitz control of the lens shift, and
* quite precise radial location of its image.

Here only elementary scale assumptions are used. Later these are met
by the successive angular and radial allowances of a wave.

We include arcing and fee properties at this level of generality,
as well as angular and signal estimates:

* `Pitch.slide`: uniform angular-variable control.
* `Wave.Steps`: list of needed scale assumptions.
* `Wave.Dock`: the tube where we use the lens; `Inside` the slightly
  narrower tube inside it with room for taking derivatives.
* `Refraction` and `Wave.Steps.lip`: arc and Lipschitz properties
  of the lens shift.
* `Wave.Picture`: radial, inclination, action control after passing
  through the lens. Enough for the hall cone test, with rather a
  lot to spare. `Layout`: a few ingredients for changing between
  polar and Cartesian.
* `correct`: correction with a weak contraction.
* `Wave.turnLens`: includes spectator variable and accounts for
  clock shift (the problem being that this is rather large).
  `Wave.Opening`: with a few additional assumptions obtain the
  **exact** fee-preserving property on the range of fees we need
  (including the high price used in the lens deposition). Also a
  local inverse at such fees.
* Application to `Wave.surface` (generalizes `Wave.polar`).
  Everything so far uses an unknown lens with the requisite properties.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.RSky

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open scoped KArith
open ZoomCalc G Harbor Set
open ZoomCalc.Cart (size)
open scoped FastAdd CourseInstances

variable [Zoom]

/-! Angular control. -/

/-- Tilt bounded away from vertical degeneracy; regular branch of
the latitude. -/
structure Pitch (z : TS K) : Prop where
  crown : z.Crown
  action : z.I ∈ Icc 0.05 20
  incline : 0.085 ≤ z.c

section

variable {d : K} {y z : TS K}

/-- To compare the angular variables we care about, no control on
the time, longitude or radial components is needed. -/
structure Tilt (d : K) (y z : TS K) : Prop where
  lat : |y.2.1 2 - z.2.1 2| ≤ d
  pp : |y.2.2 0 - z.2.2 0| ≤ d
  py : |y.2.2 2 - z.2.2 2| ≤ d

theorem Small.tilt [GenericAPI.SizeTheory] (h : Small d (y-z)) : Tilt d y z :=
  let g := h.snd
  ⟨(g.fst.app 2).abs, (g.snd.app 0).abs, (g.snd.app 2).abs⟩

structure PitchSlide (d : K) (y z : TS K) : Prop where
  crown : y.Crown
  act : |y.I-z.I| ≤ 1e12 * d
  c : |y.c-z.c| ≤ 1e12 * d

theorem bounded_price {x : K} (h : |x| ≤ 100) : Price 0 x :=
  (Price.ofNat 100).of_abs_le (h.trans (le_abs_self _))

theorem crown_of (act : z.I ∈ Icc 0.01 100) (lat : |z.2.1 2| ≤ 1.52)
    (inc : z.c ∈ Icc 0.08 2) : z.Crown := by
  have pos : 0 < z.I := by karith [act.1]
  have i : ExactPrice 0 z.I :=
    ⟨(Price.ofNat 100).of_le pos.le act.2, Track.le_low (by karith [act.1])⟩
  have c := Track.exact_price (le_trans (by karith) inc.1) (by karith [inc.2])
  have eq : z.2.2 0 = -(z.c*z.I) :=
    (neg_neg _).symm.trans (congrArg Neg.neg (div_mul_cancel₀ _ pos.ne').symm)
  exact ⟨by karith [lat,TS.pi_bounds.1],
    eq.trans_lt (neg_lt_zero.mpr (mul_pos (by karith [inc.1]) pos)),
    eq.symm ▸ (add_zero (0:ℝ)) ▸ (c.mul i).neg, c.low⟩

theorem Pitch.cos (h : Pitch z) : 0.085 ≤ K.cos (z.2.1 2) :=
  h.incline.trans h.crown.c_cos

theorem Pitch.pp (h : Pitch z) : |z.2.2 0| ≤ 20 :=
  (abs_of_neg h.crown.west).trans_le
    (h.crown.c_mul.symm.trans_le ((mul_le_of_le_one_left
      h.crown.I_pos.le h.crown.c_le).trans h.action.2))

theorem Pitch.lat (h : Pitch z) : |z.2.1 2| ≤ 1.5 := by
  karith [h.incline, h.crown.y_le, TS.pi_bounds.2]

theorem Pitch.slide (h : Pitch z) (s : Tilt d y z) (small : d ≤ 1e-16) : PitchSlide d y z := by
  have cos := (Drift.of_le s.lat).cos
  have hp := cos.nonneg
  have c₀ : 0.08 ≤ K.cos (z.2.1 2) := le_trans (by karith) h.cos
  have c₁ : 0.08 ≤ K.cos (y.2.1 2) := by
    karith [abs_le.mp cos.diff,h.cos,small]
  have aux {u v : K} (e : |u-v| ≤ d) (b : |v| ≤ 20) : Twin d 21 1 u v :=
    ⟨.of_le e, (show |u| ≤ 21 from by
      rw [← sub_add_cancel u v]
      exact (bound_add e b).trans (by karith [small])), b.trans (by karith)⟩
  have lat : |y.2.1 2| ≤ 1.52 := by
    apply abs_le.mpr
    constructor <;> karith [abs_le.mp s.lat,abs_le.mp h.lat,small]
  have py := aux s.py (z.py_le.trans h.action.2)
  have pp := aux s.pp h.pp
  have a := pp.mul (cos.toDrift.inv (by karith) c₁ c₀)
  have sq : Drift d 4e6 (y.I^2) (z.I^2) := by
    rw [TS.I_sq,TS.I_sq,div_eq_mul_inv,div_eq_mul_inv]
    exact (a.sq.add py.sq).toDrift.mono (by karith)
  have sum : 0.05 ≤ y.I+z.I := le_trans h.action.1 (le_add_of_nonneg_left y.I_nonneg)
  have act : |y.I-z.I| ≤ 8e7 * d :=
    bound_solve (by karith) sum sq.diff (by karith) (by karith)
  have i : 0.04 ≤ y.I := by karith [abs_le.mp act,h.action.1,small]
  have eq : y.c*y.I = -y.2.2 0 :=
    div_mul_cancel₀ _ (ne_of_gt ((show (0:K) < 0.04 by karith).trans_le i))
  have cz : |z.c| ≤ 1 := (abs_of_pos h.crown.c_pos).trans_le h.crown.c_le
  have inc : |y.c-z.c| ≤ 1e12 * d :=
    bound_solve (by karith [eq,h.crown.c_mul]) i
      (bound_sub (bound_neg s.pp) (bound_mul cz act)) (by karith) (by karith [hp])
  exact ⟨crown_of
    ⟨by karith [i], by karith [abs_le.mp act,h.action.2,small]⟩ lat
    ⟨by karith [abs_le.mp inc,h.incline,small], by karith [abs_le.mp inc,h.crown.c_le,small]⟩,
    act.trans (by karith [hp]), inc⟩

end

namespace Small

variable {A : Type} [AddCommGroup A] [Module K A] [Prices A] [Arcs A] [Cart A]
variable [GenericTheory] {x y z : A} {b c : K}

theorem zero (b : K) (hb : 0 ≤ b) : Small b (0 : A) :=
  Cart.size_zero.trans_le hb

theorem add (h : Small b x) (g : Small c y) : Small (b+c) (x+y) :=
  (Cart.size_add_le ..).trans (add_le_add h g)

theorem neg (h : Small b x) : Small b (-x) :=
  (Cart.size_neg _).trans_le h

theorem sub (h : Small b x) (g : Small c y) : Small (b+c) (x-y) := by
  rw [sub_eq_add_neg]
  exact h.add g.neg

theorem symm (h : Small b (x-y)) : Small b (y-x) :=
  neg_sub x y ▸ h.neg

theorem disc {r : ℝ} (h : y ∈ disc r x) : Small (mon r) (y-x) :=
  (le_abs_self _).trans (Cart.high_size.mpr h).abs_lt_mon.le

end Small

structure Radial (z : TS K) (b : K) : Prop where
  r : |z.2.1 1 - 3| ≤ b
  p : |z.2.2 1| ≤ b

theorem Radial.mono {z : TS K} {b c : K} (h : Radial z b) (g : b ≤ c) : Radial z c :=
  ⟨h.r.trans g,h.p.trans g⟩

namespace Wave

variable [Request] [Design] [Forecast] [Block] (a : Wave)

/-- The tube radius in position and action coordinates. -/
def depth := a.p.s * a.d 290

/-- A short list of scale comparisons. -/
structure Steps : Prop where
  pos : 0 < a.p.s
  less : a.p.s ≤ a.d 290
  tiny : a.d 290 ≤ 1e-20
  mist : 0 ≤ a.mist
  narrow : mon a.mist ≤ 1e-16 * a.depth
  shift : a.d 370 ≤ 1e-16 * a.d 290
  dif : a.d 259 ≤ 0.01
  signal : 1e6 * a.d 290 ≤ a.d 254
  normal : a.d 520 ≤ 1e-6 * a.depth

/-- Domain used for Lipschitz estimates. The upper action restriction
is not important; we only need momentum scaling within this domain. -/
structure Dock (z : TS K) : Prop where
  crown : z.Crown
  action : z.I ∈ Icc 0.1 10
  incl : 0.09 ≤ z.c
  radial : Radial z a.depth

/-- Further inside in every direction. -/
structure Inside (z : TS K) : Prop where
  crown : z.Crown
  action : z.I ∈ Icc 0.2 5
  incl : 0.092 ≤ z.c
  radial : Radial z (a.depth / 2)

variable {a} {z y : TS K}

theorem Dock.pitch (h : a.Dock z) : Pitch z :=
  ⟨h.crown, ⟨le_trans (by karith) h.action.1, h.action.2.trans (by karith)⟩,
    le_trans (by karith) h.incl⟩

theorem Inside.dock (h : a.Inside z) : a.Dock z :=
  ⟨h.crown, ⟨le_trans (by karith) h.action.1, h.action.2.trans (by karith)⟩,
    le_trans (by karith) h.incl,
    h.radial.mono (by karith [(abs_nonneg _).trans h.radial.r])⟩

namespace Steps

variable (s : a.Steps)
include s

theorem room : 0 < a.d 290 := s.pos.trans_le s.less

theorem deep : 0 < a.depth := mul_pos s.pos s.room

theorem unit : a.p.s ≤ 1 := s.less.trans (s.tiny.trans (by karith))

theorem wide : a.depth ≤ a.d 290 :=
  mul_le_of_le_one_left s.room.le s.unit

theorem fine : mon a.mist ≤ 1e-16 * a.d 290 :=
  s.narrow.trans (mul_le_mul_of_nonneg_left s.wide (by karith))

theorem fine_abs : mon a.mist ≤ 1e-16 := by karith [s.fine,s.tiny]

theorem in_tube (g : Pitch z) (r : Radial z (4 * a.depth)) : z ∈ a.p.tube := by
  have l := g.action.1
  have d : 4 * a.depth ≤ 1e-6 * a.p.s := by
    rw [depth]
    karith [s.tiny * s.pos, s.pos]
  exact ⟨⟨le_trans (by karith) l,g.action.2.trans (by karith)⟩,
    le_trans (by karith) g.incline, g.lat.trans (by karith),
    r.r.trans (by karith [d,s.pos]), r.p.trans (by karith [d,s.pos,l * s.pos])⟩

theorem lies (g : a.Dock z) : z ∈ a.p.tube :=
  s.in_tube g.pitch (g.radial.mono (by karith [s.deep]))

theorem near [GenericTheory] (g : a.Inside z) (h : y ∈ disc a.mist z) : a.Dock y := by
  have d := Small.disc h
  have t := g.dock.pitch.slide d.tilt s.fine_abs
  have r : Radial y (mon a.mist + a.depth/2) := by
    have k := d.snd
    refine ⟨?_,?_⟩
    · rw [← sub_add_sub_cancel _ (z.2.1 1)]
      exact bound_add (k.fst.app 1).abs g.radial.r
    · rw [← sub_add_cancel (y.2.2 1) (z.2.2 1)]
      exact bound_add (k.snd.app 1).abs g.radial.p
  have f := s.fine_abs
  exact ⟨t.crown,
    ⟨by karith [g.action.1, abs_le.mp t.act,f], by karith [g.action.2, abs_le.mp t.act,f]⟩,
    by karith [g.incl, abs_le.mp t.c,f], r.mono (by karith [s.narrow,s.deep])⟩

end Steps

theorem Steps.segment [GenericTheory] (s : a.Steps)
    (g : a.Dock z) (f : a.Dock y) (d : size (y-z) ≤ 1e-16) :
    ∀ t ∈ Icc (0:K) 1, z + t • (y-z) ∈ a.p.tube := by
  intro t ht
  have b : |t| ≤ 1 := (abs_of_nonneg ht.1).trans_le ht.2
  let v := z + t • (y-z)
  have e : Small 1e-16 (v-z) := by
    rw [Small, show v-z = _ from add_sub_cancel_left .., Cart.size_smul]
    exact (mul_le_of_le_one_left (Cart.size_nonneg _) b).trans d
  have k := g.pitch.slide e.tilt le_rfl
  refine s.in_tube ⟨k.crown, ⟨by karith [g.action.1,abs_le.mp k.act],
    by karith [g.action.2,abs_le.mp k.act]⟩, by karith [g.incl,abs_le.mp k.c]⟩ ?_
  have l : a.depth + 1 * (a.depth + a.depth) ≤ 4 * a.depth := by karith [s.deep]
  refine ⟨?_, (bound_add g.radial.p (bound_mul b (bound_sub f.radial.p g.radial.p))).trans l⟩
  change |z.2.1 1 + t * (y.2.1 1 - z.2.1 1) - 3| ≤ _
  rw [add_sub_right_comm, ← sub_sub_sub_cancel_right (y.2.1 1) (z.2.1 1) 3]
  exact (bound_add g.radial.r (bound_mul b (bound_sub f.radial.r g.radial.r))).trans l

end Wave

/-! Through the lens at any chosen time label. -/

def project (b : Lens K) (t : K) (z : TS K) : TS K :=
  (t,b.x z,b.mom z)

theorem send_zero (z : TS K) : Lens.send z 0 0 = z := by
  refine Prod.ext (add_zero _) (Prod.ext (funext ?_) rfl)
  exact TS.three (add_zero _) (add_zero _) (add_zero _)

theorem send_send (z : TS K) (t φ u θ : K) :
    Lens.send (Lens.send z t φ) u θ = Lens.send z (t+u) (φ+θ) := by
  have j (x : K) : x + 0 + 0 = x + 0 := add_zero _
  refine Prod.ext (add_assoc ..) (Prod.ext (funext ?_) rfl)
  exact TS.three (add_assoc ..) (j _) (j _)

theorem send_r (z : TS K) (t φ : K) : (Lens.send z t φ).2.1 1 = z.2.1 1 := add_zero _

theorem send_y (z : TS K) (t φ : K) : (Lens.send z t φ).2.1 2 = z.2.1 2 := add_zero _

theorem send_I (z : TS K) (t φ : K) : (Lens.send z t φ).I = z.I := by
  rw [TS.I,TS.I,send_y]; rfl

theorem send_c (z : TS K) (t φ : K) : (Lens.send z t φ).c = z.c := by
  rw [TS.c,TS.c,send_I]; rfl

theorem send_time (z : TS K) (t : K) : Lens.send z t 0 = (z.1+t,z.2) := by
  refine Prod.ext rfl (Prod.ext (funext ?_) rfl)
  exact TS.three (add_zero _) (add_zero _) (add_zero _)

theorem send_crown {z : TS K} (h : z.Crown) (t φ : K) : (Lens.send z t φ).Crown :=
  ⟨by rw [send_y]; exact h.lat, h.west, h.unit, by rw [send_c]; exact h.c_low⟩

theorem send_sub (y z : TS K) (t φ : K) :
    Lens.send y t φ - Lens.send z t φ = y-z :=
  Prod.ext (add_sub_add_right_eq_sub ..) (Prod.ext (add_sub_add_right_eq_sub ..) rfl)

theorem send_arc {f : K → TS K} {g h : K → K}
    (F : Arc f) (G : Arc g) (H : Arc h) : Arc (fun x => Lens.send (f x) (g x) (h x)) :=
  (F.fst.add G).pair ((F.snd.fst.add (TS.three H (.const _) (.const _))).pair F.snd.snd)

/-- Translation-equivariance. -/
theorem send_lens {b : Lens K} {z : TS K} {t φ : K}
    (h : b.shift (Lens.send z t φ) = b.shift z) (s u : K) :
    project b (s+u) (Lens.send z t φ) = Lens.send (project b s z) u φ ∧
    b.sigma (Lens.send z t φ) = b.sigma z := by
  have e := congrArg Prod.fst h
  have f := congrArg (fun z => z.2.1) h
  have g := congrArg (fun z => z.2.2) h
  refine ⟨Prod.ext rfl (Prod.ext ?_ (sub_left_inj.mp g)), sub_left_inj.mp e⟩
  change b.x (Lens.send z t φ) - (z.2.1 + vec3 φ 0 0) = b.x z - z.2.1 at f
  rw [sub_eq_iff_eq_add, ← add_assoc, sub_add_cancel] at f
  exact f

namespace Refraction

variable [Request] [Design] [Block] [Bell] [AlmanacTables]
variable {p : Port} {b : Lens K} (w : b.Worthy p)
include w

/-- The general arc input bound for the lens. -/
theorem arc {x : TS K} (hx : x ∈ p.tube)
    {f : K → TS K} {g h : K → K} (F : Arc f) (G : Arc g) (H : Arc h)
    (m : MapsTo f delta (disc (p.fee x.c) x))
    (v : MapsTo g delta (disc p.delay 0))
    (r : MapsTo h delta (disc p.azimuth 0)) :
    Arc (fun t => b.base (Lens.send (f t) (g t / p.slow) (h t))) :=
  by
    have e := w.hol x hx (F.pair (H.pair G)) (fun _ ht => ⟨m ht,r ht,v ht⟩)
    exact e

theorem hol_base {x : TS K} (hx : x ∈ p.tube) : Hol b.base (disc (p.fee x.c) x) := by
  intro f F m
  refine (arc w hx F (.const _) (.const _) m (fun _ _ => mem_disc_self)
    (fun _ _ => mem_disc_self)).congr ?_
  intro t _
  change b.base (Lens.send (f t) (0/p.slow) 0) = _
  rw [zero_div,send_zero]

theorem hol_shift {x : TS K} (hx : x ∈ p.tube) : HolAt b.shift x := by
  exact ⟨_, fun _ F m => (hol_base w hx F m).sub ((Arc.const 0).pair F.snd)⟩

theorem lifts_shift : LiftsOn b.shift p.tube :=
  w.lifts.sub ((LiftsOn.const 0).pair LiftsOn.id.snd)

end Refraction

namespace Wave

variable [Request] [Design] [Forecast] [Block] {a : Wave} {z y : TS K}

theorem Dock.send (g : a.Dock z) (t φ : K) : a.Dock (Lens.send z t φ) :=
  ⟨send_crown g.crown t φ, by rw [send_I]; exact g.action,
    by rw [send_c]; exact g.incl, ⟨by rw [send_r]; exact g.radial.r, g.radial.p⟩⟩

theorem Inside.send (g : a.Inside z) (t φ : K) : a.Inside (Lens.send z t φ) :=
  ⟨send_crown g.crown t φ, by rw [send_I]; exact g.action,
    by rw [send_c]; exact g.incl, ⟨by rw [send_r]; exact g.radial.r, g.radial.p⟩⟩

variable [Bell] [AlmanacTables]

namespace Steps

variable [GenericTheory] {b : Lens K} (s : a.Steps) (w : b.Worthy a.p)
include s w

theorem lip [ArcTheory] [IntegrationTheory] (f : a.Dock y) (g : a.Dock z) :
    size (b.shift y - b.shift z) ≤ 0.01 * size (y-z) := by
  by_cases h : size (y-z) ≤ 1e-16
  · exact size_sub_le_of_hasDifZ (by karith) (Refraction.lifts_shift w)
      (fun _ hx v hv => ⟨_, (Refraction.hol_shift w hx).hasDifZ v,
        (w.close_dif _ hx v hv).trans s.dif⟩)
      (s.segment g f h)
  · exact (Small.sub (w.close _ (s.lies f)) (w.close _ (s.lies g))).mono
      (by karith [s.shift,s.tiny,h])

end Steps

end Wave

namespace Wave

variable [Request] [Design] [Forecast] [Block]

/-- Narrow radial location and pitch signal, with momentum controlled. -/
structure Picture (a : Wave) (c i : K) (y : TS K) : Prop extends Pitch y where
  act : |y.I - i| ≤ a.d 290
  c_diff : |y.c - c| ≤ a.d 290
  r : |y.2.1 1 - 3 - a.p.s * c| ≤ 3 * a.depth
  pr : |y.2.2 1| ≤ 3 * a.depth

namespace Steps

variable [Bell] [AlmanacTables] [GenericTheory] {a : Wave} {z y : TS K}
  {b : Lens K} (s : a.Steps) (w : b.Worthy a.p)
include s w

theorem picture (h : a.Dock z) (t : K) (g : y ∈ disc a.mist (project b t z)) :
    a.Picture z.c z.I y := by
  have m := s.lies h
  have close := Small.snd (w.close _ m)
  change Small (a.d 370) ((project b t z).2-z.2) at close
  have d := (Small.disc g).snd
  change Small _ (y.2 - (project b t z).2) at d
  have e := d.add close
  rw [sub_add_sub_cancel] at e
  have k := h.pitch.slide (y:=y)
    ⟨(e.fst.app 2).abs,(e.snd.app 0).abs,(e.snd.app 2).abs⟩
    (by karith [s.shift,s.fine,s.tiny])
  have bnd : 1e12 * (mon a.mist + a.d 370) ≤ a.d 290 := by
    karith [s.shift,s.fine,s.room]
  have act := k.act.trans bnd
  have ang := k.c.trans bnd
  have lo : 0.05 ≤ y.I := by karith [abs_le.mp act,s.tiny,h.action.1]
  have hi : y.I ≤ 20 := by karith [abs_le.mp act,s.tiny,h.action.2]
  have inc : 0.085 ≤ y.c := by karith [abs_le.mp ang,s.tiny,h.incl]
  obtain ⟨r,p⟩ : |b.x z 1 - z.2.1 1 - a.p.s * z.c| ≤ a.depth ∧
      |b.mom z 1 - z.2.2 1| ≤ a.depth :=
    ⟨le_trans (le_add_of_nonneg_right (abs_nonneg _)) (w.radial _ m),
     le_trans (le_add_of_nonneg_left (abs_nonneg _)) (w.radial _ m)⟩
  have wide : mon a.mist + (a.depth + a.depth) ≤ 3 * a.depth := by
    karith [s.narrow,s.deep]
  refine ⟨⟨k.crown, ⟨lo,hi⟩, inc⟩, act, ang, ?_, ?_⟩
  · rw [show y.2.1 1 - 3 - a.p.s * z.c = y.2.1 1 - b.x z 1
      + ((b.x z 1 - z.2.1 1 - a.p.s * z.c) + (z.2.1 1 - 3)) by karith]
    exact (bound_add (d.fst.app 1).abs (bound_add r h.radial.r)).trans wide
  · rw [← sub_add_cancel (y.2.2 1) (b.mom z 1)]
    exact (bound_add (d.snd.app 1).abs (by
      rw [← sub_add_cancel (b.mom z 1) (z.2.2 1)]
      exact bound_add p h.radial.p)).trans wide

end Steps

end Wave

/-! Cartesian estimates. -/

namespace Wave

variable [Request] [Design] [Forecast] [Block]
variable {a : Wave} {c i : K} {y : TS K}

namespace Picture
variable (h : a.Picture c i y) (s : a.Steps)
include h s

theorem c_abs : |c| ≤ 2 := by
  apply abs_le.mpr
  have p := abs_le.mp h.c_diff
  exact ⟨by karith [p,h.incline,s.tiny], by karith [p,h.crown.c_le,s.tiny]⟩

theorem big : |y.2.1 1 - 3| ≤ 0.001 := by
  rw [← sub_add_cancel (y.2.1 1 - 3) (a.p.s * c)]
  apply le_trans (bound_add h.r (bound_mul (abs_of_pos s.pos).le (h.c_abs s)))
  karith [s.wide,s.less,s.tiny]

theorem radius_low : 2 ≤ y.2.1 1 := by karith [abs_le.mp (h.big s)]

theorem pos : 0 < y.2.1 1 := by karith [h.radius_low s]

theorem dom : y.pt.1 ∈ AxK.polarDom :=
  ⟨h.pos s,h.crown.lat⟩

theorem belt : y.pt ∈ phaseBelt :=
  ⟨⟨le_trans (by karith) (h.radius_low s),
    (show y.2.1 1 ≤ 5 by karith [abs_le.mp (h.big s)])⟩,
    h.toPitch.lat.trans (by karith)⟩

theorem band : y.pt ∈ Plate.band := by
  have b : Price 0 y.2.2 :=
    TS.three h.crown.unit.price (bounded_price (h.pr.trans (by karith [s.wide,s.tiny])))
      h.crown.py_price
  exact ⟨b,fun u => h.crown.unit.low (u.apply 0)⟩

theorem cart_band [CartTheory] : y.cart ∈ Plate.band :=
  (CartTheory.laws.band y.pt (h.belt s)).mpr (h.band s)

section
variable [AxK.Theory]

theorem radius : Hall.radius y.cart.1 = y.2.1 1 :=
  AxK.srad_polar (h.dom s)

theorem away : 0.07 * Hall.radius y.cart.1 ≤ AxK.cylrad y.cart.1 := by
  rw [h.radius s, mul_comm]
  apply le_trans _ (AxK.cylrad_polar (h.dom s)).ge
  exact mul_le_mul_of_nonneg_left (le_trans (by karith) h.toPitch.cos) (h.pos s).le

theorem view (k : Hall K) (hs : k.s = a.p.s) :
    |k.R y.cart.1 - c| ≤ 3 * a.d 290 := by
  rw [Hall.R,h.radius s,hs,div_sub' s.pos.ne',abs_div,abs_of_pos s.pos,
    div_le_iff₀ s.pos]
  exact h.r.trans_eq (by rw [depth]; karith)

end

theorem radial_bound : |y.2.1 1 * y.2.2 1| ≤ 12 * a.depth :=
  (bound_mul (show |y.2.1 1| ≤ 4 by
    rw [abs_of_pos (h.pos s)]; karith [abs_le.mp (h.big s)]) h.pr).trans (by karith)

variable [CartTheory]

theorem product :
    y.2.1 1 * Hall.length y.cart.2 ∈ Icc y.I (y.I + 12 * a.depth) := by
  let r := y.2.1 1
  let L := Hall.length y.cart.2
  have l : 0 ≤ L := K.sqrt_nonneg _
  have p : 0 < r := h.pos s
  have m : y.cart.2 ⬝ᵥ y.cart.2 = y.2.2 1 ^ 2 + (y.I / r)^2 := by
    have e := CartTheory.laws.norm_sq y.pt (h.dom s)
    rwa [TS.toTS_pt] at e
  have ll : L^2 = _ :=
    (K.sq_sqrt (m.trans_ge (add_nonneg (sq_nonneg _) (sq_nonneg _)))).trans m
  have eq : (r * L)^2 = (r * y.2.2 1)^2 + y.I^2 := by
    rw [mul_pow,ll,mul_add,← mul_pow,← mul_pow,mul_div_cancel₀ _ p.ne']
  constructor
  · exact le_of_sq_le_sq (eq.trans_ge (le_add_of_nonneg_left (sq_nonneg _))) (mul_nonneg p.le l)
  · apply le_of_sq_le_sq _ (by karith [s.deep,h.crown.I_pos])
    change (r * L)^2 ≤ _
    have k : (r * y.2.2 1)^2 ≤ (12 * a.depth)^2 :=
      sq_le_sq.mpr ((h.radial_bound s).trans (le_abs_self _))
    karith [k,eq,s.deep * h.crown.I_pos]

theorem length (hi : i = 1) : Hall.length y.cart.2 ∈ Icc 0.3 0.4 := by
  have k := abs_le.mp h.act
  rw [hi] at k
  have e := abs_le.mp (h.big s)
  have l := h.product s
  exact ⟨le_of_mul_le_mul_left (by karith [l.1,k,e,s.tiny]) (h.pos s),
    le_of_mul_le_mul_left (by karith [l.2,k,e,s.wide,s.tiny]) (h.pos s)⟩

theorem product_low : 0.05 ≤ y.2.1 1 * Hall.length y.cart.2 :=
  h.action.1.trans (h.product s).1

variable [AxK.Theory]

theorem radial :
    |Hall.radial y.cart.1 y.cart.2| / a.p.s ≤ 300 * a.d 290 := by
  have l := h.product_low s
  have p : 0 < y.2.1 1 * Hall.length y.cart.2 := lt_of_lt_of_le (by karith) l
  have eq : Hall.spatialPart y.cart.1 ⬝ᵥ y.cart.2 = y.2.1 1 * y.2.2 1 :=
    CartTheory.laws.radial y.pt (h.dom s)
  rw [Hall.radial,h.radius s,eq,div_le_iff₀ s.pos,abs_div,abs_of_pos p,div_le_iff₀ p]
  apply le_trans (h.radial_bound s)
  rw [show 300 * a.d 290 * a.p.s = 300 * a.depth by rw [depth]; karith]
  karith [s.deep,s.deep * l]

theorem inclination :
    |Hall.inclination y.cart.1 y.cart.2 - y.c| ≤ 300 * a.d 290 := by
  have l := h.product_low s
  have p : 0 < y.2.1 1 * Hall.length y.cart.2 := lt_of_lt_of_le (by karith) l
  have pp : Hall.pPhi y.cart.1 y.cart.2 = y.2.2 0 := CartTheory.laws.angular y.pt (h.dom s)
  rw [Hall.inclination,h.radius s,pp,← h.crown.c_mul,div_sub' p.ne',
    mul_comm y.c, ← sub_mul, abs_div, abs_of_pos p, div_le_iff₀ p]
  have q := h.product s
  have b : |y.I - y.2.1 1 * Hall.length y.cart.2| ≤ 12 * a.depth :=
    abs_le.mpr ⟨by karith [q.2], by karith [q.1,s.deep]⟩
  apply le_trans (bound_mul b ((abs_of_pos h.crown.c_pos).trans_le h.crown.c_le))
  karith [s.wide,s.room,s.room * l]

theorem signal (k : Hall K) (hs : k.s = a.p.s) :
    k.signal y.cart.1 y.cart.2 ≤ 400 * a.d 290 := by
  apply max_le
  · rw [hs]
    exact (h.radial s).trans (by karith [s.room])
  · apply le_trans (min_le_left ..)
    rw [← sub_sub_sub_cancel_right _ _ c]
    have l := bound_add (h.inclination s) h.c_diff
    rw [sub_add_sub_cancel] at l
    exact (bound_sub (h.view s k hs) l).trans (by karith [s.room])

theorem localized : a.Localized c y.cart where
  band := h.cart_band s
  cone k hs := ⟨(show ExactPrice _ _ from h.cart_band s).ne_zero,
    (h.signal s k hs).trans (by karith [s.signal,s.room])⟩
  radius k hs := (h.view s k hs).trans (by karith [s.signal,s.room])

end Picture
end Wave

namespace Layout

omit [Zoom] in
theorem four {P : Fin 4 → Prop} (a : P 0) (b : P 1) (c : P 2) (d : P 3) :
    ∀ i, P i :=
  Fin.cases a (TS.three b c d)

theorem pt_delta {z w : TS K} {p : ℝ} (h : Price p (z-w)) :
    Price p (z.pt-w.pt) := by
  have x := h.snd.fst
  exact ⟨four h.fst (x 0) (x 1) (x 2),h.snd.snd⟩

theorem pt_disc {p : ℝ} {z : TS K} : MapsTo TS.pt (disc p z) (disc p z.pt) :=
  fun _ ⟨r,l,h⟩ => ⟨r,l,pt_delta h⟩

theorem ts_delta {z w : Plate.Pt K} {p : ℝ} (h : Price p (z-w)) :
    Price p (Plate.toTS z - Plate.toTS w) :=
  ⟨h.fst 0,(fun i => h.fst i.succ),h.snd⟩

theorem ts_disc {p : ℝ} {z : Plate.Pt K} :
    MapsTo Plate.toTS (disc p z) (disc p (Plate.toTS z)) :=
  fun _ ⟨r,l,h⟩ => ⟨r,l,ts_delta h⟩

theorem pt_arc {f : K → TS K} (h : Arc f) : Arc (fun x => (f x).pt) := by
  have g := h.snd.fst
  exact ⟨four h.fst (g 0) (g 1) (g 2), h.snd.snd⟩

theorem ts_arc {f : K → Plate.Pt K} (h : Arc f) : Arc (fun x => Plate.toTS (f x)) :=
  ⟨h.fst 0,(fun i => h.fst i.succ),h.snd⟩

theorem pt_lift {A R : Type} [Reps A R] {f : A → TS K} {S : Set A}
    (h : LiftsOn f S) : LiftsOn (fun x => (f x).pt) S := by
  have g := h.snd.fst
  exact .pair (.pi (four h.fst (g.apply 0) (g.apply 1) (g.apply 2))) h.snd.snd

theorem send_pt (z : TS K) (t φ : K) :
    (Lens.send z t φ).pt = Plate.shift t (AxK.shiftZ φ z.pt.1,z.pt.2) := by
  refine Prod.ext (funext (four ?_ ?_ ?_ ?_)) rfl
  · change z.1 + t = z.1 + (Pi.single 0 t : KV 4) (0 : Fin 4)
    rw [Pi.single_eq_same]
  · change z.2.1 0 + φ = z.2.1 0 + φ + (Pi.single 0 t : KV 4) (1 : Fin 4)
    rw [Pi.single_eq_of_ne (by decide), add_zero]
  · change z.2.1 1 + 0 = z.2.1 1 + (Pi.single 0 t : KV 4) (2 : Fin 4)
    rw [Pi.single_eq_of_ne (by decide)]
  · change z.2.1 2 + 0 = z.2.1 2 + (Pi.single 0 t : KV 4) (3 : Fin 4)
    rw [Pi.single_eq_of_ne (by decide)]

theorem send_cart [CartTheory] {z : TS K} (h : z.pt.1 ∈ AxK.polarDom) (t φ : K) :
    (Lens.send z t φ).cart = Plate.shift t (Plate.rot φ z.cart) := by
  rw [TS.cart,send_pt,CartTheory.laws.shifts,CartTheory.laws.turns z.pt h,TS.cart]

theorem deck_cart [AxK.Theory] (z : Plate.Pt K) {φ : K}
    (h : IntK (φ / (2*K.pi))) : Plate.rot φ z = z := by
  obtain ⟨s,c⟩ := (Track.deck_iff φ 0).mp (by rwa [sub_zero])
  have eq (x : KV 4) : AxK.rot φ x = x :=
    (show AxK.rot φ x = AxK.rot 0 x by rw [AxK.rot,s,c]; rfl).trans (AxK.rot_zero _)
  rw [Plate.rot,eq,eq]
  exact Prod.ext rfl (funext (TS.three rfl rfl rfl))

theorem sends [CartTheory] [AxK.Theory] {z y : TS K} {t φ : K}
    (h : z.pt.1 ∈ AxK.polarDom) (e : y = Lens.send z t φ) :
    Wave.Sends z y t φ := by
  subst y
  exact ⟨rfl,send_cart h t φ,fun k => by rw [send_cart h,deck_cart _ k]⟩

end Layout

/-! Local inversion on price discs. -/

section
variable {A R : Type} [AddCommGroup A] [Module K A] [Prices A] [Arcs A] [Cart A]
  [Reps A R] [AddCommGroup R] [Module ℝ R] [RepsCart A R]

/-- Solve `v + k(t,v) = y(t)` along an arc `y`, on a single disc, under
ordinary small Lipschitz constant (not necessarily high-price).
Assume the residual at the center always fits the disc radius. -/
theorem correct [GenericTheory] [ArcTheory] {p : ℝ} {x : A} {y : K → A} (hy : Arc y)
    (k : K → A → A)
    (arc : ∀ v, Arc v → MapsTo v delta (disc p x) → Arc (fun t => k t (v t)))
    (lifts : ∀ t ∈ delta, LiftsOn (k t) (disc p x))
    (lip : ∀ t ∈ delta, SizeLip 0.01 (k t) (disc p x))
    (start : ∀ t ∈ delta, y t ∈ disc p (x + k t x)) :
    ∃ v, Arc v ∧ MapsTo v delta (disc p x) ∧ ∀ t ∈ delta, v t + k t (v t) = y t := by
  let f := fun t u => y t - k t u
  have w (t) (h : t ∈ delta) : WeakDisc p (f t) x := by
    refine .of_sizeLip (c:=0.01) ((LiftsOn.const _).sub (lifts t h)) ?_
      (by karith) (by karith) (Track.le_low (by karith)) ?_
    · intro a ha b hb
      unfold f
      rw [sub_sub_sub_cancel_left, ← neg_sub, Cart.size_neg]
      exact lip t h _ ha _ hb
    · rw [mem_disc, show f t x - x = y t - (x + k t x) by unfold f; abel]
      exact start t h
  refine ⟨_, WeakDisc.arc_fixedZ w (Arc.const x) (fun v a h =>
    hy.sub (arc _ a (fun t ht => h t ht))), fun t h => (w t h).mem, fun t h => ?_⟩
  exact eq_sub_iff_add_eq.mp (w t h).fixed.symm

end

/-! The lens with moving clock.

We work at plate time in toric inputs as well as outputs. So shift
the input by `a.shift v` in time before calling the legacy lens.
-/

namespace Wave

variable [Request] [Design] [Forecast] [Block] [Bell]

variable (a : Wave)

def offset (v : K) (z : TS K) := Lens.send z (a.shift v) 0

def turnLens (b : Lens K) (v : K) (z : TS K) :=
  project b z.1 (a.offset v z)

def correction (b : Lens K) (v : K) (z : TS K) : TS K :=
  (0,(b.shift (a.offset v z)).2)

theorem correct_eq (b : Lens K) (v : K) (z : TS K) :
    z + a.correction b v z = a.turnLens b v z := by
  rw [turnLens,correction,offset,send_time]
  exact Prod.ext (add_zero _) (add_sub_cancel ..)

theorem offset_sub (v : K) (y z : TS K) : a.offset v y - a.offset v z = y-z :=
  send_sub y z _ 0

theorem shift_additive (x y : K) : a.shift (x+y) = a.shift x + a.shift y := by
  unfold Wave.shift
  split
  · exact add_div ..
  · rw [add_zero]

theorem offset_add (v w : K) (z : TS K) : a.offset (v+w) z = a.offset w (a.offset v z) := by
  rw [offset,offset,offset,send_send,shift_additive,add_zero]

theorem shift_expr (x : K) :
    a.shift x = x * (if a.y.age = 0 then a.p.slow⁻¹ else 0) := by
  unfold Wave.shift
  split
  · rw [div_eq_mul_inv]
  · rw [mul_zero]

theorem shift_arc {v : K → K} (g : Arc v) : Arc (fun x => a.shift (v x)) := by
  simp_rw [shift_expr]
  exact g.mul (.const _)

theorem shift_lift {A R : Type} [Reps A R] {v : A → K} {S : Set A}
    (g : LiftsOn v S) : LiftsOn (fun x => a.shift (v x)) S := by
  simp_rw [shift_expr]
  exact g.mul (.const _)

theorem offset_arc {v : K → K} {f : K → TS K} (g : Arc v) (h : Arc f) :
    Arc (fun x => a.offset (v x) (f x)) := send_arc h (a.shift_arc g) (.const _)

theorem offset_lift {A R : Type} [Reps A R] {v : A → K} {f : A → TS K} {S : Set A}
    (g : LiftsOn v S) (h : LiftsOn f S) :
    LiftsOn (fun x => a.offset (v x) (f x)) S := by
  simp_rw [offset,send_time]
  exact (h.fst.add (a.shift_lift g)).pair h.snd

variable [AlmanacTables]

structure Opening (b : Lens K) : Prop extends Steps a where
  worthy : b.Worthy a.p
  fee (c) : a.p.fee c ≤ a.mist
  delay : a.p.delay ≤ a.mist
  wide400 : a.mist ≤ a.w 400
  /-- Motion with the spectator variable fits the disc width. Required
  only in the first year, when this motion is actually used. -/
  drift : a.y.age = 0 → ∀ z ∈ a.p.tube, ∀ t : K,
    b.shift (Lens.send z t 0) ∈ disc (a.w 400) (b.shift z)

namespace Opening

variable {a} {b : Lens K} (o : a.Opening b)
include o

theorem slides {z : TS K} (hz : a.Dock z) (v : K) :
    a.offset v z ∈ a.p.tube :=
  o.toSteps.lies (hz.send _ _)

theorem lift_base {A R : Type} [Reps A R] {v : A → K} {f : A → TS K} {S : Set A}
    (g : LiftsOn v S) (h : LiftsOn f S) (m : ∀ x ∈ S, a.Dock (f x)) :
    LiftsOn (fun x => b.base (a.offset (v x) (f x))) S :=
  o.worthy.lifts.comp (a.offset_lift g h) fun _ hx => o.slides (m _ hx) _

theorem lift {A R : Type} [Reps A R] {v : A → K} {f : A → TS K} {S : Set A}
    (g : LiftsOn v S) (h : LiftsOn f S) (m : ∀ x ∈ S, a.Dock (f x)) :
    LiftsOn (fun x => a.turnLens b (v x) (f x)) S :=
  h.fst.pair (o.lift_base g h m).snd

theorem arc_base {z : TS K} {r : ℝ} (hz : a.Dock z) (hr : a.mist ≤ r)
    {v : K} {u : K → K} {f : K → TS K} (hu : Arc u) (hf : Arc f)
    (g : MapsTo u delta (disc r v)) (h : MapsTo f delta (disc r z)) :
    Arc (fun t => b.base (a.offset (u t) (f t))) := by
  have f₀ := a.offset_arc (Arc.const v) hf
  let c := (a.offset v z).c
  have m : MapsTo (fun t => a.offset v (f t)) delta (disc (a.p.fee c) (a.offset v z)) := by
    intro t ht
    rw [mem_disc,offset_sub]
    exact (mem_disc.mp (h ht)).mono ((o.fee c).trans hr)
  by_cases active : a.y.age = 0
  · have gu : MapsTo (fun t => u t - v) delta (disc a.p.delay 0) := by
      intro t ht
      rw [mem_disc, sub_zero]
      exact (mem_disc.mp (g ht)).mono (o.delay.trans hr)
    refine (Refraction.arc o.worthy (o.slides hz v) f₀ (hu.sub (.const v)) (.const 0)
      m gu (fun _ _ => mem_disc_self)).congr ?_
    intro t _
    dsimp only
    have e : (u t - v) / a.p.slow = a.shift (u t - v) := by rw [Wave.shift, ite_eq_left active]
    rw [e, ← offset, ← offset_add, add_sub_cancel]
  · refine (Refraction.hol_base o.worthy (o.slides hz v) f₀ m).congr ?_
    intro t _
    dsimp only
    rw [offset, offset, Wave.shift, Wave.shift, ite_eq_right active, ite_eq_right active]

theorem arc {z : TS K} {r : ℝ} (hz : a.Dock z) (hr : a.mist ≤ r)
    {v : K} {u : K → K} {f : K → TS K} (hu : Arc u) (hf : Arc f)
    (g : MapsTo u delta (disc r v)) (h : MapsTo f delta (disc r z)) :
    Arc (fun t => a.turnLens b (u t) (f t)) :=
  hf.fst.pair (o.arc_base hz hr hu hf g h).snd

theorem passive {z : TS K} (hz : a.Dock z) {r : ℝ} (r₁ : r ≤ a.w 400) (u v : K) :
    a.correction b u z ∈ disc r (a.correction b v z) := by
  by_cases active : a.y.age = 0
  · have d := o.drift active _ (o.slides hz v) (a.shift (u-v))
    rw [← offset,← offset_add,add_sub_cancel] at d
    have zero : High r ((0:K)-0) := mem_disc.mp mem_disc_self
    exact mem_disc.mpr (zero.pair ((mem_disc.mp d).mono r₁).snd)
  · rw [correction,correction,offset,offset,Wave.shift,Wave.shift,ite_eq_right active,ite_eq_right active]
    exact mem_disc_self

variable [ArcTheory] [IntegrationTheory] [GenericTheory]

theorem lip (u : K) : SizeLip 0.01 (a.correction b u) {z | a.Dock z} := by
  intro y hy z hz
  have h := o.toSteps.lip o.worthy (Dock.send hy (a.shift u) 0) (Dock.send hz (a.shift u) 0)
  rw [send_sub] at h
  have zero : Small (0.01 * size (y-z)) ((0:K)-0) := by
    rw [sub_self]
    exact .zero _ ((Cart.size_nonneg _).trans h)
  have k := zero.pair (Small.snd h)
  exact k

theorem near {z : TS K} (hz : a.Inside z) {r : ℝ} (hr : r ∈ Icc a.mist (a.w 400))
    (u v : K) {y} (h : y ∈ disc r z) :
    a.turnLens b u y ∈ disc r (a.turnLens b v z) := by
  have hy := o.toSteps.near hz ((mem_disc.mp h).mono hr.1)
  have k := ((o.lip u).priceLip_zero (by karith)).high hy hz.dock (mem_disc.mp h)
  rw [add_zero] at k
  have p := disc_subset (o.passive hz.dock hr.2 u v) k
  rw [← correct_eq, ← correct_eq, mem_disc, add_sub_add_comm]
  exact (mem_disc.mp h).add p

theorem recover {z : TS K} (hz : a.Inside z) {r : ℝ} (hr : r ∈ Icc a.mist (a.w 400))
    {v : K} {u : K → K} {y : K → TS K}
    (hu : Arc u) (hy : Arc y)
    (g : MapsTo u delta (disc r v)) (h : MapsTo y delta (disc r (a.turnLens b v z))) :
    ∃ x, Arc x ∧ MapsTo x delta (disc r z) ∧
      ∀ t ∈ delta, a.turnLens b (u t) (x t) = y t := by
  simp only [← correct_eq]
  have sub : disc r z ⊆ {x | a.Dock x} := fun _ m => o.toSteps.near hz ((mem_disc.mp m).mono hr.1)
  refine correct hy (fun t => a.correction b (u t)) ?_ ?_
    (fun t _ => (o.lip (u t)).mono sub) ?_
  · intro x hx m
    refine ((o.arc hz.dock hr.1 hu hx g m).sub hx).congr ?_
    intro t _
    dsimp only
    rw [← correct_eq, add_sub_cancel_left]
  · intro t _
    refine ((o.lift (.const (u t)) .id (fun _ hx => sub hx)).sub .id).congr ?_
    intro w _
    dsimp only
    rw [← correct_eq, add_sub_cancel_left]
  · intro t ht
    rw [correct_eq]
    exact disc_subset (o.near hz hr v (u t) mem_disc_self) (h ht)

end Opening
end Wave

/-! From cylinder variables. -/

/-- Unit-action embedding into polar coordinates at plate time. -/
def unitTrack (z : Cylinder K) : TS K := track (z,1)

namespace Wave

variable [Request] [Design] [Forecast] [Block]
variable {a : Wave} {z : Cylinder K}

theorem tube_near {y : Cylinder K} (hz : z ∈ a.tube) (hy : y ∈ disc a.mist z) :
    y ∈ a.tube := by
  obtain ⟨x,p,q,g⟩ := hz
  exact ⟨x,p,q,disc_subset g hy⟩

namespace Steps

variable (s : a.Steps)
include s

theorem label (h : z ∈ a.tube) : z.1.c ∈ Icc 0.092 0.25 := by
  obtain ⟨x,⟨l,u⟩,_,d⟩ := h
  have b : |z.1.c-x.1.c| < 0.001 :=
    Track.high_lt ((mem_disc.mp d).fst.fst.mono s.mist)
  exact ⟨by karith [abs_lt.mp b,l], by karith [abs_lt.mp b,u]⟩

variable [GenericTheory]

theorem transverse (h : z ∈ a.tube) : Small (a.depth/100) z.2 := by
  obtain ⟨x,_,k,d⟩ := h
  have e := (Small.disc d).snd
  change Small _ (z.2-x.2) at e
  rw [← sub_add_cancel z.2 x.2]
  exact (e.add k).mono (by karith [s.narrow,s.normal,s.deep])

theorem rolls (h : z ∈ a.tube) {i : K} (hi : i ∈ Icc 0.1 10) : (z,i) ∈ Track.belt :=
  ⟨⟨le_trans (by karith) (s.label h).1, (s.label h).2.trans (by karith)⟩,
    (s.transverse h).mono (by karith [s.wide,s.tiny]), hi⟩

theorem belt (h : z ∈ a.tube) : (z,(1:K)) ∈ Track.belt :=
  s.rolls h ⟨by karith,by karith⟩

theorem course (h : z ∈ a.tube) {i : K} (hi : i ∈ Icc 0.2 5) :
    a.Inside (track (z,i)) := by
  have r := Track.round_of (s.rolls h (i:=i) ⟨le_trans (by karith) hi.1, hi.2.trans (by karith)⟩)
  refine ⟨r.crown, by rw [r.act]; exact hi, by rw [r.c]; exact (s.label h).1, ⟨?_,?_⟩⟩
  · change |3 + z.2.1 - 3| ≤ _
    rw [add_sub_cancel_left]
    exact (s.transverse h).fst.abs.trans (by karith [s.deep])
  · have b : |i| ≤ 5 := abs_le.mpr ⟨le_trans (by karith) hi.1,hi.2⟩
    exact (bound_mul b (s.transverse h).snd.abs).trans (by karith [s.deep])

theorem unit_in (h : z ∈ a.tube) : a.Inside (unitTrack z) :=
  s.course h ⟨by karith,by karith⟩

variable [TrackTheory]

theorem unit_lift : LiftsOn unitTrack a.tube :=
  TrackTheory.laws.lifts.comp (.pair .id (.const 1)) (fun _ h => s.belt h)

theorem unit_hol (h : z ∈ a.tube) : Hol unitTrack (disc 0 z) :=
  fun _ g m => TrackTheory.laws.hol _ (s.belt h) (g.pair (.const 1))
    (fun _ ht => (mem_disc.mp (m ht)).pair (mem_disc.mp mem_disc_self))

theorem unit_lip : SizeLip 1e10 unitTrack a.tube := by
  intro x hx y hy
  have d := Small.self (x-y)
  have i : Small (size (x-y)) ((1:K)-1) := by
    rw [sub_self]
    exact .zero _ (Cart.size_nonneg _)
  exact (TrackTheory.laws.lip _ _ (s.belt hx) (s.belt hy)).trans
    (mul_le_mul_of_nonneg_left (d.pair i) (by karith))

theorem unit_disc (h : z ∈ a.tube) {r : ℝ} (hr : a.mist ≤ r) :
    MapsTo unitTrack (disc r z) (disc r (unitTrack z)) := by
  intro y hy
  have e : (1e10 : K) = 10000000000 := by karith
  have k : Price 0 (1e10:K) := by rw [e]; exact Price.ofNat _
  have d := (s.unit_lip.priceLip k).high (tube_near h ((mem_disc.mp hy).mono hr))
    h (mem_disc.mp hy)
  exact mem_disc.mpr (d.mono (add_zero _).ge)

end Steps

variable [Bell] [AlmanacTables]

omit [AlmanacTables] in
theorem train_eq (a : Wave) (z : Cylinder K) :
    a.train z = a.offset z.1.v (unitTrack z) := by
  rw [offset,send_time]
  rfl

/-- Both `polar` and its static comparison use this prescription. -/
def surface (a : Wave) (b : Lens K) (z : Cylinder K) := project b z.1.t (a.train z)

omit [AlmanacTables] in
theorem surface_eq (a : Wave) (b : Lens K) (z : Cylinder K) :
    a.surface b z = a.turnLens b z.1.v (unitTrack z) := by
  rw [surface,train_eq]
  rfl

variable [GenericTheory]

omit [AlmanacTables] in
theorem Steps.train_inside (s : a.Steps) (h : z ∈ a.tube) : a.Inside (a.train z) := by
  rw [train_eq]
  exact (s.unit_in h).send _ _

omit [AlmanacTables] in
theorem Steps.train_belt (s : a.Steps) (h : z ∈ a.tube) :
    ((z.1.atT (a.clock z.1),z.2),(1:K)) ∈ Track.belt := s.belt (z:=z) h

omit [AlmanacTables] in
theorem Steps.train_lift [TrackTheory] (s : a.Steps) : LiftsOn a.train a.tube := by
  rw [show a.train = _ from funext (train_eq a)]
  exact a.offset_lift (.fst (.snd (.fst .id))) s.unit_lift

omit [AlmanacTables] in
theorem Steps.train_hol [TrackTheory] (s : a.Steps) (h : z ∈ a.tube) :
    Hol a.train (disc 0 z) := by
  rw [show a.train = _ from funext (train_eq a)]
  exact fun _ g m => a.offset_arc g.fst.snd.fst (s.unit_hol h g m)

namespace Opening
variable {b : Lens K} (o : a.Opening b)
include o

theorem picture_near (h : z ∈ a.tube) {y} (g : y ∈ disc a.mist (a.surface b z)) :
    a.Picture z.1.c 1 y := by
  have p := o.toSteps.picture o.worthy (o.toSteps.train_inside h).dock _ g
  have r := Track.round_of (o.toSteps.train_belt h)
  rw [show (a.train z).I = 1 from r.act, show (a.train z).c = z.1.c from r.c] at p
  exact p

theorem portrait (h : z ∈ a.tube) :
    a.Picture z.1.c 1 (a.surface b z) := o.picture_near h mem_disc_self

variable [TrackTheory]

theorem lift_train_base : LiftsOn (fun x => b.base (a.train x)) a.tube :=
  o.worthy.lifts.comp o.toSteps.train_lift fun _ h => o.toSteps.lies (o.toSteps.train_inside h).dock

theorem lift_surface : LiftsOn (a.surface b) a.tube :=
  .pair (.snd (.snd (.snd (.fst .id)))) o.lift_train_base.snd

theorem hol_train_base (h : z ∈ a.tube) :
    Hol (fun x => b.base (a.train x)) (disc a.mist z) := by
  rw [show a.train = _ from funext (train_eq a)]
  exact fun _ g m => o.arc_base (o.toSteps.unit_in h).dock le_rfl g.fst.snd.fst
    (o.toSteps.unit_hol h g (m.mono_right (fun _ d => (mem_disc.mp d).mono o.toSteps.mist)))
    (v:=z.1.v) (fun _ ht => (mem_disc.mp (m ht)).fst.snd.fst)
    ((o.toSteps.unit_disc h le_rfl).comp m)

theorem hol_surface (h : z ∈ a.tube) : Hol (a.surface b) (disc a.mist z) :=
  fun _ g m => g.fst.snd.snd.snd.pair (o.hol_train_base h g m).snd

theorem near_surface [ArcTheory] [IntegrationTheory] (h : z ∈ a.tube)
    {r : ℝ} (hr : r ∈ Icc a.mist (a.w 400)) :
    MapsTo (a.surface b) (disc r z) (disc r (a.surface b z)) := by
  intro y hy
  rw [surface_eq,surface_eq]
  exact o.near (o.toSteps.unit_in h) hr _ _ (o.toSteps.unit_disc h hr.1 hy)

end Opening
end Wave

/-! Injectivity and equivariance. -/

section

variable {A : Type} [AddCommGroup A] [Module K A] [Prices A] [Arcs A] [Cart A]
  [GenericTheory] {f : A → A} {S : Set A}

theorem lip_injOn (h : SizeLip 0.01 f S) :
    InjOn (fun x => x + f x) S := by
  intro x hx y hy e
  change x + f x = y + f y at e
  have k := h _ hx _ hy
  rw [show f x - f y = -(x-y) from by
    rw [neg_sub, sub_eq_sub_iff_add_eq_add, add_comm (f x)]
    exact e, Cart.size_neg] at k
  exact sub_eq_zero.mp (Cart.size_eq_zero.mp (by karith [k,Cart.size_nonneg (x-y)]))

end

namespace Wave
variable [Request] [Design] [Forecast] [Block] [Bell] [AlmanacTables]
  {a : Wave} {b : Lens K} {y z : TS K}

theorem Opening.injective [ArcTheory] [IntegrationTheory] [GenericTheory]
    (o : a.Opening b) (u : K) :
    InjOn (a.turnLens b u) {z | a.Dock z} := by
  rw [← show _ = a.turnLens b u from funext (a.correct_eq b u)]
  exact lip_injOn (o.lip u)

theorem Opening.rise (o : a.Opening b) (u : K) {i : K} (hi : 0 < i)
    (h : a.Dock z) (g : a.Dock (z.rise i)) :
    a.turnLens b u (z.rise i) = (a.turnLens b u z).rise i := by
  have eq := o.worthy.hom _ (o.slides h u) i hi (o.slides g u)
  have k := congrArg Prod.snd eq
  exact Prod.ext rfl k

end Wave

theorem toCart_rise [CartTheory] (z : TS K) (i : K) :
    (z.rise i).cart = Plate.zoom i z.cart :=
  CartTheory.laws.zooms i z.pt

theorem track_rise (z : Cylinder K) (i : K) :
    track (z,i) = (unitTrack z).rise i := by
  refine TS.same rfl rfl rfl rfl ?_ ?_ ?_
  · change -z.1.c * i = i * (-z.1.c * 1)
    rw [mul_one,mul_comm]
  · change i * z.2.2 = i * (1 * z.2.2)
    rw [one_mul]
  · let w : Rolls K := (z,1)
    let d := TS.cap (Track.X w) (Track.Y w) * Track.C w
    change -(-z.1.c * i) * Track.Y w / d = i * (-(-z.1.c * 1) * Track.Y w / d)
    karith

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.RSky
