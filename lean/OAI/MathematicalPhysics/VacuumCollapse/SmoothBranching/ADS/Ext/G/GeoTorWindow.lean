module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.Tor.Motion
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.GeoTorTune
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.KArith

/-!
# Working windows for optical correction

These are slightly thickened versions of the band conditions.
Cutting at a slightly wider aperture recovers ordinary conditions.
We can thus work with essentially fixed domains in solving by contraction,
without refinements whenever we pass to new coordinates or perform an
iteration.

We also consider the leading radial translation from mixed to target
coordinates: exactly shifts the aperture, and this remains true under
small errors.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section
open scoped KArith

open ZoomCalc Set
open scoped FastAdd

variable [Zoom]

namespace Tor

/-! ## Bounds up to small error -/

/-- ≤ up to an additive error of strictly positive valuation. -/
def Fog (x y : K) : Prop :=
  ∃ a : K, High 0 a ∧ x ≤ y + a

namespace Fog
variable {x y z : K}

theorem of_le (h : x ≤ y) : Fog x y :=
  ⟨0,.zero,by rw [add_zero]; exact h⟩

theorem trans (h : Fog x y) (j : Fog y z) : Fog x z :=
  let ⟨_,a,b⟩ := h; let ⟨_,c,d⟩ := j
  ⟨_,a.add c,by karith [b,d]⟩

theorem mono (h : Fog x y) (k : y ≤ z) : Fog x z :=
  h.trans (.of_le k)

theorem near (h : High 0 (x-y)) : Fog x y := ⟨_,h,(add_sub_cancel _ _).symm.le⟩

theorem near_abs (h : High 0 (x-y)) : Fog |x| |y| :=
  ⟨_,h.abs,by karith [abs_sub_abs_le_abs_sub x y]⟩

theorem neg (h : Fog x y) : Fog (-y) (-x) :=
  let ⟨_,a,b⟩ := h; ⟨_,a,by karith [b]⟩

theorem push (h : Fog x y) {d : K} (p : 0 ≤ d) (l : Low 0 d) : x < y + d := by
  obtain ⟨a,i,j⟩ := h
  have s := (le_abs_self _).trans_lt (i.abs_lt l)
  rw [abs_of_nonneg p] at s
  karith [j,s]

end Fog

theorem low_coin {x : K} (h : 0.00000001 ≤ x) : Low 0 x := by
  intro hx
  have g := (Price.ofNat 100000000).mul_high hx
  rw [add_zero] at g
  have a := lt_of_le_of_lt (le_abs_self _) g.abs_lt_mon
  rw [mon_zero] at a
  change 100000000*x < 1 at a
  karith [a, h]

theorem Fog.rough {x y} (h : Fog x y) : x ≤ y + 0.00000001 :=
  (h.push (by karith) (low_coin le_rfl)).le

/-- A latitude strip. -/
def strip : Set K := {y | Fog |y| 1.9}

theorem strip_two {y} (h : y ∈ strip) : |y| ≤ 2 := by karith [Fog.rough h]

theorem cozy_strip {w} (hw : 0 ≤ w) : (Mesh.disc w strip).Cozy :=
  Mesh.cozy_disc fun _ hx _ hy => (Fog.near_abs ((mem_disc.mp hy).mono hw)).trans hx

end Tor
open Tor

namespace Booth

/-- Choice of radial width. -/
inductive Span
  | short | wide | long

def Span.rad (j : Span) (e : K) : K :=
  match j with
  | .short => 0.006 - 0.0001*e
  | .wide => 3 - 0.01*e
  | .long => 8 - 0.01*e

def Span.window (j : Span) (e : K) : Caliper :=
  { Caliper.broad e with maxR := j.rad e }

/-- Thickened window. All inequalities have positive-valuation leeway. -/
structure Thick (b : Booth K) (e : K) (m : Bool) (j : Span) (z : TS K) : Prop where
  crown : z.Crown
  lo : Fog (0.2 + 0.01*e) (-z.2.2 0)
  hi : Fog (-z.2.2 0) (2.5 - 0.01*e)
  c : Fog (0.0575 + 0.0001*e) z.c
  r : Fog |b.rSlot m z| (j.rad e)
  p : Fog |b.pSlot z| (0.006 - 0.0001*e)

abbrev Deep (b : Booth K) (e : K) := b.Thick e false .short
abbrev Hole (b : Booth K) (e : K) := b.Thick e true .short
abbrev Flat (b : Booth K) (e : K) := b.Thick e false .wide
abbrev Long (b : Booth K) (e : K) := b.Thick e false .long

variable {b : Booth K} {e e' : K} {m : Bool} {j : Span} {z : TS K}

theorem Span.bounds (j : Span) (he : |e| ≤ 8) : j.rad e ∈ Icc 0 8.1 := by
  obtain ⟨l,h⟩ := abs_le.mp he
  cases j <;> constructor <;> rw [Span.rad] <;> karith [l,h]

theorem Span.fitsIn (j : Span) (h : e' ≤ e) :
    (j.window e).FitsIn (j.window e') (0.0001*(e-e')) := by
  obtain ⟨a,b,c,_,d⟩ := Caliper.broad_in h
  refine ⟨a,b,c,?_,d⟩
  cases j <;> dsimp only [Span.window, Span.rad] <;> karith [h]

namespace Thick
variable (h : b.Thick e m j z)

theorem of_fit (w : (j.window e).Fits b m z) : b.Thick e m j z :=
  ⟨w.crown,.of_le w.lo,.of_le w.hi,.of_le w.c,.of_le w.r,.of_le w.p⟩

include h

theorem fit {v d} (hw : (j.window e).FitsIn v d) (p : 0 ≤ d) (l : Low 0 d) :
    v.Fits b m z := by
  obtain ⟨x,y,c,r,a⟩ := hw
  dsimp only [Span.window, Caliper.broad] at x y c r a
  exact ⟨h.crown, by karith [x,h.lo.push p l], (h.hi.push p l).le.trans y,
    by karith [c,h.c.push p l], (h.r.push p l).le.trans r, (h.p.push p l).le.trans a⟩

theorem at_fit (k : e' < e) (l : Low 0 (e-e')) : (j.window e').Fits b m z :=
  h.fit (j.fitsIn k.le) (by karith [k])
    (((low_coin (by karith)).mul l).mono (zero_add _).le)

theorem mono (k : e' ≤ e) : b.Thick e' m j z := by
  obtain ⟨x,y,c,r,a⟩ := ((j.fitsIn k).mono (d' := 0) (by karith [k]))
  rw [add_zero] at x y c r a
  exact ⟨h.crown, (Fog.of_le x).trans h.lo, h.hi.mono y,
    (Fog.of_le c).trans h.c, h.r.mono r, h.p.mono a⟩

theorem span {j' : Span} (k : j.rad e ≤ j'.rad e) :
    b.Thick e m j' z :=
  ⟨h.crown, h.lo, h.hi, h.c, h.r.mono k, h.p⟩

end Thick

theorem of_far (hs : 0 < b.scale) (he : |e| ≤ 8) (h : z ∈ b.Far e) :
    b.Deep e z :=
  Thick.of_fit ((far_iff hs he).mp h)

theorem Thick.far (h : b.Deep e z) (hs : 0 < b.scale) (he : |e'| ≤ 8)
    (k : e' < e) (l : Low 0 (e-e')) : z ∈ b.Far e' :=
  (far_iff hs he).mpr (h.at_fit k l)

theorem of_shore (hs : 0 < b.scale) (he : |e| ≤ 8) (h : z ∈ b.Shore e) :
    b.Hole e z :=
  Thick.of_fit ((shore_iff hs he).mp h)

theorem Thick.shore (h : b.Hole e z) (hs : 0 < b.scale) (he : |e'| ≤ 8)
    (k : e' < e) (l : Low 0 (e-e')) : z ∈ b.Shore e' :=
  (shore_iff hs he).mpr (h.at_fit k l)

theorem of_wide (hs : 0 < b.scale) (he : |e| ≤ 8) (h : z ∈ b.Wide e) :
    b.Flat e z :=
  Thick.of_fit ((wide_iff hs he).mp h)

theorem Thick.wide (h : b.Flat e z) (hs : 0 < b.scale) (he : |e'| ≤ 8)
    (k : e' < e) (l : Low 0 (e-e')) : z ∈ b.Wide e' :=
  (wide_iff hs he).mpr (h.at_fit k l)

namespace Thick

variable {z' : TS K}

theorem belt (h : b.Thick e m j z) (he : |e| ≤ 8) : z.Belt :=
  let l := (abs_le.mp he).1
  ⟨h.crown.lat, by karith [l,h.lo.rough], by karith [l,h.hi.rough], by karith [l,h.c.rough]⟩

theorem strip (h : b.Thick e m j z) : z.2.1 2 ∈ strip :=
  Fog.of_le (by karith [h.crown.lat, TS.pi_bounds.2])

theorem pr (h : b.Thick e m j z) (hs : 0 < b.scale) (he : |e| ≤ 8) :
    |z.2.2 1| ≤ b.scale := by
  have p := (pSlot_le hs h.crown.I_pos 0.01).mp (by karith [(abs_le.mp he).1,h.p.rough])
  karith [p, hs*(h.belt he).I_hi, hs]

theorem radial (h : b.Thick e false j z) (hs : 0 < b.scale) (he : |e| ≤ 8) :
    |z.2.1 1 - 3| ≤ 9*b.scale :=
  (rSlot_le hs false _ _).mp (by karith [(j.bounds he).2,h.r.rough])

theorem rise (h : b.Thick e m j z) {s : K} (hs : 0 < s) (hp : ExactPrice 0 s)
    (hw : -(z.rise s).2.2 0 ∈ Icc (0.2 + 0.01*e) (2.5 - 0.01*e)) :
    b.Thick e m j (z.rise s) := by
  refine ⟨h.crown.rise hs hp, .of_le hw.1, .of_le hw.2, ?_, ?_, ?_⟩
  · rw [TS.c_rise z hs]; exact h.c
  · rw [rSlot_rise b m z hs]; exact h.r
  · rw [pSlot_rise b z hs]; exact h.p

theorem west (h : b.Thick e m j z) (he : |e| ≤ 8) : b.Thick e m j z.west := by
  refine h.rise (inv_pos.mpr (neg_pos.mpr h.crown.west))
    (by simpa only [neg_zero] using h.crown.unit.neg.inv) ?_
  change -z.west.2.2 0 ∈ _
  rw [TS.west_eq h.crown.west.ne, neg_neg]
  constructor <;> karith [(abs_le.mp he).2]

theorem lower (h : b.Thick e m j z) (he : |e| ≤ 8) (j' : Span) :
    b.Thick e false j' z.foot := by
  refine ⟨h.crown.foot, h.lo, h.hi, h.c, ?_, ?_⟩
  · rw [rSlot_foot, abs_zero]; exact .of_le (j'.bounds he).1
  · rw [pSlot_foot, abs_zero]; exact .of_le (by karith [(abs_le.mp he).2])

theorem foot (h : b.Thick e false j z) : b.Thick e false j z.foot := by
  refine ⟨h.crown.foot, h.lo, h.hi, h.c, ?_, ?_⟩
  · rw [rSlot_foot, abs_zero]; exact (Fog.of_le (abs_nonneg _)).trans h.r
  · rw [pSlot_foot, abs_zero]; exact (Fog.of_le (abs_nonneg _)).trans h.p

theorem drift (h : b.Thick e m j z) {d} (g : TS.Drift d) :
    b.Thick e m j (z+d) := by
  have r : b.rSlot m (z+d) = b.rSlot m z := by
    rw [rSlot,g.c_add,g.add_r,g.add_y]; rfl
  have p : b.pSlot (z+d) = b.pSlot z := by rw [pSlot,g.add_p,g.I_add]; rfl
  refine ⟨g.crown_add h.crown, ?_, ?_, ?_, ?_, ?_⟩
  · rw [g.add_p]; exact h.lo
  · rw [g.add_p]; exact h.hi
  · rw [g.c_add]; exact h.c
  · rw [r]; exact h.r
  · rw [p]; exact h.p

theorem rotor (h : b.Thick e false j z) (x y) :
    b.Thick e false j (z.rotor x y) := by
  refine ⟨(h.crown.aim_rotor x y).crown, h.lo, h.hi, ?_, ?_, ?_⟩
  · rw [h.crown.c_rotor]; exact h.c
  · rw [rSlot, Bool.cond_false, show (z.rotor x y).2.1 1 = z.2.1 1 by rfl]
    exact h.r
  · rw [pSlot,h.crown.I_rotor]; exact h.p

theorem remap (h : b.Thick e m j z) {b' : Booth K} {m' : Bool}
    (hz : z'.Crown) (hp : High 0 (z'.2.2 0-z.2.2 0))
    (hc : High 0 (z'.c-z.c))
    (hr : High 0 (b'.rSlot m' z' - b.rSlot m z))
    (hn : High 0 (b'.pSlot z' - b.pSlot z)) :
    b'.Thick e m' j z' :=
  ⟨hz,h.lo.trans (Fog.near hp).neg,(Fog.near hp.sub_symm).neg.trans h.hi,
    h.c.trans (.near hc.sub_symm),(Fog.near_abs hr).trans h.r,(Fog.near_abs hn).trans h.p⟩

end Thick

/-- Basic hypotheses for working with thick windows.
`w` is an inverse width and `s` is the valuation
of the small spatial scale. -/
structure Look (b : Booth K) (e : K) (s w : ℝ) : Prop where
  pos : 0 < b.scale
  small : b.scale ≤ 0.001
  val : ExactPrice s b.scale
  nonneg : 0 ≤ s
  le : s ≤ w
  aperture : |e| ≤ 8
  modest : b.Modest
  light : Light (Mesh.disc w strip).pad w b.boost

variable {s w : ℝ}

namespace Look
variable (l : b.Look e s w)
include l

theorem openRate : 0 ≤ w := l.nonneg.trans l.le

theorem price : Price 0 b.scale := l.val.price.mono l.nonneg

theorem move (he : |e'| ≤ 8) : b.Look e' s w :=
  ⟨l.pos,l.small,l.val,l.nonneg,l.le,he,l.modest,l.light⟩

theorem fringe : Fringe (Mesh.disc w strip).pad s b.boost :=
  l.light.fringe (fun y hy => l.val.price.of_abs_le ((l.modest y (strip_two hy)).trans
    (le_abs_self _)))

end Look

/-- Leading radial shift, the p-radial derivative of the initial generator. -/
def offset (b : Booth K) (z : TS K) : K :=
  b.boost (z.2.1 2) - b.scale * z.c

theorem rSlot_true (b : Booth K) (z : TS K) :
    b.rSlot true z = (z.2.1 1 - 3 + b.offset z)/b.scale := by
  rw [rSlot, Bool.cond_true, offset]
  congr 1; karith

theorem rSlot_true' (b : Booth K) (z : TS K) :
    b.rSlot true z = b.rSlot false z + b.offset z/b.scale :=
  (rSlot_true _ _).trans (add_div _ _ _)

theorem Look.offset_bound (l : b.Look e s w) (h : z.Crown) :
    |b.offset z| ≤ 2*b.scale := by
  obtain ⟨a,d⟩ := abs_le.mp (l.modest (z.2.1 2) (by karith [h.lat, TS.pi_bounds.2]))
  rw [offset, abs_le]
  exact ⟨by karith [a,l.pos*h.c_le], by karith [d,l.pos,l.pos*h.c_pos]⟩

theorem Look.slot_diff (l : b.Look e s w) (h : z.Crown) :
    |b.rSlot true z - b.rSlot false z| ≤ 2 := by
  rw [rSlot_true', add_sub_cancel_left, abs_div, abs_of_pos l.pos, div_le_iff₀ l.pos]
  exact l.offset_bound h

namespace Thick
open scoped RealArith

variable (l : b.Look e s w)
include l

theorem flip_slot (h : b.Thick e m j z) (n : Bool) :
    |b.rSlot n z| ≤ |b.rSlot m z| + 2 := by
  have p : |b.rSlot n z - b.rSlot m z| ≤ 2 := by
    cases m <;> cases n
    · rw [sub_self, abs_zero]; karith
    · exact l.slot_diff h.crown
    · rw [abs_sub_comm]; exact l.slot_diff h.crown
    · rw [sub_self, abs_zero]; karith
  karith [p,abs_sub_abs_le_abs_sub (b.rSlot n z) (b.rSlot m z)]

theorem radial' (h : b.Thick e m j z) :
    |z.2.1 1 - 3| ≤ 11*b.scale := by
  apply (rSlot_le l.pos false z _).mp
  have p : |b.rSlot m z| ≤ 9 := by karith [(j.bounds l.aperture).2,h.r.rough]
  karith [p,h.flip_slot l false]

theorem box (h : b.Thick e m j z) : z.Box :=
  let ⟨x,y⟩ := abs_le.mp (h.radial' l)
  ⟨h.belt l.aperture,⟨by karith [x,l.small], by karith [y,l.small]⟩,
    (h.pr l.pos l.aperture).trans (by karith [l.small])⟩

theorem wider (h : b.Thick e m j z) (n) {i : Span}
    (k : j.rad e + 2 ≤ i.rad e) : b.Thick e n i z :=
  let ⟨_,x,y⟩ := h.r
  ⟨h.crown,h.lo,h.hi,h.c,⟨_,x,by karith [k,y,h.flip_slot l n]⟩,h.p⟩

theorem flat (h : b.Thick e m .short z) : b.Flat e z := by
  apply h.wider l; dsimp only [Span.rad]; karith [(abs_le.mp l.aperture).2]

theorem longer (h : b.Thick e m .wide z) (n) : b.Thick e n .long z := by
  apply h.wider l; dsimp only [Span.rad]; karith

theorem price_r (h : b.Thick e m j z) :
    Price s (z.2.1 1 - 3) :=
  (((Price.ofNat 11).mul l.val.price).mono (zero_add _).ge).of_abs_le
    ((h.radial' l).trans (le_abs_self _))

theorem price_pr (h : b.Thick e m j z) :
    Price s (z.2.2 1) :=
  l.val.price.of_abs_le ((h.pr l.pos l.aperture).trans (le_abs_self _))

theorem price_foot (h : b.Thick e m j z) : Price s (z-z.foot) :=
  have p (x : K) : Price s (x-x) := by rw [sub_self]; exact .zero
  ⟨p _, TS.three (p _) (h.price_r l) (p _),
    TS.three (p _) ((h.price_pr l).sub .zero) (p _)⟩

variable [ArcTheory] [ElemTheory] {z' : TS K}

theorem vary (h : b.Thick e m j z)
    (k : High 0 (z'-z)) (r : High s (z'.2.1 1 - z.2.1 1))
    (p : High s (z'.2.2 1 - z.2.2 1))
    (g : m = true → High s (b.boost (z'.2.1 2) - b.boost (z.2.1 2))) :
    b.Thick e m j z' := by
  have hz := h.crown.near k
  have c := h.crown.high_c le_rfl k
  refine h.remap hz (k.snd.snd.apply 0) c ?_ ?_
  · rw [rSlot,rSlot,← sub_div]
    apply High.mono (High.div (p := s) _ l.val.low) (sub_self _).ge
    cases m
    · rw [Bool.cond_false,Bool.cond_false,sub_sub_sub_cancel_right]
      exact r
    · rw [Bool.cond_true,Bool.cond_true,sub_sub_sub_comm,sub_sub_sub_cancel_right,
        add_sub_add_comm,← mul_sub]
      exact (r.add (g rfl)).sub ((l.val.price.mul_high c).mono (add_zero _).ge)
  · rw [pSlot,pSlot,mul_comm b.scale,mul_comm b.scale,
      ← div_div, ← div_div, ← sub_div]
    apply High.mono (High.div (p := s) _ l.val.low) (sub_self _).ge
    rw [div_sub_div _ _ hz.I_pos.ne' h.crown.I_pos.ne', mul_comm z'.I (z.2.2 _)]
    have a := p.mul_price h.crown.I_exact.price
    have d := (h.price_pr l).mul_high (h.crown.high_I le_rfl k)
    have e := a.sub d
    rw [sub_mul, mul_sub, sub_sub_sub_cancel_right] at e
    exact (e.div (hz.I_exact.low.mul h.crown.I_exact.low)).mono (by rarith)

theorem near (h : b.Thick e m j z) (k : High w (z'-z)) : b.Thick e m j z' := by
  refine h.vary l (k.mono l.openRate) ((k.snd.fst.apply 1).mono l.le)
    ((k.snd.snd.apply 1).mono l.le) (fun _ => ?_)
  exact (l.light.high (cozy_strip l.openRate) h.strip (mem_disc.mpr (k.snd.fst.apply 2))).mono l.le

end Thick

theorem Look.cozy [ArcTheory] [ElemTheory] (l : b.Look e s w) :
    (Mesh.disc w (Set.ofPred (b.Thick e m j))).Cozy :=
  Mesh.cozy_disc fun _ hx _ hy => Thick.near l hx (mem_disc.mp hy)

end Booth

/-! ## Translation of radius -/

namespace TS

/-- Add to the radius. -/
def slideR (z : TS K) (a : K) : TS K :=
  (z.1, vec3 (z.2.1 0) (z.2.1 1+a) (z.2.1 2), z.2.2)

theorem slideR_eq (z : TS K) (a : K) :
    z.slideR a = z + a • ex 1 := by
  apply same
  all_goals simp [slideR, ex, vec3]

theorem Crown.slideR {z : TS K} (h : z.Crown) (a) :
    (z.slideR a).Crown := ⟨h.lat, h.west, h.unit, h.c_low⟩

end TS

namespace Booth

/-- Leading shift from mixed to target. -/
def east (b : Booth K) (z : TS K) : TS K :=
  z.slideR (b.offset z)

/-- Leading shift from target to mixed. -/
def back (b : Booth K) (z : TS K) : TS K :=
  z.slideR (-b.offset z)

theorem back_east (b : Booth K) (z : TS K) : b.back (b.east z) = z :=
  TS.same rfl rfl (add_neg_cancel_right _ _) rfl rfl rfl rfl

theorem east_back (b : Booth K) (z : TS K) : b.east (b.back z) = z :=
  TS.same rfl rfl (neg_add_cancel_right _ _) rfl rfl rfl rfl

theorem slot_east (b : Booth K) (z : TS K) :
    b.rSlot false (b.east z) = b.rSlot true z := by
  rw [rSlot_true]
  change (z.2.1 1 + b.offset z - 3)/_ = _
  congr 1; karith

variable {b : Booth K} {z : TS K} {j : Span} {e : K}

theorem Thick.east (h : b.Thick e true j z) : b.Thick e false j (b.east z) :=
  ⟨h.crown.slideR _,h.lo,h.hi,h.c,by rw [slot_east]; exact h.r,h.p⟩

theorem Thick.back (h : b.Thick e false j z) : b.Thick e true j (b.back z) :=
  ⟨h.crown.slideR _,h.lo,h.hi,h.c,by rw [← slot_east, east_back]; exact h.r,h.p⟩

theorem east_motion {m : Motion}
    (g : b.boost (m.d * z.2.1 2) = b.boost (z.2.1 2)) :
    b.east (m.act z) = m.act (b.east z) := by
  refine TS.same rfl rfl ?_ rfl rfl rfl rfl
  rw [m.r_act]
  change (m.act z).2.1 1 + b.offset (m.act z) = _
  rw [m.r_act,offset,m.y_act,m.c_act,g]
  rfl

theorem back_motion {m : Motion}
    (g : b.boost (m.d * z.2.1 2) = b.boost (z.2.1 2)) :
    b.back (m.act z) = m.act (b.back z) := by
  nth_rw 1 [← east_back b z]
  rw [← east_motion (z := b.back z) g,back_east]

theorem initialA_motion {m : Motion}
    (g : b.boost (m.d * z.2.1 2) = b.boost (z.2.1 2)) :
    b.initialA (m.act z) = m.l*m.e * b.initialA z := by
  rw [initialA,m.y_act,g,m.c_act,m.pr_act,mul_left_comm]
  rfl

theorem initialQ_motion (z : TS K) (m : Motion) :
    initialQ (m.act z) = m.l * initialQ z := by
  rw [initialQ,initialQ,m.r_act,m.pr_act,m.I_act,mul_pow,mul_pow,m.e_sq,mul_one]
  rw [mul_left_comm 2, sq m.l, mul_assoc m.l m.l,mul_left_comm (3:K),mul_left_comm (3:K),
    mul_div_mul_left _ _ m.pos.ne', mul_div_assoc]
  karith

end Booth

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G
