module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Place.Venue

/-!
# Finding child parties by angle

A bearing in pocket-angle coordinates attached to each chamber.
For an old ray the two children have separated bearings, by
the incidence guarantee. Thus an angular test can disambiguate
arms as well as cells.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Place.Atlas

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open ZoomCalc Place T.Glide

variable [Request] [Design] [Forecast] [Zoom] {b : Book}

def bearing (a : Atlas b) (c : a.Cell) (n : Node b.page) :=
  a.y c + a.lamp.D * ((a.lensAt c).β * a.s c n)

variable {a : Atlas b} {c : a.Cell} {n : Node b.page}
namespace Venue

variable (h : a.Venue)
include h

lemma bearing_beta (c : a.Cell) : ExactPrice 0 (a.lensAt c).β := by
  have hb := abs_le.mp (h.lit c).β_bound
  have hu : Price 0 (2 : K) := by
    rw [← map_ofNat K.real 2]; exact .real _
  have hl : ExactPrice 0 (1/2 : K) := by
    have he : (1/2 : K) = K.real (1/2) := by rw [map_div₀, map_one, map_ofNat]
    rw [he]
    exact .real (by norm_num)
  refine ⟨hu.of_abs_le (abs_le.mpr ⟨?_, ?_⟩), hl.low.of_abs_le ?_⟩
  · norm_num; linarith
  · norm_num; linarith
  · norm_num
    exact le_trans (by linarith) (le_abs_self _)

lemma bearing_d : ExactPrice b.d a.lamp.D := by
  convert h.clear.price.pow 5 using 1
  norm_num
  ring
  rfl

lemma bearing_near (hw : a.works c n.job) :
    Price b.d (a.bearing c n - a.y c) := by
  have hp : Price 0 (a.s c n) := ((h.turf hw).center (n := n) rfl).apply 3
  rw [bearing, add_sub_cancel_left]
  simpa only [add_zero] using h.bearing_d.price.mul ((h.bearing_beta c).price.mul hp)

/-- An occupant in a node chamber sees that bearing to its spot width. -/
theorem bearing_onNode {j ξ p w}
    (hp : p ∈ Glass.window b.d (a.y c)) (hw : w ≤ 0.9*b.d)
    (hn : a.OnNode c (a.unroll c j ξ p) w n) :
    Price (b.d+w) (p 3 - a.bearing c n) := by
  let p' := slide (-a.time c j ξ p) 0 p
  let q := a.unroll c j ξ p
  have eq : p' 3 = p 3 := add_zero _
  have hp' : p' ∈ Glass.window b.d (a.lensAt c).y := by
    rw [h.y_eq]
    exact ⟨by rw [show p' 2 = p 2 from add_zero _]; exact hp.1, by rw [eq]; exact hp.2⟩
  have hq : q ∈ Glass.patch := (h.lit c).into_back hp'
  have he := (h.lit c).angle hq
  rw [show (a.lensAt c).port q = p' from (h.lit c).right hp', eq, h.y_eq] at he
  have hm : Price w ((a.lensAt c).β * (q 3 - a.s c n)) :=
    ((h.bearing_beta c).price.mul hn.2).mono (by simp)
  convert h.bearing_d.price.mul ((he.mono hw).add hm) using 1
  rw [bearing]
  have : a.lamp.D ≠ 0 := h.bearing_d.low.ne_zero
  field_simp
  ring

lemma bearing_turn (ha : Pos b.w b.ann.a) {t : K} (ht : Turn t)
    (hp : Price b.d (b.ann.a*t)) : t = 0 := by
  have hm := ha.inv.mul hp
  rw [← mul_assoc, inv_mul_cancel₀ ha.pos.ne', one_mul] at hm
  have tiny : High 0 t := hm.high (by linarith only [h.clear.nonneg, h.clear.small])
  have two : ExactPrice 0 (2*K.pi) := by
    rw [K.pi, ← map_ofNat K.real 2, ← map_mul]
    exact .real (by positivity)
  let z := t/(2*K.pi)
  have hz : IntK z := ht
  have ez : (2*K.pi)*z = t := mul_div_cancel₀ _ two.low.ne_zero
  suffices z = 0 by rw [← ez, this, mul_zero]
  by_contra e
  have l : Low 0 z := ExactPrice.one.low.of_abs_le (by
    rw [abs_one]
    rcases lt_or_gt_of_ne e with en | en
    · rw [abs_of_neg en]
      linarith only [hz.add_one_le IntK.zero en]
    · rw [abs_of_pos en]
      linarith only [IntK.zero.add_one_le hz en])
  have := two.low.mul l
  rw [add_zero, ez] at this
  exact this tiny

variable {r : Ray b.page} {o o' : Bool} {d : Date b.page}

lemma bearing_arm (hw : a.works c r.node.job) (later : r.node.date < d)
    (hb : High 0 (a.s c (Node.kid r o d later) - a.s c (Node.kid r o' d later))) :
    o = o' := by
  let n := Node.kid r o d later
  let m := Node.kid r o' d later
  let s : Ray b.page := ⟨m, Classical.arbitrary _⟩
  have t := h.turf hw
  have en : a.x c n - (a.line c r).vX * a.s c n - a.bias c r = 0 :=
    t.prev (n := n) rfl rfl
  have em : a.x c m - (a.line c r).vX * a.s c m - a.bias c r = 0 :=
    t.prev (n := m) rfl rfl
  have e : a.intercept c s (a.center c n) =
      ((a.line c r).vX - (a.line c s).vX) * (a.s c n - a.s c m) := by
    change a.x c n - (a.line c s).vX * a.s c n -
      (a.x c m - (a.line c s).vX * a.s c m) = _
    linear_combination en - em
  have high : High 0 (a.intercept c s (a.center c n)) := by
    rw [e, ← add_zero (0:ℝ)]
    exact ((t.line rfl).x.sub (t.line (r := s) rfl).x).mul_high hb
  rcases t.incidence (n := n) (r := s) rfl rfl high with eq | ⟨i, ei⟩
  · have pe : some (r, o) = some (r, o') := congrArg Node.prev? eq.symm
    exact (Prod.mk.inj (Option.some.inj pe)).2
  · change some (r, o) = _ at ei
    have : r.node.date = d :=
      congrArg (fun u : Ray b.page => u.node.date) (Prod.mk.inj (Option.some.inj ei)).1
    exact (later.ne this).elim

/-- For a fixed lane and later day, angular separation of bearings
of child chambers across cells and arms (with turns). -/
theorem bearing_unique {c' : a.Cell} {t : K}
    (ha : Pos b.w b.ann.a)
    (hw : a.works c r.node.job) (hw' : a.works c' r.node.job)
    (hl : a.lane c r.node.job = a.lane c' r.node.job)
    (later : r.node.date < d) (ht : Turn t)
    (high : High b.d (a.bearing c (Node.kid r o d later) -
      (a.bearing c' (Node.kid r o' d later) + b.ann.a*t))) :
    c = c' ∧ t = 0 ∧ o = o' := by
  have hn : Price b.d (a.y c - (a.y c' + b.ann.a*t)) := by
    convert ((high.price.add (h.bearing_near (n := Node.kid r o' d later) hw')).sub
      (h.bearing_near (n := Node.kid r o d later) hw)) using 1
    ring
  have ec := (h.unique_lane ⟨t, ht, hn⟩ hl).1
  subst c'
  have et : t = 0 := h.bearing_turn ha ht (by convert hn.neg using 1; ring)
  refine ⟨rfl, et, h.bearing_arm hw later ?_⟩
  rw [et, mul_zero, add_zero, bearing, bearing, add_sub_add_left_eq_sub,
    ← mul_sub, ← mul_sub] at high
  by_contra l
  apply h.bearing_d.low.mul ((h.bearing_beta c).low.mul l)
  rwa [add_zero, add_zero]

theorem bearing_lifts (hb : Lifts (fun c => (a.lensAt c).β)) (n : Node b.page) :
    Lifts (fun c => a.bearing c n) :=
  h.read.y.add ((LiftsOn.const _).mul (hb.mul (h.read.s.apply n)))

end Venue

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Place.Atlas
