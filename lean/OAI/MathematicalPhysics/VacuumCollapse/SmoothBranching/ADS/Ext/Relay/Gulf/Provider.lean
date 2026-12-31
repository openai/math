module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.StagecastTruck
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Gulf.API
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Gulf.Inlet
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Gulf.Quay
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.FacetMarch
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.Geo.Shore
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.Geo.ScallopsCove
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Slip.DGeoMeasure
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.MenuPrice

/-!
# Protection of the combined footprints

See ADS dann and rgeo.

* Braid: main argument protecting combined reach.
* Sextant: depth and angle kinematics.
* Routing: connection with sleeve geometry.
* Assembly: providing `Pierhead` and `Channel`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Gulf

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

section
open scoped D.Geo.Shore KArith
open ZoomCalc Silo D.Geo DSL

open scoped ZoomCalc.Fast

section Braid

/-!
## Braid: Protecting combined reach at the mouths

Along an actuator we test transmission of acquisition up to a rank,
in the appropriate direction along the ruling (`Swoop`). Even next
year's packets must preserve envelope acquisition. Here is the
argument, abstracting:

* Elementary kinematics and scale comparisons (`Kinematics`).
* A few facts about relay reach here (`Splice`). The key simplification
  is that at rank 4 or higher and shallow enough, being above one
  specific depth edge suffices for combined acquisition. We can
  exploit this both for transport on the short chords and on the arc
  packets.
* Information on relay wings, including transport rules farther out
  (`Voyage`).
* Short-chord propagation and comb geometry (`Surf`, `Foam`).

See ADS rgeo and dann.
-/

variable [Request] [Design] [Forecast] [Block] [Zoom]

variable (t : Brochure)
local notation "dial" => t.slip.dial
local notation "ann" => t.hall.ann
local notation "L" => t.hall.level
local notation "H" => t.slip.dial.Hdiam
local notation "B" => collar t

/-- Elementary scale and meridian-angle motion facts. -/
structure Kinematics : Prop where
  orient : (ann).orient = -1
  a_pos : 0 < (dial).a
  delta_pos : 0 < (dial).Δ
  bounds (k : Row) : (dial).lipDiam ≤ k.diam dial ∧ k.diam dial ≤ H
  small : 2 * H ≤ B
  small_angle (k : Row) : 100 * k.ℓ dial ≤ B
  follow {x x' Y Y'} : Sight ann x Y → Sight ann x' Y' → |Y' - Y| ≤ 10 * Row.high.ℓ dial →
    (dial).Admit ann 1e9 x → (dial).Admit ann 430 x'
  lap {x x'} : Coast t x x' → L x ≤ 2 * H → LapEq (dial).lipDiam (L x) (L x')
  ease {x x'} (k : Row) : Coast t x x' → L x ≤ 2 * H → (dial).Admit ann k.rung x →
    ∃ Y Y', Sight ann x Y ∧ Sight ann x' Y' ∧ Easing ann (k.ℓ dial) Y Y'

/-- A few facts about relay reach here. -/
structure Splice [Loom] : Prop where
  below (v x) : score t 2 v x = -75
  pocket {a v x} : a ∈ rates → AtLeast (score t 3 v x) a → (dial).Admit ann 1e9 x
  edge {a v x x'} : a ∈ rates → L x ∈ shoulder t → L x' ∈ shoulder t →
    Price (2 * t.slip.dialPrices.Δ) (x' - x) →
    AtLeast (score t 3 v x) a → AtLeast (score t 3 v x') a
  lip {j a v x} : 4 ≤ j → a ∈ rates → AtLeast (score t j v x) a → over t a x
  fill {j a v x} : 4 ≤ j → a ∈ rates → 0 ≤ L x → L x ≤ 2 * B → over t a x →
    Salvage t j a v x

/-- The motion and transport data we need for a wing, which can be
of the current year or the next. Note the transports away from
the mouth are pure relay. -/
structure Voyage [Loom] (w : Wing K) (r : ℤ) (v : K) : Prop where
  nonneg {x} : Lamp w x → 0 ≤ L x
  course :
    (∀ ⦃x⦄, Lamp w x → 4 * B ≤ L x) ∨
    ((∀ ⦃x⦄, Lamp w x → (dial).Admit ann 1e9 x) ∧
      ∀ ⦃x x'⦄, Swoop w x x' → Pull t x x') ∨
    (r = 4 ∧ ∀ ⦃x x'⦄, Swoop w x x' → Coast t x x')
  upper {x x' j a} : Swoop w x x' → B ≤ L x' →
    4 ≤ j → a ∈ rates → AtLeast (score t j v x) a → AtLeast (score t j v x') a
  third {x x' a} : Swoop w x x' →
    (∀ z, Swoop w z x' → 0.865 * H ≤ L z) →
    a ∈ rates → AtLeast (score t 3 v x) a → AtLeast (score t 3 v x') a

variable {t} {a : ℝ} {x x' : K4}

omit [Request] [Design] [Forecast] [Block] in
private theorem admit_weaken {g : T.Glide.Ann K} {e : D.Dial K}
    (pos : 0 < e.Δ) {r s} (h : s ≤ r) (a : e.Admit g r x) : e.Admit g s x := by
  obtain ⟨q,hq,he,f⟩ := a
  refine ⟨q,hq,he,?_⟩
  rcases f with p | ⟨i,z,v,p⟩
  · exact .inl p
  right
  refine ⟨i,z,v,fun b hb => (p b hb).trans (add_le_add ?_ le_rfl)⟩
  exact sub_le_sub le_rfl (mul_le_mul_of_nonneg_right h pos.le)

omit [Request] [Design] [Forecast] [Block] in
theorem lip_range (ha : a ∈ rates) : lip a ∈ Set.Icc (0.04 : K) 0.06 := by
  unfold lip
  kshore [ha]

theorem Coast.ratio (h : Coast t x x') :
    0.99 * L x ≤ L x' ∧ 0.99 * L x' ≤ L x := by
  obtain ⟨_,_,h,g,_,e,_⟩ := h
  kshore [h.depth, g.depth, e]

namespace Kinematics
variable (h : Kinematics t)
include h

theorem lip_pos : 0 < (dial).lipDiam := mul_pos (by norm_num) h.a_pos

theorem lo_pos : 0 < (dial).Ldiam := h.lip_pos.trans_le (h.bounds .low).1

theorem lip_le : (dial).lipDiam ≤ H := (h.bounds .high).1

theorem of_over (ha : a ∈ rates) (g : over t a x) : 0 ≤ L x := by
  unfold over at g
  kshore [g, (lip_range ha).1 * h.lip_pos]

theorem over_high (ha : a ∈ rates) (g : 0.1 * H ≤ L x) : over t a x := by
  unfold over
  kshore [h.lip_le, g, (lip_range ha).2 * h.lip_pos]

theorem over_coast (ha : a ∈ rates) (c : Coast t x x') (g : over t a x) : over t a x' := by
  rcases le_total (L x) (2 * H) with hl | hl
  · exact Lap.trans g (h.lap c hl).le
  · exact h.over_high ha (by kshore [hl, c.ratio, h.lip_pos, h.lip_le])

private theorem pocket430 (p : (dial).Admit ann 1e9 x) : (dial).Admit ann 430 x :=
  admit_weaken h.delta_pos (by karith) p

/-! ### Paying for combined acquisition -/

variable [Loom]
variable (b : Splice t) {f : Sounding} (hf : Foam t.hall.ann t.slip.dial f)
variable {shell : Bool} {j : ℤ} {v : K}
include hf

omit [Loom] in
/-- Well inside a high-row pocket we can go straight to D,
with rank already only 2. -/
private theorem booked (hj : 2 ≤ j) (ha : a ∈ rates)
    (p : (dial).Admit ann 430 x)
    (g : -0.3 * (dial).Ldiam ≤ L x) (k : L x ≤ 0.99 * H) :
    Reached f shell j a x := by
  refine hf.acquire (k := .high) (fun _ => h.orient) hj ha ?_ k ?_ shell
  · change _ ≤ L x
    karith [g,h.lo_pos]
  exact admit_weaken h.delta_pos (by change 340 + (12 : K) ≤ 430; karith) p

include b

theorem salvage (hj : 2 ≤ j) (ha : a ∈ rates)
    (g : Salvage t j a v x) : Afloat t f shell j a v x := by
  rcases g with g | ⟨hl,hu,p⟩
  · rcases hj.eq_or_lt with rfl | hj'
    · rw [b.below] at g
      exfalso
      kshore [g, ha]
    exact .inr ⟨by omega,g⟩
  exact .inl (h.booked hf hj ha p (by karith [hl,h.lo_pos]) (by karith [hl,hu]))

/-- Rank 4 or higher at the lip: either covered directly or we can pay
with the high row. -/
theorem float (hj : 4 ≤ j) (ha : a ∈ rates)
    (hx : L x ≤ 2 * B) (g : over t a x) :
    Afloat t f shell j a v x :=
  h.salvage b hf (by omega) ha (b.fill hj ha (h.of_over ha g) hx g)

theorem land : Land t f where
  salvage := h.salvage b hf
  fill := by
    intro j v x hj hx
    have hp : (10:ℝ) ∈ rates := ⟨by norm_num, le_rfl⟩
    refine h.float b hf hj hp hx.2 (Lap.of_le ?_)
    have hq : lip 10 * (dial).lipDiam ≤ 0.06 * (dial).lipDiam :=
      mul_le_mul_of_nonneg_right (lip_range hp).2 h.lip_pos.le
    apply hq.trans
    unfold D.Dial.lipDiam
    karith [hx.1, h.a_pos]

/-! ### Motion on the short chords -/

/-- For rank 3, on this scale we're near the rim of the high row or we
can pay with it. In both cases we're very much in an aperture. -/
private theorem surf_third (ha : a ∈ rates) (m : Skim t f x x')
    (g : AtLeast (score t 3 v x) a) :
    Afloat t f shell 3 a v x' := by
  have p := b.pocket ha g
  rcases le_total (L x) (0.99 * H) with hx | hx
  · exact .inl (m.carry ha (h.booked hf (by decide) ha (h.pocket430 p) m.start.1 hx))
  rcases le_total (L x') (0.99 * H) with hx' | hx'
  · obtain ⟨_,_,s,s',e⟩ := m.angle
    exact .inl (h.booked hf (by decide) ha (h.follow s s' e p) m.stop.1 hx')
  have pos := h.lip_pos.trans_le h.lip_le
  have u : 1.01 * H ≤ 1.02 * H := by karith [pos]
  have fp := m.close (by karith [hx,pos])
  exact .inr ⟨le_rfl,b.edge ha ⟨hx,m.start.2.trans u⟩ ⟨hx',m.stop.2.trans u⟩ fp g⟩

theorem surf (ha : a ∈ rates) (m : Skim t f x x')
    (g : Afloat t f shell j a v x) : Afloat t f shell j a v x' := by
  rcases g with d | ⟨hj,g⟩
  · exact .inl (m.carry ha d)
  rcases hj.eq_or_lt with rfl | hj
  · exact h.surf_third b hf ha m g
  -- At the higher ranks use the lip edge.
  have hl : 4 ≤ j := by omega
  rcases m.edge h.orient (lip_range ha) (b.lip hl ha g) with k | k
  · exact h.float b hf hl ha
      (m.stop.2.trans (by karith [h.small,h.lip_pos,h.lip_le])) k
  · left
    have q := (AtLeast.weaken k ha.2).mono (hf.mono false (show (0:ℤ) ≤ j by omega) x')
    cases shell
    · exact q
    · exact q.mono (hf.sub _ _)

/-! ### Motion on relay wings -/

variable {w : Wing K} {r : ℤ} (u : Voyage t w r v)
include u

/-- When acquired by D. Go to the geometry of one particular row. -/
private theorem sailing_from_d (hj : shell = true ∨ r ≤ j) (ha : a ∈ rates)
    (m : Swoop w x x') (g : Reached f shell j a x) :
    Afloat t f shell j a v x' := by
  obtain ⟨k,p⟩ := hf.split ha g
  have stop := u.nonneg m.lamp_stop
  have hx : L x ≤ 1.01 * H :=
    p.upper.trans (by karith [(h.bounds k).2,h.lip_pos,h.lip_le])
  have near : L x ≤ 2 * H := by karith [hx,h.lip_pos,h.lip_le]
  rcases u.course with high | ⟨-,pull⟩ | ⟨hr,arc⟩
  · exfalso
    karith [near,high m.lamp_start,h.small,h.lip_pos,h.lip_le]
  · -- Falling shallower at definite pace: even scallops won't be a problem.
    obtain ⟨_,_,s,s',d⟩ := pull m (by karith [near,h.small,h.lip_pos,h.lip_le])
    exact .inl (p.nudge s s' stop (Lap.of_le (le_sub_iff_add_le.mpr
      ((add_le_add le_rfl (mul_le_mul_of_nonneg_right (h.small_angle k)
        (abs_nonneg _))).trans d))))
  · -- Moving toward the aperture center, depth essentially unchanged.
    have c := arc m
    by_cases hlow : shell = true ∨ L x ≤ 0.9 * k.diam dial
    · have hl : Lap (k.diam dial) (L x') (L x) := by
        kshore [h.lap c near, (h.bounds k).1, h.lip_pos]
      have hl' : -0.64 * (dial).Ldiam ≤ L x' := by karith [stop,h.lo_pos]
      exact .inl (p.drift hlow hl' hl (.inr (h.ease k c near p.admit)))
    · -- Could cross scallops, but acquiring at this rank is easy.
      obtain ⟨hs,hl⟩ := not_or.mp hlow
      have hj' : 4 ≤ j := hr ▸ hj.resolve_left hs
      have close : L x' ≤ 2 * B := by karith [c.ratio.2,hx,h.small,h.lip_pos,h.lip_le]
      refine h.float b hf hj' ha close (Lap.of_le ?_)
      kshore [hl, c.ratio, (h.bounds k).1, (lip_range ha).2 * h.lip_pos]

omit b u [Loom] in
private theorem in_pocket (hj : 2 ≤ j) (ha : a ∈ rates)
    (p : (dial).Admit ann 1e9 x) (lo : 0 ≤ L x) (hi : L x ≤ 0.99 * H) :
    Reached f shell j a x :=
  h.booked hf hj ha (h.pocket430 p) (by karith [lo,h.lo_pos]) hi

private theorem sailing_third (hj : shell = true ∨ r ≤ 3) (ha : a ∈ rates)
    (m : Swoop w x x') (g : AtLeast (score t 3 v x) a) :
    Afloat t f shell 3 a v x' := by
  by_cases high : ∀ z, Swoop w z x' → 0.865 * H ≤ L z
  · exact .inr ⟨le_rfl,u.third m high ha g⟩
  -- Touching the shallow region.
  push Not at high
  obtain ⟨z,mz,hz⟩ := high
  have pos := h.lip_pos.trans_le h.lip_le
  rcases u.course with up | ⟨p,pull⟩ | ⟨-,arc⟩
  · exfalso
    karith [up mz.lamp_start,hz,h.small,pos]
  · -- The endpoint is also shallow.
    obtain ⟨_,_,_,_,drop⟩ := pull mz (by karith [hz,h.small,pos])
    have bn : 0 ≤ B := by karith [h.small,pos]
    have hi := (le_add_of_nonneg_right (mul_nonneg bn (abs_nonneg _))).trans drop
    exact .inl (h.in_pocket hf (by decide) ha (p m.lamp_stop) (u.nonneg m.lamp_stop)
      (hi.trans (by karith [hz,pos])))
  · -- The whole stretch is shallow. At the start, where we have the
    -- rank-3 pocket, we can acquire by D.
    have hx : L x ≤ 0.99 * H := by
      karith [hz,(arc mz).ratio.2,(arc m).ratio.1,pos]
    exact h.sailing_from_d b hf u hj ha m
      (h.in_pocket hf (by decide) ha (b.pocket ha g) (u.nonneg m.lamp_start) hx)

/-- Protection against erosion along a relay wing. -/
theorem sailing (hj : shell = true ∨ r ≤ j) (ha : a ∈ rates)
    (m : Swoop w x x') (g : Afloat t f shell j a v x) :
    Afloat t f shell j a v x' := by
  rcases g with g | ⟨fj,g⟩
  · exact h.sailing_from_d b hf u hj ha m g
  rcases fj.eq_or_lt with rfl | fj
  · exact h.sailing_third b hf u hj ha m g
  have j4 : 4 ≤ j := by omega
  rcases le_total B (L x') with high|low
  · exact .inr ⟨fj.le,u.upper m high j4 ha g⟩
  -- Shallow endpoint.
  have pos := h.lip_pos.trans_le h.lip_le
  have near : L x' ≤ 2 * B := by karith [low,h.small,pos]
  rcases u.course with up | ⟨p,-⟩ | ⟨-,arc⟩
  · exfalso
    karith [low,up m.lamp_stop,pos,h.small]
  · -- Pocket or high enough.
    rcases le_total (L x') (0.99 * H) with lo|hi
    · exact .inl (h.in_pocket hf (by omega) ha (p m.lamp_stop) (u.nonneg m.lamp_stop) lo)
    exact h.float b hf j4 ha near (h.over_high ha (by karith [hi,pos]))
  · -- Respecting the lip gives acquisition.
    exact h.float b hf j4 ha near (h.over_coast ha (arc m) (b.lip j4 ha g))

end Kinematics

end Braid

section Sextant

/-!
## Sextant: Azimuth at the pockets

Establishing the kinematic facts for the relay/short-chord splice.

* View positions near the short-chord layers: essentially the
  correct depth and angle, even on the scale of the tiniest
  footprints.
* Easing of angle: on an arc packet beginning within an aperture,
  we move toward its center, not crossing.
* Scale checks.
-/

open Fly T.Glide

variable [Zoom]

namespace Azimuth

/-! ### Sightings -/

variable {a : Ann K} {w : ℝ} {d : D.Dial K} {x x' : K4} {Y Y' : K}

/-- Read aperture in any lift of angle. -/
theorem ap (ha : a.Regular w) {r} (s : Sight a x Y)
    (h : d.Admit a r x) : d.Ap a r Y := by
  obtain ⟨q,hq,rfl,rfl⟩ := s
  obtain ⟨p,hp,eq,ap⟩ := h
  rcases ap with k | ⟨i,v,hv,g⟩
  · exact .inl k
  right
  have e : Turn (q 3 - p 3) := ((ha.chart_eq hq hp).mp eq.symm).2.2.2
  refine ⟨i,_,Quay.turn_add hv e,?_⟩
  rw [show a.a*q 3 - a.a*(a.center i + (v+(q 3-p 3))) =
    a.a*p 3 - a.a*(a.center i + v) by karith]
  exact g

theorem follow (ha : a.Regular w) (s : Sight a x Y) (s' : Sight a x' Y')
    (g : |Y'-Y| ≤ d.Δ)
    (h : d.Admit a 1e9 x) : d.Admit a 430 x' := by
  apply s'.admit
  rcases ap ha s h with k | ⟨i,v,hv,p⟩
  · exact .inl k
  right
  refine ⟨i,v,hv,fun r hr => ?_⟩
  unfold D.Dial.edge at *
  kshore [p r hr,g]

theorem near (z : a.orient = -1) (p : 0 < d.Δ) (k : Row) (h : d.Ap a k.rung Y) :
    ∃ i v, Turn v ∧ |Y - a.a*(a.center i+v)| ≤ 0.5*(a.a*a.door) := by
  rcases h with h | ⟨i,v,hv,h⟩
  · exfalso; karith [h,z]
  refine ⟨i,v,hv,?_⟩
  have one : 1 ≤ (k.rung : K) := by cases k <;> simp only [Row.rung] <;> karith
  have g := h 1 one_pos
  rw [map_one, D.Dial.edge] at g
  exact g.trans (by karith [mul_le_mul_of_nonneg_right one p.le])

/-! ### Easing on an arc packet -/

theorem outside (q : Quay.Quarter a) (l : Leg) (i) {v} (hv : Turn v) :
    a.a*(a.center i+v) ≤ a.a*l.lo a ∨ a.a*l.hi a ≤ a.a*(a.center i+v) := by
  have p := mul_pos q.scale q.door
  rcases q.center_clearY l i hv with h|h|h|h
  · left; karith [p,h]
  · exact .inl h.le
  · exact .inr h.ge
  · right; karith [p,h]

/-- Beginning in an aperture, the aft relation means we move
toward its center, even at this scale. -/
theorem ease [Request] [Design] [Block] {h : Hall K} {r : K}
    (q : Quay.Quarter h.ann) (rp : 0 < r) (small : r ≤ gap h)
    {i v} (hv : Turn v)
    (near : |Y - h.ann.a*(h.ann.center i+v)| ≤ 0.5*(h.ann.a*h.ann.door))
    {u u' : View} (hu : u.Good h) (hu' : u'.Good h)
    (e : u.leg = u'.leg) (aft : u.Y ∈ u'.aft h)
    (s : LapEq r Y u.Y) (s' : LapEq r Y' u'.Y) : Easing h.ann r Y Y' := by
  refine ⟨i,v,hv,near.trans (by karith [mul_pos q.scale q.door]),?_⟩
  have m := le_min_iff.mp hu.2
  have m' := le_min_iff.mp hu'.2
  rw [e] at m
  have hinge := q.hinge_clearY u'.leg
  rcases outside q u'.leg i hv with l | l
  · left
    refine ⟨?_, s'.le.trans ((Lap.of_le ?_).trans s.symm.le)⟩
    · kshore [s',l,m'.1,rp,small]
    · refine (min_le_iff.mp aft.1).resolve_right ?_
      kshore [s,l,m.1,hinge.1,(abs_le.mp near).2,rp,small]
  · right
    refine ⟨?_, s.le.trans ((Lap.of_le ?_).trans s'.symm.le)⟩
    · kshore [s',l,m'.2,rp,small]
    · refine (le_max_iff.mp aft.2).resolve_right ?_
      kshore [s,l,m.2,hinge.2,(abs_le.mp near).1,rp,small]

/-! ### Passing to a true sighting -/

theorem abs_lt {z v : K} {p} (h : High p z) (g : Low p v) (hv : 0 < v) :
    |z| < v :=
  (h.abs_lt g).trans_eq (abs_of_pos hv)

theorem price_factor {z : K} {p} (n : ℕ) [n.AtLeastTwo] (h : Price p z) :
    Price p ((OfNat.ofNat n : K) * z) :=
  ((Price.ofNat n).mul h).mono (zero_add _).ge

private theorem angle (ha : a.Regular w)
    {y y' z z' r : K} (e : y = a.a * z) (e' : y' = a.a * z') (g : |z - z'| ≤ r) :
    |y-y'| ≤ |r| := by
  rw [e,e', ← mul_sub,abs_mul,abs_of_pos ha.a.pos]
  exact (mul_le_of_le_one_left (abs_nonneg _) ha.a_le).trans (g.trans (le_abs_self _))

/-- Depth and angle error from paying above annular and target costs. -/
theorem locate (ha : a.Regular w) {u : View}
    (hg : High w u.x) (hx : High w (a.level x))
    {p q} (h : Price p (x-u.cart a)) (hq : 0 ≤ q) (hp : w + q < p) :
    High q (a.level x - u.x) ∧ ∃ Y, Sight a x Y ∧ High q (Y-u.Y) := by
  obtain ⟨r,hb,hc⟩ := exists_between hp
  have len := Cove.pos_low ha.len
  have pr := price_factor 100 (Price.mon r)
  have hi : High q (100 * mon r / a.len) := (pr.div len).high (by kshore [hb])
  have band : u.q ∈ a.pocketBand := Cove.band ha hg
  have diff (i) : |x i - u.cart a i| ≤ mon r :=
    (abs_lt ((h.apply i).high hc) (ExactPrice.mon r).low (mon_pos _)).le
  constructor
  · rw [show u.x = a.level (u.cart a) from (Cove.level ha band).symm]
    exact hi.of_abs_le (angle ha rfl rfl
      (by rw [sub_sub_sub_cancel_right]; exact ha.pitch_lip _ _ _ diff))
  · have l := abs_lt (pr.high (by kshore [hb,hq])) len ha.len.pos
    obtain ⟨v,hv,e,f⟩ := ha.branch_near (q := a.pocket u.q) _ band (Cove.tube ha hx) diff
      ((le_abs_self _).trans_lt l)
    refine ⟨_,⟨v,hv,e,rfl⟩,hi.of_abs_le (angle ha rfl ?_ (f 3))⟩
    exact (mul_div_cancel₀ _ ha.a.pos.ne').symm

end Azimuth

variable [Request] [Design] [Forecast] [Block] (t : Brochure)

local notation "ann" => t.hall.ann
local notation "cost" => t.slip.annulusFee
local notation "L" => t.hall.level
local notation "dial" => t.slip.dial
local notation "H" => t.slip.dial.Hdiam
local notation "fees" => t.slip.dialPrices

/-! ### Scales -/

structure Compass : Prop where
  seq : t.slip.Sequence
  regular : (ann).Regular cost
  orient : (ann).orient = -1
  collar_pos : 0 < collar t
  collar_low : Low cost (collar t)
  collar_gap : collar t ≤ gap t.hall

namespace Compass
variable {t} (h : Compass t)
include h

theorem fee_room : cost < (fees).Δ :=
  calc
    _ ≤ Slip.dialMargin * cost :=
      le_mul_of_one_le_left t.slip.annulusFee_pos.le Slip.dialMargin_one
    _ < (fees).χ := h.seq.cost_chi
    _ ≤ Slip.dialMargin * (fees).χ :=
      le_mul_of_one_le_left t.slip.chi_pos.le Slip.dialMargin_one
    _ < _ := t.slip.chi_room

theorem room_W : (fees).Δ < (fees).W / 2 := by
  have l : (fees).Δ < (fees).pi :=
    (le_mul_of_one_le_left t.slip.room_pos.le Slip.dialMargin_one).trans_lt h.seq.room_pitch
  kshore [l,t.slip.pitch_W,h.seq.pitch_pos]

theorem fee_W : cost < (fees).W := by kshore [h.fee_room,h.room_W,h.seq.W_pos]

theorem small : 2 * H ≤ collar t := by
  have hi := (Azimuth.price_factor 2 t.slip.H_price.price).high h.fee_W
  exact (le_abs_self _).trans (Azimuth.abs_lt hi h.collar_low h.collar_pos).le

theorem high_angle (k : Row) (n : ℕ) [n.AtLeastTwo] :
    High (fees).Δ ((OfNat.ofNat n : K) * k.ℓ dial) :=
  (Azimuth.price_factor n (t.slip.ℓ_price k).price).high
    (h.room_W.trans_le (h.seq.fee_bounds k).1)

theorem small_angle (k : Row) : 100 * k.ℓ dial ≤ collar t := by
  have hi := (h.high_angle k 100).mono h.fee_room.le
  exact (le_abs_self _).trans (Azimuth.abs_lt hi h.collar_low h.collar_pos).le

theorem small_gap (k : Row) : k.ℓ dial ≤ gap t.hall :=
  calc
    _ ≤ 100 * k.ℓ dial := by karith [t.slip.ℓ_pos k]
    _ ≤ _ := (h.small_angle k).trans h.collar_gap

theorem small_room (k : Row) : 10 * k.ℓ dial ≤ (dial).Δ :=
  (le_abs_self _).trans
    (Azimuth.abs_lt (h.high_angle k 10) t.slip.dial_Δ.low t.slip.dial_Δ_pos).le

theorem paid : cost + (fees).a < t.slip.x * c 180 := by
  have l := h.fee_W.trans (h.seq.W_lt_delta.trans h.seq.delta_lt_x)
  have g : 11 ≤ (c 180 : ℝ) := by eprice []
  rw [t.slip.prices_a]
  kshore [l,g*t.slip.pos]

/-! ### Motion on arcs -/

variable {x x' : K4}

theorem locate {u} (s : Slipway t x u) (low : u.x ≤ 3 * H) :
    LapEq (dial).lipDiam (L x) u.x ∧
    ∃ Y, Sight ann x Y ∧ ∀ k : Row, LapEq (k.ℓ dial) Y u.Y := by
  have hi : High cost (4 * H) := (Azimuth.price_factor 4 t.slip.H_price.price).high h.fee_W
  have gu : High cost u.x := hi.of_abs_le (by kshore [s.depth,low])
  have gx : High cost (L x) := hi.of_abs_le (by kshore [s.depth,low])
  have nn : 0 ≤ (fees).a := by rw [t.slip.prices_a]; kshore [t.slip.pos]
  obtain ⟨d,Y,p,a⟩ := Azimuth.locate h.regular gu gx (s.close low) nn h.paid
  refine ⟨LapEq.of_high d t.slip.lip_price.low, Y,p,fun k => LapEq.of_high a ?_⟩
  refine (t.slip.ℓ_price k).low.mono ((h.seq.fee_bounds k).2.trans ?_)
  rw [t.slip.prices_a]
  kshore [t.slip.pos]

omit h in
private theorem shallow {u} (s : Slipway t x u) (hx : L x ≤ 2 * H) : u.x ≤ 3 * H := by
  kshore [s.depth,hx]

theorem lap (c : Coast t x x') (hx : L x ≤ 2 * H) :
    LapEq (dial).lipDiam (L x) (L x') := by
  obtain ⟨_,_,s,s',_,e,_⟩ := c
  have low := shallow s hx
  refine (h.locate s low).1.trans ?_
  rw [e]
  exact (h.locate s' (e ▸ low)).1.symm

theorem ease (k : Row) (c : Coast t x x') (hx : L x ≤ 2 * H)
    (pock : (dial).Admit ann k.rung x) :
    ∃ Y Y', Sight ann x Y ∧ Sight ann x' Y' ∧ Easing ann (k.ℓ dial) Y Y' := by
  obtain ⟨_,_,s,s',leg,e,aft⟩ := c
  have low := shallow s hx
  obtain ⟨Y,p,q⟩ := (h.locate s low).2
  obtain ⟨Y',p',q'⟩ := (h.locate s' (e ▸ low)).2
  obtain ⟨i,v,hv,w⟩ := Azimuth.near h.orient t.slip.dial_Δ_pos k (Azimuth.ap h.regular p pock)
  exact ⟨Y,Y',p,p',Azimuth.ease (Quay.quarter h.regular) (t.slip.ℓ_pos k) (h.small_gap k)
    hv w s.good s'.good leg aft (q k) (q' k)⟩

theorem kinematics : Kinematics t where
  orient := h.orient
  a_pos := t.slip.dial_a_pos
  delta_pos := t.slip.dial_Δ_pos
  bounds := h.seq.diam_bounds
  small := h.small
  small_angle := h.small_angle
  follow s s' g := Azimuth.follow h.regular s s' (g.trans (h.small_room _))
  lap := h.lap
  ease := h.ease

end Compass

end Sextant

section Routing

/-!
## Routing: Footprint splice with sleeve geometry

See ADS rgeo. We use sleeve slots of the relay. The main results here
are `Harbor.plan` and `Harbor.breakwater`. We combine

* the pure-relay movement property (staying *low*, for a given
  cumulative rank, backwards along a walk);
* layout and motion facts by layer;
* the argument of `Braid`.

We also get year-pair blur and end taper properties.
-/

open Zinc
open Room (Pin)
open Room.Zones (capped)

/-! ### Thresholds -/

theorem rate_max : (10 : ℝ) ∈ rates := ⟨by norm_num, le_rfl⟩

theorem rate_min : (-10 : ℝ) ∈ rates := ⟨le_rfl, by norm_num⟩

section
variable [Zoom]

private theorem threshold {f f' : K} {a : ℝ} (ha : a ∈ rates) (start : AtLeast f a)
    (dual : ∀ t ∈ fees, capped f' t → capped f t) :
    AtLeast f' a := by
  intro r hr
  by_contra! g
  have hy : max r (-11) < a := by kshore [hr,ha]
  obtain ⟨t,ht,ta⟩ := exists_between hy
  have low := dual (max r (-11)) (by kshore [hr,ha]) (fun x hx => by kshore [hx,g])
  exact (start.strict ta).not_ge (low t ht)

end

/-! ### The layers -/

def tier (r : Role) : ℤ := r.rank.val

theorem layers (r : Role) : r = .rim ∨ r = .fly ∨ 5 ≤ tier r := by
  cases r <;> decide

theorem third_layer {X : Token} (h : X.rank ≤ 3) : X.role = .rim := by
  have f : ∀ r : Role, tier r ≤ 3 → r = .rim := by intro r; cases r <;> decide
  exact f _ h

theorem fourth_layer {X : Token} (h : X.rank = 4) : X.role = .fly := by
  have f : ∀ r : Role, tier r = 4 → r = .fly := by intro r; cases r <;> decide
  exact f _ h

theorem tier_rim {r} (e : r = Role.rim) : tier r = 3 := e ▸ rfl

theorem tier_fly {r} (e : r = Role.fly) : tier r = 4 := e ▸ rfl

variable [Request] [Design] [Forecast] [Zoom] [PiecerAll]

section
variable [Press] [Head] [Harmony]

theorem on_board (t : Brochure) {q i} (vi : Vessel q i) :
    ∃ b : Take, b.plays ∧ b.b = t ∧ b.crop = q ∧
      tier b.role = i.rank.val ∧ ∀ v, vessel t q i v = b.stave v := by
  obtain ⟨b,p,rfl,rfl,_,rfl⟩ := take_exists t q false vi.1
  exact ⟨b,p,rfl,rfl,rfl,b.press_stave⟩

end

/-! ### Working assumptions -/

variable [Block] [Bell] [AlmanacTables] [Desk] [Calendar] [Iron] [Grain] [Peaks] [Loom]

structure Harbor (g : Coupon) : Prop where
  dock (d) {X : Token} : X.Valid → Dock g d X
  scope {d} {b : Take} : b.plays → b.b = g.day d → b.Scope g d
  rim : Banket g
  fly : Slipstream g
  gold : Gold g
  slip : ∃ i, (i = 0 ∨ i = 1) ∧ g.y.slip = Calendar.slip i
  hall (d) : (g.day d).hall = g.y.hall
  kinDay (d) : Kinematics (g.day d)

namespace Harbor
variable {g : Coupon} (h : Harbor g)
variable {d : Bool} {X : Token} {j : ℤ} {v : K} {a : ℝ} {x x' : K4}
include h

local notation "L" => g.y.hall.level
local notation "H" => g.y.slip.dial.Hdiam

theorem kin : Kinematics g.y := h.kinDay false

theorem Hpos : 0 < H := h.kin.lip_pos.trans_le h.kin.lip_le

theorem collar_pos : 0 < collar g.y := by karith [h.kin.small,h.Hpos]

theorem site (hv : X.Valid) (hl : lit g d X (v,x)) :
    Sites (g.day d) X.rank x g.y.slip.dial := by
  obtain ⟨i,hi,e⟩ := h.slip
  rw [e]
  exact (h.dock d hv).layout hl i hi

/-! ### Peeling a slot -/

theorem lower {t : K} :
    t ≤ score (g.day d) j v x ↔ t ≤ 20 ∧
      (t ≤ -75 ∨ ∃ X : Token, X.Valid ∧ X.rank ≤ j ∧ t ≤ value g X d false (v,x)) := by
  rw [show score (g.day d) j v x = _ from h.gold.through j d (v,x)]
  exact le_through_iff

theorem buy (ha : a ∈ rates) (hv : X.Valid) (hj : X.rank ≤ j)
    (hg : AtLeast (value g X d false (v,x)) a) :
    AtLeast (score (g.day d) j v x) a := by
  intro r hr
  exact h.lower.mpr ⟨by kshore [ha,hr], .inr ⟨X,hv,hj,hg r hr⟩⟩

theorem peel (ha : a ∈ rates) (hg : AtLeast (score (g.day d) j v x) a) :
    ∃ X : Token, X.Valid ∧ X.rank ≤ j ∧
      AtLeast (value g X d false (v,x)) a ∧ Sites (g.day d) X.rank x g.y.slip.dial := by
  have low : -11 ≤ score (g.day d) j v x := by kshore [ha,hg]
  rcases (h.lower.mp (le_refl (score (g.day d) j v x))).2 with k | ⟨X,hv,hj,k⟩
  · exfalso; karith [k,low]
  exact ⟨X,hv,hj,hg.mono k,h.site hv (.inr (low.trans k))⟩

/-! ### Blur -/

private theorem blur (pair : g.pair) (d : Bool) {v'}
    (mv : (v',x') ∈ disc (g.y.slip.x * c 100) (v,x))
    (shoal : d = true → Shoal g.z x ∧ Shoal g.z x')
    (ha : a ∈ rates) (hg : AtLeast (score (g.day d) j v x) a) :
    AtLeast (score (g.day d) j v' x') a := by
  obtain ⟨X,hv,hj,hg,-⟩ := h.peel ha hg
  exact h.buy ha hv hj ((h.dock d hv).blur pair mv shoal ha hg)

theorem blur_y (pair : g.pair) : Blur g.y (g.y.slip.x * c 100) Set.univ := by
  intro _ _ _ _ mv _ _ _ _
  exact h.blur pair false mv (by simp)

theorem blur_z (pair : g.pair) : Blur g.z (g.y.slip.x * c 100) {x | Shoal g.z x} := by
  intro _ _ _ _ mv o p _ _
  exact h.blur pair true mv (fun _ => ⟨o,p⟩)

/-! ### Splicing acquisition -/

theorem formula (j v x) : score g.y j v x = cost g j false false (v,x) :=
  h.gold.through j false (v,x)

theorem belt (hj : 4 ≤ j) (hx : L x ∈ Set.Icc (0.75*H) (2*collar g.y)) :
    19 ≤ score g.y j v x := by
  obtain ⟨X,hv,val,r⟩ := h.fly.belt (v,x) hx
  exact (h.lower (d := false)).mpr ⟨by karith,.inr ⟨X,hv,r.trans hj,val⟩⟩

theorem lip (ha : a ∈ rates) (hg : AtLeast (score g.y j v x) a) : over g.y a x := by
  obtain ⟨X,hv,-,val,s⟩ := h.peel (d := false) ha hg
  change Sites g.y _ _ _ at s
  by_cases deep : 0.1*H ≤ L x
  · exact h.kin.over_high ha deep
  have fly : X.rank = 4 := by
    by_contra! k
    exact deep ((show 0.1*H ≤ 0.36*H by karith [h.Hpos]).trans (s.deep k))
  have dep := not_le.mp deep
  have near : L x ∈ Set.Icc 0 (0.75*H) :=
    ⟨by karith [s.lower,h.kin.a_pos],by karith [dep,h.Hpos]⟩
  exact (h.fly.gate v ha near).1 ⟨X,hv,fourth_layer fly,val⟩

theorem splice : Splice g.y where
  below v x := by rw [h.formula]; exact through_small (by decide)
  pocket ha hg := by
    obtain ⟨X,-,r,-,s⟩ := h.peel (d := false) ha hg
    exact s.pocket (tier_rim (third_layer r))
  edge ha hx hx' diff hg := by
    obtain ⟨X,hv,r,val,-⟩ := h.peel (d := false) ha hg
    exact h.buy ha hv r (h.rim.edge hv (third_layer r) hx hx' diff ha val)
  lip _ := h.lip
  fill := by
    intro j a v x hj ha lo hi over
    rcases le_total (0.75 * H) (L x) with high|low
    · left; kshore [ha,h.belt (v := v) hj ⟨high,hi⟩]
    rcases (h.fly.gate v ha ⟨lo,low⟩).2 over with ⟨X,hv,e,val⟩ | pock
    · have rk : X.rank ≤ j := (tier_fly e).trans_le hj
      exact .inl (h.buy ha hv rk val)
    exact .inr ⟨lo,by karith [low,h.Hpos],pock⟩

theorem plan : Plan g.y where
  mono _ hj v x := by rw [h.formula,h.formula]; exact through_mono hj
  site hg := by
    obtain ⟨_,_,_,_,s⟩ := h.peel (d := false) rate_min hg
    exact ⟨s.lower,s.floor⟩
  belt := h.belt
  land := h.kin.land h.splice

/-! ### End tapers -/

variable {b : Take} {e : Bool}

theorem lamp (sc : b.Scope g d) (hl : Lamp ((b.stave v).wing e) x) :
    Sites (g.day d) (tier b.role) x g.y.slip.dial :=
  h.site (sc.valid_tag e) (.inl (sc.flag_lamp hl))

private theorem clinker (low : ¬ 5 ≤ tier b.role) : Clinker g b.role := by
  rcases layers b.role with k | k | k
  · exact k.symm ▸ h.rim.clinker
  · exact k.symm ▸ h.fly.clinker
  · exact (low k).elim

private theorem pay_taper
    (hit : buried g.y x ∨
      ∃ X : Token, X.Valid ∧ X.rank < j ∧ 19 ≤ value g X false false (v,x)) :
    Salvage g.y (j-1) 10 v x := by
  rcases hit with k | ⟨X,hv,r,val⟩
  · exact .inr k
  exact .inl (h.buy (d := false) rate_max hv (by omega) (by kshore [val]))

theorem clean [Press] [Head] [Harmony] {q} (crop : q ≠ Crop.lower) :
    Clean g.y q := by
  intro i vi v e
  obtain ⟨b,p,y,rfl,r,k⟩ := on_board g.y vi
  rw [k, ← r]
  have sc := h.scope (d := false) p y
  intro w z l s ca cb shoal
  apply h.pay_taper
  by_cases f : far g.y.hall (w.chart.pos z)
  · exact .inr (sc.snag (v := v) (e := e) l s ca cb f false)
  have low : ¬ 5 ≤ tier b.role := by
    intro hi
    apply f
    exact (show collar g.y ≤ 4*collar g.y by karith [h.collar_pos]).trans
      ((h.lamp (v := v) (e := e) sc ⟨z,l,rfl⟩).high hi)
  exact h.clinker low rfl p y crop v e z l s ca cb shoal f

/-! ### Transport

Motion on a relay wing. In the far region use sleeve geometry:
at rank 4 or higher, a low endpoint in this region forces the
start also low. For rank 3, also a test on the whole segment.
-/

theorem upper (sc : b.Scope g d) (m : Swoop ((b.stave v).wing e) x x')
    (high : far g.y.hall x') (hj : 4 ≤ j)
    (ha : a ∈ rates) (hg : AtLeast (score g.y j v x) a) :
    AtLeast (score g.y j v x') a := by
  rcases sc.swoop m with rfl | ⟨w,k,s,-,rfl,rfl,rfl,-⟩
  · exact hg
  exact threshold ha hg fun _ hf cap =>
    (h.gold.movement k s hf hj 0 ⟨le_rfl,k.length.le⟩ _ ⟨k.length.le,le_rfl⟩ ⟨high,cap⟩).2

theorem third (sc : b.Scope g d) (m : Swoop ((b.stave v).wing e) x x')
    (high : ∀ z, Swoop ((b.stave v).wing e) z x' → 0.865*H ≤ L z)
    (ha : a ∈ rates) (hg : AtLeast (score g.y 3 v x) a) :
    AtLeast (score g.y 3 v x') a := by
  rcases sc.swoop m with rfl | ⟨w,k,s,-,rfl,rfl,rfl,chain⟩
  · exact hg
  exact threshold ha hg fun _ hf =>
    h.gold.rim k s hf 0 ⟨le_rfl,k.length.le⟩ _ ⟨k.length.le,le_rfl⟩
      (fun t ht => high _ (chain t ht))

theorem voyage (pair : g.pair) (sc : b.Scope g d) (row : Rowing g b.role b) (v e) :
    Voyage g.y ((b.stave v).wing e) (tier b.role) v where
  nonneg hl := by
    rw [← h.hall d]
    karith [(h.lamp sc hl).lower,(h.kinDay d).a_pos]
  course := by
    rcases layers b.role with k | k | k
    · right; left
      refine ⟨?_, fun _ _ m => h.rim.pull pair (k ▸ row) m⟩
      intro x hl
      rw [← h.hall d]
      exact (h.lamp sc hl).pocket (tier_rim k)
    · exact .inr (.inr ⟨tier_fly k, fun _ _ m => h.fly.coast pair (k ▸ row) m⟩)
    · left
      intro x hl
      unfold collar
      rw [← h.hall d]
      exact (h.lamp sc hl).high k
  upper := h.upper sc
  third := h.third sc

theorem breakwater [Press] [Head] [Harmony] (pair : g.pair)
    {f} (hf : Foam g.y.hall.ann g.y.slip.dial f) :
    Breakwater g.y g.z f where
  surf := h.kin.surf h.splice hf
  now := by
    intro i j e x x' shell a v vi hj ha
    obtain ⟨b,p,y,crop,r,k⟩ := on_board g.y vi
    rw [k]
    have sc := h.scope (d := false) p y
    have u := h.voyage pair sc ⟨rfl,p,.inl ⟨y,crop⟩⟩ v e
    exact h.kin.sailing h.splice hf u (.inr (r.trans_le hj)) ha
  next := by
    intro i j e x x' a v vi ha
    obtain ⟨b,p,z,crop,-,k⟩ := on_board g.z vi
    rw [k]
    have sc := h.scope (d := true) p z
    have u := h.voyage pair sc ⟨rfl,p,.inr ⟨z,crop⟩⟩ v e
    exact h.kin.sailing h.splice hf u (.inl rfl) ha

end Harbor

end Routing

section Assembly

/-!
## Assembly: Footprint protection in the running relay

Here we provide `Pierhead` and `Channel`. See `Harbor`.
-/

open Zinc

variable [Request] [Design] [Forecast] [Block]
variable [Bell]

/-! ### Scale checks at a year -/

section
open Calendar
variable [AlmanacTables] [Zoom] [Desk] [Calendar]

theorem sequence [Desk.Compact] (i) : (slip i).Sequence where
  page := by
    have h := Desk.menu_next (i-1)
    rw [sub_add_cancel] at h
    exact h
  old_pos := Desk.xw_pos _
  rate := by
    have h := xw_next (i-1)
    rw [sub_add_cancel] at h
    exact h

theorem fee [Desk.Compact] [Forecast.Ready] (main : lane = .main)
    {i} (hi : Run i) : dw * s 630 ≤ (slip i).annulusFee := by
  rcases dw_cases with e | ⟨e,h⟩
  · rw [e, zero_mul]
    exact (slip i).annulusFee_pos.le
  have := initial h
  have v : (slip i).page.v 245 = s 245 := Desk.menu_v_first i (by decide)
  have l := x_ge hi
  rw [e, one_mul, main] at l
  rw [e, one_mul, Slip.annulusFee, v]
  exact (le_div_iff₀ (by eprice [])).mpr (le_trans (by rw [Stage.Lane.startWt]; eprice []) l)

theorem compass [Aperture] [Vista] [Rider] [Forecast.Ready]
    {p : Province} {t : Stagebill} (hp : p.OK) (ht : t.OK p)
    (reg : p.hall.ann.Regular (dw * s 630)) (ori : p.hall.ann.orient = -1) :
    Compass t.b := by
  have := hp.compact
  have hi : Run t.i := stage.mono fun h => add_nonneg h (by have := ht.index; omega)
  have dpos : 0 < p.hall.d := hp.conditions.coins.d.pos
  have done : p.hall.d ≤ 1 :=
    hp.conditions.d_le_eta.trans (((hp.conditions.margin hi).eta_tiny).trans (by karith))
  constructor
  · rw [ht.edition.slip]; exact sequence _
  · rw [ht.hall, ht.edition.slip]; exact reg.mono (fee hp.main hi)
  · rw [ht.hall]; exact ori
  · rw [collar, ht.hall]; exact pow_pos dpos _
  · rw [ht.edition.slip, collar, ht.hall]
    exact (hp.conditions.coins.d.pow _).low.mono (fee hp.main hi)
  · rw [collar, ht.hall]
    exact pow_le_pow_of_le_one dpos.le done (by eprice [])

end

variable [Aperture] [Vista] [Rider]

private theorem kin [T.Ridge] [T.Glide.Loop] [T.Glide.Cap] [T.Bridge.Outlook]
    [Geod.RoundTheory] [Margin] [Province.Trust]
    [Forecast.Ready] [AlmanacTables] [Zoom] [Desk] [Calendar]
    {p : Province} {t : Stagebill} (hp : p.OK) (ht : t.OK p) :
    Kinematics t.b := by
  obtain ⟨_,echo⟩ := hp.depot.echo
  refine (compass hp ht (echo.regular.mono ?_) (echo.position.orient.trans (ite_eq_left rfl))).kinematics
  exact mul_le_mul_of_nonneg_left (by rw [T.Glide.annWidth]; eprice []) Calendar.dw_nonneg

/-! ### Layout -/

variable [PiecerAll] [Iron]
variable [RimPort] [FlyPort] [ArcPort] [BridgePort] [MatePort] [WallPort] [PolePort]

theorem docks : ∀ r, Docks r
  | .rim => RimPort.docks
  | .fly => FlyPort.docks
  | .arc => ArcPort.docks
  | .bridge => BridgePort.docks
  | .mate => MatePort.docks
  | .wall => WallPort.docks
  | .pole => PolePort.docks

variable [Press] [Head] [Harmony]
variable [Grain] [Peaks] [Treasury] [Film]

theorem pierhead : Pierhead where
  layout := by
    intro _ _ _ _ p t hp ht i hi q j vi v x flare
    obtain ⟨b,hb,y,-,r,k⟩ := on_board t.b vi
    rw [k] at flare
    have he : t.solo.OK p := Stagebill.OK.solo ht
    have sc := Take.scope (d := false) hp he hb y
    obtain ⟨e,h⟩ : ∃ e, lit t.solo.coupon false (b.tag e) (v,x) := by
      rcases flare with f | ⟨e,f⟩
      · obtain ⟨e,u,rfl,hu⟩ := sc.clean.flag_sail f
        exact ⟨e,.inl (sc.flag_shows (.inr hu))⟩
      · exact ⟨e,.inl (sc.flag_lamp f)⟩
    rw [← r]
    exact (docks _ hp he _ _ (sc.valid_tag e) rfl).layout h i hi

/-! ### Footprints -/

variable [Forecast.Ready] [Loom] [Zinc.Bank] [Rimmouth] [Flymouth]
variable [T.Ridge] [T.Glide.Loop] [T.Glide.Cap] [T.Bridge.Outlook]
    [Geod.RoundTheory] [Margin] [Province.Trust]

omit [Press] [Head] [Harmony] in
theorem harbor [AlmanacTables] [Zoom] [Desk] [Calendar] {p : Province} {e : Ensemble}
    (hp : p.OK) (he : e.OK p) : Harbor e.coupon where
  dock d _ hv := docks _ hp he d _ hv rfl
  scope := Take.scope hp he
  rim := Rimmouth.banket hp he
  fly := Flymouth.slipstream hp he
  gold := Zinc.Bank.gold hp he
  slip := ⟨_,he.y.index,he.y.edition.slip⟩
  hall
    | false => rfl
    | true => he.z.hall.trans he.y.hall.symm
  kinDay
    | false => kin hp he.y
    | true => kin hp he.z

theorem channel : Channel where
  plan hp ht := (harbor hp (Stagebill.OK.solo ht)).plan
  pier hp he pair :=
    let h := harbor hp he
    { clean := h.clean (by decide)
      clean_next := (harbor hp (Stagebill.OK.solo he.z)).clean (by decide)
      blur := h.blur_y pair
      blur_next := h.blur_z pair
      breakwater := h.breakwater pair }

end Assembly

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance]
  SmoothBranching.ADS.Ext.Relay.Gulf.pierhead
  SmoothBranching.ADS.Ext.Relay.Gulf.channel

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Gulf
