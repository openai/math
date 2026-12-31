module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Wall.Packing

/-!
# Contacts at wall sleeves

Plans for querying the two sleeves, contact and crossing tests.

* `Aiming`: an angle function; near an exposure we can recover
  the aperture coordinate from it.
* `Spot`: claims over an exposure (`Due` query).
* `Register`: claims including `Spot`, for each coupon. Here are
  also claims used for the onset and propagation of contact.
* `Picks`: the needed plans.
* `Dial`: estimates for the radial derivative of the angle.

-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Wall

set_option autoImplicit false

@[expose] public section
noncomputable section

section
open Ultra ZoomCalc

open Silo Zinc Roads
open Room (Pin)
open Room.Zones (ray)
open Set
set_option genSizeOf false
set_option genInjectivity false

variable [Request] [Design] [Forecast] [Block] [Zoom]

/-- Reader of aperture coordinates. -/
abbrev Aiming := Brochure → Copy → Pin → K

variable [Grain]

/-- Signed depth by side. `true` denotes the lower angle. -/
def lip (w : Copy) (l : Bool) (a : K) : K :=
  if l then a - low p w else high p w - a

variable [Factory]

def sideOf (f : Aiming) (c : Coupon) (w : Copy) (q : Query) : Bool :=
  decide (f c.y w q.x ≤ 0.5*p)

abbrev probe (f : Aiming) (b : Brochure) (w : Copy) (l : Bool) (x : Pin) : K :=
  lip w l (f b w x)

/-- Range of estimates for the angle. -/
def sight (z : Param K) : Prop :=
  z.1 1 ∈ Icc (0.18*p) (1.04*p) ∧ |z.2| ≤ 1.15

/-- Derivative with respect to radius in scaled units. -/
abbrev roll (h : Hall K) (f : Pin → K) (x : Pin) : K :=
  difZ f x (0,h.s • ray x.2)

structure Dial (f : Aiming) (b : Brochure) : Prop where
  turn {w e z x} : sight z → Place b w e z x →
    let r := roll b.hall (probe f b w true) x
    |r| ≤ (p^6)⁻¹ ∧
    (b.hall.d ^ s 305 ≤ |z.2| → z.2 * r < 0) ∧
    (ep ≤ |z.2| → p^6 ≤ |r|)
  normal {w e z x} : sight z → Place b w e z x → ep ≤ z.2 →
    let g := probe f b w true
    ∀ i, |difZ g x (0,Pi.single i 1) / difZ g x (0,ray x.2) - ray x.2 i| ≤ 1e-18

def Backing (f : Aiming) (c : Coupon) (w : Copy) (q : Query) : Prop :=
  let b := c.day q.base
  corner q → b.hall.d ^ s 695 + 68 * width b ≤ depth w (f b w q.x)

variable [Peaks] [PiecerAll]

open Classical in
def plan (f : Aiming) (c : Coupon) (w : Copy) : Plan where
  solid q := 19 ≤ value c w.token q.base q.wide q.x ∧ Backing f c w q
  flag d := flying (c.day d) w
  reply q := {
    D d := probe f (c.day d) w (sideOf f c w q)
    E d _ := width (c.day d)
    test := test c w q.x
    tag := if Top c.y.hall q then some .wide else none
  }
  onFoot := travels c w

variable [Iron]

def Picks (f : Aiming) (c : Coupon) : Prop :=
  ∀ w, Iron.get c w.token = plan f c w

/-- Direction in one's own chart which enters the other sleeve. -/
def dir (w : Copy) (l : Bool) : K := if l then w.sign else -w.sign

/-- At a contact of two wall sleeves. -/
def Hinge (f : Aiming) (b : Brochure) : Prop :=
  ∀ ⦃w v : Copy⦄ ⦃e a z t x l j⦄, w ≠ v →
    sight z → Place b w e z x → |probe f b w l x| ≤ b.hall.d ^ s 239 →
    sight t → Place b v a t x → |probe f b v j x| ≤ b.hall.d ^ s 239 →
      l = j ∧
      0 < difZ (probe f b v j) x (0, vec b w e x.1 z (0,dir w l))

/-- Constraints on positions near an exposure, both days. -/
structure Spot (f : Aiming) (c : Coupon) (w : Copy) (q : Query) : Prop where
  small (d) {x} : x ∈ nudge c.y.hall q →
    |probe f (c.day d) w (sideOf f c w q) x| ≤ c.y.hall.d ^ s 239
  top : Top c.y.hall q → w = .minus ∧ sideOf f c w q = true
  chart (d) {x} : x ∈ nudge c.y.hall q →
    ∃ e z, sight z ∧ Place (c.day d) w e z x
  range {x d e z} : x ∈ nudge c.y.hall q → sight z → Place (c.day d) w e z x →
    z.1 1 ∈ Icc (0.19*p) (1.01*p) ∧ |z.2| ≤ 1.13 ∧
    probe f (c.day d) w (sideOf f c w q) x = depth w (z.1 1) ∧
    (Top c.y.hall q → 2*ep ≤ z.2)

/-- Strengthened high-query test along movements nearby. -/
def Glint (c : Coupon) (q : Query) (X Y : Token) : Prop :=
  ∀ ⦃k⦄, Step c X k → k.swing →
    ∀ t ∈ k.span, k.trace t ∈ nudge c.y.hall q → ∀ d,
      let r := (reply c Y q).slope d 0 (k.trace t) (k.velocity t)
      0 < r ∧ Low 0 r

/-- Contact geometry, distinct from claims about realizing
the necessary walks on pencils. -/
structure Register (f : Aiming) (c : Coupon) : Prop where
  current {w q} : Due c q (Copy.token w) → Current c w.token q (reply c w.token q)
  spot {w q} : Due c q (Copy.token w) → Spot f c w q
  hinge (d) : Hinge f (c.day d)
  bore {w q} : Due c q (Copy.token w) → corner q →
    c.y.hall.R q.x.2 ∈ Icc (0.116 - 0.33*ep) (0.116 - 0.31*ep) →
    u q.x.2 ≤ 0.30 → ∀ x ∈ box c.y.hall q, ∀ α,
      bite c.y.hall ≤ (reply c w.token q).slope false α x (ray q.x.2)
  glint {w q Y} : q.high → Due c q (Copy.token w) → Due c q Y →
    w.token ≠ Y → Y.rank ∈ Icc 6 8 → Glint c q w.token Y ∧ Glint c q Y w.token
  view {q w x d e z} : Anchor c q → 8 ≤ q.rank → x ∈ nudge c.y.hall q →
    Clear w (38 * width (c.day d)) 1.15 z → Place (c.day d) w e z x → Due c q w.token
  earns : (∀ ⦃w k⦄, Step c (Copy.token w) k → Walks c w.token k) →
    Hops c .wall → Funded c .wall

end

/-! ## Recognizing wall tokens and reading out their plans -/

open Ultra ZoomCalc
open Silo Zinc Roads

variable [Request] [Design] [Forecast] [Block] [PiecerAll]

namespace Studio.cast

variable {f : Studio}

theorem valid (h : f.cast) (w : Copy) : w.token.Valid := by
  change w.slot ∈ (Piecer.piece .wall).slots
  rw [h.slots]
  exact w.slot_mem

theorem tokens (h : f.cast) {X : Token} (hr : X.role = .wall) (hv : X.Valid) :
    ∃ w : Copy, X = w.token := by
  cases X
  case mk r i =>
    cases hr
    exact ⟨.ofSlot i, by
      change Token.mk .wall i = ⟨.wall, (Copy.ofSlot i).slot⟩
      rw [Copy.slot_ofSlot]
      rw [← h.slots]
      exact hv⟩

end Studio.cast

variable [Grain] [Factory] [Zoom] [Peaks] [Iron]

namespace Picks

variable {f : Aiming} {c : Coupon} {w : Copy} (h : Picks f c)
include h

theorem solid (q) :
    (Iron.get c w.token).solid q = (19 ≤ value c w.token q.base q.wide q.x ∧ Backing f c w q) := by
  rw [h w]; rfl

theorem flag (d) : (Iron.get c w.token).flag d = flying (c.day d) w := by
  rw [h w]; rfl

theorem walk : (Iron.get c w.token).onFoot = travels c w := by
  rw [h w]; rfl

theorem travels {k} (hk : Step c w.token k) : Roads.travels c w k := by
  rw [← h.walk]
  exact hk.onFoot

variable (q : Query)

theorem D (d) :
    (reply c w.token q).D d = probe f (c.day d) w (sideOf f c w q) := by
  rw [reply, h w]; rfl

theorem E (d) :
    (reply c w.token q).E d = fun _ => width (c.day d) := by
  rw [reply, h w]; rfl

theorem test :
    (reply c w.token q).test = Roads.test c w q.x := by
  rw [reply, h w]; rfl

open Classical in
theorem tag :
    (reply c w.token q).tag = if Top c.y.hall q then some .wide else none := by
  rw [reply, h w]; rfl

end Picks

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Wall
