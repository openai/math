module
public import OAI.NumberTheory.EllipticRank.Engine.Model
public import OAI.NumberTheory.RankCircuits.HX.ZoneDim

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Engine
open OAI.NumberTheory.RankCircuits NSA Growth
set_option synthInstance.maxSize 4096

open HX Motor Market
variable {s : AlphabetH} {G : Scale} {b : Budget G s} {K : Sig G}
  {H : Motor b K} {o : Obs G} {A B C : K.Wire}

namespace Motor
variable (H)

/-- Zone of a ticket. -/
def zone (E : H.Ticket A) : H.model.Zone A := H.band E

@[legal] theorem legal_zone : Legal (@zone _ _ _ _ H) := Band.legal_band

theorem rep_zone (U : H.model.Zone A) : ∃ E : H.Ticket A, U = H.zone E := Band.rep U

theorem present_zone {I : NSA.Obj} [Testable I] {W : I → K.Wire}
    {U : ∀ i, H.model.Zone (W i)} (h : Legal U) :
    ∃ E : ∀ i, H.Ticket (W i), Legal E ∧ U = fun i => H.zone (E i) :=
  Band.present (U := U) h

theorem image_zone (E : H.Ticket A) (f : K.Arr A B) :
    (H.zone E).image f = H.zone (H.image E f) :=
  Band.image_band ..

theorem ker_zone (E : H.Ticket A) (f : K.Arr A B) :
    (H.zone E).ker f = H.zone (H.cutBy E f) :=
  Band.cut_band ..

theorem prod_zone (E : H.Ticket A) (F : H.Ticket B) :
    (H.zone E).prod (H.zone F) = H.zone (H.product E F) :=
  Band.prod_band ..

theorem pi_zone {I : NSA.Obj.{0}} [G.Small I] {W : I → K.Wire}
    (E : ∀ i, H.Ticket (W i)) (hw : Legal W) (he : Legal E) :
    H.model.piZone (fun i => H.zone (E i)) = H.zone (H.stack E hw he) :=
  Band.pi_band ..

theorem dim_zone (E : H.Ticket A) :
    (H.zone E).dim = H.dim E := rfl

theorem zone_leAt (E F : H.Ticket A) :
    H.zone E ⊆[o] H.zone F ↔ o.Vanish (H.toll (H.eye A) E F) :=
  H.pts_le E F

theorem zone_le (E F : H.Ticket A) :
    H.zone E ≤ H.zone F ↔ H.toll (H.eye A) E F = 0 := by
  simpa using H.zone_leAt (o := ⊤) E F

/-- Wire expression (should be live) to pin. -/
def pin (o : Obs G) (x : H.Signal A) : H.model.Pin o A := H.snap o x

theorem rep_pin (p : H.model.Pin o A) :
    ∃ x, H.Live o x ∧ H.pin o x = p :=
  Point.rep p

theorem present_pin {I : NSA.Obj} [Testable I] {W : I → K.Wire}
    {p : ∀ i, H.model.Pin o (W i)} (h : Legal p) :
    ∃ x : ∀ i, H.Signal (W i), Legal x ∧ (∀ i, H.Live o (x i)) ∧
      p = fun i => H.pin o (x i) :=
  rep_point h

theorem legal_pin {I : NSA.Obj} {W : I → K.Wire} {x : ∀ i, H.Signal (W i)}
    (h : ∀ i, H.Live o (x i)) (l : Legal x := by legal) :
    Legal (fun i => H.pin o (x i)) :=
  legal_snap h l

/-- Membership via socket solution. -/
theorem mem_zone {E : H.Ticket A} {p : H.model.Pin o A} :
    p ∈ₕ H.zone E ↔ ∃ i, H.Ready o i ∧ H.Silent o (plug i ▷ E.g) ∧
      H.pin o (plug i ⋆ₑ E.x) = p :=
  mem_pts

theorem plays_zone (E : H.Ticket A) {u} (a : H.Plays o u) (g : H.Silent o (u ▷ E.g)) :
    H.pin o (u ⋆ₑ E.x) ∈ₕ H.zone E :=
  plays_mem E a g

@[simp] theorem pin_zero : H.pin o (0 : H.Signal A) = 0 := H.snap_zero o

end Motor
namespace Market.Live

variable {x y : H.Signal A}

theorem pin_eq (hx : H.Live o x) (hy : H.Live o y) :
    H.pin o x = H.pin o y ↔ H.Silent o {see (H.eye A) 0 (x-y)} := hx.snap_eq hy

theorem pin_eq_zero (hx : H.Live o x) :
    H.pin o x = 0 ↔ H.Silent o {see (H.eye A) 0 x} := hx.snap_eq_zero

theorem pin_add (hx : H.Live o x) (hy : H.Live o y) :
    H.pin o (x+y) = H.pin o x + H.pin o y := hx.snap_add hy

theorem pin_sub (hx : H.Live o x) (hy : H.Live o y) :
    H.pin o (x-y) = H.pin o x - H.pin o y := hx.snap_sub hy

theorem act_pin (hx : H.Live o x) (f : K.Arr A B) :
    H.model.act f (H.pin o x) = H.pin o (H.send f x) :=
  hx.act f
