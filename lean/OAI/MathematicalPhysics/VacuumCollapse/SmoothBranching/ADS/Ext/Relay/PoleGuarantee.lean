module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Zinc.FacetZinc
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.PoleContract
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.StagecastTake
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.StagecastSparkCriteria

/-!
# Contacts at the trench

Here we cash in wall information where it overlaps with the pole pen.
This covers sleeve contacts, angular clearances, and what's needed to
recover the launch data at the training points (using rather local
nominal agreement). For use with `Contract`, `Zinc`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open Ultra ZoomCalc Stage Silo Zinc Set ZoomCalc.Cart
open scoped Matrix

namespace Pole

variable [Zoom]

/-- The slab for wall-pole overlap. -/
def quay : Set (V4 K) :=
  {x | |x 1| ≤ 0.9 ∧ a x ≤ 0.68}

/-- Difference dominated by its second component. -/
def steep (x : V4 K) : Prop :=
  size x ≤ 2 * |x 1|

variable [Request] [Design] [Forecast] [Block]
variable [Grain] [Peaks] [Intake] [PiecerAll] [Iron]

/-! ## The wall slots -/

def wallScore (s : Brochure) (v : K) (b : Bool) (x : V4 K) : K :=
  let c := supply s b v
  min 30 (max (-70)
    (p * max (c.w false x) (c.w true x) / s.slip.width.wide - 50))

variable (c : Coupon) (b : Bool)

def pierPos (x : V4 K) := (cape c.y.hall b).cart gloss x

/-- Required direction of test arrows: sufficiently strict inwards to
the pole slab (inwards in the radial coordinate). -/
def inward (q : Query) (x τ : V4 K) : Prop :=
  let j := difZ ((cape c.y.hall b).cap gloss) q.x.2 τ
  steep j ∧ j 1 * x 1 < 0 ∧ (q.high → Low 0 (j 1))

structure Moat : Prop where
  buried {x} : x ∈ quay → 0.27 ≤ a x → ∀ d w v,
    ∃ X : Token, X.role = .wall ∧ X.Valid ∧ 19 ≤ value c X d w (v,pierPos c b x)
  anchor {q x} : Anchor c q → 8 ≤ q.rank → x ∈ quay → q.x.2 = pierPos c b x →
    a x ≤ 0.27
  due {q x X} : Due c q X → X.role = .wall → x ∈ quay → q.x.2 = pierPos c b x →
    0.2 ≤ a x
  test {q x X} : Due c q X → X.role = .wall → x ∈ quay → q.x.2 = pierPos c b x →
    q.rank = 9 → |x 1| ∈ Icc 0.47 0.53 →
      ∀ τ ∈ (reply c X q).test, inward c b q x τ

  score {x} : x ∈ quay → a x ∈ Icc 0.2 0.31 →
    ∀ v, IsGreatest
      ((fun X => value c X false false (v,pierPos c b x)) '' {X | X.role = .wall ∧ X.Valid})
      (wallScore c.y v b x)

/-! ## Ray probes -/

open DSL (Coord Launch)

/-- Range for ray velocities on either wall copy. -/
def wakes (B : Bay K) (x : V4 K) (H : V2 K) (v : V4 K) : Prop :=
  ∃ d ∈ Icc (B.p^10) (1/B.p^10), ∃ t ∈ Icc (4:K) 6, ∃ j ∈ Icc (1e-6:K) 0.01,
    ∃ u ∈ Icc (0.9:K) 1.1,
      d • v = B.velocity gloss x (put t (B.s*j) (u • H))

/-- Testing the wall tile on velocities close to pole-ray ones. -/
def tests (B : Bay K) (x grad : V4 K) : Prop :=
  ∀ t ∈ Icc 3 7, ∀ j : K, |j| ≤ 1e-12 →
    ∀ v : V2 K, size v ≤ 1.01 →
      let u := B.velocity gloss x (put t (B.s*j) v)
      |grad ⬝ᵥ u| ∈ Icc (B.p^10) (1/B.p^10)

structure Sounds (B : Bay K) (c : Conduit K) (m : Bool) (f : Half K) (short : Bool) : Prop where
  angle {u x} : (0 < f.light u ∨ 0 < f.mark short u) →
    x ∈ quay → f.win.pos u = B.cart gloss x →
      0.23 ≤ a x ∧ wakes B x (c.H m x) (difZ f.win.pos u (0,1)) ∧
        tests B x (f.shot.gradient u)
  same_cap {u x} : (0 < f.light u ∨ 0 < f.mark short u) →
    x ∈ quay → f.win.pos u = B.cart gloss x →
      ∀ {u' x' b'}, 0 < f.light u' → x' ∈ quay →
        f.win.pos u' = Bay.cart {B with south := b'} gloss x' → b' = B.south
  brief {l : Launch K} {s t : K} {x y} :
    0 < f.light (l,s) → 0 < f.light (l,t) →
    x ∈ quay → f.win.pos (l,s) = B.cart gloss x →
    y ∈ quay → f.win.pos (l,t) = B.cart gloss y →
    |t - s| ≤ B.p^30 →
      steep (y-x) ∧ B.p^15 * |t - s| ≤ size (y-x) ∧ size (y-x) ≤ 1e-12

def HarborSounds (Y : Brochure) : Prop :=
  ∀ A : Take, A.plays → A.role = .wall → A.b = Y →
    ∀ e, ∃ m, ∀ b v,
      Sounds (cape Y.hall b) (supply Y b v) m (A.half e v) A.short

/-! ## Locality

At a launch point where the pole uses a wall copy in an arm, we are
able to sweep **out** along that wall ray as needed for recovering the
trench input. This is to extend the erasing process while staying on one
side of the interface: it even works at points where the wall isn't lit.
-/

/-- Possible points along an outgoing sweep from `x` in an arm.
It's OK if the depth is very negative. -/
def lane (c : Conduit K) (m : Bool) (x : V4 K) : Set (V4 K) :=
  {z | z ∈ quay ∧ a z ∈ Icc 0.2 0.31 ∧ bitSign m * z 1 ≤ bitSign m * x 1 ∧
    steep (z-x) ∧ c.w m z = c.w m x}

/-- Recovery of the input at `x`, given agreement along the lane. -/
def Local (Y Z : Brochure) (v w : K) : Prop :=
  ∀ b m, ∀ x ∈ alley, a x ∈ Icc 0.221 0.29 →
    bitSign m * x 1 ∈ Icc (-0.53) (-0.47) →
    (∀ z ∈ lane (supply Y b v) m x,
      Y.nom v =ᶠ[nhdsZ ((cape Y.hall b).cart gloss z)] Z.nom w) →
      (supply Y b v).F m =ᶠ[nhdsZ x] (supply Z b w).F m

end Pole

variable [Request] [Design] [Forecast] [Block] [Aperture] [Vista] [Bell] [Rider]
variable [Grain] [Peaks] [PiecerAll] [Iron]

/-- Escrow: a corner that won't have to be handled at pole rank. -/
class Pole.Escrow : Prop where
  clear [AlmanacTables] [Zoom] [Desk] [Calendar] {p : Province} {e : Ensemble} :
    p.OK → e.OK p →
      ∀ ⦃q⦄, Anchor e.coupon q → q.rank = 9 →
        Zinc.u q.x.2 ≤ 0.30 →
        |p.hall.R q.x.2 - 0.116| ≤ 0.47 * Zinc.ep →
          False

open Pole

class Wall.TrenchDeed [Intake] : Prop where
  moat [AlmanacTables] [Zoom] [Desk] [Calendar] {p : Province} {e : Ensemble} :
    p.OK → e.OK p → ∀ b, Moat e.coupon b
  sounds [AlmanacTables] [Zoom] [Desk] [Calendar] {p : Province} {s : Stagebill} :
    p.OK → s.OK p → HarborSounds s.b
  recover [AlmanacTables] [Zoom] [Desk] [Calendar] {p : Province} {s t : Stagebill} :
    p.OK → s.OK p → t.OK p → s.b.toTicket = t.b.toTicket →
      ∀ v w, Pole.Local s.b t.b v w

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay
