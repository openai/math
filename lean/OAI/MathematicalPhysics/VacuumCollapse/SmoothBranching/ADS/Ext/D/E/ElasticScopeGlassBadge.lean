module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Place.Maker
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Elastic.Symbol.Wicket

/-!
# Reading a hard-edge symbol

At a cell, read symbol configuration data from the atlas and
evaluate the TT rank tests (F D8, D10) at the pilot and
on the actual payment.
This file uses the relative-weight normalization of
`Place` (not multiplied by the boost).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open Elastic Elastic.Symbol ZoomCalc
open scoped Matrix

namespace Place

namespace Dim
variable (d : Dim)

/-- Distinguished hard edges (cut and pair cases). -/
def corner : (k : Kind) → Bool → d.Edge k
  | .cut => id
  | .pair => Sum.inr
  | _ => fun _ => Classical.ofNonempty

theorem feature_iff_corner {k} (e : d.Edge k) :
    d.Feature e ↔ k = .pair ∧ ∃ i, e = d.corner k i := by
  by_cases h : k = .pair
  · subst k
    exact d.feature_pair.trans (and_iff_right rfl).symm
  · exact iff_of_false (fun he => h (d.feature_kind he)) (fun he => h he.1)

theorem corner_injective {k} (h : k = .cut ∨ k = .pair) :
    Function.Injective (d.corner k) := by
  rcases h with rfl | rfl
  · exact fun _ _ he => he
  · exact fun _ _ he => Sum.inr.inj he

end Dim

namespace Atlas

variable [Request] [Design] [Forecast] [Zoom]
variable {b : Book} (a : Atlas b) (c : a.Cell) (n : Node b.page)

def design (x : Option (Chit b.page K)) : Symbol.Sample (Leg n.kind) K :=
  let l := a.lines c n
  Symbol.Sample.make (fun i => (l i).vX) (fun i => (l i).vZ) (fun i =>
    match x with
    | none => (l i).pilot
    | some y => a.weight c (n.ray i) y)

variable (x : Option (Chit b.page K))

/-- Hard corners of this sample, as a cut sample. -/
def inset : Symbol.Sample (Leg .cut) K :=
  (a.design c n x).along (fun i => dims.hit (dims.corner n.kind i.1) i.2)

/-- Action-times-receiver column on one hard edge, each polarization.
For the symbol test take all-white (word zero). -/
def badge (e : Edge n.kind) (w : Symbol.Word dims) : Fin 2 → K :=
  let s := (a.design c n x).edge e
  s.action w • Symbol.column (a.old c n) s

def pennant : KMat 2 2 :=
  let f := fun b => a.badge c n x (dims.corner n.kind b) 0
  Matrix.of fun i j => ![f false i, f true i] j

end Atlas
end Place

namespace Elastic.ScopeGlass
open Place

variable [Request] [Design]
section
variable [Forecast] [Zoom]

/-- Pilot, or actual inspection with head 1. -/
def Ink (b : Book) (n : Node b.page) : Option (Chit b.page K) → Prop
  | none => True
  | some x => x (n.date, .head) = 1 ∧ Price (-b.i 4) x

variable [Symbol.Boards]
variable {b : Book} (a : Atlas b)

structure Verified (c : a.Cell) (n : Node b.page) (x : Option (Chit b.page K)) : Prop where
  old : Symbol.Supported (a.old c n)
  warm : Warm b (a.inset c n x)
  pair : Pair b (a.old c n) (a.inset c n x)
  badge (side w) : Price (-(2*b.i 10)) (a.badge c n x (dims.corner n.kind side) w)
  det : Low (10*b.i 10) (a.pennant c n x).det
  inv : Price (-(10*b.i 10)) (a.pennant c n x)⁻¹

/-- Control at a node. -/
structure Prints (n : Node b.page) : Prop where
  price {c} : a.works c n.job → ∀ v, Price 0 (a.design c n none v)
  close {c x} : a.works c n.job → Ink b n x →
    ∀ v, Price (0.99*b.i 13) (a.design c n x v - a.design c n none v)
  fiber {c x} : a.works c n.job → Ink b n x →
    ∀ f, Warm (k:=.square) b ((a.design c n x).fiber f)
  verified {c x} : a.works c n.job → Ink b n x → (n.kind = .cut ∨ n.kind = .pair) →
    Verified a c n x
  looks (hk : n.kind = .cut ∨ n.kind = .pair) (side w) :
    LiftsOn (fun c => a.badge c n none (dims.corner n.kind side) w)
      {c | a.works c n.job}
  reads (hk : n.kind = .cut ∨ n.kind = .pair) (side w) :
    LiftsOn (fun p : a.Cell × Chit b.page K => a.badge p.1 n (some p.2) (dims.corner n.kind side) w)
      {p | a.works p.1 n.job ∧ Ink b n (some p.2)}
end

class BadgeTheory [FrameTheory] [Symbol.Boards] [Wicket] : Prop where
  prints [Forecast] [Zoom] {b : Book} {a : Atlas b} {r} {s : Sprite b r} {o tests} :
    a.Credential s o tests → o.cloth = squareProbe → o.cut = cutProbe →
    ∀ n, Prints a n

end Elastic.ScopeGlass

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E
