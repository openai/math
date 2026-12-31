module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Source
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.Folio.Voyage
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.Specialize

/-!
# Shifted backgrounds as tagged plays
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.PF.Rail

open _root_.OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed
open Tensor (Format)
open scoped Ac NNReal
open Arith Clips Folio
open scoped PrimeCentral

variable {B : Base} {N L I S : Type} {α β : Shape}

set_option backward.isDefEq.respectTransparency.types false in
/-- A split list of wires, with bundle biproducts; shape parameter fixed. -/
structure Track (B : Base) (α : Shape) where
  tag : α.pos → Type
  finite : ∀ i, Finite (tag i)
  st : Stair B.ground ⟨α, tag, finite⟩

attribute [instance] Track.finite

abbrev Track.bank (t : Track B α) : Bank := ⟨α, t.tag, t.finite⟩

/-- A background over labels `L` with small-leg indices `I`. -/
structure Car (B : Base) (L I : Type) (α β : Shape) where
  left : Track B α
  right : Track B β
  f : L → I → Mor left.st.obj right.st.obj

namespace Car
variable (x : Car B L I α β)

abbrev a := x.left.bank
abbrev b := x.right.bank
abbrev P : Stair B.ground x.a := x.left.st
abbrev Q : Stair B.ground x.b := x.right.st

abbrev print := fun l => x.P.printG x.Q (x.f l)

abbrev Seat (N : Type) := Ticket x.a x.b N I
abbrev Layout (S : Type) := Flex x.a x.b S I

abbrev Runs (t : α.pos → ℝ) (u : β.pos → ℝ) :=
  ∀ l i, Directed.Runs (x.P.g.ports t) (x.Q.g.ports u) (x.f l i)

structure Valid (d : x.Seat N) : Prop where
  runs : x.Runs d.src d.tgt
  scores : d.format.LocalSum d.score

variable {x} {d : x.Seat N}

theorem Valid.legal (h : x.Valid d) :
    Legal (C := arena B) Bundle.BoundedSlopes
      (x.P.g.ports d.src) (x.Q.g.ports d.tgt) d.format d.score x.f :=
  ⟨x.P.bounded, x.Q.bounded, h.scores, h.runs⟩

def Valid.play [Finite I] (h : x.Valid d) : Play B N L :=
  ⟨x.P.g.ports d.src, x.Q.g.ports d.tgt, d.framed, d.charge, x.print,
    ⟨x.P.bounded, x.Q.bounded, (Flex.sites_score _ _).prod
      (h.scores.prod (Flex.sites_score _ _).neg), fun l =>
        (charge_ok d _ _ (h.legal.allowed l)).runs⟩⟩

abbrev Funded (x : Car B L I α β) (D : B.R.Twist) :=
  ∀ l i, Bundle.Budget x.P.obj x.Q.obj (x.f l i).val D

theorem print_budget {D} (h : x.Funded D) (k : ∃ e, 0 ≤ e ∧ D ≤ e) (l i) :
    Bundle.Budget x.P.obj x.Q.obj (x.print l i).val D := by
  let t : Tour B.ground Empty := ⟨Empty.elim, fun {i} => i.elim, 1, zero_le_one, by simp⟩
  exact (x.P.budget x.Q (t := t) (b := 0) (fun j => ⟨h l j, k, fun i => i.elim⟩) i).pays

theorem Valid.integral [Finite I] (h : x.Valid d) (hf : x.Funded 0) :
    h.play.Integral := print_budget hf ⟨0, le_rfl, le_rfl⟩

variable [SlopeTensor B.R] [∀ v : B.ground, v.val.Central] {X : Roster B N}

variable (x)

abbrev spec (p : Nat.Primes) := fun l i => atPlace (post B p) (x.f l i)

abbrev Pg (p : Nat.Primes) := x.P.l (post B p)
abbrev Qg (p : Nat.Primes) := x.Q.l (post B p)

abbrev RunsAt (p : Nat.Primes) (t : α.pos → ℝ) (u : β.pos → ℝ) :=
  ∀ l i, Directed.Runs ((x.Pg p).ports t) ((x.Qg p).ports u) (x.spec p l i)

structure ValidAt (p : Nat.Primes) (d : x.Seat N) : Prop where
  runs : x.RunsAt p d.src d.tgt
  scores : d.format.LocalSum d.score

/-- Tagged local reading (at primes where valid). -/
abbrev localTag [Finite L] [Finite I] (X : Roster B N) (p : Nat.Primes) (i : X.world p)
    (d : x.Seat N) :=
  (X.localD p i).token ((x.Pg p).ports d.src) ((x.Qg p).ports d.tgt) d.framed d.charge
    (fun l j => atPlace (post B p) (x.print l j))

variable {x}

theorem Valid.here (h : x.Valid d) (p) : x.ValidAt p d :=
  ⟨fun l i => (h.runs l i).specialize _, h.scores⟩

theorem Valid.render [Finite L] [Finite I] (h : x.Valid d) (s : Station X) (p i) :
    s.render h.play p i = x.localTag X p i d := rfl

end Car
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.PF.Rail
