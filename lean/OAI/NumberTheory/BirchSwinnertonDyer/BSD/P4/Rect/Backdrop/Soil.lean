module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rect.Pay
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rational
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rect.Backdrop.Laminate
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rect.Spanway
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Dress.Res

/-!
# Scalar residue inputs

`groundZ` is an integral gauge on scalar packet slots;
`plumb` the restriction in AQ. Here all hypotheses and estimates
are pointwise. All formulas require the packet faces to be available.
These statements are used to deduce packet flight laws: after
horizontal splitting the packet is a sum of such scalar slots
tensored with a grading of the constant Lie quotient.
-/

public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rect.Backdrop
open _root_.CategoryTheory CategoryTheory Limits
open Packet
open Log (Proj)

variable {τ υ ξ : ℕ}
variable {C : Context} {p q r : Packet}

theorem here_of_spanway (h : Spanway τ p υ q) (hq : Here C q.face) : Here C p.face :=
  fun _ hx ↦ hq (h.face hx)

variable (D : Backdrop C)

/-- Scalar slot. -/
@[expose, instance_reducible]
noncomputable def groundZ (D : Backdrop C) (τ : ℕ) (p : Packet) : Log.Raw C.R.A :=
  (D.baseFloor τ p).raw

abbrev ground (τ : ℕ) (p : Packet) : QA C := (payQ C).obj (D.groundZ τ p)

theorem groundZ_over (τ : ℕ) (h : Here C p.face) :
    (D.groundZ τ p).over (C.inBlock (D.foot p.face)) := by
  exact (D.base_valid τ h).over

theorem ground_over (τ : ℕ) (h : Here C p.face) :
    (D.ground τ p).over (C.inBlockQ (D.foot p.face)) :=
  fun i j ↦ (C.mem_inBlockQ _).mpr (D.groundZ_over τ h i j)

variable {D} {E G : Backdrop C}

/-- Restriction together with increasing base. -/
@[expose] noncomputable def plumb (_b : D ≤ E) (_h : Spanway τ p υ q) :
    D.ground τ p ⟶ E.ground υ q :=
  (payQ C).map ((D.baseFloor τ p).res (E.baseFloor υ q))

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rect.Backdrop
