module
public import OAI.NumberTheory.EllipticRank.Rebase.Spiral

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Square

open NSA Growth HX
set_option synthInstance.maxSize 4096
open ScaleSeq

namespace Params
variable (z : Params)

@[legal] theorem legal_slim : Legal z.Slim := by unfold Slim; legal

/-- Guard interpolating between comparisons through `sharp`. -/
@[internal,trop_unfold] def Near (x y : ℝˢ) := x ≤ y + (Ej 30)⁻¹

/-- Guard for `Pass`. -/
def Hatch (x y : ℝˢ) (A : z.mat) :=
  z.Slim x ∧ z.Slim y ∧ z.OK A ∧ Near (x + z.ht A) y

@[legal] theorem legal_hatch : Legal z.Hatch := by unfold Hatch; legal

/-- Guard for `CheapB`. -/
@[internal,trop_unfold] def ListB (A : z.branch) := z.priceB A ≤ z.ledge
/-- Guard for `Valid`. -/
@[internal,trop_unfold] def Board (m : Mode) := |z.load m.shift| ≤ z.ledge
/-- Guard for `Seat`. -/
@[internal,trop_unfold] def Sit (q : ℕˢ) := |z.load q| ≤ z.ledge

end Params

namespace Plates
variable (z : Plates true) [Rooted z]

theorem near {x y} (h : Params.Near x y) : x ≤ₐ[z.sharp.v] y := by
  rw [Rooted.sharp,Rooted.mid]; trop

theorem hatch_pass {x y A} (h : z.Hatch x y A) : z.Pass x y A :=
  ⟨z.slim_width h.1,z.slim_width h.2.1,h.2.2.1,z.near h.2.2.2⟩
theorem listed {A} (h : z.ListB A) : z.CheapB A := by trop [z.loft_mod]
theorem valid {m} (h : z.Board m) : z.Valid m := by trop [z.loft_mod]
theorem seat {q} (h : z.Sit q) : z.Seat q := by trop [z.loft_mod]

end Plates

open HX.Obj
namespace Span
attribute [local implicit_reducible] sheets
variable {z : Plates true} [Rooted z] (b : Span z)

theorem slim {x} (h : b.sheets.Width x) : z.Slim x := by
  change 0 ≤ x ∧ z.basic.Mod x at h
  trop
theorem width {x} (h : b.sheets.Width x) : z.Width x := z.slim_width (b.slim h)
theorem wide {x} (h : b.sheets.Wide x) : z.Wide x := ⟨b.width h.width,h.2⟩

theorem near {x y} (h : x ≤ₐ[b.sheets.sharp.v] y) : Params.Near x y := by
  change x ≤ₐ[(EjS 54).v] y at h
  trop
theorem near_le {x y} (h : x ≤ₐ[b.sheets.sharp.v] y) : x ≤ₐ[z.sharp.v] y :=
  z.near (b.near h)
theorem near_eq {x y} (h : x =ₐ[b.sheets.sharp.v] y) : x =ₐ[z.sharp.v] y := by
  have := b.near_le (show x ≤ₐ[b.sheets.sharp.v] y by trop)
  have := b.near_le (show y ≤ₐ[b.sheets.sharp.v] x by trop)
  trop

theorem hatch {x y A} (h : b.sheets.Pass x y A) : z.Hatch x y A :=
  ⟨b.slim h.left,b.slim h.right,h.ok,b.near h.covers⟩
theorem pass {x y A} (h : b.sheets.Pass x y A) : z.Pass x y A :=
  z.hatch_pass (b.hatch h)

theorem listB {A} (h : b.sheets.CheapB A) : z.ListB A := by
  change z.basic.Mod (z.priceB A) at h
  trop
theorem cheapB {A} (h : b.sheets.CheapB A) : z.CheapB A := z.listed (b.listB h)
theorem board {m} (h : b.sheets.Valid m) : z.Board m := by
  change z.basic.Mod (z.load m.shift) at h
  trop
theorem valid {m} (h : b.sheets.Valid m) : z.Valid m := z.valid (b.board h)
theorem sit {q} (h : b.sheets.Seat q) : z.Sit q := by
  change z.basic.Mod (z.load q) at h
  trop
theorem seat {q} (h : b.sheets.Seat q) : z.Seat q := z.seat (b.sit h)

end Span

end OAI.NumberTheory.RankCircuits.Square
