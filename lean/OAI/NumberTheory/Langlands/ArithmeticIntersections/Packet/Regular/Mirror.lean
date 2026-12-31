module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Regular.Twin
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Regular.Passive
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Regular.Defect

/-!
# A twin comparison at one scale

On a product with a twin, use a gauge quotient on each side.
The `Mirror` uses D in this total product; project it in two
ways by killing the gauge kernel in the second or first factor.
In array shapes, just take matching arrays of D.

`toll` is defect applied to this comparison; `loss` is shortfall.
See `Defect`.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Regular

open Cut Pt

open scoped Pointwise

variable {S : Space}

def hall (P : Palette S) (g : Sym) := P.base ⊗ᵥ g • P.base

structure Mirror (P : Palette S) (g : Sym) (s : Set Wire) where
  bound : Bound P s
  twin : Twin g s
  B : Ivl S
  quotient : B.IsQuot P.base
  supp : Supports s B
  D : Cut S
  has : (hall P g).Has D
  both : Supports (s ∪ g • s) D

namespace Mirror

variable {P : Palette S} {g : Sym} {s : Set Wire} (M : Mirror P g s)

/-- The normalization. -/
def mass : ℝ := M.B.rk

/-- The left target of the projection correspondence. The right
target is its g-image. -/
def left (a : Shape) : Ivl S := P.arr a ⊗ᵥ g • M.B

def lift (a : Shape) : Cut S → Cut S := paint P (g • M.B) a

/-- Arrays of D. -/
def block : Shape → Cut S
 | .one => M.D
 | a ⋈ b => (block a).prod (block b)

def toll (a : Shape) (X : Cut S) := defect g (M.block a) (M.lift a X)

def loss (a : Shape) := shortfall (M.left a) (M.block a)


theorem bare : M.B.Bare := by
  unfold Ivl.Bare
  rw [M.quotient.hi_eq]
  exact M.bound.bare

theorem pass : Passive P (g • M.B) :=
  M.bound.passive (M.bare.smul g) (M.bound.loc.smul g) M.twin.away.symm (M.supp.smul g)

theorem quotient' : (g • M.B).IsQuot (g • P.base) where
  lo_le := (Cut.smul_le_smul g).mpr M.quotient.lo_le
  hi_eq := congrArg (g • ·) M.quotient.hi_eq

theorem left_quotient : (M.left .one).IsQuot (hall P g) :=
  (Ivl.IsQuot.refl _).tensor M.quotient'

theorem right_eq : g • M.left .one = M.B ⊗ᵥ g • P.base := by
  rw [left,arr_one,Ivl.smul_tensor,M.twin.square M.supp,Ivl.tensor_comm]

theorem right_quotient : (g • M.left .one).IsQuot (hall P g) := by
  rw [M.right_eq]
  exact M.quotient.tensor (.refl _)

theorem left_join (a b) : M.left (a ⋈ b) = (M.left a).prod (M.left b) :=
  Ivl.prod_tensor _ _ M.pass.bare

theorem right_hi (a) : (g • M.left a).hi = (M.left a).hi := by
  induction a with
  | one => exact M.right_quotient.hi_eq.trans M.left_quotient.hi_eq.symm
  | join _ _ i j =>
    rw [left_join,Ivl.smul_prod,Ivl.prod_hi,Ivl.prod_hi,i,j]

theorem block_join (a b) : M.block (a ⋈ b) = (M.block a).prod (M.block b) := rfl

theorem block_le (a) : M.block a ≤ (M.left a).hi := by
  induction a with
  | one => exact M.has.2.trans_eq M.left_quotient.hi_eq.symm
  | join _ _ i j =>
    rw [block_join,left_join,Ivl.prod_hi]
    exact prod_mono i j

theorem lift_lo (a) : M.lift a (P.arr a).lo = (M.left a).lo := paint_lo

theorem lift_hi (a) : M.lift a (P.arr a).hi = (M.left a).hi := paint_hi

theorem has_lift {a X} (h : (P.arr a).Has X) :
    (M.left a).Has (M.lift a X) := h.cyl _

private theorem cyl_as_corect {I J B : Ivl S} {X : Cut S} (h : I.Has X)
    (q : B.IsQuot J) : I.cyl B X = I.corect J X B.lo := by
  rw [Ivl.cyl_eq h,q.hi_eq]
  rfl

theorem lift_one {X} (h : P.base.Has X) :
    M.lift .one X = P.base.corect (g • P.base) X (g • M.B.lo) :=
  cyl_as_corect h M.quotient'

theorem twin_lift {X} (h : P.base.Has X) :
    g • M.lift .one X = P.base.corect (g • P.base) M.B.lo (g • X) := by
  rw [M.lift_one h,Cut.smul_corect,M.twin.square M.bound.base,
    M.twin.square M.supp.loK,Ivl.corect_comm]

end Mirror
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Regular
