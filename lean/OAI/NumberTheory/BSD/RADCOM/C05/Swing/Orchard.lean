module

public import OAI.NumberTheory.BSD.RADCOM.C05.EI.Mat

@[expose] public section
noncomputable section

universe uI uL

namespace OAI.NumberTheory.BSD.RADCOM
open Energy

set_option linter.checkUnivs false in
/-- Data of a family of stabilizations. The "terms at stage i" are those U such that
`Fresh i U`. They are closed under lattice operations and remain fresh at any later
stage with the same rank and degree. -/
structure Orchard {B : Blocks} (v : Dims B) where
  Stage : Type uI
  Term : Type uL
  Lane : Type
  [preorder : Preorder Stage]
  [lattice : Lattice Term]
  [boundedOrder : BoundedOrder Term]
  [fintype : Fintype Lane]
  Fresh : Stage → Term → Prop
  r : Stage → Term → ℝ
  d : Stage → Term → Form v
  piece : Set Lane → Term
  w : Lane → ℝ
  g : Lane → Form v

namespace Orchard

attribute [instance] preorder lattice boundedOrder fintype

variable {B : Blocks} {v : Dims B} (O : Orchard v)

/-- The lane grade-mass of term U in the ordering by the given `LinearOrder`. -/
def grade [LinearOrder O.Lane] (m : O.Term → ℝ) (U : O.Term) (a : O.Lane) : ℝ :=
  m (U ⊓ O.piece (Set.Iic a)) - m (U ⊓ O.piece (Set.Iio a))

/-- Availability of terms and setup of lanes. -/
structure Setup : Prop where
  fresh_bot (i) : O.Fresh i ⊥
  fresh_top (i) : O.Fresh i ⊤
  fresh_inf {i U V} : O.Fresh i U → O.Fresh i V → O.Fresh i (U ⊓ V)
  fresh_sup {i U V} : O.Fresh i U → O.Fresh i V → O.Fresh i (U ⊔ V)
  fresh_mono {i j U} : i ≤ j → O.Fresh i U → O.Fresh j U
  fresh_piece (i S) : O.Fresh i (O.piece S)
  piece_empty : O.piece ∅ = ⊥
  piece_univ : O.piece Set.univ = ⊤
  piece_inter (S T) : O.piece (S ∩ T) = O.piece S ⊓ O.piece T
  piece_union (S T) : O.piece (S ∪ T) = O.piece S ⊔ O.piece T
  weight_sum : ∑ a, O.w a = 1
  kappa (b : B) : B.κ b = 1

/-- A family of rank functions with given lane weights. -/
structure Ranks (m : O.Stage → O.Term → ℝ) (w' : O.Lane → ℝ) : Prop where
  r_bot (i) : m i ⊥ = 0
  r_mono (i) : Monotone (m i)
  r_val (i U V) : m i (U ⊓ V) + m i (U ⊔ V) = m i U + m i V
  r_stable {i j U} : i ≤ j → O.Fresh i U → m j U = m i U
  w_pos (a) : 0 < w' a
  r_piece (i a) : m i (O.piece {a}) = w' a

/-- Static properties of the data, available before studying optimization. -/
structure Basic : Prop extends O.Setup, O.Ranks O.r O.w where
  d_bot (i) : O.d i ⊥ = 0
  d_val {i U V} : O.Fresh i U → O.Fresh i V →
    O.d i (U ⊓ V) + O.d i (U ⊔ V) = O.d i U + O.d i V
  d_stable {i j U} : i ≤ j → O.Fresh i U → O.d j U = O.d i U
  d_piece (i a) : O.d i (O.piece {a}) = O.w a • O.g a
  d_le [LinearOrder O.Lane] {i U} : O.Fresh i U →
    O.d i U ≤ ∑ a, O.grade (O.r i) U a • O.g a

end Orchard
end OAI.NumberTheory.BSD.RADCOM
