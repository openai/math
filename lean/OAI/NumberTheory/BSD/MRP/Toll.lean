module
public import OAI.NumberTheory.BSD.MRP.BankOps
public import OAI.NumberTheory.BSD.MRP.BitPair
public import Mathlib.Analysis.Real.Sqrt

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.BSD.MRP
open ShaFiniteness Stage Obj

/-- Displacement costs, for all banks simultaneously. The motivating example
is normalized RMS flag displacement under product action on matched pairs.
Only the costs of units are relevant. -/
structure Toll (C : Stage) (ι : Type) [C.Tensor] where
  /-- Budget for right-local shear. -/
  bit : ℝ
  bit_nonneg : 0 ≤ bit
  cost {B : Bank C ι} : B.End → ℝ
  cost_nonneg {B : Bank C ι} (u : B.End) : 0 ≤ cost u
  cost_mul {B : Bank C ι} {u v : B.End} :
    IsUnit u → IsUnit v → cost (u * v) ≤ cost u + cost v
  cost_inv {B : Bank C ι} {u v : B.End} :
    u * v = 1 → v * u = 1 → cost v = cost u
  cost_push {B B' : Bank C ι} (e : Enlarge B B') {u : B.End} :
    IsUnit u → cost (e.push u) = cost u
  cost_inL {B : Bank C ι} {u : B.EndL} :
    IsUnit u → cost (B.inL u) = 0
  cost_bit {B : Bank C ι} (b : BitPair B.EndL) (x : B.EndR) :
    cost (1 + B.inL b.e * B.inR x) ≤ bit
  /-- Low-rank control. We need this only under a reversibility hypothesis:
  conjugation by some left-local involution inverts the unit. -/
  cost_rank {B : Bank C ι} {u : B.End} {δ : ℝ} {s : B.EndL} :
    IsUnit u → 0 ≤ δ → (u-1).RankLE δ →
    s*s = 1 → (u * B.inL s) * (u * B.inL s) = 1 →
    cost u ≤ 4 * √δ
  /-- Diagonal contraction for upper triangular products.
  Here `v` is block-diagonal; `u` differs just in the upper-right block. -/
  cost_ut {B : Bank C ι} {u v : B.End} {p : B.EndL} :
    IsUnit u → IsUnit v → p*p = p →
    Commute v (B.inL p) →
    u * B.inL p = v * B.inL p →
    (1 - B.inL p) * u = (1 - B.inL p) * v →
    cost v ≤ cost u

variable {C : Stage} {ι : Type} [C.Tensor] [C.TensorVol]

namespace Bank

variable (B : Bank C ι)

/-- Double on the left by a fresh binary coordinate. -/
def double : Bank C ι :=
  B.tensorLeft (C.unit ×ₒ C.unit) (by simp)

def boost : Enlarge B B.double :=
  Enlarge.tensorLeft B (C.unit ×ₒ C.unit) (by simp)

/-- Fresh left-local matrix units. -/
def digitL : BitPair B.double.EndL :=
  (BitPair.copies C.unit).map (.pi fun i => (Slot.left _ (B.left i)).end)

def digit : BitPair B.double.End :=
  B.digitL.map B.double.inL

variable {B}

theorem inL_e : B.double.inL B.digitL.e = B.digit.e := rfl
theorem inL_f : B.double.inL B.digitL.f = B.digit.f := rfl
theorem inL_p : B.double.inL B.digitL.p = B.digit.p := (B.digitL.map_p _).symm
theorem inL_q : B.double.inL B.digitL.q = B.digit.q := (B.digitL.map_q _).symm

/-- Upper triangular unipotent matrix. -/
def End.shear (x : B.End) : B.double.End :=
  1 + B.digit.e * B.boost.push x

end Bank

/-- Shear gauge on endomorphisms. -/
def Toll.gauge (T : Toll C ι) {B : Bank C ι} (x : B.End) : ℝ :=
  T.cost x.shear

end OAI.NumberTheory.BSD.MRP
