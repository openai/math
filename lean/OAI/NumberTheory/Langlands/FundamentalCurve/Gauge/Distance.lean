module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Gauge
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Ideal
public import OAI.NumberTheory.Langlands.TensorSbBasic
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.ArithTensor
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.Fiber
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.ReplicaBasic

/-!
# Effective divisor sequences

Gauge is a positive-rank bundle isogeny (recorded as an actual subobject).
Use representatives throughout, not quotients.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Gauge

open ArithmeticIntersections Arith Filter
open scoped Ac Topology

variable {R S : Arith}

def mass (f : Gauge R) : ℝ := R.deg f.U.quot / f.B.rank

theorem idealOK (I : R.Ideal) :
    0 < R.unit.rank ∧ IsTorsion I.sub.quot := I.pre_good

/-- Tensor two isogenies. -/
def product (f g : Gauge R) : Gauge R where
  B := f.B.tensor g.B
  U := f.U.tensor g.U
  pos := (mul_pos f.pos g.pos).trans_eq
    (R.rank_tensor f.B.gen g.B.gen).symm
  torsion := by
    rw [← (f.B.tensor g.B).fiber_eq_top, Bundle.fiber_tensor,
      (f.B.fiber_eq_top _).mpr f.torsion, (g.B.fiber_eq_top _).mpr g.torsion, Sb.top_tensor_top]

def ofIdeal (I : R.Ideal) : Gauge R where
  B := R.unit
  U := I.sub
  pos := (idealOK I).1
  torsion := (idealOK I).2

/-- Replica distance Δ*. -/
def delta (f g : Gauge R) : ℝ :=
  let x := f.U.tensor (⊤ : Sb g.B.obj)
  let y := (⊤ : Sb f.B.obj).tensor g.U
  (R.deg (x ⊔ y).obj - R.deg (x ⊓ y).obj) / (f.B.rank * g.B.rank)

def Effective (f : ℕ → Gauge R) : Prop :=
  Tendsto (fun p : ℕ × ℕ => delta (f p.1) (f p.2)) atTop (𝓝 0)

def Equivalent (f g : ℕ → Gauge R) : Prop :=
  Tendsto (fun n => delta (f n) (g n)) atTop (𝓝 0)

/-- g is an image of f, allowing isomorphism. -/
def Taken (F : AF R.C S.C) (f : Gauge R) (g : Gauge S) : Prop :=
  ∃ e : IsoA (F f.B.obj) g.B.obj, e.hom.push (F.sub f.U) = g.U

def TakenSeq (F : AF R.C S.C) (f : ℕ → Gauge R) (g : ℕ → Gauge S) : Prop :=
  ∀ n, Taken F (f n) (g n)

def Takes (F : AF R.C S.C) : Prop := ∀ f, ∃ g, Taken F f g

end OAI.NumberTheory.Langlands.FundamentalCurve.Gauge
