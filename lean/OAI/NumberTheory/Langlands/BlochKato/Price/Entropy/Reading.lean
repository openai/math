module

public import OAI.NumberTheory.Langlands.BlochKato.Price.Entropy.Box
public import OAI.NumberTheory.Langlands.ScalarRing
public import OAI.NumberTheory.Langlands.BlochKato.Price.VenueBasic
public import Mathlib.Topology.UnitInterval

public import OAI.NumberTheory.Langlands.BiproDefs

/-!
# Weighted stacks in a thermal category

We totalize entropy on real weights, extending by positive part.
We will show that the relation defining its value is total and
single-valued.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.BlochKato.Price.Entropy

open scoped Ac

abbrev Scalars (C : Ac.{0}) [Tensor C] := Mor (tUnit C) (tUnit C)

variable {C D : Ac.{0}} [Tensor C] [Tensor D] {I J : Type}
variable {X U : C} {Y : I → C} {V : J → C}

/-- Rows with common source. -/
abbrev Rows (X : C) (Y : I → C) := ∀ i, Mor X (Y i)

/-- Plain stack value (without weights). -/
def height [Finite I] (r : Rank C) (A : Rows X Y) : ℝ :=
  r.val (bipro.lift A)

/-- Multiply an arrow by a scalar. -/
def byScalar {Z : C} (s : Scalars C) (f : Mor X Z) : Mor X Z :=
  tScalar s X ≫ₐ f

def color (A : Rows X Y) (s : I → Scalars C) : Rows X Y :=
  fun i => byScalar (s i) (A i)

def travel (F : TFun C D) (A : Rows X Y) : Rows (F X) (fun i => F (Y i)) :=
  fun i => F.map (A i)

def joint (A : Rows X Y) (B : Rows U V) :
    Rows (X ⊗ₒ U) (fun p : I × J => Y p.1 ⊗ₒ V p.2) :=
  fun p => A p.1 ⊗ₐ B p.2

/-- Compute entropy in any thermal extension with scalars of
specified ranks, using a common scaling factor `c`. -/
inductive Reading [Finite I] (r : Rank C) (A : Rows X Y) (z : I → ℝ) : ℝ → Prop
  | eval {D : Ac.{0}} [Tensor D] {q : Rank D} {F : TFun C D}
      (keep : r.Keeps q F) (s : I → Scalars D)
      {c : ℝ} (hc : 0 ≤ c)
      (prices : ∀ i, c * (q.val (s i) : ℝ) = max (z i) 0) :
      Reading r A z (c * height q (color (travel F A) s))

def entropy [Finite I] (r : Rank C) (A : Rows X Y) (z : I → ℝ) : ℝ :=
  Classical.epsilon (Reading r A z)

/-- Compare to the identity. The order of the two rows here is
`(false, true)`. -/
def probe {Z : C} (f : Mor X Z) : Rows X (duo X Z)
  | false => aid X
  | true => f

def tail (r : Rank C) {Z : C} (f : Mor X Z) (a : ℝ) : ℝ :=
  entropy r (probe f) (duo a 1) - a * (r.dim X : ℝ)

structure Stock (r : Rank C) where
  coin : unitInterval → Scalars C
  value (a) : (r.val (coin a) : ℝ) = (a : ℝ)
  zero : coin 0 = 0
  one : coin 1 = 1
  mul (a b) : coin (a * b) = coin a * coin b

/-- Every small thermal category admits a thermal extension
with a multiplicative scalar system. -/
def Provision : Prop :=
  ∀ {C : Ac.{0}} [Tensor C] (r : Rank C),
    ∃ (D : Ac.{0}) (_inst : Tensor D) (s : Rank D) (F : TFun C D),
      r.Keeps s F ∧ Nonempty (Stock s)

end OAI.NumberTheory.Langlands.BlochKato.Price.Entropy
