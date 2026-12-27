module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.LengthDefs
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Obs
public import Mathlib.Order.Hom.BoundedLattice
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic


@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P7

open SharedCat

universe u

/-- We can carry out length calculations (e.g. with direct sums) in the
ambient category. -/
inductive Rich : ∀ (Z : Type u) [CompleteLattice Z] [MetricSpace Z] [LengthLattice Z], Prop
  | sub (C : Type u) [CategoryTheory.SmallCategory C] [CategoryTheory.Abelian C]
      [Length C] [Length.Complete C] (V : C) : Rich (CategoryTheory.Subobject V)

/-- Lattice data of the incidence domain, register and their tensor product. -/
structure Plane (X : Type u) [CompleteLattice X] [MetricSpace X] [LengthLattice X] where
  Y : Type u
  [latticeY : CompleteLattice Y]
  [metricY : MetricSpace Y]
  [lengthY : LengthLattice Y]
  [completeY : CompleteSpace Y]
  Z : Type u
  [latticeZ : CompleteLattice Z]
  [metricZ : MetricSpace Z]
  [lengthZ : LengthLattice Z]
  [completeZ : CompleteSpace Z]
  topX : size (⊤ : X) = 1
  topY : size (⊤ : Y) = 1
  topZ : size (⊤ : Z) = 1
  cylX : BoundedLatticeHom X Z
  cylY : BoundedLatticeHom Y Z
  independent (x : X) (y : Y) : size (cylX x ⊓ cylY y) = size x * size y
  rich : Rich Z

namespace Plane

attribute [instance] latticeY metricY lengthY completeY latticeZ metricZ lengthZ completeZ

variable {X : Type u} [CompleteLattice X] [MetricSpace X] [LengthLattice X] (P : Plane X)

/-- Test membership in y after reduction modulo x. -/
def block (x : X) (y : P.Y) : P.Z := P.cylX x ⊔ P.cylY y

end Plane

/-- Minimal arena data needed for far transport. Here α is the string space including
the inactive suffix, and n>0 the large scale parameter. -/
structure Arena (X : Type u) [CompleteLattice X] [MetricSpace X] [LengthLattice X]
    (α : Type) (n : ℝ) extends Plane X where
  /-- Upper levels on the register clipped to [-h,h]. -/
  level (h : ℝ) (o : Obs α) (s : ℝ) : Y
  level_antitone (h : ℝ) (o : Obs α) : Antitone (level h o)
  level_int (h : ℝ) (hh : 0 ≤ h) (o : Obs α) :
    ∫ s in -h..h, size (level h o s) = h
  level_error (h : ℝ) (hh : 0 ≤ h) (o p : Obs α) (d : ℕ)
    (h₁ : o.ListBound p d) (h₂ : p.ListBound o d) :
    (∫ s in -h..h, dist (level h o s) (level h p s))
      ≤ 2 * Real.sqrt (Real.log d / Real.log 2 / n)
  action (e : Equiv.Perm α) : Z ≃o Z
  action_size (e : Equiv.Perm α) (z : Z) : size (action e z) = size z
  action_block (e : Equiv.Perm α) (x : X) (h : ℝ) (o : Obs α) (s : ℝ) :
    action e (toPlane.block x (level h o s)) = toPlane.block x (level h (o.comap e) s)

namespace Arena

variable {X : Type u} [CompleteLattice X] [MetricSpace X] [LengthLattice X]
variable {α : Type} {n : ℝ} (A : Arena X α n)

/-- Joint kernel for the block observations at this level. -/
def reading (h : ℝ) {ι : Type*} [Fintype ι] (S : ι → X) (o : ι → Obs α) (s : ℝ) : A.Z :=
  Finset.univ.inf (fun i => A.block (S i) (A.level h (o i) s))

theorem reading_antitone (h : ℝ) {ι : Type*} [Fintype ι] (S : ι → X) (o : ι → Obs α) :
    Antitone (A.reading h S o) := by
  intro s t hst
  exact Finset.inf_mono_fun (fun i _ => sup_le_sup_left
    (OrderHomClass.mono A.cylY <| A.level_antitone _ _ hst) _)

end Arena

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P7
