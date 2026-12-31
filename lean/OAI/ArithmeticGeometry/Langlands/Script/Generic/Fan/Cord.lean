module

public import OAI.ArithmeticGeometry.Langlands.Script.Generic.Fan.Knot
public import OAI.ArithmeticGeometry.Langlands.Script.Generic.Plug

/-!
# Arrow family from the compensated kernel
-/

@[expose] public section
noncomputable section

namespace OAI.ArithmeticGeometry.Langlands.Script.Generic

open NumberTheory.Langlands

open ED
open scoped Ac Scalar

variable {C : Ac.{0}} [Scalar C] {X Y Z : C}
variable {R : Type} [CommRing R] [Algebra K0 R]
variable [Division] [TorsionData] {d : Type} [Fintype d]
open Torsion

open Code

variable {K J : Type} {W : Width d}
variable {f : K → Param d → K0} {g : J → Param d → K0}

namespace Fan

variable (F : Fan W f g)

/-- Fixed finite-dimensional coefficient space for all compensations. -/
def cloud := Submodule.span K0 (Set.range F.r)

instance : Module.Finite K0 F.cloud :=
  Module.Finite.span_of_finite K0 (Set.finite_range _)

theorem cloud_le : F.cloud ≤ gamma (W+W) :=
  Submodule.span_le.mpr (Set.range_subset_iff.mpr F.mem_r)

theorem cloud_mem (b) : F.r b ∈ F.cloud :=
  Submodule.subset_span (Set.mem_range_self _)

variable [Fintype K] (r : Rep R Y) (x : Seat d R) (a : K → Mor X Y)

def cord (j : J) (t : Param d) : Mor X Y :=
  ∑ b, F.r b t • (∑ k, a k ≫ₐ r (x.read (W+W) (F.l k j b)))

theorem based_cord (j : J) : Based F.cloud (F.cord r x a j) :=
  Based.sums fun b => Based.leaf (F.cloud_mem b) _

variable [TorsionLaws] [Division.Laws] [Phases] [PhaseLaws] [UnaryLaws] [InfiniteLaws]

theorem cord_single (t : Param d) :
    ∃ u : Rˣ, ∀ j,
      F.cord r x a j t =
        (∑ k, a k ≫ₐ r ((x.translate t).read W (f k))) ≫ₐ
          r (↑u * (x.translate (-t)).read W (g j)) := by
  obtain ⟨u,h⟩ := F.single x t
  exact ⟨u, fun j => by simp only [cord, Rep.contract_base, h, Rep.factor]⟩

theorem cord_knot {e : Type} [Fintype e]
    (z : Seat e R) (T S : Matrix d e P) (t : Param d) :
    ∃ u : Rˣ, ∀ j,
      plug r ((z.push S).translate t) (W+W) (F.cord r (z.push T) a j) =
        (∑ k, a k ≫ₐ r (((z.push (T+S)).translate t).read W (f k))) ≫ₐ
          r (↑u * ((z.push (T-S)).translate (-t)).read W (g j)) := by
  obtain ⟨u,h⟩ := F.knot z T S t
  exact ⟨u, fun j => by
    unfold cord
    simp only [plug_sum, Rep.contract, h, Rep.factor]⟩

end Fan

end OAI.ArithmeticGeometry.Langlands.Script.Generic
