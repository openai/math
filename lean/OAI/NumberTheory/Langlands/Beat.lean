module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Raise.Vertical
public import OAI.NumberTheory.Langlands.ED.Score
public import OAI.NumberTheory.Langlands.MeanRide
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.BundleMap
import OAI.NumberTheory.Langlands.AF

/-!
# The input to a tour

For a filter l on I (later: nonprincipal ultrafilter), an ambient
height, and a source Hilbert space V. Use varying isometric embeddings
J_i of V into the ambient height. For Bessel these will involve
a varying time drift; for fixed renewal, they will be constant.
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.ED

open ArithmeticIntersections Arith

variable [Division]
variable {d : Type} [Fintype d]

/-- Post-compose agrees with relations on graphs. -/
theorem Diagram.post_graph {R S : Arith} (A : Diagram d R.B) (f : AddMap R S) :
    A.graph.post f = (A.post f.bundleAF).graph := by
  unfold RelDiagram.post graph
  refine congrArg (RelDiagram.mk _) ?_
  funext W V a
  exact (f.g.relMap_asRel _).trans (congrArg Mor.asRel (f.bundle_map _ _ _).symm)

end OAI.NumberTheory.Langlands.ED

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Renewal

open ArithmeticIntersections Arith ED Filter Topology

variable [Division]
variable {d : Type} [Fintype d]

section

variable {I : Type} {R : Arith} {s : Scalar R}
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
variable {J : I → V →ₗᵢ[ℂ] s.H}

/-- Converges in the J-frame. -/
def Tracks (l : Filter I) (J : I → V →ₗᵢ[ℂ] s.H)
    (a : I → s.H) (x : V) : Prop :=
  ∃ u : I → V, Tendsto u l (𝓝 x) ∧ ∀ i, a i = J i (u i)

/-- Actual diagrams track v and concentrate at r. -/
structure Echo (l : Filter I) (s : Scalar R) (J : I → V →ₗᵢ[ℂ] s.H)
    (A : I → Diagram d R.B) (v : (d → ℂ) → V) (r : Width d → ℝ) : Prop where
  horizontal (i) : s.Horizontal (A i)
  peaks (W) : Peaks (R := R) l (fun i => A i W) (fun _ => r W)
  tracks (x) : Tracks l J (fun i => s.vec (A i) x) (v x)

/-- Expressed as graphs. -/
def Sounds (l : Filter I) (s : Scalar R) (J : I → V →ₗᵢ[ℂ] s.H)
    (X : I → RelDiagram d R) (v : (d → ℂ) → V) (r : Width d → ℝ) : Prop :=
  ∃ A : I → Diagram d R.B, X = (fun i => (A i).graph) ∧ Echo l s J A v r

end

variable {G : Type} [Group G] [TopologicalSpace G] {I : Type} {R : Arith} [R.NeutralTensor]
variable {P : PrimePlaces R} {m : PrimeMotion P G} {close : Bool}

/-- Input to generate a tour. -/
structure Beat (l : Filter I) (s : Scalar R)
    (V : HilbRep (TimeGroup G)) (J : I → V →ₗᵢ[ℂ] s.H)
    (v : (d → ℂ) →ₗ[ℂ] V) (D : Raise I m close d) : Prop where
  shift : D.r = score v
  twist : Sounds l s J D.twist v D.r
  moved {z t} : Tendsto z l (𝓝 t) →
    Sounds l s J (D.moved z) (V.ride t ∘ v) (fun W => t.scale * D.r W)

end OAI.NumberTheory.Langlands.FundamentalCurve.Renewal
