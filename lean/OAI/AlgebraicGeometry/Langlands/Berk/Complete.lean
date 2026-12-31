module

public import OAI.AlgebraicGeometry.Langlands.Berk.CurvesAPI.CurveAPI
public import OAI.AlgebraicGeometry.Langlands.Berk.Punctured
import OAI.AlgebraicGeometry.Langlands.Berk.Emerge
import OAI.AlgebraicGeometry.Langlands.CFF.Constant
import OAI.AlgebraicGeometry.Langlands.Berk.Simple
import OAI.AlgebraicGeometry.Langlands.Berk.FiniteFiber
import OAI.AlgebraicGeometry.Langlands.Affinoid.Pure
import OAI.AlgebraicGeometry.Langlands.CFF.ModelFrames
import OAI.NumberTheory.Langlands.Study.LineFacts

/-! # Charts by stability -/

@[expose] public section

noncomputable section
open Set Filter Topology

namespace OAI.AlgebraicGeometry.Langlands.Berk

open NumberTheory.Langlands

variable {K L : Type} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
  [IsAlgClosed K] [NormedField L] [NormedAlgebra K L] [CompleteSpace L]
  {B : Type} [NormedCommRing B] [NormedAlgebra K B] [IsUltrametricDist B]
    [CompleteSpace B] [Affinoid K B]
  (p : ℕ) [Fact p.Prime] [CharP K p]

open IntermediateField

omit [CompleteSpace K] [IsAlgClosed K] in
private lemma one_disk (x : Berk (TateAlg (Fin 1) K)) :
    Dense (K⟮x.val K (TateAlg.X 0)⟯ : Set (x.H K)) := by
  let L := K⟮x.val K (TateAlg.X 0)⟯
  let T := L.toSubfield.topologicalClosure
  have val (a) : x.val K a ∈ T := by
    change x.val K a ∈ closure (L : Set _)
    refine TateAlg.denseRange_ofPoly.induction_on a
      (isClosed_closure.preimage (x.continuous_val K)) ?_
    intro p
    apply subset_closure
    change _ ∈ L
    induction p using MvPolynomial.induction_on with
    | C c =>
      change x.val K (TateAlg.ofPoly (algebraMap K _ c)) ∈ L
      rw [AlgHom.commutes,AlgHom.commutes]
      exact L.algebraMap_mem _
    | add _ _ ha hb => rw [map_add,map_add]; exact L.add_mem ha hb
    | mul_X _ i ha =>
      rw [map_mul,map_mul,TateAlg.ofPoly_X,Subsingleton.elim i 0]
      exact L.mul_mem ha (mem_adjoin_simple_self _ _)
  intro y
  refine closure_minimal ?_ isClosed_closure (x.dense_frac K y)
  rintro _ ⟨a,b,-,rfl⟩
  exact T.div_mem (val a) (val b)

variable {k : Type} [Field k] [IsAlgClosed k] [CharP k p] [Algebra k K]

private lemma shine (s : Stability.CurveThm)
    (hr : Stability.Represents k K) (hl : CFF.LocalFinite p k)
    (c : IsCurve B) (x : Berk B) (hx : x ∈ inner K B) :
    Bright K x := by
  by_contra h
  let D : Dimmed K (x.H K) :=
    ⟨AffinoidAlg.of K B,c,x,hx,h,x.val K,x.norm_val K,x.dense_frac K⟩
  let := Algebra.compHom (x.H K) (algebraMap k K)
  have : IsScalarTower k K (x.H K) := IsScalarTower.of_algebraMap_eq' rfl
  have := c.1
  obtain ⟨f,hf,-⟩ := c.pure.normalization K
  let y := map f x
  let := normedAlgebraH f (y := x) (x := y) rfl
  have := towerH f (y := x) (x := y) rfl
  have : FiniteDimensional (y.H K) (x.H K) := finite_mapH f hf (y := x) (x := y) rfl
  rcases s p K (y.H K) (x.H K) k hr _ (one_disk y) with ⟨-,z,-,hz⟩|hz
  · exact D.not_simple (emergence p) (Study.lineFacts _) hz
  · exact CFF.no_const p hl (Study.lineFacts _) D (emergence p) hr hz

theorem punctured_of_stability (s : Stability.CurveThm)
    (hr : Stability.Represents k K) (hl : CFF.LocalFinite p k) :
    PuncturedCurves K :=
  fun c => shine p s hr hl c _

theorem of_stability (s : Stability.CurveThm) : CurvesAPI where
  both {p} _ {k} _ _ _ {K} _ _ _ _ _ hr hl := by
    have := charP_of_injective_algebraMap (algebraMap k K).injective p
    refine ⟨⟨fun c hx => ?_⟩,CFF.frames_of_finite p hl hr⟩
    obtain ⟨d,hm,ha,_⟩ := punctured_of_stability p s hr hl c hx
    exact ⟨d,hm,ha⟩

end OAI.AlgebraicGeometry.Langlands.Berk
