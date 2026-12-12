module

public import OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.CurveDetection.CoefficientsEvaluationMaps

/-!
# Target of the product evaluation map
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.CurveDetection

open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems
open Matrix

namespace CoefficientConstruction

open Transport Coefficients

variable {E : IntermediateField ℚ ℂ} [FiniteDimensional ℚ E] {ι : Type} [Finite ι]
  {Y : BoundaryPair E ι}

open _root_.Topology

variable {P : Plain E (Option (J ι))} {b c : ℚ}

variable {D : MobiusBoundary P} {H : SeparatedDivisors Y P b c}

abbrev Tuple (Y : BoundaryPair E ι) (c : ℚ) :=
  (Y.U.Pt × (Clean.line E c).H.Pt) ×
  (LegendreFamily.line E).H.Pt × (LegendreFamily.line E).H.Pt

def hereVal (v : Tuple Y c) := Y.open.coord v.1.1
def freshVal (v : Tuple Y c) := (Clean.line E c).coord v.1.2 ()
def auxVal (v : Tuple Y c) : Bool → ℂ
  | false => (LegendreFamily.line E).coord v.2.1 ()
  | true => (LegendreFamily.line E).coord v.2.2 ()

def stamp (v : Tuple Y c) : ((Option ι ⊕ Unit) ⊕ (Unit ⊕ Unit)) → ℂ :=
  Sum.elim (Sum.elim (Y.open.coord v.1.1) ((Clean.line E c).coord v.1.2))
    (Sum.elim ((LegendreFamily.line E).coord v.2.1) ((LegendreFamily.line E).coord v.2.2))

private lemma sum_open {m n X Z : Type} [TopologicalSpace X] [TopologicalSpace Z]
    {f : X → m → ℂ} {g : Z → n → ℂ} (hf : IsOpenEmbedding f) (hg : IsOpenEmbedding g) :
    IsOpenEmbedding (fun p : X × Z => Sum.elim (f p.1) (g p.2)) :=
  Homeomorph.sumArrowHomeomorphProdArrow.symm.isOpenEmbedding.comp (hf.prodMap hg)

lemma stamp_open : IsOpenEmbedding (stamp (Y := Y) (c := c)) :=
  sum_open (sum_open Y.open.isOpenEmbedding_coord (Clean.line E c).isOpenEmbedding_coord)
    (sum_open (LegendreFamily.line E).isOpenEmbedding_coord (LegendreFamily.line E).isOpenEmbedding_coord)

lemma tuple_ext {v u : Tuple Y c} (a : hereVal v = hereVal u)
    (f : freshVal v = freshVal u) (g : ∀ i, auxVal v i = auxVal u i) : v = u := by
  refine stamp_open.injective (funext ?_)
  rintro ((i|⟨⟩)|⟨⟩|⟨⟩)
  · exact congrFun a i
  · exact f
  · exact g false
  · exact g true

namespace EvaluationMaps

variable (A : EvaluationMaps D H)

def pureOut := A.pure.comp D.letIn
def sideOut (i) := (A.side i).comp D.letIn

def tuple : C(D.out.total.H.Pt, Tuple Y c) :=
  (A.main.pt.prodMk A.pureOut.pt).prodMk
    ((A.sideOut false).pt.prodMk (A.sideOut true).pt)

lemma tuple_here (t) :
    hereVal (A.tuple t) = H.R.W.here (P.coord (D.out.base.pt t) ∘ some) (t D.out.z) :=
  A.main_pt _

lemma tuple_fresh (t) :
    freshVal (A.tuple t) = H.fresh (D.out.base.pt t) (t D.out.z) := by
  change (Clean.line E c).coord (A.pureOut.pt t) () = _
  rw [pureOut,comp_pt,A.pure_pt,D.base_pt,D.z_pt]

lemma sideOut_pt (t i) :
    (LegendreFamily.line E).coord ((A.sideOut i).pt t) () =
      aux i (P.coord (D.out.base.pt t) ∘ some) (t D.out.z) := by
  rw [sideOut,comp_pt,A.side_pt,D.base_pt,D.z_pt]

lemma tuple_aux (t i) :
    auxVal (A.tuple t) i = aux i (P.coord (D.out.base.pt t) ∘ some) (t D.out.z) := by
  cases i
  · exact A.sideOut_pt t false
  · exact A.sideOut_pt t true
