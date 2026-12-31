module

public import OAI.AlgebraicGeometry.Langlands.Betti.U.Haze
import OAI.AlgebraicGeometry.Langlands.Betti.Chord
import OAI.NumberTheory.Langlands.AG.Noetherian

/-! Landing for analytic form complex, via binary MV. -/

noncomputable section
namespace OAI.AlgebraicGeometry.Langlands.Betti.U

open NumberTheory.Langlands
open EtaleTheory _root_.CategoryTheory AG Space TopologicalSpace

variable {X : Over (spec ℂ)}

abbrev area (X : Over (spec ℂ)) (U : Opens X.left.Pt) :=
  An (Over.mk (inc U ≫ X.hom))

variable {U V : Opens X.left.Pt}

def edge (h : U ≤ V) : area X U → area X V :=
  An.map (op (inc V ≫ X.hom) (sub h))

lemma localEdge (h : U ≤ V) : LocalIso (edge h) :=
  An.localIso_open (open_sub h)

lemma inj (h : U ≤ V) : Function.Injective (edge h) :=
  An.map_injective (open_sub h).mono

lemma ran (h : U ≤ V) (y : area X V) :
    y ∈ Set.range (edge h) ↔ ptMap (inc V) y.pt ∈ U := by
  erw [edge,An.range_map_open]
  · exact mem_sub h _
  exact open_sub h

lemma duo (U V : Opens X.left.Pt) :
    Duet (edge (le_sup_left (a:=U) (b:=V))) (edge le_sup_right)
      (edge inf_le_left) (edge inf_le_right) := by
  refine ⟨localEdge _,localEdge _,localEdge _,localEdge _,inj _,inj _,inj _,inj _,?_,rfl,?_⟩
  · refine Set.eq_univ_of_forall fun y => ?_
    rw [Set.mem_union,ran,ran]
    exact mem_inc y.pt
  · intro x y e
    obtain ⟨z,k,l⟩ := (pb_inf U V).exists_app x.val y.val (congrArg An.val e)
    refine ⟨⟨z,?_⟩,An.ext k,An.ext l⟩
    exact (congrArg ((inc U ≫ X.hom).app) k).trans x.over

public lemma haze_landing [Concrete] (h : SS X) (n : Nice (An X)) (p) :
    Landing (haze p) X.hom := by
  have := h.finiteType.noetherian
  apply landing
  constructor
  · have : IsEmpty (area X ⊥) := ⟨fun x => mem_inc x.pt⟩
    exact Form.void (X:=area X ⊥) p
  · have nice (U : Opens X.left.Pt) : Nice (area X U) := by
      let f : _ ⟶ X := op _ (inc U)
      have o := An.open_embedding (f:=f) (open_inc U)
      have := o.isEmbedding.t2Space
      have := o.isInducing.secondCountableTopology
      exact (An.localIso_open (f:=f) (open_inc U)).nice
    intro U V
    have := nice (U ⊔ V)
    exact (duo U V).mv p

end OAI.AlgebraicGeometry.Langlands.Betti.U
