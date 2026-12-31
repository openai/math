module

public import OAI.NumberTheory.Langlands.AG.GenericChart
public import OAI.NumberTheory.Langlands.AG.MorphismsAPI
import OAI.NumberTheory.Langlands.AG.DenseGraph
import OAI.NumberTheory.Langlands.AG.FinitePart
import OAI.NumberTheory.Langlands.AG.Preirreducible
import OAI.NumberTheory.Langlands.AG.DimensionExtension
import OAI.NumberTheory.Langlands.AG.DimensionBasic
import OAI.NumberTheory.Langlands.AG.Spectral
import OAI.NumberTheory.Langlands.AG.Finite
import OAI.NumberTheory.Langlands.AG.Smooth
import OAI.NumberTheory.Langlands.AG.IntegralChart
import OAI.NumberTheory.Langlands.AG.AffSpace.Geometry

/-! # A finite étale map between dense opens of a proper scheme and affine space -/

open CategoryTheory

namespace OAI.NumberTheory.Langlands.AG

open Space

variable {k : Type} [CommRing k] [ProperFiniteAPI k]
variable {K : Type} [Field K] [PerfectField K] [Algebra k K]
variable {X : Space k} {x : X ⟶ Spec (CommAlgCat.of k K)}

public lemma affine_part (ht : Proper x) (hr : Reduced X) (hi : IrreducibleSpace X.Pt)
    {d : ℕ} (hd : dim X = d) :
    ∃ (U V : Space k) (u : U ⟶ X)
      (v : V ⟶ AffSpace (Spec (CommAlgCat.of k K)) (Fin d)) (t : U ⟶ V),
      OpenImm u ∧ OpenImm v ∧ Nonempty V.Pt ∧
      FiniteMap t ∧ Etale t ∧ Function.Surjective (ptMap t) ∧
      u ≫ x = t ≫ v ≫ AffSpace.π _ _ := by
  let S := Spec (CommAlgCat.of k K)
  have ha := AffSpace.affine_π S (Fin d)
  have hs := AffSpace.smooth_π S (Fin d)
  have ft : FiniteType (AffSpace.π S (Fin d)) :=
    ⟨hs.locallyFinitePresentation.locallyFiniteType,ha.quasiCompact⟩
  have hK := Field.toIsField K
  have := AffSpace.irreducible S (Fin d)
  have := pt_quasiSober (AffSpace S (Fin d))
  have D : dim (AffSpace S (Fin d)) = d := by
    simpa using (AffSpace.pureDim (K := CommAlgCat.of k K) (Fin d) hK).dim_eq
  obtain ⟨U,u,t,hu,hn,he,e⟩ := generic_chart ht.finiteType hr hi hd
  obtain ⟨Y,i,a,b,-,hY,hb,w,dy,-,sq,rfl⟩ :=
    dense_graph hK ht hr hi ft ha.separated hu hn e
  obtain ⟨V,W,v,l,t,hv,hnv,hl,e',hf,het,hst⟩ :=
    finite_part hK hb ft (by rw [D,dy,hd]) (hu.base sq.flip) hn he
  refine ⟨_,_,_,_,_,hl.comp hu,hv,hnv,hf,het,hst,?_⟩
  rw [Category.assoc, e, ← Category.assoc, ← Category.assoc, e', Category.assoc]

end OAI.NumberTheory.Langlands.AG
