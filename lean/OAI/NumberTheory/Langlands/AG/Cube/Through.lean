module

public import OAI.NumberTheory.Langlands.AG.Cube.Modification
import OAI.NumberTheory.Langlands.AG.DenseImage
import OAI.NumberTheory.Langlands.AG.IntegralChart
import OAI.NumberTheory.Langlands.AG.MorphismsClosed

/-! # A cubical witness passing through a field-valued point -/

open CategoryTheory

namespace OAI.NumberTheory.Langlands.AG.Cube

open Space

variable {k : Type} [CommRing k] [LynFacts]
variable {X B : Space k}

public lemma cubical {f : X ⟶ B} {n : ℕ} {i : X ⟶ Cube n B} (hi : Immersion i)
    (e : i ≫ π n B = f) (hf : Proper f) : Cubical f := by
  have hp : Proper i := .of_comp (e.symm ▸ hf) (proper n B).separated
  exact ⟨n,i,hi.closedImm hp.universallyClosed.isClosed_range,e⟩

public lemma through (hB : IsAffine B) {f : X ⟶ B} (hf : Proper f) {K : CommAlgCat.{0} k}
    (hK : IsField K) (x : X K) :
    ∃ (Y : Space k) (r : Y ⟶ X) (y : Y K), Cubical r ∧ Cubical (r ≫ f) ∧ r.app y = x := by
  let : Field K := hK.toField
  have : Nonempty (Spec K).Pt := (ptSpec K).surjective.nonempty
  have : Subsingleton (Spec K).Pt := (ptSpec K).injective.subsingleton
  have : IrreducibleSpace (Spec K).Pt := { toNonempty := inferInstance }
  have := hB.scheme
  have := hf.finiteType.representable.scheme
  obtain ⟨Z,s,l,e,hd,hr,hl⟩ := exists_dense_image (reduced_spec K) (ofPoint x)
  have hz := irreducible_denseRange hd
  have hp := hl.finiteMap.proper.comp hf
  obtain ⟨Y,a,-,-,ha,-,⟨U,j,i,hj,hjd,sq⟩,⟨n,t,ht,et⟩,_,_,hv,ev⟩ :=
    modification hB hr hz hp.finiteType hp.separated
  have eia : i ≫ a = j := sq.w
  obtain ⟨_,hu,p,rfl⟩ := Dense.inter_open_nonempty hd _ hj.isOpen
    (@Set.range_nonempty _ _ hjd.nonempty _)
  obtain ⟨b,hb⟩ := hj.exists_lift s (by rintro _ ⟨q,rfl⟩; rwa [Subsingleton.elim q p])
  refine ⟨Y,a ≫ l,(b ≫ i).app (𝟙 _),
    ⟨n,t ≫ map n l,ht.comp (hl.base (pullback n l).flip),
      by rw [Category.assoc, map_π, ← Category.assoc, et]⟩,
    ?_, ?_⟩
  · rw [Category.assoc]
    exact cubical hv ev (ha.comp hp)
  · have he : (b ≫ i) ≫ a ≫ l = ofPoint x := by
      rw [Category.assoc, ← Category.assoc i, eia, ← Category.assoc, hb, e]
    exact (congrArg (fun g => g.app (𝟙 _)) he).trans (map_id ..)

end OAI.NumberTheory.Langlands.AG.Cube
