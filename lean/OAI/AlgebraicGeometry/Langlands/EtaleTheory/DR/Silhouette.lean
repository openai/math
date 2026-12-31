module

public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.DR.Square
public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.DR.Plot.Capture
public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.DR.Across
import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Forms.Sub

/-! # Restricting forms to a dense open -/

public section

namespace OAI.AlgebraicGeometry.Langlands.EtaleTheory.DR

open CategoryTheory NumberTheory.Langlands.AG Space

variable {K : Type} [CommRing K] {X Y : Spc} {u : X ⟶ spec K}
  {I : Band} {n : ℕ}

namespace Plot

variable (a : Plot X) (b : Plot Y) (u : X ⟶ spec K) (f : Y ⟶ X)

lemma allowed :
    Forms.Allows (a.base u) (b.base (f ≫ u)) (a.ringMap b f) :=
  .of_comm (.id K) _ (DFunLike.congr_fun (a.base_comp b u f).symm)

lemma read_map (x : ((forms I K).val u).X n) :
    read (f ≫ u) b.x (((forms I K).r u f).f n x) =
      Forms.map _ (a.allowed b u f) (read u a.x x) :=
  read_res f rfl a.x b.x _ (a.w b f) x

lemma chart [IsScheme X] (p : X.Pt) :
    ∃ (U : Spc) (_ : Plot U) (i : U ⟶ X), OpenImm i ∧ p ∈ Set.range (ptMap i) := by
  obtain ⟨A,x,h,k⟩ := IsScheme.exists_chart p
  exact ⟨_,⟨A,(affSwitch A).hom⟩,ofPoint x,h, (range_ptMap_ofPoint x).symm ▸ k⟩

end Plot

lemma HasSquare.injective (s : HasSquare u) (a : Plot X) (hx : Reduced X)
    {f : Y ⟶ X} (hf : Etale f) (hd : DenseRange (ptMap f)) (I n) :
    Function.Injective (((forms I K).r u f).f n) := by
  have := a.affine.scheme
  have := hf.representable.scheme
  obtain ⟨_,⟨t⟩⟩ := s
  apply (injective_iff_map_eq_zero _).mpr
  intro x h
  let v : Forms.grade (a.base u) n := ⟨read u a.x x, read_graded ..⟩
  suffices v = 0 from read_inj u a.x ((congrArg Subtype.val this).trans (map_zero _).symm)
  apply ((t.coords a).basis n).repr.injective
  rw [map_zero]
  ext l
  refine a.zero_on_dense hx hd _ ?_
  rintro _ ⟨p,rfl⟩
  obtain ⟨_,b,j,hj,q,rfl⟩ := Plot.chart p
  refine ⟨_,j ≫ f,b,⟨q,ptMap_comp ..⟩,?_⟩
  have e := hj.etale.comp hf
  have z : Forms.mapGrade (a.allowed b u (j ≫ f)) n v = 0 := by
    have c := a.read_map b u (j ≫ f) x
    rw [← Coeff.r_r,h,map_zero,map_zero] at c
    exact Subtype.ext c.symm
  rw [← (t.coords a).map_repr ((t.res e).coords b) (a.allowed b u (j ≫ f)) (t.res_coord _ _ e), z]
  rw [map_zero]
  rfl

end OAI.AlgebraicGeometry.Langlands.EtaleTheory.DR
