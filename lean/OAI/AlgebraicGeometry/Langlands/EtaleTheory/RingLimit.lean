module

public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.RingSpec
public import OAI.NumberTheory.Langlands.AG.InvSystem.AffineLimitDefs
import OAI.NumberTheory.Langlands.AG.InvSystem.Spec
import OAI.NumberTheory.Langlands.AG.AlgebraColim.Algebra
import OAI.NumberTheory.Langlands.AG.Separated

/-! # Absolute spectra as inverse limit -/

@[expose] public section

noncomputable section

namespace OAI.AlgebraicGeometry.Langlands.EtaleTheory.spec

open CategoryTheory CategoryTheory.Limits NumberTheory.Langlands.AG Space

variable {k : Type} [CommRing k]
variable {ι : Type} [Preorder ι]

private def intAlg : CommAlgCat.{0} k ⥤ CommAlgCat.{0} ℤ where
  obj A := .of ℤ A
  map f := CommAlgCat.ofHom f.hom.toRingHom.toIntAlgHom
  map_id _ := rfl
  map_comp _ _ := rfl

def system (A : ι ⥤ CommAlgCat.{0} k) : InvSystem ℤ ι where
  obj i := spec (A.obj i)
  map a := sp (A.map (homOfLE a)).hom.toRingHom
  map_refl i := by rw [show homOfLE (le_refl i) = 𝟙 i from rfl, A.map_id]; rfl
  map_trans a b := by
    rw [← sp_comp, show homOfLE (a.trans b) = homOfLE a ≫ homOfLE b from rfl, A.map_comp]
    rfl

variable {A : ι ⥤ CommAlgCat.{0} k}

def systemProj (c : Cocone A) (i : ι) : spec c.pt ⟶ (system A).obj i :=
  sp (c.ι.app i).hom.toRingHom

private abbrev under (k : Type) [CommRing k] :=
  (commAlgCatEquivUnder (CommRingCat.of k)).functor

lemma limit [Nonempty ι] [IsDirectedOrder ι] {c : Cocone A} (hc : IsColimit c) :
    (system A).IsAffineLimit (systemProj c) where
  toIsLimit := by
    change (InvSystem.spec (A ⋙ intAlg)).IsLimit
      (fun i => Spec.map ((intAlg.mapCocone c).ι.app i))
    have := reflectsColimit_of_reflectsIsomorphisms ((A ⋙ intAlg) ⋙ under ℤ) (Under.forget _)
    let t := isColimitOfPreserves (Under.forget _) (isColimitOfPreserves (under k) hc)
    exact InvSystem.spec_isLimit (isColimitOfReflects (under ℤ)
      (isColimitOfReflects (Under.forget _) t))
  stage i := by
    change QcqsScheme (spec _)
    exact { compact := inferInstance
            quasiSeparated := (QcSepScheme.sep _).quasiSeparated }
  transition _ := affine_spec _

end OAI.AlgebraicGeometry.Langlands.EtaleTheory.spec
