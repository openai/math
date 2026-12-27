module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Synthetic.Table
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Realize
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Build
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.RayData.Pullbacks.RKE
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.RayData.LocalHigh
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.FrameModel
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Seam.Switch
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.RefinesPole.PlaceAtlas
public import OAI.NumberTheory.BirchSwinnertonDyer.Presentation
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Cut.CutDirected

/-!
Realize the projective frames. Morphisms and short exact sequences:
sections extend uniquely from the high region; Čech on charts is exact.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Synthetic
open _root_.CategoryTheory CategoryTheory Limits SharedCat
open scoped SharedCat.Cut

attribute [local instance 2000] Preorder.smallCategory

variable {C : Type*} [Category* C] [Abelian C] {I : Type} [Finite I] [LinearOrder I]

abbrev paths (I : Type) :=
  (RefinesPole.placeAtlas Pole).rays I Seam

structure Seat (V : WideD I ⥤ C) where
  X : Sh I (Divisor I) (Ind C)
  sheaf : (paths I).IsSheaf X
  frame : IsFrame 0 0 FrameRule (RΓ X)
  models : FiniteModels (RΓ X)
  iso : V ⋙ Ind.yoneda ≅ H0wide 0 (RΓ X)

namespace Seat
variable {U V Z : WideD I ⥤ C}
open Functor

lemma nonempty (h : IsProjectiveFrame 0 0 FrameRule U) : Nonempty (Seat U) := by
  obtain ⟨X,s,k⟩ := (h.crSquares.realize Ind.yoneda).exists_sheaf (RefinesPole.placeAtlas Pole)
  refine ⟨⟨X,s,h.frame_realize Ind.yoneda k,fun t => ?_,k.iso.some.symm⟩⟩
  obtain ⟨M,hM,hm⟩ := k.exists_model Ind.yoneda (includePred (· ∈ t))
  exact ⟨M,hM,hm.symm⟩

omit [LinearOrder I] in
lemma high : ∀ᶠ d in (paths I).high, d.Wide :=
  Atlas.wideWith_high _ _

variable (s : Seat U) (t : Seat V) (v : Seat Z)

def sections : U ⋙ Ind.yoneda ≅ includePred (fun d : Divisor I => d.Wide) ⋙ Γ s.X :=
  s.iso ≪≫ isoWhiskerLeft _ (ΓzeroIso _)

def stamp (d : WideD I) : Ind.yoneda.obj (U.obj d) ≅ (Γ s.X).obj d.val := s.sections.app d

def map (a : U ⟶ V) : s.X ⟶ t.X :=
  s.sheaf.lift t.sheaf
    (t.sheaf.toIsWeak.pullbacks.desc high
      (s.sections.inv ≫ whiskerRight a _ ≫ t.sections.hom))

lemma Γmap_app (a : U ⟶ V) {d : Divisor I} (h : d.Wide) :
    (Γmap (s.map t a)).app d =
      (s.stamp ⟨d,h⟩).inv ≫ Ind.yoneda.map (a.app ⟨d,h⟩) ≫
        (t.stamp ⟨d,h⟩).hom := by
  rw [map,s.sheaf.Γmap_lift,t.sheaf.toIsWeak.pullbacks.desc_app high _ h]
  rfl

lemma map_id : s.map s (𝟙 _) = 𝟙 _ := by
  apply s.sheaf.ext_high s.sheaf
  exact high.mono (fun _ h => by rw [s.Γmap_app _ _ h]; simp)

lemma map_comp (a : U ⟶ V) (b : V ⟶ Z) :
    s.map v (a ≫ b) = s.map t a ≫ t.map v b := by
  apply s.sheaf.ext_high v.sheaf
  exact high.mono (fun _ h => by
    rw [s.Γmap_app _ _ h, Γmap_comp, NatTrans.comp_app,NatTrans.comp_app,
      s.Γmap_app _ _ h, t.Γmap_app _ _ h]; simp)

lemma ses {a : U ⟶ V} {b : V ⟶ Z} (k : ∀ d, IsSES (a.app d) (b.app d)) :
    IsSES (RΓmap (s.map t a)) (RΓmap (t.map v b)) := by
  suffices IsSES (s.map t a) (t.map v b) from this.map _
  apply s.sheaf.ses_of_high t.sheaf v.sheaf
  refine high.mono (fun d h => ?_)
  rw [s.Γmap_app _ _ h,t.Γmap_app _ _ h]
  exact ((k ⟨d,h⟩).map Ind.yoneda).of_iso
    (s.stamp _) (t.stamp _) (v.stamp _) (by simp) (by simp)

lemma stamp_hom (d : WideD I) :
    (s.iso.app d).hom ≫ (Γzero s.X d.val).hom = (s.stamp d).hom := rfl

lemma natural (a : U ⟶ V) (d : WideD I) :
    (s.iso.app d).hom ≫ HomologicalComplex.homologyMap ((RΓmap (s.map t a)).app d.val) 0 =
      Ind.yoneda.map (a.app d) ≫ (t.iso.app d).hom := by
  erw [← cancel_mono (Γzero t.X d.val).hom, Category.assoc, Γzero_naturality,
    ← Category.assoc, s.stamp_hom, s.Γmap_app _ _ d.property,
    Iso.hom_inv_id_assoc, Category.assoc, t.stamp_hom]

end Seat
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Synthetic
