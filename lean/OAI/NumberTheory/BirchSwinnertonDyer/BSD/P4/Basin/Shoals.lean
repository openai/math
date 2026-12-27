module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Seam
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Basin.Optic

/-!
# Raw formal G,L via rim
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits
open Category
namespace BSD.P4.Basin

open SharedCat P3.Stars Shore Rect

variable (B : Basin)
variable {C : Type*} [Category* C] [Abelian C]
variable (J : Air B.R ⥤ C) [J.Additive]
variable {p : Site} {Y Z : Primary} (y : p.Admits Y) (z : p.Admits Z)

private lemma band_dry (X : Wide.Band C) (h : ∀ k l, IsZero (X.B k l)) :
    IsZero X.laur := by
  have e k : IsZero (X.tail k) :=
    (IsZero.iff_id_eq_zero _).mpr (X.tail_ext fun l =>
      (IP.const.map_isZero (h k l)).eq_of_tgt ..)
  exact (IsZero.iff_id_eq_zero _).mpr (X.laurIP_ext fun k => (e k).eq_of_src ..)

lemma dry_l : (B.rim_head p).Dry (B.raw J y).l := by
  intro s hs
  refine (IsZero.iff_id_eq_zero _).mpr (((B.raw J y).lparts s).π_ext fun v => ?_)
  have h : ¬Here B.toContext s.val.face := fun e => hs ((B.rim_iff s).mpr e)
  exact (band_dry (((B.raw J y).bl v).obj s) (fun k l =>
    (B.ash J).map_isZero (B.back.perform_band_zero y h v k l))).eq_of_tgt ..


lemma dry_g : (B.rim_head p).Dry (B.raw J y).g :=
  fun s h => IsZero.of_mono ((B.raw J y).gl.app s) (B.dry_l J y s h)


section
variable {X Y : p.cfg.Plays ⥤ IP C}
variable (F : FaceLimit (X ⋙ Pro.const)) (G : FaceLimit (Y ⋙ Pro.const))
variable (h : (B.rim_head p).Dry X) (i : (B.rim_head p).Dry Y)

@[instance_reducible] def moor :
    FaceLimit ((B.plays p ⋙ X) ⋙ Pro.const) where
  diagram := F.diagram
  proj s := F.proj (B.play p s)
  __ := F.dropDead (B.rim_le p) (fun {a b} e ha hb => (B.rim_head p).low
    (a := ⟨a,ha⟩) (b := ⟨b,B.rim_le p b hb⟩) e hb) (h.post Pro.const)

lemma moor_map (f : X ⟶ Y) :
    formalMap F G f = (B.moor F h).map (B.moor G i)
      (Functor.whiskerRight (Functor.whiskerLeft _ f) Pro.const) := by
  refine NatTrans.ext (funext fun t => (B.moor G i).hom_ext fun s e => ?_)
  exact (formalMap_proj F G f t (B.play p s) e.ge).trans
    ((B.moor F h).map_app_proj (B.moor G i)
      (Functor.whiskerRight (Functor.whiskerLeft _ f) Pro.const) t s e.ge).symm

end


abbrev foamG : FaceLimit (B.rimG J y ⋙ Pro.const) :=
  B.moor (B.raw J y).G (B.dry_g J y)

lemma Ghom_eq (f : Y ⟶ Z) :
    (B.raw J y).Ghom (B.raw J z) (B.rawMap J y z f) =
      (B.foamG J y).map (B.foamG J z) (Functor.whiskerRight (B.rimGMap J y z f) Pro.const) := by
  rw [Valid.Ghom_eq]
  exact B.moor_map (B.raw J y).G (B.raw J z).G (B.dry_g J y) (B.dry_g J z) _

lemma rimG_regular : Regular (B.rimG J y ⋙ Pro.const) B.stars :=
  ((B.raw J y).g_tests.post Pro.const).regular.restrict B.rim_domain (B.rim_le p)
    (fun _ _ => base_valid _)


abbrev foamL : FaceLimit (B.rimL J y ⋙ Pro.const) :=
  B.moor (B.raw J y).L (B.dry_l J y)

lemma Lhom_eq (f : Y ⟶ Z) :
    (B.raw J y).Lhom (B.raw J z) (B.rawMap J y z f) =
      (B.foamL J y).map (B.foamL J z) (Functor.whiskerRight (B.rimLMap J y z f) Pro.const) := by
  rw [Valid.Lhom_eq]
  exact B.moor_map (B.raw J y).L (B.raw J z).L (B.dry_l J y) (B.dry_l J z) _

lemma rimL_regular : Regular (B.rimL J y ⋙ Pro.const) B.stars :=
  ((B.raw J y).l_tests.post Pro.const).regular.restrict B.rim_domain (B.rim_le p)
    (fun _ _ => base_valid _)


lemma GL_eq :
    (B.raw J y).GL = (B.foamG J y).map (B.foamL J y)
      (Functor.whiskerRight (B.rimGL J y) Pro.const) :=
  B.moor_map (B.raw J y).G (B.raw J y).L (B.dry_g J y) (B.dry_l J y) (B.raw J y).gl

end BSD.P4.Basin

end OAI.NumberTheory.BirchSwinnertonDyer
