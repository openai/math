module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SoundPlay
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Sound.Scale
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Depth.RankCat

/-!
# Acoustic functors

Finite precision evaluation on arithmetic depth, characterized
by the realized objects and matrices in coordinates.
-/

public section
noncomputable section
universe v u v' u'

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits Filter Topology
open BSD.Depth BSD.SharedCat
open scoped ERankMetric ENNReal
namespace BSD.P4.Sound
open Depth.RankCat

variable {D : Type u'} [Category.{v'} D] [Preadditive D] [RankCat D]
  {C : Type u} [Category.{v} C] [Abelian C] [LengthInf C]
  [HasLimitsOfSize.{0,0} C] [HasColimitsOfSize.{0,0} C]

variable {T : TameSys D} [T.Law] [T.RankComplete] {r : Regime}

structure Acoustic (F : D ⥤ C) (E : RCat T r ⥤ C) where
  listen (X : RCat T r) : tape (X.seq.map F.obj) ≅ E.obj X
  plays {X Y : RCat T r} (f : X ⟶ Y) :
    Plays (X := X.seq.map F.obj) (Y := Y.seq.map F.obj)
      (.of fun i j => F.map (f i j))
      ((listen X).hom ≫ E.map f ≫ (listen Y).inv)

namespace Acoustic

variable {F F' : D ⥤ C} {E E' : RCat T r ⥤ C}

variable (a : Acoustic F E) (b : Acoustic F' E')

@[reassoc] lemma slot {X Y : RCat T r} (f : X ⟶ Y) (i : Y.ι) (j : X.ι) :
    inPin (X.seq.map F.obj) j ≫ (a.listen X).hom ≫ E.map f ≫
    (a.listen Y).inv ≫ outPin (Y.seq.map F.obj) i = F.map (f i j) := by
  simpa only [Category.assoc, Mat.of_apply] using (a.plays f).entry i j

/-- Compatible change in coefficients. -/
@[expose] def Square (u : F ⟶ F') (v : E ⟶ E') : Prop :=
  ∀ X, (a.listen X).hom ≫ v.app X =
    scale (S := X.toShape) (fun i => u.app (X.obj i)) ≫ (b.listen X).hom

/-- Restrict to a stricter regime. -/
@[expose] def down {r' : Regime} (h : r' ≤ r) : Acoustic F (RCat.up T h ⋙ E) where
  listen X := a.listen ((RCat.up T h).obj X)
  plays f := a.plays ((RCat.up T h).map f)

variable {a b} in
lemma Square.down {u : F ⟶ F'} {v : E ⟶ E'} (s : a.Square b u v)
    {r' : Regime} (h : r' ≤ r) :
    (a.down h).Square (b.down h) u (Functor.whiskerLeft _ v) :=
  fun X => s ((RCat.up T h).obj X)

variable [AB5OfSize.{0,0} C]

/-- Change base coefficient evaluation along an isomorphism. -/
@[expose] def pre (e : F' ≅ F) : Acoustic F' E where
  listen X := scaleIso (S := X.toShape) (fun i => e.app (X.obj i)) ≪≫ a.listen X
  plays {X Y} f := by
    constructor
    · simp only [Iso.trans_hom, Iso.trans_inv, scaleIso]
      simpa only [Category.assoc] using! (sane_scale (S := X.toShape)
        (fun i => e.hom.app (X.obj i))).comp (((a.plays f).sane).comp
          (sane_scale (S := Y.toShape) (fun i => e.inv.app (Y.obj i))))
    · intro i j
      simp only [Iso.trans_hom, Iso.trans_inv, scaleIso, Category.assoc, scale_pin,
        pin_scale_assoc, Iso.app_hom, Iso.app_inv]
      rw [a.slot_assoc f i j, ← e.hom.naturality_assoc, Iso.hom_inv_id_app, Category.comp_id]

variable {a b} in
lemma Square.pre {u : F ⟶ F'} {v : E ⟶ E'} (s : a.Square b u v)
    {G G' : D ⥤ C} (e : G ≅ F) (e' : G' ≅ F') (z : G ⟶ G')
    (h : e.hom ≫ u = z ≫ e'.hom) :
    (a.pre e).Square (b.pre e') z v := by
  intro X
  simp only [Acoustic.pre, Iso.trans_hom, scaleIso, Iso.app_hom, Category.assoc]
  rw [s, ← scale_comp_assoc, ← scale_comp_assoc]
  have k (i : X.ι) :
      e.hom.app (X.obj i) ≫ u.app (X.obj i) = z.app (X.obj i) ≫ e'.hom.app (X.obj i) :=
    NatTrans.congr_app h _
  simp_rw [k]

variable [T.AllObj] [T.AllMap]

private abbrev coreIso (X : D) : F.obj X ≅ E.obj ((RCat.core T r).obj X) :=
  lonely (((RCat.core T r).obj X).seq.map F.obj) () ≪≫ a.listen _

/-- Specialize evaluation on cores. -/
def core : F ≅ RCat.core T r ⋙ E :=
  NatIso.ofComponents a.coreIso (by
    intro X Y f
    change F.map f ≫ (a.coreIso Y).hom =
      (a.coreIso X).hom ≫ E.map _
    rw [← cancel_mono (a.coreIso Y).inv, Category.assoc, Iso.hom_inv_id, Category.comp_id]
    erw [coreIso, coreIso, Iso.trans_hom, Iso.trans_inv, Category.assoc, Category.assoc]
    exact (a.slot ((RCat.core T r).map f) () ()).symm)

lemma core_hom (X : D) :
    a.core.hom.app X =
      inPin (((RCat.core T r).obj X).seq.map F.obj) () ≫ (a.listen _).hom := by rfl

variable {a b} in
@[reassoc] lemma Square.core {u : F ⟶ F'} {v : E ⟶ E'} (s : a.Square b u v) (X : D) :
    a.core.hom.app X ≫ v.app ((RCat.core T r).obj X) = u.app X ≫ b.core.hom.app X := by
  erw [core_hom, core_hom, Category.assoc, s, pin_scale_assoc]

lemma core_down {r' : Regime} (h : r' ≤ r) (X : D) :
    (a.down h).core.hom.app X = a.core.hom.app X := by rfl

end Acoustic
end BSD.P4.Sound

end OAI.NumberTheory.BirchSwinnertonDyer
