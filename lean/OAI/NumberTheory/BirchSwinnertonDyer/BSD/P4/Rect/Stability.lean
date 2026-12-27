module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rect.Valid.Middle
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rect.FullSteady
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rect.Valid.BandBounds
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.FaceBig.FaceBig
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Tail.RootStrict.Laurent
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.FaceBaseChange
import OAI.NumberTheory.BirchSwinnertonDyer.MapExact


@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rect

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits Category Opposite
open SharedCat P3.Stars

attribute [local instance_reducible] Tunnel.id
  IP.const PIP.const PIP.ofPro

universe v

variable {p : Cfg} {C : Type*} [Category.{v} C] [Abelian C]
  {X : Raw p C}

attribute [local instance] Abelian.hasFiniteBiproducts

namespace Comp

open _root_.HomologicalComplex HomologicalComplex

variable {A B : Type*} [Category* A] [Category* B] [Abelian A] [Abelian B]
  {F G : A ⥤ B} (τ : F ⟶ G)
  [F.Additive] [G.Additive] [PreservesFiniteLimits F] [PreservesFiniteLimits G]
  [PreservesFiniteColimits F] [PreservesFiniteColimits G]

lemma iso_coH (J) (n) (S : Finset ℝ ⥤ A) (h : ∀ i, IsIso (τ.app (S.obj i))) :
    IsIso (τ.app ((coH J n).obj S)) := by
  have : IsIso (Functor.whiskerLeft S τ) :=
    have : ∀ i, IsIso ((Functor.whiskerLeft S τ).app i) := h
    NatIso.isIso_of_isIso_app _
  change IsIso (τ.app (((faceCochain 0 J).obj S).homology n))
  -- as in Tail.BandDup
  refine @IsIso.of_isIso_comp_right _ _ _ _ _ _
    (((faceCochain 0 J).obj S).mapHomologyIso G n).inv _ ?_
  rw [mapHomologyIso_inv_naturality_natTrans]
  refine @IsIso.of_isIso_comp_right _ _ _ _ _ _ (homologyMap (faceCochain.post 0 J G S).hom n) _ ?_
  rw [assoc, ← homologyMap_comp, faceCochain.post_natTrans, homologyMap_comp]
  infer_instance

lemma iso_five {X Y Z W V : A}
    {f : X ⟶ Y} {g : Y ⟶ Z} {k : Z ⟶ W} {l : W ⟶ V}
    (e₁ : ExactPair f g) (e₂ : ExactPair g k) (e₃ : ExactPair k l)
    (hx : IsIso (τ.app X)) (hy : IsIso (τ.app Y))
    (hw : IsIso (τ.app W)) (hv : IsIso (τ.app V)) :
    IsIso (τ.app Z) :=
  (e₁.map F).five (e₂.map F) (e₃.map F) (e₁.map G) (e₂.map G) (e₃.map G)
    _ _ _ _ _ (τ.naturality _).symm (τ.naturality _).symm
    (τ.naturality _).symm (τ.naturality _).symm inferInstance hy hw inferInstance

abbrev inn (C : Type*) [Category.{v} C] [Abelian C] :=
  Pro.mapNatTrans (Ind.mapNatTrans (Pro.dup (C := C)))

lemma inn_iso (Y : C) : IsIso ((inn C).app (PIP.const.obj Y)) :=
  (iso_pro (Ind.mapNatTrans Pro.dup)).mpr ((iso_ind _).mpr inferInstance)

lemma constant (Y : PIP C) (o : Pro.const.essImage Y)
    (m : IsIso ((middle C).app Y)) (n : IsIso ((inn C).app Y)) :
    PIP.const.essImage Y := by
  obtain ⟨Z,⟨e⟩⟩ := o
  obtain ⟨W,⟨d⟩⟩ := (Ind.isIso_dup_iff Z).mp <|
    (iso_pro _).mp (((middle C).isIso_app_iff_of_iso e).mpr m)
  let u := Pro.const.mapIso d ≪≫ e

  obtain ⟨A,⟨v⟩⟩ := (Pro.isIso_dup_iff W).mp <|
    (iso_ind _).mp ((iso_pro _).mp (((inn C).isIso_app_iff_of_iso u).mpr n))
  exact ⟨A, ⟨PIP.ofPro.mapIso v ≪≫ u⟩⟩

end Comp

namespace Valid
open _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rect.Comp
variable (x : Valid X) {r : Rate p} {J : Finset ℝ}

lemma inner_G (i) : IsIso ((inn C).app (x.G.diagram.obj i)) :=
  iso_face _ x.G (fun s ↦ (iso_pro (Ind.mapNatTrans Pro.dup)).mpr <|
    iso_colimit _ (x.gColimit s) fun a ↦
      iso_colimit _ (x.gcColimit s a) fun _ ↦ (iso_ind _).mpr inferInstance) i

open scoped QuickProLimit in
lemma inner_Pc [fl : Flooring p] {i} (d : Tableau p i) : IsIso ((inn C).app (x.Pc d)) := by
  refine iso_bin _ (.std (x.Early d) (x.wE d.s d.y)) ?_
    (iso_limit _ (limit.isLimit (x.bE d.s d.y)) fun j ↦
      (iso_pro (Ind.mapNatTrans Pro.dup)).mpr <|
        iso_colimit (c := (x.panel (p.hand j)).E.cocone d.y) _ ((x.panel _).eColim d.y)
          fun _ ↦ (iso_ind _).mpr inferInstance)
  obtain ⟨A, ⟨e⟩⟩ := x.Early_const d
  exact ((inn C).isIso_app_iff_of_iso e).mp (inn_iso A)

lemma inner_R [fl : Flooring p] (i) : IsIso ((inn C).app (x.R.obj i)) :=
  iso_limit _ (x.pc_reel i).isLimit x.inner_Pc

lemma inner_Lv (h : StableOn X r ↑J) (n : ℤ) (hn : n + 2 ≤ J.card) (v) :
    IsIso ((inn C).app ((coH J n).obj (x.Lv v).diagram)) := by
  let l := p.patch_ok J
  have t := (x.lv_tests v).post Pro.const
  let H := FaceLimit.chosen (p.patch_stage J).domain (t.stable h).regular.subdiv
  have := block_isoH (x.Lv v) J H t.toSubdivision (le_refl (J : Set ℝ)) n
  let e := asIso ((coH J n).map ((x.Lv v).reduceHom l H))
  exact ((inn C).isIso_app_iff_of_iso e).mpr <|
    Tail.RootStrict.isIso_dup (x.bl_basic v l)
      (x.bl_insert v l h (fun _ ↦ p.patch_axes J))
      (x.bl_speed v l) (p.patch_stage J) J le_rfl H 0 n (by omega)

attribute [local instance] coH_additive

lemma inner_L (h : StableOn X r ↑J) (n : ℤ) (hn : n + 2 ≤ J.card) :
    IsIso ((inn C).app ((coH J n).obj x.L.diagram)) :=
  iso_parts _ (x.LParts.map (coH J n)) (x.inner_Lv h n hn)

variable [fl : Flooring p]

lemma inner_V (h : StableOn X r ↑J) (n : ℤ) (hn : n + 3 ≤ J.card) :
    IsIso ((inn C).app ((coH J n).obj x.V)) := by
  have bin (m : ℤ) (hm : m + 2 ≤ J.card) :
      IsIso ((inn C).app ((coH J m).obj x.lr.pt)) :=
    iso_bin _ (x.lr.image (coH J m)) (x.inner_L h m hm)
      (iso_coH _ J m x.R x.inner_R)
  let e := co_ses (x.V_ses x.lr) J
  exact iso_five _ (e.exact₂ n) (e.exact₃ n) (e.exact₁ n)
    (iso_coH _ J n _ x.inner_G) (bin n (by omega))
    (iso_coH _ J (n+1) _ x.inner_G) (bin _ (by omega))

lemma V_steady {I : Finset ℝ} (h : StableOn X r ↑J) (l : I ⊆ J)
    (n : ℤ) (hn : max 1 n + 3 ≤ I.card) :
    Steady l n x.V := by
  have bin (m : ℤ) (hm : m + 2 ≤ I.card) : Steady l m x.lr.pt :=
    steady_bin x.lr (star_steady x.L x.l_tests h l m hm) (x.R_steady h l (by omega) hm)
  exact steady_right (x.V_ses x.lr) n
    (star_steady x.G x.g_tests h l _ (by omega)) (bin n (by omega))
    (star_steady x.G x.g_tests h l _ (by omega)) (bin _ (by omega))

lemma V_const_impl (i : Finset ℝ) (h : StableOn X r i)
    (n : ℤ) (hn : max 1 n + 3 ≤ i.card) :
    PIP.const.essImage ((FaceBig.co i x.V).homology n) :=
  constant ((coH i n).obj x.V) (x.V_steady h le_rfl n hn).const
    (iso_coH _ i n _ x.middle_V) (x.inner_V h n (by omega))

lemma V_quasi_impl (i j : Finset ℝ) (h : StableOn X r i)
    (k : (j : Set ℝ) ⊆ i) (n : ℤ) (hn : max 1 n + 3 ≤ j.card) :
    QuasiIsoAt (FaceBig.res x.V k) n :=
  (quasiIsoAt_iff_isIso_homologyMap _ _).mpr
    (x.V_steady h (Finset.coe_subset.mp k) n hn).iso

end Valid
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rect
