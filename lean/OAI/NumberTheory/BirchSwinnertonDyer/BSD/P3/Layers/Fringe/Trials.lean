module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Layers.Focus
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Layers.Fringe.Diamond
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.piComplex.PiParts
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.CRep.Strict


@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits _root_.HomologicalComplex HomologicalComplex _root_.CochainComplex CochainComplex BSD.SharedCat

namespace BSD.P3.Layers

open BSDSpec.Laurent.Layers Replay Cascade Common Raw

variable {K : Type} [Field K] [NumberField K] [Places K]
  {S : Finset Nat.Primes}
  {D : Type 1} [LargeCategory D] [Abelian D]

variable {r : Ref K}
  {W : ModuleCat ℤ ⥤ D} [W.Additive] [PreservesFiniteLimits W] [PreservesFiniteColimits W]
  {pg : Side (eRes S r) D} (e : Route (art S r W) pg)

open _root_.CategoryTheory.Subobject CategoryTheory.Subobject mappingFiber

namespace Fringe

/-! ## The vertical comparisons starting at ordinary cohomology -/

variable (r W) in
def zoneShift (v : SPlace K S) (x : localCat v) (i : ℤ) :
    (((art S r W).zone v).obj x).homology (i+1) ≅ W.obj (x.obj.H i) :=
  zoneIso r W v x (i+1) ≪≫ (W.mapIso (asIso (loopH x.obj.cochains i (i+1) rfl))).symm

variable (r W) in
lemma zoneShift_natural (v : SPlace K S) {x y : localCat v} (f : x ⟶ y) (i : ℤ) :
    homologyMap (((art S r W).zone v).map f) (i+1) ≫ (zoneShift r W v y i).hom =
      (zoneShift r W v x i).hom ≫ W.map (f.hom.H i) := by
  simp only [zoneShift, Iso.trans_hom, Iso.symm_hom, Functor.mapIso_inv, asIso_inv]
  rw [zoneIso_natural_assoc, Category.assoc, ← W.map_comp, ← W.map_comp, loopMap_fac _ i _ rfl,
    Category.assoc, Category.assoc, IsIso.hom_inv_id, Category.comp_id]

def βc (x : EFin K S ℤ) (d : ℤ) :
    W.obj (x.obj.Hc r d) ⟶ (pg.center.obj x).homology d :=
  (centerIso r W x d).inv ≫ homologyMap (e.center.app x) d

def βz (v : SPlace K S) (x : localCat v) (i : ℤ) :
    W.obj (x.obj.H i) ⟶ ((pg.zone v).obj x).homology (i+1) :=
  (zoneShift r W v x i).inv ≫ homologyMap ((e.zone v).app x) (i+1)

lemma hook_β (x : EFin K S ℤ) (v : SPlace K S) (i : ℤ) :
    βz e v ((eRes S r v).obj x) i ≫ homologyMap ((pg.hook v).app x) (i+1) =
      W.map (x.obj.toCompactAt r v i) ≫ βc e x (i+1) := by
  have hv : ((art S r W).hook v).app x ≫ e.center.app x =
      (e.zone v).app _ ≫ (pg.hook v).app x := NatTrans.congr_app (e.hook v) x
  have h : homologyMap (e.center.app x) (i+1) =
      (centerIso r W x (i+1)).hom ≫ βc e x (i+1) :=
    (Iso.hom_inv_id_assoc ..).symm
  have g : loopH ((eRes S r v).obj x).obj.cochains i (i+1) rfl ≫
      homologyMap (((ordinary S r).hook v).app x) (i+1) = x.obj.toCompactAt r v i :=
    corner_homology (x.obj.locMap r) (Broad.here S r ℤ x.obj v) i (i+1) rfl
  simp only [βz, zoneShift, Iso.trans_inv, Iso.symm_inv, Functor.mapIso_hom, asIso_hom,
    Category.assoc]
  erw [← homologyMap_square hv (i+1), h, ← Category.assoc (homologyMap _ _),
    hook_iso, Category.assoc (zoneIso ..).hom, Iso.inv_hom_id_assoc,
    ← W.map_comp_assoc, g]

lemma center_top (x : EFin K S ℤ) (d : ℤ) :
    post (βc e x d) ⊤ = e.centerImage d x := post_top_epi ..

lemma zone_top (v : SPlace K S) (x : localCat v) (i : ℤ) :
    post (βz e v x i) ⊤ = e.zoneImage (i+1) v x := post_top_epi ..

lemma inlet (x : EFin K S ℤ) (v : SPlace K S) (i : ℤ) :
    e.inlet (i+1) x v =
      post (βc e x (i+1)) (imageSubobject (x.obj.toCompactAt r v i)) := by
  erw [← push_top, post_push (hook_β e x v i), zone_top]
  rfl

variable (r) in
def localParts (x : EFin K S ℤ) (i : ℤ) :
    Parts (fun v : SPlace K S ↦ (x.obj.loc r v.val).H i) (x.obj.localH r i) :=
  (piComplex.parts (fun v : SPlace K S ↦ (x.obj.loc r v.val).cochains)).homology i

lemma incoming (x : EFin K S ℤ) (i : ℤ) :
    e.incoming (i+1) x =
      post (βc e x (i+1)) (kernelSubobject (x.obj.fromCompact r (i+1))) := by
  let := Fintype.ofFinite (SPlace K S)
  rw [← exact_image (x.obj.loc_exact₁ r i), ← image_parts (localParts r x i), post_finset_sup]
  exact Finset.sup_congr rfl fun v _ ↦ inlet e x v i

/-! ## Completing embeddings to short exact sequences -/

lemma global_ses {x y : EFin K S ℤ} (f : x ⟶ y) (hf : Function.Injective f.hom) :
    ∃ (z : EFin K S ℤ) (g : y ⟶ z), CRep.StrictSES f.hom g.hom := by
  have ses := f.hom.strictSES_coker hf
  exact ⟨⟨f.hom.coker, f.hom.discrete_coker, y.adm.of_surjective _ ses.surjective⟩,
    ⟨f.hom.cokerπ⟩, ses⟩

lemma local_ses (v : SPlace K S) {x y : localCat v} (f : x ⟶ y)
    (hf : Function.Injective f.hom) :
    ∃ (z : localCat v) (g : y ⟶ z), CRep.StrictSES f.hom g.hom :=
  ⟨⟨f.hom.coker, f.hom.finite_coker, f.hom.discrete_coker⟩,
    ⟨f.hom.cokerπ⟩, f.hom.strictSES_coker hf⟩

/-! ## Arithmetic descriptions of trials (for embeddings) -/

variable {e}

lemma zone_trial (i : ℤ) (h : Focus e (i+1)) (v : SPlace K S)
    {x y : localCat v} (f : x ⟶ y) (hf : Function.Injective f.hom) :
    pg.zoneTrial (i+1) v f = post (βz e v x i) (kernelSubobject (f.hom.H i)) := by
  obtain ⟨z, g, s⟩ := local_ses v f hf
  have p := post_pull (i+1) (e.zone v) ((art_polished S r W).zone v s)
    (h.polished.zone v s) (h.zone_low v z _ (by omega)) (h.zone_top v z)
    (zoneShift_natural r W v f i) ⊥
  rw [post_bot, pull_bot, pull_bot] at p
  exact p

variable (r) in
def candidate {x y : EFin K S ℤ} (d : ℤ) (f : x ⟶ y) : Subobject (x.obj.Hc r d) :=
  (if d = 2 then kernelSubobject (y.obj.fromCompact r d) else ⊥).pull (f.hom.Hc r d)

lemma center_trial {d : ℤ} (h : Focus e d)
    {x y : EFin K S ℤ} (f : x ⟶ y) (hf : Function.Injective f.hom) :
    e.centerTrial d f = post (βc e x d) (candidate r d f) := by
  obtain ⟨z, g, s⟩ := global_ses f hf
  have p (P : Subobject (y.obj.Hc r d)) :
      (post (βc e y d) P).pull (homologyMap (pg.center.map f) d) =
        post (βc e x d) (P.pull (f.hom.Hc r d)) :=
    post_pull d e.center ((art_polished S r W).center s) (h.polished.center s)
      (h.center_low z _ (by omega)) (h.center_top z) (centerIso_natural r W f d) P
  rw [candidate, ← p, Route.centerTrial]
  split
  next hd =>
    subst d
    rw [show (2 : ℤ) = 1+1 from rfl, incoming]
    rfl
  next => rw [post_bot, pull_bot]

end Fringe
end BSD.P3.Layers

end OAI.NumberTheory.BirchSwinnertonDyer
