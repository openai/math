module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Layers.Tables
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Layers.InvertLoop
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.CompactSES
public import OAI.NumberTheory.BirchSwinnertonDyer.CochainComplex.mappingFiber.Functor
public import OAI.NumberTheory.BirchSwinnertonDyer.MapIso
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Prism
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Gal

/-!
# Looking down the back arrows

At the arithmetic end of the stage take the compact cochains and local
loops on the ambient model; pass to ordinary along restriction; center
comparison and zone comparisons to the wire of ordinary H.

`Focus`: input from a rectangular calculation. A back together with
a comparison, low comparison through d (isos below, mono at d);
the back additively exact in coefficients.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits _root_.HomologicalComplex HomologicalComplex _root_.CochainComplex CochainComplex BSD.SharedCat
namespace BSD.P3.Layers

open mappingFiber

section Corner

/-! ## The corner arrow from a loop to a fiber -/
open scoped ZeroObject

variable {C D : Type*} [Category* C] [Category* D] [Abelian C] [Abelian D]

section

variable {X Y Z X' Y' Z' : CochainComplex C ℤ}
  (φ : X ⟶ Y) (k : Z ⟶ Y)

abbrev corner : loop Z ⟶ mappingFiber φ :=
  loopMap k ≫ ι φ

@[reassoc]
lemma corner_fst (i : ℤ) :
    (corner φ k).f i ≫ fst φ i = 0 := by simp [corner]

@[reassoc]
lemma corner_snd (i j : ℤ) (hji : j + 1 = i) :
    (corner φ k).f i ≫ snd φ i j hji = snd _ i j hji ≫ k.f j := by simp [corner, loopMap]

lemma corner_eq :
    corner φ k = mappingFiber.map _ _ 0 k (by simp) := by
  simp [corner, loopMap, ι, ← mappingFiber.map_comp]

lemma corner_natural (φ' : X' ⟶ Y') (k' : Z' ⟶ Y')
    (a : X ⟶ X') (b : Y ⟶ Y') (c : Z ⟶ Z')
    (h : a ≫ φ' = φ ≫ b) (w : c ≫ k' = k ≫ b) :
    loopMap c ≫ corner φ' k' = corner φ k ≫ mappingFiber.map φ φ' a b h := by
  simp only [corner_eq, loopMap, ← mappingFiber.map_comp, Category.id_comp, zero_comp, w]

lemma loopMap_fac (f : X ⟶ Y) (i j : ℤ) (h : i + 1 = j) :
    homologyMap (loopMap f) j = inv (loopH X i j h) ≫ homologyMap f i ≫ loopH Y i j h := by
  rw [loopH_natural, IsIso.inv_hom_id_assoc]

lemma corner_homology (i j : ℤ) (h : i + 1 = j) :
    loopH Z i j h ≫ homologyMap (corner φ k) j = homologyMap k i ≫ δ' φ i j h := by
  rw [corner, homologyMap_comp, δ', loopH_natural_assoc]

lemma fiber_zero_term (i : ℤ) (hX : IsZero (X.X i)) (hY : IsZero (Y.X (i-1))) :
    IsZero ((mappingFiber φ).X i) :=
  IsZero.iff_id_eq_zero _ |>.mpr (mappingFiber.hom_ext φ (i-1) (sub_add_cancel ..)
    (hX.eq_of_tgt ..) (hY.eq_of_tgt ..))

lemma loop_zero_term (i : ℤ) (h : IsZero (Y.X (i-1))) :
    IsZero ((loop Y).X i) :=
  fiber_zero_term _ i ((eval _ _ i).map_isZero (Limits.isZero_zero _)) h

end

/-! ## Transport of loops -/

variable (W : C ⥤ D) [W.Additive] {X Y : CochainComplex C ℤ} {X' Y' : CochainComplex D ℤ}

def loopOver (b : (W.mapHomologicalComplex _).obj Y ⟶ Y') :
    (W.mapHomologicalComplex _).obj (loop Y) ⟶ loop Y' :=
  mapOver W _ _ 0 b (by simp)

instance (b : (W.mapHomologicalComplex _).obj Y ⟶ Y') [IsIso b] : IsIso (loopOver W b) := by
  unfold loopOver
  have : IsIso (0 : (W.mapHomologicalComplex (ComplexShape.up ℤ)).obj 0 ⟶ 0) :=
    IsZero.isIso ((W.mapHomologicalComplex _).map_isZero (Limits.isZero_zero _))
      (Limits.isZero_zero _) _
  infer_instance

@[reassoc]
lemma loopOver_snd (b : (W.mapHomologicalComplex _).obj Y ⟶ Y')
    (i j : ℤ) (hji : j + 1 = i) :
    (loopOver W b).f i ≫ snd _ i j hji = W.map (snd _ i j hji) ≫ b.f j := by
  rw [loopOver, mapOver_f_snd]

lemma loopOver_natural (φ : X ⟶ Y) (φ' : X' ⟶ Y')
    (a : (W.mapHomologicalComplex _).obj X ⟶ X')
    (b : (W.mapHomologicalComplex _).obj Y ⟶ Y')
    (w : (W.mapHomologicalComplex _).map φ ≫ b = a ≫ φ') :
    (W.mapHomologicalComplex _).map (loopMap φ) ≫ loopOver W b =
      loopOver W a ≫ loopMap φ' := by
  simp only [loopOver, loopMap, map_mapOver, mapOver_map, w, comp_zero, zero_comp]

lemma loopOver_fac (b : (W.mapHomologicalComplex _).obj Y ⟶ Y') :
    loopOver W b = loopOver W (𝟙 _) ≫ loopMap b := by
  simp only [loopOver, loopMap, mapOver_map, zero_comp, Category.id_comp]

lemma loopOver_mono (b : (W.mapHomologicalComplex _).obj Y ⟶ Y')
    (i j : ℤ) (h : i + 1 = j) (hb : Mono (homologyMap b i)) :
    Mono (homologyMap (loopOver W b) j) := by
  rw [loopOver_fac, homologyMap_comp, loopMap_fac b i j h]
  infer_instance

lemma loopOver_iso (b : (W.mapHomologicalComplex _).obj Y ⟶ Y')
    (i j : ℤ) (h : i + 1 = j) (hb : IsIso (homologyMap b i)) :
    IsIso (homologyMap (loopOver W b) j) := by
  rw [loopOver_fac, homologyMap_comp, loopMap_fac b i j h]
  infer_instance

lemma corner_over {Z : CochainComplex C ℤ} {Z' : CochainComplex D ℤ}
    (φ : X ⟶ Y) (k : Z ⟶ Y) (φ' : X' ⟶ Y') (k' : Z' ⟶ Y')
    (a : (W.mapHomologicalComplex _).obj X ⟶ X')
    (b : (W.mapHomologicalComplex _).obj Y ⟶ Y')
    (c : (W.mapHomologicalComplex _).obj Z ⟶ Z')
    (h : a ≫ φ' = (W.mapHomologicalComplex _).map φ ≫ b)
    (w : (W.mapHomologicalComplex _).map k ≫ b = c ≫ k') :
    (W.mapHomologicalComplex _).map (corner φ k) ≫ mapOver W φ φ' a b h =
      loopOver W c ≫ corner φ' k' := by
  simp only [corner_eq, loopOver, map_mapOver, mapOver_map, Functor.map_zero, zero_comp, w]

end Corner

/-! ## The arithmetic back -/

open BSDSpec.Laurent.Layers Replay Cascade Common Raw
open BSDSpec.Laurent.Impact

variable {K : Type} [Field K] [NumberField K] [Places K]
  {S : Finset Nat.Primes}

variable {D : Type 1} [LargeCategory D] [Abelian D]

variable (S) (r : Ref K)

/-- Restrict to a full subcategory. Spelled out for performance
(fewer projections when comparing cochain columns). -/
abbrev select {A B : Type*} [Category* A] [Category* B] (P : ObjectProperty A)
    (F : A ⥤ B) : P.FullSubcategory ⥤ B where
  obj x := F.obj x.obj
  map f := F.map f.hom
  map_id _ := F.map_id _
  map_comp _ _ := F.map_comp _ _

instance {A B : Type*} [Category* A] [Category* B] [Preadditive A] [Preadditive B]
    (P : ObjectProperty A) (F : A ⥤ B) [F.Additive] : (select P F).Additive :=
  (inferInstance : (P.ι ⋙ F).Additive)

namespace Broad

variable (R : Type) [CommRing R]

abbrev loc (v : SPlace K S) := CRep.resFunctor (R := R) (GalS.loc S r v.val)

abbrev here (x : CRep R (GalS K S)) (v : SPlace K S) :=
  piComplex.ι (fun w : SPlace K S ↦ (x.loc r w).cochains) v

abbrev ambientHere (x : CRep R (GalS K S)) (v : SPlace K S) :=
  piComplex.ι (fun w : SPlace K S ↦ (x.loc r w).ambient (r.loc w)) v

def ordinary : Side (loc S r R) (ModuleCat R) where
  center := CRep.compactFunctor R S r
  zone _ := CRep.cochainsFunctor R _ ⋙ loops _
  hook v := {
    app := fun x ↦ corner (x.locMap r) (here S r R x v)
    naturality := fun x y f ↦
      corner_natural (x.locMap r) (here S r R x v) (y.locMap r) (here S r R y v)
        f.cochains (f.localCochains r) (f.loc r v).cochains
        (CRep.locMap_naturality r f)
        (piComplex.ι_map (fun v : SPlace K S ↦ (f.loc r v).cochains) v).symm }

def ambient : Side (loc S r R) (ModuleCat R) where
  center := CRep.ambientCompactFunctor R S r
  zone v := CRep.ambientFunctor R (r.loc v) ⋙ loops _
  hook v := {
    app := fun x ↦ corner (x.ambientLocMap r) (ambientHere S r R x v)
    naturality := fun x y f ↦
      corner_natural (x.ambientLocMap r) (ambientHere S r R x v)
        (y.ambientLocMap r) (ambientHere S r R y v)
        f.homogeneous (f.ambientLocal r) ((f.loc r v).ambient (r.loc v))
        (CRep.ambientLocMap_naturality r f)
        (piComplex.ι_map
          (fun v : SPlace K S ↦ (f.loc r v).ambient (r.loc v)) v).symm }

def resRoute : Route (ambient S r R) (ordinary S r R) where
  center := {
    app := fun x ↦ x.ambientCompactRes r
    naturality := fun _ _ f ↦ CRep.ambientCompactRes_naturality r f }
  zone v := {
    app := fun x ↦ loopMap (x.ambientRes (r.loc v))
    naturality := fun _ _ f ↦
      (Functor.whiskerRight (CRep.ambientResNat (r.loc v)) (loops _)).naturality f }
  hook v := NatTrans.ext (funext fun x ↦
    (corner_natural (x.ambientLocMap r) (ambientHere S r R x v)
      (x.locMap r) (here S r R x v)
      (x.ambientRes (ContinuousMonoidHom.id _)) (x.ambientLocalRes r)
      ((x.loc r v).ambientRes (r.loc v))
      (x.ambientRes_locMap r)
      (piComplex.ι_map (fun w : SPlace K S ↦ (x.loc r w).ambientRes (r.loc w)) v).symm).symm)

variable {S r}

def narrow (X : Side (loc S r ℤ) D) : Side (eRes S r) D where
  center := select _ X.center
  zone v := select _ (X.zone v)
  hook v := {
    app := fun x ↦ (X.hook v).app x.obj
    naturality := fun _ _ f ↦ (X.hook v).naturality f.hom }

def narrowRoute {X Y : Side (loc S r ℤ) D} (e : Route X Y) :
    Route (narrow X) (narrow Y) where
  center := {
    app := fun x ↦ e.center.app x.obj
    naturality := fun _ _ f ↦ e.center.naturality f.hom }
  zone v := {
    app := fun x ↦ (e.zone v).app x.obj
    naturality := fun _ _ f ↦ (e.zone v).naturality f.hom }
  hook v := NatTrans.ext (funext fun x ↦ NatTrans.congr_app (e.hook v) x.obj)

end Broad

def ordinary := Broad.narrow (Broad.ordinary S r ℤ)
def ambient := Broad.narrow (Broad.ambient S r ℤ)
def resRoute : Route (ambient S r) (ordinary S r) := Broad.narrowRoute (Broad.resRoute S r ℤ)

lemma center_quasi (x : EFin K S ℤ) : QuasiIso ((resRoute S r).center.app x) :=
  x.obj.quasiIso_ambientCompactRes r

lemma zone_quasi (v : SPlace K S) (x : localCat v) :
    QuasiIso (((resRoute S r).zone v).app x) := by
  have := x.obj.ambientRes_quasiIso _ (r.loc_injective v)
  exact quasiIso_map _ _ (𝟙 _) (x.obj.ambientRes (r.loc v)) (by simp)

lemma resRoute_quasi (a x) : QuasiIso (((resRoute S r).wing.app a).app x) := by
  rcases a with ⟨_|v⟩
  · exact center_quasi S r x
  · exact zone_quasi S r v _

variable {S r}

/-- Additive wing concentrated in the right degrees, sends short exact
sequences of coefficients to short exact sequences of complexes. -/
structure Polished (X : Side (eRes S r) D) : Prop where
  ready : Ready X.wing
  center {x y z : EFin K S ℤ} {f : x ⟶ y} {g : y ⟶ z} (h : CRep.StrictSES f.hom g.hom) :
    IsSES (X.center.map f) (X.center.map g)
  zone (v) {x y z : localCat v} {f : x ⟶ y} {g : y ⟶ z} (h : CRep.StrictSES f.hom g.hom) :
    IsSES ((X.zone v).map f) ((X.zone v).map g)

lemma Polished.slot {X : Side (eRes S r) D} (p : Polished X) (a)
    {x y z : EFin K S ℤ} {f : x ⟶ y} {g : y ⟶ z} (h : CRep.StrictSES f.hom g.hom) :
    IsSES ((X.wing.obj a).map f) ((X.wing.obj a).map g) := by
  rcases a with ⟨_|v⟩; exact p.center h; exact p.zone v (h.loc r v)

lemma makeReady (X : Side (eRes S r) D)
    (ac : X.center.Additive) (az : ∀ v, (X.zone v).Additive)
    (zc : ∀ x i, i < 0 → IsZero ((X.center.obj x).X i))
    (zz : ∀ v x i, i < 1 → IsZero (((X.zone v).obj x).X i)) :
    Ready X.wing where
  add a := by
    rcases a with ⟨_|v⟩
    · exact ac
    · exact (inferInstance : (eRes S r v ⋙ X.zone v).Additive)
  late a x := by rcases a with ⟨_|v⟩; exact zc x; exact zz v _

variable (S r)

lemma ordinary_polished : Polished (ordinary S r) where
  ready := makeReady _ (by dsimp [ordinary, Broad.narrow, Broad.ordinary]; infer_instance)
    (by intro v; dsimp [ordinary, Broad.narrow, Broad.ordinary]; infer_instance)
    (fun x i hi ↦ fiber_zero_term (x.obj.locMap r) i (CRep.cochains_isZero_neg hi)
      (CRep.localCochains_isZero_neg (by omega)))
    (fun _ _ i hi ↦ loop_zero_term i (CRep.cochains_isZero_neg (by omega)))
  center h := h.compact r
  zone _ := fun h ↦ h.cochains.map (loops _)

lemma ambient_polished : Polished (ambient S r) where
  ready := makeReady _ (by dsimp [ambient, Broad.narrow, Broad.ambient]; infer_instance)
    (by intro v; dsimp [ambient, Broad.narrow, Broad.ambient]; infer_instance)
    (fun x i hi ↦ fiber_zero_term (x.obj.ambientLocMap r) i (CRep.ambient_isZero_neg hi)
      (CRep.ambientLocal_isZero_neg (by omega)))
    (fun _ _ i hi ↦ loop_zero_term i (CRep.ambient_isZero_neg (by omega)))
  center h := h.ambientCompact r
  zone v := fun h ↦ (h.ambient _ (r.loc_injective v)).map (loops _)

/-! ## Wiring and focus -/

variable {S r} (W : ModuleCat ℤ ⥤ D) [W.Additive]

def wired {V : Type} {E : Type 1} [LargeCategory E]
    {F : V → Type 1} [∀ v, LargeCategory (F v)] {res : ∀ v, E ⥤ F v}
    (X : Side res (ModuleCat ℤ)) : Side res D where
  center := X.center ⋙ W.mapHomologicalComplex _
  zone v := X.zone v ⋙ W.mapHomologicalComplex _
  hook v := Functor.whiskerRight (X.hook v) (W.mapHomologicalComplex _)

def wiredPiece (X : Side (eRes S r) (ModuleCat ℤ)) :
    ∀ (a : Leg (SPlace K S)), (wired W X).part a ≅ X.part a ⋙ W.mapHomologicalComplex _
  | .star => Iso.refl _
  | .place _ => Iso.refl _

lemma wiredPiece_natural (X : Side (eRes S r) (ModuleCat ℤ))
    {a b : Leg (SPlace K S)} (f : b ⟶ a) :
    (wired W X).link f ≫ (wiredPiece W X b).hom =
      (wiredPiece W X a).hom ≫ Functor.whiskerRight (X.link f) (W.mapHomologicalComplex _) := by
  cases f with
  | id => simp [Side.link]
  | loc v =>
    change Functor.whiskerRight (X.hook v) (W.mapHomologicalComplex _) ≫ 𝟙 _ =
      𝟙 _ ≫ Functor.whiskerRight (X.hook v) (W.mapHomologicalComplex _)
    simp

def wiredWingIso (X : Side (eRes S r) (ModuleCat ℤ)) :
    (wired W X).wing ≅
      X.wing ⋙ (Functor.whiskeringRight _ _ _).obj (W.mapHomologicalComplex _) :=
  NatIso.ofComponents (fun a ↦ wiredPiece W X a.unop) (fun f ↦ wiredPiece_natural W X f.unop)

abbrev art (S : Finset Nat.Primes) (r : Ref K) (W : ModuleCat ℤ ⥤ D) [W.Additive] :=
  wired W (ambient S r)

variable {W} in
/-- Hypothesis on the rectangle. -/
structure Focus {pg : Side (eRes S r) D} (e : Route (art S r W) pg) (d : ℤ) : Prop
    extends Low e d where
  polished : Polished pg

variable {W} in
lemma Focus.le {pg : Side (eRes S r) D} {e : Route (art S r W) pg} {d c : ℤ}
    (h : Focus e d) (hc : c ≤ d) : Focus e c := by
  rcases hc.eq_or_lt with rfl|hlt
  · exact h
  exact {
    center_low := fun x i hi ↦ h.center_low x i (hi.trans hlt)
    center_top := fun x ↦ letI := h.center_low x c hlt; inferInstance
    zone_low := fun v x i hi ↦ h.zone_low v x i (hi.trans hlt)
    zone_top := fun v x ↦ letI := h.zone_low v x c hlt; inferInstance
    polished := h.polished }

variable [PreservesFiniteLimits W] [PreservesFiniteColimits W]

lemma Polished.wired {X : Side (eRes S r) (ModuleCat ℤ)} (p : Polished X) :
    Polished (wired W X) where
  ready := {
    add := fun a ↦ by
      have := p.ready.add a
      have e : (X.wing.obj a ⋙ W.mapHomologicalComplex _).Additive := inferInstance
      rcases a with ⟨_|v⟩ <;> exact e
    late := fun a x i hi ↦ by
      have e := W.map_isZero (p.ready.late a x i hi)
      rcases a with ⟨_|v⟩ <;> exact e }
  center h := (p.center h).map (W.mapHomologicalComplex _)
  zone v := fun h ↦ (p.zone v h).map (W.mapHomologicalComplex _)

variable (S r) in
lemma art_polished : Polished (art S r W) :=
  (ambient_polished S r).wired W

/-! ## Comparison isomorphisms -/

section

variable {X X' Y Y' : CochainComplex (ModuleCat.{0} ℤ) ℤ}

def wireIso (f : X ⟶ X') (hf : QuasiIso f) (i : ℤ) :
    ((W.mapHomologicalComplex _).obj X).homology i ≅ W.obj (X'.homology i) :=
  mapHomologyIso X W i ≪≫ W.mapIso (asIso (homologyMap f i))

lemma wireIso_natural {f : X ⟶ X'} (hf : QuasiIso f) {g : Y ⟶ Y'} (hg : QuasiIso g)
    {a : X ⟶ Y} {b : X' ⟶ Y'} (h : a ≫ g = f ≫ b) (i : ℤ) :
    homologyMap ((W.mapHomologicalComplex _).map a) i ≫ (wireIso W g hg i).hom =
      (wireIso W f hf i).hom ≫ W.map (homologyMap b i) := by
  simp only [wireIso, Iso.trans_hom, Functor.mapIso_hom, asIso_hom]
  rw [mapHomologyIso_hom_naturality_assoc, Category.assoc, ← W.map_comp, ← W.map_comp,
    homologyMap_square h]

end

variable (r)

def centerIso (x : EFin K S ℤ) (i : ℤ) :
    ((art S r W).center.obj x).homology i ≅ W.obj (x.obj.Hc r i) :=
  wireIso W _ (center_quasi S r x) i

def zoneIso (v : SPlace K S) (x : localCat v) (i : ℤ) :
    (((art S r W).zone v).obj x).homology i ≅ W.obj ((loop x.obj.cochains).homology i) :=
  wireIso W _ (zone_quasi S r v x) i

@[reassoc]
lemma centerIso_natural {x y : EFin K S ℤ} (f : x ⟶ y) (i : ℤ) :
    homologyMap ((art S r W).center.map f) i ≫ (centerIso r W y i).hom =
      (centerIso r W x i).hom ≫ W.map (f.hom.Hc r i) :=
  wireIso_natural W (center_quasi S r x) (center_quasi S r y)
    ((resRoute S r).center.naturality f) i

@[reassoc]
lemma zoneIso_natural (v : SPlace K S) {x y : localCat v} (f : x ⟶ y) (i : ℤ) :
    homologyMap (((art S r W).zone v).map f) i ≫ (zoneIso r W v y i).hom =
      (zoneIso r W v x i).hom ≫ W.map (homologyMap (loopMap f.hom.cochains) i) :=
  wireIso_natural W (zone_quasi S r v x) (zone_quasi S r v y)
    (((resRoute S r).zone v).naturality f) i

@[reassoc]
lemma hook_iso (v : SPlace K S) (x : EFin K S ℤ) (i : ℤ) :
    homologyMap (((art S r W).hook v).app x) i ≫ (centerIso r W x i).hom =
      (zoneIso r W v ((eRes S r v).obj x) i).hom ≫
        W.map (homologyMap (((ordinary S r).hook v).app x) i) :=
  wireIso_natural W (zone_quasi S r v ((eRes S r v).obj x)) (center_quasi S r x)
    (NatTrans.congr_app ((resRoute S r).hook v) x) i

end BSD.P3.Layers

end OAI.NumberTheory.BirchSwinnertonDyer
