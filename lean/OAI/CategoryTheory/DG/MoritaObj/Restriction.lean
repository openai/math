import OAI.CategoryTheory.DG.BicategoryData.Restriction
import OAI.CategoryTheory.DG.Kernel.BarAugmentation

/-!
Restriction is lax for bar composition and transports cohomology classes in the fibers.
-/

namespace OAI.CategoryTheory.DG.MoritaObj.Restriction

open scoped OAI.CategoryTheory.BigradedDG.Morita

noncomputable section

set_option backward.isDefEq.respectTransparency false

open _root_.CategoryTheory OAI.Algebra.BigradedComplex BigradedDG

open DerivedBimodule DerivedHom BicategoryData

private lemma tape_strip {I I' : Type} {A : Morita.IndexedCategory I}
    {A' : Morita.IndexedCategory I'}
    (f : Morita.DGFunctor A A') {n i j} {s : BarWord A.semicategory n i j} {r}
    (hs : s.Homogeneous r) : (mapIndex f s).Homogeneous r := by
  induction hs with
  | nil => rw [mapIndex]; exact .nil _
  | cons h _ ih =>
    rw [mapIndex]
    exact .cons ((f.map _ _).preservesDegree h) ih

section Strict

variable {I J K L I' J' K' L' : Type}
  {A : Morita.IndexedCategory I} {B : Morita.IndexedCategory J} {C : Morita.IndexedCategory K}
    {D : Morita.IndexedCategory L}
  {A' : Morita.IndexedCategory I'} {B' : Morita.IndexedCategory J'} {C' : Morita.IndexedCategory K'}
    {D' : Morita.IndexedCategory L'}
  (F : Morita.DGFunctor A A') (G : Morita.DGFunctor B B') (H : Morita.DGFunctor C C')
    (T : Morita.DGFunctor D D')

def diag : BimoduleMapOver F F A.diagonal A'.diagonal where
  app i j := F.map j i
  left a x := F.map_comp a x
  right x b := F.map_comp x b

def unit : A.diagonal ⟶ A'.diagonal.res F F := (diag F).toBimoduleHom

def cmp (P : Morita.Bimodule A' B') (Q : Morita.Bimodule B' C') :
    P.res F G ⊚ Q.res G H ⟶ (P ⊚ Q).res F H :=
  ((BimoduleMapOver.res P F G).horiz (.res Q G H)).toBimoduleHom

open BigradedDG.Morita.Bimodule

lemma cmp_word (P : Morita.Bimodule A' B') (Q : Morita.Bimodule B' C')
    {i j j' k n} (s : BarWord B.semicategory n j j')
    (x : (P.res F G).c i j') (y : (Q.res G H).c j k) :
    (cmp F G H P Q).app i k ((P.res F G).word (Q.res G H) s x y) =
      P.word Q (mapIndex G s) x y :=
  (BimoduleMapOver.res P F G).horiz_word (.res Q G H) s x y

lemma res_app {P Q : Morita.Bimodule A' B'} (f : P ⟶ Q) (i j x) :
    (f.res F G).asHom.app i j x = f.app (F.obj i) (G.obj j) x := rfl

lemma cmp_nat {P P' : Morita.Bimodule A' B'} {Q Q' : Morita.Bimodule B' C'} (f : P ⟶ P')
    (g : Q ⟶ Q') :
    barMap (f.res F G).asHom (g.res G H).asHom ≫ cmp F G H P' Q' =
      cmp F G H P Q ≫ ((barMap f g).res F H).asHom := by
  apply app_ext
  intro i k x
  induction x using wordInduction with
  | zero => simp
  | add => simp [*]
  | word => rw [comp_app, comp_app, barMap_word, cmp_word, cmp_word,
      res_app, res_app, res_app, barMap_word]

section
attribute [local irreducible] Morita.barAssociatorMap Morita.Bimodule.word comp barMap

lemma cmp_assoc (P : Morita.Bimodule A' B') (Q : Morita.Bimodule B' C')
    (R : Morita.Bimodule C' D') :
    (Morita.barAssociatorMap (P.res F G) (Q.res G H) (R.res H T)).asHom ≫
      barMap (cmp F G H P Q) (𝟙 _) ≫ cmp F H T (P ⊚ Q) R =
    barMap (𝟙 _) (cmp G H T Q R) ≫ cmp F G T P (Q ⊚ R) ≫
      ((Morita.barAssociatorMap P Q R).asHom.res F T).asHom := by
  apply app_ext
  intro i l x
  induction x using wordInductionFirst with
  | zero => simp
  | add => simp [*]
  | @word n j j' r s hs x d hx y =>
    induction y using wordInduction with
    | zero => simp
    | add => simp [*]
    | @word m k k' t y z =>
      rw [comp_app, comp_app, comp_app, comp_app,
        arr_app, associate_word _ _ _ hs _ hx, CochainMap.map_smul, CochainMap.map_smul,
        barMap_word, id_app, cmp_word, cmp_word, barMap_word, id_app,
        cmp_word, cmp_word, res_app, arr_app]
      exact (associate_word P Q R (i := F.obj i) (tape_strip G hs)
        (mapIndex H t) hx y z).symm

lemma cmp_left (P : Morita.Bimodule A' B') :
    barMap (unit F) (𝟙 (P.res F G)) ≫ cmp F F G A'.diagonal P ≫
      (P.leftAug.asHom.res F G).asHom = (P.res F G).leftAug.asHom := by
  apply app_ext
  intro i j x
  induction x using wordInduction with
  | zero => simp
  | add => simp [*]
  | @word n i' i'' s x y =>
    rw [comp_app, comp_app, barMap_word, id_app, cmp_word, res_app, arr_app, arr_app]
    cases n with
    | succ => rw [leftAug_plus, leftAug_plus]
    | zero =>
      cases s
      rw [mapIndex, Morita.Bimodule.word_nil, leftAug_app, Morita.Bimodule.word_nil, leftAug_app]
      rfl

lemma cmp_right (P : Morita.Bimodule A' B') :
    barMap (𝟙 (P.res F G)) (unit G) ≫ cmp F G G P B'.diagonal ≫
      (P.rightAug.asHom.res F G).asHom = (P.res F G).rightAug.asHom := by
  apply app_ext
  intro i j x
  induction x using wordInduction with
  | zero => simp
  | add => simp [*]
  | @word n j' j'' s x y =>
    rw [comp_app, comp_app, barMap_word, id_app, cmp_word, res_app, arr_app, arr_app]
    cases n with
    | succ => rw [rightAug_plus, rightAug_plus]
    | zero =>
      cases s
      rw [mapIndex, Morita.Bimodule.word_nil, rightAug_app, Morita.Bimodule.word_nil, rightAug_app]
      rfl

end

abbrev barPair (P : Morita.Bimodule A B) (Q : Morita.Bimodule B C) (i j k) :=
  Morita.barPairing (P := P) (Q := Q) (i := i) (j := j) (k := k)

lemma classMap_res (P : Morita.Bimodule A' B') {i j} (x : (P.res F G).cohomology i j) :
    (BimoduleMapOver.res P F G).classMap x = x := by
  change mapH (Cochain.id _) x = x
  rw [mapH_id]; rfl

lemma cmp_barPair (P : Morita.Bimodule A' B') (Q : Morita.Bimodule B' C') {i j k}
    (x : (P.res F G).cohomology i j) (y : (Q.res G H).cohomology j k) :
    fiberH (ho (cmp F G H P Q)) (x ⋈ y) =
      barPair P Q (F.obj i) (G.obj j) (H.obj k) x y := by
  rw [fiberH_ho]
  have h := (BimoduleMapOver.res P F G).horiz_barPair (.res Q G H) x y
  rw [classMap_res, classMap_res] at h
  exact h

end Strict

variable {A B C D A' B' C' D' : DG.DGCat}

abbrev funOf (F : A ⟶ A') :
    Morita.DGFunctor (Morita.IndexedCategory.ofCategory A) (Morita.IndexedCategory.ofCategory A') :=
      F

local notation:max "★" f:arg => funOf f

variable (F : A ⟶ A') (G : B ⟶ B') (H : C ⟶ C') (T : D ⟶ D')

open DerivedProduct

section
attribute [local irreducible] Morita.Bimodule.res Morita.Bimodule.comp restrictBimodule ho
  Coherence.α

lemma naturality {P P' : bimodules A' B'} {Q Q' : bimodules B' C'} (a : DerivedHom P P')
    (b : DerivedHom Q Q') :
    bicategory.map (restrictBimodule ★F ★G a) (restrictBimodule ★G ★H b) ≫ ho (cmp ★F ★G ★H P' Q') =
      ho (cmp ★F ★G ★H P Q) ≫ restrictBimodule ★F ★H (bicategory.map a b) := by
  let L : Ho (bimodules A' B' × bimodules B' C') ⥤ Ho (bimodules A C) := {
    obj p := .of (p.obj.1.res ★F ★G ⊚ p.obj.2.res ★G ★H)
    map f := bicategory.map (restrictBimodule ★F ★G (fst f)) (restrictBimodule ★G ★H (snd f))
    map_id p := by cases p; rw [HoAction.id, HoAction.id, restrictBimodule_id, restrictBimodule_id, bicategory.map_id]; rfl
    map_comp _ _ := by rw [HoAction.comp, HoAction.comp, restrictBimodule_comp, restrictBimodule_comp, bicategory.map_comp]
  }
  let R : Ho (bimodules A' B' × bimodules B' C') ⥤ Ho (bimodules A C) := {
    obj p := .of ((p.obj.1 ⊚ p.obj.2).res ★F ★H)
    map f := restrictBimodule ★F ★H (bicategory.map (fst f) (snd f))
    map_id p := by cases p; erw [HoAction.id, HoAction.id, bicategory.map_id, restrictBimodule_id]
    map_comp _ _ := by rw [HoAction.comp, HoAction.comp, bicategory.map_comp, restrictBimodule_comp]
  }
  have h := Ho.naturality L R (fun p => ho (cmp ★F ★G ★H p.1 p.2)) (by
    intro p p' f
    dsimp only [L, R]
    rw [fst_ho, snd_ho, restrictBimodule_ho, restrictBimodule_ho, map_ho, map_ho,
        restrictBimodule_ho,
      ← ho_comp, ← ho_comp]
    exact congrArg ho (cmp_nat ★F ★G ★H f.1 f.2)) (DerivedHom.pair a b)
  simpa only [L, R, DerivedHom.fst_pair, DerivedHom.snd_pair] using h

open Coherence

lemma assoc (P : bimodules A' B') (Q : bimodules B' C') (R : bimodules C' D') :
    bicategory.map (ho (cmp ★F ★G ★H P Q)) (𝟙 (Ho.of (R.res ★H ★T))) ≫
      ho (cmp ★F ★H ★T (P ⊚ Q) R) ≫ restrictBimodule ★F ★T (α P Q R).hom =
      (α (P.res ★F ★G) (Q.res ★G ★H) (R.res ★H ★T)).hom ≫
        bicategory.map (𝟙 (Ho.of (P.res ★F ★G))) (ho (cmp ★G ★H ★T Q R)) ≫
          ho (cmp ★F ★G ★T P (Q ⊚ R)) := by
  erw [← cancel_epi (α (P.res ★F ★G) (Q.res ★G ★H) (R.res ★H ★T)).inv,
    Iso.inv_hom_id_assoc, ← cancel_mono (restrictBimodule ★F ★T (α P Q R).inv)]
  simp only [Category.assoc]
  rw [← restrictBimodule_comp, Iso.hom_inv_id, restrictBimodule_id, Category.comp_id]
  erw [map_ho_id, map_id_ho, α_inv, α_inv, restrictBimodule_ho]
  rw [← ho_comp, ← ho_comp, ← ho_comp, ← ho_comp]
  exact congrArg ho (cmp_assoc ★F ★G ★H ★T P Q R)

lemma left (P : bimodules A' B') :
    bicategory.map (ho (unit ★F)) (𝟙 (Ho.of (P.res ★F ★G))) ≫
      ho (cmp ★F ★F ★G _ P) ≫ restrictBimodule ★F ★G (l P).hom =
      (l (P.res ★F ★G)).hom := by
  rw [map_ho_id, l_hom, l_hom, restrictBimodule_ho, ← ho_comp, ← ho_comp]
  exact congrArg ho (cmp_left ★F ★G P)

lemma right (P : bimodules A' B') :
    bicategory.map (𝟙 (Ho.of (P.res ★F ★G))) (ho (unit ★G)) ≫
      ho (cmp ★F ★G ★G P _) ≫ restrictBimodule ★F ★G (r P).hom =
      (r (P.res ★F ★G)).hom := by
  rw [map_id_ho, r_hom, r_hom, restrictBimodule_ho, ← ho_comp, ← ho_comp]
  exact congrArg ho (cmp_right ★F ★G P)

/-- Lax restriction. -/
def laxRestriction {S : Type*} {X Y : S → DG.DGCat} (f : ∀ i, X i ⟶ Y i) :
    LaxFunctor (bicategory.reindex Y) bicategory X where
  obj {i j} P := Ho.of (P.obj.res ★(f i) ★(f j))
  map {i j} := restrictBimodule ★(f i) ★(f j)
  map_id _ := restrictBimodule_id _ _ _
  map_comp := restrictBimodule_comp _ _
  unit i := ho (unit ★(f i))
  cmp {i j k} P Q := ho (cmp ★(f i) ★(f j) ★(f k) P.obj Q.obj)
  naturality := naturality _ _ _
  assoc P Q R := assoc _ _ _ _ P.obj Q.obj R.obj
  left P := Restriction.left _ _ P.obj
  right P := Restriction.right _ _ P.obj

end

lemma map_barPair {P P' : bimodules A B} {Q Q' : bimodules B C}
    (p : DerivedHom P P') (q : DerivedHom Q Q') {i j k} (x : P.cohomology i j)
      (y : Q.cohomology j k) :
    fiberH (bicategory.map p q) (x ⋈ y) = fiberH p x ⋈ fiberH q y := by
  change fiberH (DerivedHom.append p Q ≫ prepend P' q) _ = _
  rw [fiberH_comp, append_barPair, prepend_barPair]

end

end OAI.CategoryTheory.DG.MoritaObj.Restriction

namespace OAI.CategoryTheory.DG.MoritaObj

noncomputable section

set_option backward.isDefEq.respectTransparency false

open _root_.CategoryTheory OAI.Algebra.BigradedComplex BigradedDG

open BicategoryData Restriction DerivedHom
local notation:max "★" f:arg => funOf f

variable {A B C A' B' C' : DG.DGCat}

lemma cmp_id_weakEq (F : A ⟶ A') (H : C ⟶ C') (P : bimodules A' B) (Q : bimodules B C') :
    WeakEq (cmp ★F ★(𝟙 B) ★H P Q) := by
  change (DerivedBimodule.BimoduleMapOver.horiz (.res P ★F ★(𝟙 B)) (.res Q ★(𝟙 B) ★H)).Quasi
  exact DerivedBimodule.BimoduleMapOver.Quasi.horiz (fun _ _ => CochainMap.quasiIso_id _)
    (fun _ _ => CochainMap.quasiIso_id _)
    Function.bijective_id (fun _ _ => CochainMap.quasiIso_id _)

def restrictions : RestrictionSystem bicategory (fun A B : DG.DGCat => A ⟶ B) where
  id A := 𝟙 A
  lax := laxRestriction VerticalArrow.arrow
  strongAt A := {
    unit := WeakEq.isIso (f := unit ★(𝟙 A)) (fun _ _ => CochainMap.quasiIso_id _)
    cmp {f g} P Q := (cmp_id_weakEq f.arrow g.arrow P.obj Q.obj).isIso
  }
  idResIso A B := NatIso.ofComponents (fun P => Iso.refl (Ho.of P.obj))
    (fun {P Q} f => by
      change f ≫ 𝟙 _ = 𝟙 _ ≫ restrictBimodule ★(𝟙 A) ★(𝟙 B) f
      erw [restrict_id, Category.comp_id, Category.id_comp])

end

end OAI.CategoryTheory.DG.MoritaObj
