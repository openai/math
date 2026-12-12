import OAI.CategoryTheory.BigradedDG.Morita.DGAlgebra
import OAI.CategoryTheory.DG.DerivedBimodule.MapsOver
import OAI.CategoryTheory.DG.DerivedTensor

/-!
Bimodule maps in the localization have representatives by zigzags of maps and quasi-isomorphisms.
Restriction acts on these derived maps.
-/

namespace OAI.CategoryTheory.DG

noncomputable section

open _root_.CategoryTheory OAI.Algebra.BigradedComplex BigradedDG

def homologySet : Cochain ⥤ Type where
  obj X := Morita.Cohomology X
  map f := ↾(mapH f)
  map_id X := by
    ext x
    change mapH X.id x = x
    rw [mapH_id]
    rfl
  map_comp f g := by
    ext x
    change mapH (CochainMap.comp g f) x = _
    rw [mapH_comp]
    rfl

lemma quasi_iff_map_iso {X Y : Cochain} (f : X ⟶ Y) :
    CochainMap.QuasiIso f ↔ IsIso (homologySet.map f) := by
  rw [isIso_iff_bijective]
  exact quasi_iff_total f

instance : Relative Cochain where
  weakEq _ _ f := CochainMap.QuasiIso f
  iso f _ := (quasi_iff_map_iso f).mpr inferInstance
  three := by
    have h : (fun _ _ (f : _ ⟶ _) => CochainMap.QuasiIso f : MorphismProperty Cochain) =
        (MorphismProperty.isomorphisms _).inverseImage homologySet := by
      ext
      exact quasi_iff_map_iso _
    rw [h]
    infer_instance

instance : RelativeTensor Cochain where
  tensor hf hg := Tensor.quasi _ _ hf hg

lemma weakEq_chain {X Y : Cochain} (f : X ⟶ Y) :
    WeakEq f ↔ CochainMap.QuasiIso f := .rfl

def homologySetHo : Ho Cochain ⥤ Type :=
  Ho.ext homologySet (fun _ _ f => (quasi_iff_map_iso f).mp)

lemma weakEq_of_ho_isIso {X Y : Cochain} (f : X ⟶ Y) [IsIso (ho f)] : WeakEq f := by
  have h : IsIso (homologySetHo.map (ho f)) := inferInstance
  erw [homologySetHo, Ho.ext_map_ho] at h
  exact (quasi_iff_map_iso f).mpr h

instance : Relative Morita.DGAlgebra := Relative.via Morita.DGAlgebra.asChain

instance : RelativeTensor Morita.DGAlgebra where
  tensor {_ _ _ _} {f g} hf hg :=
    WeakEq.tensor (f := Morita.DGAlgebra.asChain.map f) (g := Morita.DGAlgebra.asChain.map g) hf hg

lemma weakEq_alg {A B : Morita.DGAlgebra} (f : A ⟶ B) :
    WeakEq f ↔ (Morita.DGAlgebra.chainMap f).QuasiIso := .rfl

end

end OAI.CategoryTheory.DG

/-! Matrices as a relative category. -/

namespace OAI.CategoryTheory

noncomputable section

open _root_.CategoryTheory OAI.Algebra.BigradedComplex BigradedDG

open DG

variable {I J : Type} {A : Morita.IndexedCategory I} {B : Morita.IndexedCategory J}
  {P Q R : Morita.Bimodule A B}

instance : Category (Morita.Bimodule A B) where
  Hom := Morita.BimoduleMap
  id := Morita.BimoduleMap.id
  comp f g := ⟨f.underlying.compose g.underlying⟩
  id_comp _ := rfl
  comp_id _ := rfl
  assoc _ _ _ := rfl

namespace BigradedDG.Morita.Bimodule

def component (i : I) (j : J) : Morita.Bimodule A B ⥤ Cochain where
  obj P := P.c i j
  map f := f.app i j
  map_id _ := rfl
  map_comp _ _ := rfl

instance : Relative (Morita.Bimodule A B) where
  weakEq _ _ := BimoduleMap.QuasiIso
  iso f _ i j := WeakEq.iso ((component i j).map f)
  three := {
    comp_mem := fun f g h k i j =>
      WeakEq.comp (f := (component i j).map f) (g := (component i j).map g) (h i j) (k i j)
    of_postcomp := fun f g h k i j =>
      (WeakEq.left (f := (component i j).map f) (g := (component i j).map g) (h i j)).mp (k i j)
    of_precomp := fun f g h k i j =>
      (WeakEq.right (f := (component i j).map f) (g := (component i j).map g) (h i j)).mp (k i j)
  }

lemma component_derives (i : I) (j : J) :
    Homotopical (component (A := A) (B := B) i j) :=
  fun _ _ _ w => w i j

end BigradedDG.Morita.Bimodule

abbrev BigradedDG.Morita.BimoduleMap.asHom (f : Morita.BimoduleMap P Q) : P ⟶ Q := f

lemma BigradedDG.Morita.BimoduleMap.QuasiIso.weakEquiv {f : Morita.BimoduleMap P Q}
    (w : f.QuasiIso) :
    WeakEq f.asHom := w

namespace BigradedDG.Morita.Zigzag
variable {e : Bool}

def derivedHom {P Q : Morita.Bimodule A B} : Zigzag e P Q → DerivedHom P Q
  | .forward f _ => ho (f : _ ⟶ _)
  | .backward _ w => w.weakEquiv.isoHo.inv
  | .trans f g => f.derivedHom ≫ g.derivedHom

lemma forward_derivedHom (f : BimoduleMap P Q) (w) :
    (forward (e := e) f w).derivedHom = ho (f : _ ⟶ _) := by
  rw [derivedHom]

lemma backward_derivedHom (f : BimoduleMap P Q) (w) :
    (backward (e := e) f w).derivedHom = w.weakEquiv.isoHo.inv := by
  rw [derivedHom]

lemma trans_derivedHom (f : Zigzag e P Q) (g : Zigzag e Q R) :
    (f.trans g).derivedHom = f.derivedHom ≫ g.derivedHom := by rw [derivedHom]

lemma relax_derivedHom (f : DerivedEquivalence P Q) :
    (f.relax (e := e)).derivedHom = f.derivedHom := by
  induction f <;> simp only [relax, forward_derivedHom, backward_derivedHom, trans_derivedHom, *]

/-- The isomorphism represented by a `DerivedEquivalence`. -/
def derivedIso (f : DerivedEquivalence P Q) : Ho.of P ≅ Ho.of Q where
  hom := f.derivedHom
  inv := f.symm.derivedHom
  hom_inv_id := by
    induction f with
    | forward a w =>
      rw [symm, forward_derivedHom, backward_derivedHom]
      exact (w rfl).weakEquiv.isoHo.hom_inv_id
    | backward a w =>
      rw [symm, backward_derivedHom, forward_derivedHom]
      exact w.weakEquiv.isoHo.inv_hom_id
    | trans f g hf hg =>
      rw [symm, trans_derivedHom, trans_derivedHom, Category.assoc, ← Category.assoc g.derivedHom,
          hg, Category.id_comp]
      exact hf
  inv_hom_id := by
    induction f with
    | forward a w =>
      rw [symm, forward_derivedHom, backward_derivedHom]
      exact (w rfl).weakEquiv.isoHo.inv_hom_id
    | backward a w =>
      rw [symm, backward_derivedHom, forward_derivedHom]
      exact w.weakEquiv.isoHo.hom_inv_id
    | trans f g hf hg =>
      rw [symm, trans_derivedHom, trans_derivedHom, Category.assoc,
          ← Category.assoc f.symm.derivedHom, hf, Category.id_comp]
      exact hg

instance (f : DerivedEquivalence P Q) : IsIso f.derivedHom :=
  f.derivedIso.isIso_hom

end BigradedDG.Morita.Zigzag

namespace DG.DerivedHom

theorem exists_zigzag (f : DerivedHom P Q) : ∃ z : Morita.DerivedMap P Q, z.derivedHom = f := by
  induction f using DerivedHom.induct with
  | arr g => exact ⟨.forward g (by simp), Morita.Zigzag.forward_derivedHom ..⟩
  | rev w => exact ⟨.backward _ w, Morita.Zigzag.backward_derivedHom ..⟩
  | comp f g hf hg =>
    obtain ⟨u, rfl⟩ := hf
    obtain ⟨v, rfl⟩ := hg
    exact ⟨u.trans v, u.trans_derivedHom v⟩

def zigzag (f : DerivedHom P Q) : Morita.DerivedMap P Q := (exists_zigzag f).choose

lemma zigzag_ho (f : DerivedHom P Q) : (zigzag f).derivedHom = f := (exists_zigzag f).choose_spec

end DG.DerivedHom

namespace DG
namespace MoritaHomotopy

/-- Codomain for cohomology. Objects indexed by complexes. -/
structure Graded where
  of ::
  un : Cochain

instance : Category Graded where
  Hom X Y := Morita.CohomologyMap X.un Y.un
  id X := Morita.CohomologyMap.id X.un
  comp f g := Morita.CohomologyMap.comp g f
  id_comp _ := rfl
  comp_id _ := rfl
  assoc _ _ _ := rfl

private lemma ext {X Y : Graded} (f g : X ⟶ Y)
    (h : ∀ x, (@id (Morita.CohomologyMap X.un Y.un) f) x = (@id (Morita.CohomologyMap X.un Y.un) g)
        x) :
    f = g :=
  DFunLike.ext (F := Morita.CohomologyMap _ _) _ _ h

def map : Cochain ⥤ Graded where
  obj := Graded.of
  map f := Morita.CohomologyMap.ofMap f
  map_id X := by
    apply ext
    intro x
    change mapH X.id x = x
    rw [mapH_id]; rfl
  map_comp f g := by
    apply ext
    intro x
    change mapH (CochainMap.comp g f) x = _
    rw [mapH_comp]; rfl

lemma inverts : (equivs Cochain).IsInvertedBy map := by
  intro _ _ f w
  have bij : Function.Bijective (Morita.CohomologyMap.ofMap f) := mapH_bijective _ w
  refine ⟨(Morita.CohomologyMap.ofMap f).inv bij, ?_, ?_⟩
  · exact ext _ _ (Morita.CohomologyMap.inv_apply _ bij)
  · exact ext _ _ (Morita.CohomologyMap.apply_inv _ bij)

end MoritaHomotopy

namespace DerivedHom
variable {X Y Z : Cochain}

/-- Action of a derived cell on cohomology. -/
def homology (f : DerivedHom X Y) : Morita.CohomologyMap X Y :=
  (Ho.ext MoritaHomotopy.map MoritaHomotopy.inverts).map f

lemma homology_ho (f : X ⟶ Y) : homology (ho f) = Morita.CohomologyMap.ofMap f :=
  Ho.ext_map_ho _ MoritaHomotopy.inverts f

lemma homology_comp (f : DerivedHom X Y) (g : DerivedHom Y Z) (x) :
    homology (f ≫ g) x = homology g (homology f x) := by
  unfold homology
  rw [Functor.map_comp]
  rfl

lemma homology_id (x : Morita.Cohomology X) : homology (𝟙 _) x = x := by
  unfold homology
  rw [CategoryTheory.Functor.map_id]
  rfl

variable {i : I} {j : J}

/-- Component action. -/
def fiberH (f : DerivedHom P Q) : Morita.CohomologyMap (P.c i j) (Q.c i j) :=
  homology ((Morita.Bimodule.component_derives i j).map f)

lemma fiberH_ho (f : P ⟶ Q) (x : P.cohomology i j) : fiberH (ho f) x = f.mapCohomology x := by
  unfold fiberH
  erw [Homotopical.map_ho, homology_ho]
  rfl

lemma fiberH_comp (f : DerivedHom P Q) (g : DerivedHom Q R) (x : P.cohomology i j) :
    fiberH (f ≫ g) x = fiberH g (fiberH f x) := by
  unfold fiberH
  erw [Homotopical.map_comp, homology_comp]
  rfl

lemma fiberH_id (x : P.cohomology i j) : fiberH (𝟙 _) x = x := by
  unfold fiberH
  erw [Homotopical.map_id, homology_id]

lemma fiberH_bijective (f : DerivedHom P Q) [IsIso f] (i j) :
    Function.Bijective (fiberH (i := i) (j := j) f) := by
  have hl : Function.LeftInverse (fiberH (i := i) (j := j) (inv f)) (fiberH f) :=
    fun x => by rw [← fiberH_comp, IsIso.hom_inv_id, fiberH_id]
  have hr : Function.RightInverse (fiberH (i := i) (j := j) (inv f)) (fiberH f) :=
    fun x => by rw [← fiberH_comp, IsIso.inv_hom_id, fiberH_id]
  exact ⟨hl.injective, hr.surjective⟩

end DerivedHom

end DG

lemma BigradedDG.Morita.Zigzag.derivedHom_cohomology {e} (z : Morita.Zigzag e P Q) {i j}
    (x : P.cohomology i j) :
    DerivedHom.fiberH z.derivedHom x = z.cohomMap x := by
  induction z with
  | forward => rw [forward_derivedHom, DerivedHom.fiberH_ho, forward_cohomMap]
  | backward f w =>
    obtain ⟨x, rfl⟩ := (f.bij w i j).surjective x
    rw [backward_derivedHom, backward_cohomMap, Morita.CohomologyMap.inv_apply]
    have h : DerivedHom.fiberH w.weakEquiv.isoHo.hom x = f.mapCohomology x :=
      DerivedHom.fiberH_ho f.asHom x
    rw [← h, ← DerivedHom.fiberH_comp, CategoryTheory.Iso.hom_inv_id, DerivedHom.fiberH_id]
  | trans _ _ ih ih' => rw [trans_derivedHom,DerivedHom.fiberH_comp,ih,ih',trans_cohomMap]

lemma DG.DerivedHom.zigzag_h (f : DerivedHom P Q) {i j} (x : P.cohomology i j) :
    f.zigzag.cohomMap x = f.fiberH x := by rw [← Morita.Zigzag.derivedHom_cohomology, DerivedHom.zigzag_ho]

end

end OAI.CategoryTheory

/-! Restriction on bimodules. -/

namespace OAI.CategoryTheory

noncomputable section

set_option backward.isDefEq.respectTransparency false

open _root_.CategoryTheory OAI.Algebra.BigradedComplex BigradedDG DG DG.DerivedBimodule

variable {I J I' J' : Type}
variable {A : Morita.IndexedCategory I} {B : Morita.IndexedCategory J}
  {A' : Morita.IndexedCategory I'} {B' : Morita.IndexedCategory J'}
variable {P Q R : Morita.Bimodule A B}
variable (f : Morita.DGFunctor A' A) (g : Morita.DGFunctor B' B)

def BigradedDG.Morita.BimoduleMap.res (p : Morita.BimoduleMap P Q) :
    Morita.BimoduleMap (P.res f g) (Q.res f g) :=
  ((BimoduleMapOver.res P f g).vert (.pure p)).toBimoduleHom

def BigradedDG.Morita.Bimodule.pull : Morita.Bimodule A B ⥤ Morita.Bimodule A' B' where
  obj M := M.res f g
  map p := Morita.BimoduleMap.res f g p
  map_id _ := rfl
  map_comp _ _ := rfl

lemma BigradedDG.Morita.Bimodule.pull_derives : Homotopical (Morita.Bimodule.pull f g) :=
  fun _ _ _ h i j => h (f.obj i) (g.obj j)

namespace DG.DerivedHom

def restrictBimodule (d : DerivedHom P Q) : DerivedHom (P.res f g) (Q.res f g) :=
  (Morita.Bimodule.pull_derives f g).map d

lemma restrictBimodule_ho (p : P ⟶ Q) :
    restrictBimodule f g (ho p) = ho (Morita.BimoduleMap.res f g p).asHom :=
  (Morita.Bimodule.pull_derives f g).map_ho _

lemma restrictBimodule_id (P : Morita.Bimodule A B) :
    restrictBimodule f g (𝟙 (Ho.of P)) = 𝟙 _ :=
  (Morita.Bimodule.pull_derives f g).map_id _

@[reassoc]
lemma restrictBimodule_comp (d : DerivedHom P Q) (e : DerivedHom Q R) :
    restrictBimodule f g (d ≫ e) = restrictBimodule f g d ≫ restrictBimodule f g e :=
  (Morita.Bimodule.pull_derives f g).map_comp _ _

instance (d : DerivedHom P Q) [IsIso d] : IsIso (restrictBimodule f g d) :=
  inferInstanceAs (IsIso ((Morita.Bimodule.pull_derives f g).hoAction d))

lemma restrictBimodule_component (d : DerivedHom P Q) (i j) :
    (Morita.Bimodule.component_derives i j).hoAction (restrictBimodule f g d) =
      (Morita.Bimodule.component_derives (f.obj i) (g.obj j)).hoAction d :=
  HoAction.same ((Morita.Bimodule.pull_derives f g).hoAction.trans
      (Morita.Bimodule.component_derives i j).hoAction)
    (Morita.Bimodule.component_derives (f.obj i) (g.obj j)).hoAction
    (by intros; simp; rfl) d

lemma fiberH_restrictBimodule (d : DerivedHom P Q) (i j) :
    fiberH (i := i) (j := j) (restrictBimodule f g d) =
      fiberH (i := f.obj i) (j := g.obj j) d :=
  congrArg homology (restrictBimodule_component f g d i j)

lemma restrict_id (d : DerivedHom P Q) :
    restrictBimodule (A' := A) (B' := B) (.id _) (.id _) d = d :=
  HoAction.same (Morita.Bimodule.pull_derives (A' := A) (B' := B) (.id _) (.id _)).hoAction
    .refl (by intros; simp; rfl) d

lemma restrict_comp {I'' J'' : Type} {A'' : Morita.IndexedCategory I''}
    {B'' : Morita.IndexedCategory J''}
    (f' : Morita.DGFunctor A'' A') (g' : Morita.DGFunctor B'' B') (d : DerivedHom P Q) :
    restrictBimodule (f.comp f') (g.comp g') d =
      restrictBimodule f' g' (restrictBimodule f g d) :=
  HoAction.same (Morita.Bimodule.pull_derives (f.comp f') (g.comp g')).hoAction
    ((Morita.Bimodule.pull_derives f g).hoAction.trans
        (Morita.Bimodule.pull_derives f' g').hoAction)
    (by intros; simp; rfl) d

end DG.DerivedHom

end

end OAI.CategoryTheory
