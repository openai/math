import OAI.CategoryTheory.BigradedDG.Morita.CounitCriterion
import OAI.CategoryTheory.BimoduleAdjunction
import OAI.CategoryTheory.DG.CoherentCones
import OAI.CategoryTheory.DG.KernelEquivalence

/-!
The unit and counit of a right adjoint bimodule induce mate correspondences and transport
comparisons under composition.
-/

/-! ## Morita adjunction of an enhanced functor -/

namespace OAI.CategoryTheory.BigradedDG.Morita

noncomputable section

set_option backward.isDefEq.respectTransparency false

open DG _root_.CategoryTheory Category

variable {I J K L : Type} {A : IndexedCategory I} {B : IndexedCategory J} {C : IndexedCategory K}
  {D : IndexedCategory L}

namespace RightAdjoint
open DG.DerivedHom DG.MoritaObj.Coherence
open scoped Bicategory

variable {f : I → J} {F : QuasiFunctor A B f} (d : RightAdjoint F)

instance : IsIso d.leftTriangle :=
  isIso_of_fiberH _ fun i j => by rw [funext d.leftTriangle_h]; exact Function.bijective_id

instance : IsIso d.rightTriangle :=
  isIso_of_fiberH _ fun j i => by rw [funext d.rightTriangle_h]; exact Function.bijective_id

def adjunction : F.bimodule.morita ⊣ d.bimodule.morita :=
  @TriangleCorrection.adj MoritaObj _ _ _ F.bimodule.morita d.bimodule.morita d.unit.derivedHom
    d.counit.derivedHom
    (inferInstanceAs (IsIso d.leftTriangle)) (inferInstanceAs (IsIso d.rightTriangle))

/-- Unit (corrected). -/
def moritaUnit : DerivedHom A.diagonal (F.bimodule ⊚ d.bimodule) := d.adjunction.unit

lemma moritaUnit_eq :
    d.moritaUnit = d.unit.derivedHom ≫ append (inv d.leftTriangle) d.bimodule := rfl

lemma moritaUnit_point (i) :
    d.moritaUnit.fiberH (A.diagonalUnit i) = F.mark i ⋈ d.generator i := by
  have h : fiberH (inv d.leftTriangle) (F.mark i) = F.mark i := by
    apply (fiberH_bijective d.leftTriangle ..).injective
    rw [← fiberH_comp, IsIso.inv_hom_id, fiberH_id, d.leftTriangle_t]
  rw [moritaUnit_eq, fiberH_comp, Zigzag.derivedHom_cohomology, d.unit_point, append_barPair, h]

lemma moritaUnit_iso (ff : F.FullyFaithful) : IsIso d.moritaUnit := by
  have := isIso_of_fiberH d.unit.derivedHom fun i j => by
    rw [funext d.unit.derivedHom_cohomology]
    exact d.unit_bij ff i j
  rw [moritaUnit_eq]
  infer_instance

variable {P : Morita.Bimodule C A} {Q : Morita.Bimodule C B}

/-- Mating for appending a graph. -/
def mateRight : DerivedHom (P ⊚ F.bimodule) Q ≃ DerivedHom P (Q ⊚ d.bimodule) :=
  d.adjunction.homEquiv₂ (g := P.morita) (h := Q.morita)

/-- Mating for prepending dual of a graph. -/
def mateLeft {S : Morita.Bimodule A C} {T : Morita.Bimodule B C} :
    DerivedHom (d.bimodule ⊚ S) T ≃ DerivedHom S (F.bimodule ⊚ T) :=
  (d.adjunction.homEquiv₁ (g := S.morita) (h := T.morita)).symm

def cupRight (P : Morita.Bimodule C A) : DerivedHom P ((P ⊚ F.bimodule) ⊚ d.bimodule) :=
  (r _).inv ≫ prepend P d.moritaUnit ≫ (α _ _ _).inv

def cupLeft (S : Morita.Bimodule A C) : DerivedHom S (F.bimodule ⊚ d.bimodule ⊚ S) :=
  (l _).inv ≫ append d.moritaUnit S ≫ (α _ _ _).hom

def capRight (Q : Morita.Bimodule C B) : DerivedHom ((Q ⊚ d.bimodule) ⊚ F.bimodule) Q :=
  (α _ _ _).hom ≫ prepend Q d.counit.derivedHom ≫ (r _).hom

def capLeft (T : Morita.Bimodule B C) : DerivedHom (d.bimodule ⊚ F.bimodule ⊚ T) T :=
  (α _ _ _).inv ≫ append d.counit.derivedHom T ≫ (l _).hom

lemma mateRight_eq (u : DerivedHom (P ⊚ F.bimodule) Q) :
    d.mateRight u = d.cupRight P ≫ append u d.bimodule := by
  simp only [cupRight, assoc]
  rfl

lemma mateRight_symm_eq (u : DerivedHom P (Q ⊚ d.bimodule)) :
    d.mateRight.symm u = append u F.bimodule ≫ d.capRight Q :=
  rfl

variable {S : Morita.Bimodule A C} {T : Morita.Bimodule B C}

lemma mateLeft_eq (u : DerivedHom (d.bimodule ⊚ S) T) :
    d.mateLeft u = d.cupLeft S ≫ prepend F.bimodule u := by
  simp only [cupLeft, assoc]
  rfl

lemma mateLeft_symm_eq (u : DerivedHom S (F.bimodule ⊚ T)) :
    d.mateLeft.symm u = prepend d.bimodule u ≫ d.capLeft T :=
  rfl

section
variable {X Y : Type*} [Category* X] [Category* Y] {F' : X ⥤ Y} {G' : Y ⥤ X}
  (η : ∀ x, x ⟶ G'.obj (F'.obj x))
  (ε : ∀ y, F'.obj (G'.obj y) ⟶ y)
  (h : ∀ x y, (F'.obj x ⟶ y) ≃ (x ⟶ G'.obj y))
  (a : ∀ x y f, h x y f = η x ≫ G'.map f)
  (b : ∀ x y g, (h x y).symm g = F'.map g ≫ ε y)

private def adj (a : ∀ x y f, h x y f = η x ≫ G'.map f)
    (b : ∀ x y g, (h x y).symm g = F'.map g ≫ ε y) : F' ⊣ G' :=
  Adjunction.mkOfHomEquiv
  { homEquiv := h
    homEquiv_naturality_left_symm := fun _ _ => by rw [b,b,F'.map_comp,assoc]
    homEquiv_naturality_right := fun _ _ => by rw [a,a,G'.map_comp,assoc] }

private lemma adj_unit (x) :
    (adj η ε h a b).unit.app x = η x := by
  change h x _ (𝟙 _) = η x
  rw [a, G'.map_id, comp_id]

private lemma adj_counit (y) :
    (adj η ε h a b).counit.app y = ε y := by
  change (h _ y).symm (𝟙 _) = ε y
  rw [b, F'.map_id, id_comp]

end

def rightAdj :
    appending (A := C) F.bimodule ⊣ appending d.bimodule :=
  adj (fun x => d.cupRight x.obj) (fun y => d.capRight y.obj)
    (fun _ _ => d.mateRight) (fun _ _ => d.mateRight_eq)
    (fun _ _ => d.mateRight_symm_eq)

lemma rightAdj_unit (X) :
    (d.rightAdj (C := C)).unit.app X = d.cupRight X.obj :=
  adj_unit ..

lemma rightAdj_counit (Y) :
    (d.rightAdj (C := C)).counit.app Y = d.capRight Y.obj :=
  adj_counit ..

lemma cupRight_iso (w : IsIso d.moritaUnit) (P : Morita.Bimodule C A) :
    IsIso (d.cupRight P) := by
  unfold cupRight
  infer_instance

lemma capRight_iso (w : IsIso d.counit.derivedHom) (Q : Morita.Bimodule C B) :
    IsIso (d.capRight Q) := by
  unfold capRight
  infer_instance

def leftAdj :
    prepending (C := C) d.bimodule ⊣ prepending F.bimodule :=
  adj (fun x => d.cupLeft x.obj) (fun y => d.capLeft y.obj)
    (fun _ _ => d.mateLeft) (fun _ _ => d.mateLeft_eq)
    (fun _ _ => d.mateLeft_symm_eq)

lemma leftAdj_unit (X) :
    (d.leftAdj (C := C)).unit.app X = d.cupLeft X.obj :=
  adj_unit ..

lemma leftAdj_counit (Y) :
    (d.leftAdj (C := C)).counit.app Y = d.capLeft Y.obj :=
  adj_counit ..

lemma cupLeft_iso (w : IsIso d.moritaUnit) (P : Morita.Bimodule A C) :
    IsIso (d.cupLeft P) := by
  unfold cupLeft
  infer_instance

lemma capLeft_iso (w : IsIso d.counit.derivedHom) (Q : Morita.Bimodule B C) :
    IsIso (d.capLeft Q) := by
  unfold capLeft
  infer_instance

lemma rightAdj_unit_iso (ff : F.FullyFaithful) : IsIso (d.rightAdj (C := C)).unit :=
  @NatIso.isIso_of_isIso_app _ _ _ _ _ _ _ (fun _ => by
    rw [rightAdj_unit]; exact d.cupRight_iso (d.moritaUnit_iso ff) _)

lemma counit_iso (ff : F.FullyFaithful) (gen : B.bundled.Generates f) : IsIso d.counit.derivedHom :=
  isIso_of_fiberH _ fun i j => by
    rw [funext d.counit.derivedHom_cohomology]
    exact d.counit_bij ff gen i j

lemma leftAdj_unit_iso (ff : F.FullyFaithful) : IsIso (d.leftAdj (C := C)).unit :=
  @NatIso.isIso_of_isIso_app _ _ _ _ _ _ _ (fun _ => by
    rw [leftAdj_unit]; exact d.cupLeft_iso (d.moritaUnit_iso ff) _)

lemma leftAdj_counit_iso (ff : F.FullyFaithful) (gen : B.bundled.Generates f) :
    IsIso (d.leftAdj (C := C)).counit :=
  @NatIso.isIso_of_isIso_app _ _ _ _ _ _ _ (fun _ => by
    rw [leftAdj_counit]; exact d.capLeft_iso (d.counit_iso ff gen) _)

lemma mateRight_h (u : DerivedHom (P ⊚ F.bimodule) Q) {k i} (x : P.cohomology k i) :
    fiberH (d.mateRight u) x = fiberH u (x ⋈ F.mark i) ⋈ d.generator i := by
  rw [mateRight_eq, cupRight, fiberH_comp, fiberH_comp, fiberH_comp, fiberH_r_inv,
    prepend_barPair, moritaUnit_point, fiberH_α_inv, append_barPair]

lemma mateLeft_h (u : DerivedHom (d.bimodule ⊚ S) T) {i k} (x : S.cohomology i k) :
    fiberH (d.mateLeft u) x = F.mark i ⋈ fiberH u (d.generator i ⋈ x) := by
  rw [mateLeft_eq, cupLeft, fiberH_comp, fiberH_comp, fiberH_comp, fiberH_l_inv,
    append_barPair, moritaUnit_point, fiberH_α, prepend_barPair]

end RightAdjoint

namespace QuasiFunctor

open DG.DerivedHom

lemma FullyFaithful.append_bijective {f : I → J} {F : QuasiFunctor A B f} (ff : F.FullyFaithful)
    (P Q : Morita.Bimodule C A) :
    Function.Bijective (fun u : DerivedHom P Q => append u F.bimodule) := by
  have := F.rightAdjointData.rightAdj_unit_iso (C := C) ff
  exact F.rightAdjointData.rightAdj.fullyFaithfulLOfIsIsoUnit.map_bijective (Ho.of P) (Ho.of Q)

lemma FullyFaithful.prepend_bijective {f : I → J} {F : QuasiFunctor A B f} (ff : F.FullyFaithful)
    (gen : B.bundled.Generates f) (P Q : Morita.Bimodule B C) :
    Function.Bijective (fun u : DerivedHom P Q => prepend F.bimodule u) := by
  have := F.rightAdjointData.leftAdj_counit_iso (C := C) ff gen
  exact F.rightAdjointData.leftAdj.fullyFaithfulROfIsIsoCounit.map_bijective (Ho.of P) (Ho.of Q)

end QuasiFunctor

end

end OAI.CategoryTheory.BigradedDG.Morita

/-! ## Enhanced transformations -/

namespace OAI.CategoryTheory

noncomputable section

set_option backward.isDefEq.respectTransparency false

open DG
open _root_.CategoryTheory Functor Category
open Function (Bijective Surjective Injective)
open OAI.Algebra.BigradedComplex BigradedDG

variable {I J K : Type} {A : Morita.IndexedCategory I} {B : Morita.IndexedCategory J}
  {C : Morita.IndexedCategory K}
 {f g h : I → J} {F : Morita.QuasiFunctor A B f} {G : Morita.QuasiFunctor A B g}
   {H : Morita.QuasiFunctor A B h}

namespace BigradedDG.Morita.QuasiFunctor

abbrev Transformation (F : QuasiFunctor A B f) (G : QuasiFunctor A B g) :=
  DerivedHom F.bimodule G.bimodule

private def atChart (G : QuasiFunctor A B g) (i j) :
    CohomologyMap (B.homComplex j (g i)) (G.bimodule.c i j) :=
  .atLeft (G.bimodule.pairRight ..) (G.degree_mark i)

namespace Transformation
variable (u : Transformation F G) (v : Transformation G H)

def app (i : I) : B.cohomHom (f i) (g i) :=
  (G.atChart i _).inv (G.universal i _) (u.fiberH (F.mark i))

lemma act (i : I) : u.fiberH (F.mark i) = G.mark i ◁ u.app i :=
  ((G.atChart i _).apply_inv (G.universal i _) _).symm

lemma gr (i : I) : Homogeneous 0 (u.app i) :=
  CohomologyMap.graded _ <| u.fiberH.graded (F.degree_mark i)

lemma natural {i j} (x : A.cohomHom i j) :
    G.mapCohomology x ⋄ u.app i = u.app j ⋄ F.mapCohomology x := by
  apply (G.universal ..).injective
  dsimp only
  rw [← rightAction_assoc, G.lift_mark, actions_commute, ← act, ← rightAction_assoc, ← act,
      ← DerivedHom.fiberH_rightAct, F.lift_mark, DerivedHom.fiberH_leftAct]

abbrev comp : Transformation F H := u ≫ v

abbrev one (F : QuasiFunctor A B f) : Transformation F F := 𝟙 _

lemma one_app (i : I) : (one F).app i = B.one (f i) := by
  apply (F.universal ..).injective
  dsimp only
  rw [← act, rightAction_one, DerivedHom.fiberH_id]

lemma comp_app (i : I) : (u.comp v).app i = v.app i ⋄ u.app i := by
  apply (H.universal ..).injective
  dsimp only
  rw [← act, DerivedHom.fiberH_comp, act, DerivedHom.fiberH_rightAct, act, rightAction_assoc]

abbrev pre {k} (P : QuasiFunctor C A k) : Transformation (P.compose F) (P.compose G) :=
  u.prepend P.bimodule

abbrev post {k} (P : QuasiFunctor B C k) : Transformation (F.compose P) (G.compose P) :=
  u.append P.bimodule

lemma pre_app {k} (P : QuasiFunctor C A k) (i : K) : (u.pre P).app i = u.app (k i) := by
  apply ((P.compose G).universal ..).injective
  dsimp only
  rw [← act (u.pre P) i]
  dsimp only [pre, compose]
  rw [DerivedHom.prepend_barPair, act, barPairing_rightAction]

lemma post_app {k} (P : QuasiFunctor B C k) (i : I) :
    (u.post P).app i = P.mapCohomology (u.app i) := by
  apply ((G.compose P).universal ..).injective
  dsimp only
  rw [← act (u.post P) i]
  dsimp only [post, compose]
  rw [DerivedHom.append_barPair, act, barPairing_rightAction, lift_mark, barPairing_balance]

abbrev op [IsIso u] : Transformation G F := inv u

def iso [IsIso u] (i : I) : CohomologyIso B (f i) (g i) :=
  ⟨_, u.gr i, _, u.op.gr i, by
    have a : u.op.comp u = one G := IsIso.inv_hom_id u
    have b : u.comp u.op = one F := IsIso.hom_inv_id u
    exact ⟨by rw [← comp_app,a,one_app], by rw [← comp_app,b,one_app]⟩⟩

lemma isIso (hu : ∀ i, IsInvertible (u.app i)) : IsIso u := by
  apply DerivedHom.isIso_of_fiberH
  intro i j
  apply (Function.Bijective.of_comp_iff _ (F.universal i j)).mp
  simp only [Function.comp_def, DerivedHom.fiberH_rightAct, act, rightAction_assoc]
  apply (G.universal i j).comp
  obtain ⟨y, a, b⟩ := hu i
  refine Function.bijective_iff_has_inverse.mpr ⟨fun z => y ⋄ z, ?_, ?_⟩ <;>
    intro x <;> dsimp only
  · rw [← cohomComp_assoc, b, id_cohomComp]
  · rw [← cohomComp_assoc, a, id_cohomComp]

lemma comparison [IsIso u] :
    MarkedDG.Comparison F.markedMap G.markedMap (fun i => ArrowUnit.ofIso (u.iso i)) := by
  obtain ⟨z, hz⟩ := DerivedHom.exists_derivedEquiv_of_isIso u
  rw [MarkedDG.comparison_marked]
  exact ⟨u.iso, fun _ => rfl, ⟨⟨z, fun i => by rw [← Zigzag.derivedHom_cohomology, hz, act];rfl⟩⟩⟩

end Transformation

lemma detectedOnCohomology_iff :
    DetectedOnCohomology F.bimodule G.bimodule ↔ ∀ u v : Transformation F G,
      (∀ i, u.app i = v.app i) → u = v := by
  constructor
  · intro h u v e
    apply h
    intro i j x
    obtain ⟨b, rfl⟩ := (F.universal i j).surjective x
    rw [DerivedHom.fiberH_rightAct, DerivedHom.fiberH_rightAct, u.act, v.act, e]
  · intro h u v huv
    refine h _ _ fun i => ?_
    apply (G.universal ..).injective
    dsimp only
    rw [← Transformation.act, ← Transformation.act, huv]

end BigradedDG.Morita.QuasiFunctor

lemma DG.MarkedDG.Comparison.exists_trans {p : I → ArrowUnit B}
    (h : Comparison F.markedMap G.markedMap p) :
    ∃ (u : F.Transformation G), IsIso u ∧ ∀ i, ArrowMonoid.tag (u.app i) = p i := by
  obtain ⟨q, hq, ⟨k⟩⟩ := MarkedDG.comparison_marked.mp h
  let u : F.Transformation G := k.eqv.derivedHom
  refine ⟨u, show IsIso (k.eqv.derivedIso.hom) from inferInstance, fun i => ?_⟩
  rw [← hq, ArrowUnit.val_ofIso]
  congr 1
  apply (G.universal ..).injective
  dsimp only
  rw [← u.act]
  unfold u
  rw [Morita.Zigzag.derivedHom_cohomology, k.app]

end

end OAI.CategoryTheory

/-! ## The cup and cap lift to diagrams -/

namespace OAI.CategoryTheory

open scoped OAI.CategoryTheory.BigradedDG.Morita

noncomputable section

set_option backward.isDefEq.respectTransparency false

open DG
open _root_.CategoryTheory Functor Category
open Function (Bijective Surjective Injective)
open OAI.Algebra.BigradedComplex BigradedDG

variable {I J K : Type} {A : Morita.IndexedCategory I} {B : Morita.IndexedCategory J}
  {C : Morita.IndexedCategory K}
 {f g h : I → J} {F : Morita.QuasiFunctor A B f} {G : Morita.QuasiFunctor A B g}
   {H : Morita.QuasiFunctor A B h}

open DG.MoritaObj.Coherence BigradedDG.Morita.Bimodule DG.DerivedHom
variable {L : Type} {D : Morita.IndexedCategory L}
attribute [local irreducible] BigradedDG.Morita.Bimodule.comp barMap α l r

namespace DG.LiftsComponents

lemma whiskerL {Q Q' : Morita.Bimodule B C} (v : DerivedHom Q Q') :
    LiftsComponents (postBar (A := A) Q) (postBar Q') (fun P => prepend P v) := by
  have s {Q Q' : Morita.Bimodule B C} (u : Q ⟶ Q') :
      LiftsComponents (postBar (A := A) Q) (postBar Q') (fun P => prepend P (ho u)) := by
    simp only [prepend_ho]
    exact strict ⟨_, fun {P P'} h => by
      change barMap h _ ≫ barMap _ u = barMap _ u ≫ barMap h _
      rw [← barMap_comp, ← barMap_comp, id_comp, comp_id, id_comp, comp_id]⟩
  induction v using DerivedHom.induct with
  | arr u => exact s u
  | @rev _ _ f wf =>
    simp only [← IsIso.Iso.inv_hom, ← inv_prepend]
    apply inverse
    rw [WeakEq.isoHo_hom]
    exact s _
  | comp _ _ i j =>
    simp only [prepend_comp]
    exact i.comp j

lemma right :
    LiftsComponents (postBar (A := A) B.diagonal) (𝟭 _) (fun P => (r P).hom) := by
  simp only [r_hom]
  exact strict ⟨_, fun {_ _} h => rightAug_naturality h⟩

lemma alphaL (Q : Morita.Bimodule B C) (R : Morita.Bimodule C D) :
    LiftsComponents (postBar (A := A) (Q ⊚ R)) (postBar Q ⋙ postBar R)
      (fun P => (α P Q R).inv) := by
  simp only [α_inv]
  exact strict ⟨_, fun {_ _} h => by
    change barMap h (𝟙 (Q ⊚ R)) ≫ _ = _ ≫ _
    rw [← barMap_id]
    exact barMap_naturality h _ _⟩

end DG.LiftsComponents

lemma BigradedDG.Morita.RightAdjoint.natural_cupRight (d : Morita.RightAdjoint F) :
    LiftsComponents (𝟭 _) (postBar (A := C) F.bimodule ⋙ postBar d.bimodule) d.cupRight := by
  unfold Morita.RightAdjoint.cupRight
  refine LiftsComponents.comp ?_ ((LiftsComponents.whiskerL _).comp (LiftsComponents.alphaL ..))
  simp only [← IsIso.Iso.inv_hom]
  exact LiftsComponents.right.inverse

lemma BigradedDG.Morita.RightAdjoint.natural_capRight (d : Morita.RightAdjoint F) :
    LiftsComponents (postBar (A := C) d.bimodule ⋙ postBar F.bimodule) (𝟭 _) d.capRight := by
  unfold Morita.RightAdjoint.capRight
  refine LiftsComponents.comp ?_ ((LiftsComponents.whiskerL _).comp LiftsComponents.right)
  simp only [← IsIso.Iso.inv_inv]
  exact (LiftsComponents.alphaL ..).inverse

namespace DG.LiftsComponents

lemma whiskerR {P P' : Morita.Bimodule A B} (v : DerivedHom P P') :
    LiftsComponents (preBar (C := C) P) (preBar P') (fun Q => append v Q) := by
  have s {P P' : Morita.Bimodule A B} (u : P ⟶ P') :
      LiftsComponents (preBar (C := C) P) (preBar P') (fun Q => append (ho u) Q) := by
    simp only [append_ho]
    exact strict ⟨_, fun {_ _} h => by
      change barMap _ h ≫ barMap u _ = barMap u _ ≫ barMap _ h
      rw [← barMap_comp, ← barMap_comp, id_comp, comp_id, id_comp, comp_id]⟩
  induction v using DerivedHom.induct with
  | arr u => exact s u
  | @rev _ _ f wf =>
    simp only [← IsIso.Iso.inv_hom, ← inv_append]
    apply inverse
    rw [WeakEq.isoHo_hom]
    exact s _
  | comp _ _ i j =>
    simp only [append_comp]
    exact i.comp j

lemma left :
    LiftsComponents (preBar (C := B) A.diagonal) (𝟭 _) (fun P => (l P).hom) := by
  simp only [l_hom]
  exact strict ⟨_, fun {_ _} h => leftAug_naturality h⟩

lemma alphaR (P : Morita.Bimodule A B) (Q : Morita.Bimodule B C) :
    LiftsComponents (preBar Q ⋙ preBar P) (preBar (C := D) (P ⊚ Q))
      (fun R => (α P Q R).inv) := by
  simp only [α_inv]
  exact strict ⟨_, fun {_ _} h => by
    change _ ≫ _ = _ ≫ barMap (𝟙 (P ⊚ Q)) h
    rw [← barMap_id]
    exact barMap_naturality _ _ h⟩

end DG.LiftsComponents

lemma BigradedDG.Morita.RightAdjoint.natural_capLeft (d : Morita.RightAdjoint F) :
    LiftsComponents (preBar (C := C) F.bimodule ⋙ preBar d.bimodule) (𝟭 _) d.capLeft :=
  (LiftsComponents.alphaR ..).comp ((LiftsComponents.whiskerR _).comp LiftsComponents.left)

lemma BigradedDG.Morita.RightAdjoint.natural_cupLeft (d : Morita.RightAdjoint F) :
    LiftsComponents (𝟭 _) (preBar (C := C) d.bimodule ⋙ preBar F.bimodule) d.cupLeft := by
  unfold Morita.RightAdjoint.cupLeft
  refine LiftsComponents.comp (G := preBar A.diagonal) ?_ ((LiftsComponents.whiskerR _).comp ?_)
  · simp only [← IsIso.Iso.inv_hom]
    exact LiftsComponents.left.inverse
  · simp only [← IsIso.Iso.inv_inv]
    exact (LiftsComponents.alphaR ..).inverse

attribute [local irreducible] Morita.RightAdjoint.rightAdj Morita.RightAdjoint.leftAdj

theorem DG.LiftsComponents.congr {U : Type*} {V : Type*} [Category* U] [Category* V]
    [Relative V] {F G : U ⥤ V} {p q} (hp : LiftsComponents F G p)
    (e : ∀ z, q z = p z) : LiftsComponents F G q := (funext e).symm ▸ hp

theorem BigradedDG.Morita.RightAdjoint.liftsCones (d : Morita.RightAdjoint F)
    {P : Morita.Bimodule C A} {Q : Morita.Bimodule C B}
    (h : LiftsCones P (Q ⊚ d.bimodule)) : LiftsCones (P ⊚ F.bimodule) Q :=
  LiftsCones.adjoint (l := postBar_derives F.bimodule) (r := postBar_derives d.bimodule)
    d.rightAdj h
    (d.natural_capRight.congr (fun z => d.rightAdj_counit (.of z)))

theorem BigradedDG.Morita.QuasiFunctor.FullyFaithful.liftsCones_append (ff : F.FullyFaithful)
    (P Q : Morita.Bimodule C A) :
    LiftsCones (P ⊚ F.bimodule) (Q ⊚ F.bimodule) ↔ LiftsCones P Q :=
  let d := F.rightAdjointData
  LiftsCones.left_iff (l := postBar_derives F.bimodule) (r := postBar_derives d.bimodule)
    d.rightAdj P Q (fun z => by
      have := d.rightAdj_unit_iso (C := C) ff
      exact inferInstanceAs <| IsIso ((d.rightAdj (C := C)).unit.app (.of z)))
    (d.natural_cupRight.congr (fun z => d.rightAdj_unit (.of z)))
    (d.natural_capRight.congr (fun z => d.rightAdj_counit (.of z)))

theorem BigradedDG.Morita.RightAdjoint.liftsCones_prepend (d : Morita.RightAdjoint F)
    (ff : F.FullyFaithful) (S T : Morita.Bimodule A C) :
    LiftsCones (d.bimodule ⊚ S) (d.bimodule ⊚ T) ↔ LiftsCones S T :=
  LiftsCones.left_iff (l := preBar_derives d.bimodule) (r := preBar_derives F.bimodule)
    d.leftAdj S T (fun z => by
      have := d.leftAdj_unit_iso (C := C) ff
      exact inferInstanceAs <| IsIso ((d.leftAdj (C := C)).unit.app (.of z)))
    (d.natural_cupLeft.congr (fun z => d.leftAdj_unit (.of z)))
    (d.natural_capLeft.congr (fun z => d.leftAdj_counit (.of z)))

theorem BigradedDG.Morita.QuasiFunctor.FullyFaithful.liftsCones_prepend (ff : F.FullyFaithful)
    (gen : B.bundled.Generates f)
    (P Q : Morita.Bimodule B C) :
    LiftsCones (F.bimodule ⊚ P) (F.bimodule ⊚ Q) ↔ LiftsCones P Q := by
  let d := F.rightAdjointData
  have := d.capLeft_iso (C := C) (d.counit_iso ff gen)
  let e (X : Morita.Bimodule B C) := asIso (d.capLeft X)
  rw [← d.liftsCones_prepend ff]
  exact ⟨fun h => h.iso (e P) (e Q), fun h => h.iso (e P).symm (e Q).symm⟩

end

end OAI.CategoryTheory

/-! ## Transport `CoherentEnd` along fully faithful composition -/

namespace OAI.CategoryTheory

noncomputable section

set_option backward.isDefEq.respectTransparency false

open DG
open _root_.CategoryTheory Functor Category
open Function (Bijective Surjective Injective)
open OAI.Algebra.BigradedComplex BigradedDG

variable {I J K : Type} {A : Morita.IndexedCategory I} {B : Morita.IndexedCategory J}
  {C : Morita.IndexedCategory K}
 {f g h : I → J} {F : Morita.QuasiFunctor A B f} {G : Morita.QuasiFunctor A B g}
   {H : Morita.QuasiFunctor A B h}

namespace BigradedDG.Morita.QuasiFunctor
variable {u v : K → I} {U : QuasiFunctor C A u} {V : QuasiFunctor C A v}

lemma FullyFaithful.post_bijective (ff : F.FullyFaithful) :
    Bijective (fun w : Transformation U V => w.post F) :=
  ff.append_bijective ..

lemma FullyFaithful.detectedOnCohomology_post (ff : F.FullyFaithful) (U : QuasiFunctor C A u)
    (V : QuasiFunctor C A v) :
    DetectedOnCohomology (U.compose F).bimodule (V.compose F).bimodule ↔
      DetectedOnCohomology U.bimodule V.bimodule := by
  rw [detectedOnCohomology_iff, detectedOnCohomology_iff]
  constructor
  · intro h x y e
    exact ff.post_bijective.injective (h _ _ fun k => by
      rw [Transformation.post_app, Transformation.post_app, e])
  · intro h x y e
    obtain ⟨a, rfl⟩ := ff.post_bijective.surjective x
    obtain ⟨b, rfl⟩ := ff.post_bijective.surjective y
    rw [h a b]
    intro k
    apply (ff ..).injective
    rw [← Transformation.post_app, ← Transformation.post_app, e]

lemma FullyFaithful.pre_bijective (ff : U.FullyFaithful) (gen : A.bundled.Generates u) :
    Bijective (fun w : Transformation F G => w.pre U) :=
  ff.prepend_bijective gen ..

lemma FullyFaithful.detectedOnCohomology_of_pre (ff : U.FullyFaithful) (gen : A.bundled.Generates u)
    (h : DetectedOnCohomology (U.compose F).bimodule (U.compose G).bimodule) :
    DetectedOnCohomology F.bimodule G.bimodule := by
  rw [detectedOnCohomology_iff] at h ⊢
  intro x y e
  exact (ff.pre_bijective gen).injective (h _ _ fun k => by
    rw [Transformation.pre_app, Transformation.pre_app, e])

lemma FullyFaithful.iso_of_pre (ff : U.FullyFaithful) (gen : A.bundled.Generates u)
    (w : Transformation F G) (h : IsIso (w.pre U)) : IsIso w := by
  obtain ⟨v, hv⟩ :=
    (ff.pre_bijective gen).surjective (show (U.compose G).Transformation (U.compose F)
    from inv (w.pre U))
  dsimp only at hv
  refine ⟨v, ?_, ?_⟩
  · apply (ff.prepend_bijective gen ..).injective
    dsimp only
    rw [DerivedHom.prepend_comp, DerivedHom.prepend_id]
    change w.pre U ≫ v.pre U = _
    rw [hv, IsIso.hom_inv_id]
    rfl
  · apply (ff.prepend_bijective gen ..).injective
    dsimp only
    rw [DerivedHom.prepend_comp, DerivedHom.prepend_id]
    change v.pre U ≫ w.pre U = _
    rw [hv, IsIso.inv_hom_id]
    rfl

end BigradedDG.Morita.QuasiFunctor

namespace DG.MarkedDG
variable {X Y Z : MarkedDG} {a : X ⟶ Y} {b : Y ⟶ Z}

theorem QuasiFullyFaithful.coherentEnd_post (ff : QuasiFullyFaithful b) :
    CoherentEnd (a ≫ b) ↔ CoherentEnd a := by
  induction a using induction with | named _ F =>
  induction b using induction with | named _ G =>
  have full : G.FullyFaithful := ff
  rw [← marked_comp, coherentEnd_marked, coherentEnd_marked]
  exact and_congr (full.liftsCones_append ..) (full.detectedOnCohomology_post ..)

theorem QuasiFullyFaithful.coherentEnd_of_pre (ff : QuasiFullyFaithful a)
    (gen : Y.dg.bundled.Generates a.obj)
    (h : CoherentEnd (a ≫ b)) : CoherentEnd b := by
  induction a using induction with | named _ F =>
  induction b using induction with | named _ G =>
  have full : F.FullyFaithful := ff
  rw [← marked_comp, coherentEnd_marked] at h
  exact (coherentEnd_marked G).mpr ⟨(full.liftsCones_prepend gen ..).mp h.1,
    full.detectedOnCohomology_of_pre gen h.2⟩

private lemma generates_of_dk (dk : DKEquivalence a) : Y.dg.bundled.Generates a.obj := by
  rw [Morita.BundledCategory.generates_iff]
  intro y
  obtain ⟨x, t, ⟨p, _⟩⟩ := dk.cover y
  exact .split p.val p.inv p.inverse_laws.2 (.of ⟨x, rfl⟩)

theorem DKEquivalence.coherentEnd_pre (dk : DKEquivalence a) :
    CoherentEnd (a ≫ b) ↔ CoherentEnd b := by
  refine ⟨dk.qff.coherentEnd_of_pre (generates_of_dk dk), fun h => ?_⟩
  obtain ⟨s, p, v⟩ := dk.lift (𝟙 Y)
  have ds := dk.of_comp_left (v.dk (dk_of_iso _))
  apply ds.qff.coherentEnd_of_pre (generates_of_dk ds)
  have w := v.post b
  rw [id_comp, assoc] at w
  exact h.comparison w

end DG.MarkedDG

end

end OAI.CategoryTheory
