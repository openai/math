import OAI.CategoryTheory.BigradedDG.KernelAdjunctions
import OAI.CategoryTheory.HorizontalBar.FreeBasis

/-!
Quasi-functors between algebras are taken up to marked equivalence. Composition and the induced maps
on cohomology respect this relation.
-/

/-! ## DGA arrows at π₀ -/

namespace OAI.CategoryTheory.BigradedDG.Morita

noncomputable section

open OAI.Algebra.BigradedComplex BigradedDG
open Function

variable {A B C D : Morita.DGAlgebra}

private def quasiFunctorSetoid (A B : Morita.DGAlgebra) : Setoid (AlgebraMorphism A B) where
  r F G := Nonempty (F.MarkedIso G)
  iseqv := ⟨fun F => ⟨.refl F⟩, by rintro _ _ ⟨p⟩; exact ⟨p.symm⟩,
    by rintro _ _ _ ⟨p⟩ ⟨q⟩; exact ⟨p.trans q⟩⟩

def AlgebraMorphismClass (A B : Morita.DGAlgebra) : Type 1 := Quotient (quasiFunctorSetoid A B)

def QuasiFunctor.algebraClass (F : AlgebraMorphism A B) : AlgebraMorphismClass A B :=
  Quotient.mk _ F

namespace AlgebraMorphismClass

lemma ofMorphism_eq {F G : AlgebraMorphism A B} :
    F.algebraClass = G.algebraClass ↔ Nonempty (F.MarkedIso G) :=
  ⟨Quotient.exact, by intro h; apply Quotient.sound; exact h⟩

def representative (f : AlgebraMorphismClass A B) : AlgebraMorphism A B := Quotient.out f

lemma ofMorphism_representative (f : AlgebraMorphismClass A B) :
    f.representative.algebraClass = f :=
  Quotient.out_eq f

@[elab_as_elim] lemma ind {motive : AlgebraMorphismClass A B → Prop}
    (ofAlgebraClass : ∀ F, motive (QuasiFunctor.algebraClass F))
    (f) : motive f :=
  f.ofMorphism_representative ▸ ofAlgebraClass f.representative

def comp (f : AlgebraMorphismClass A B) (g : AlgebraMorphismClass B C) : AlgebraMorphismClass A C :=
  Quotient.lift₂ (fun F G => (F.compose G).algebraClass)
    (by rintro _ _ _ _ ⟨p⟩ ⟨q⟩; exact ofMorphism_eq.mpr ⟨(p.append _).trans (q.prepend _)⟩) f g

scoped infixr:80 " ≫ₜ " => comp

lemma ofMorphism_comp (F : AlgebraMorphism A B) (G : AlgebraMorphism B C) :
    (F.compose G).algebraClass = F.algebraClass ≫ₜ G.algebraClass := rfl

lemma assoc (f : AlgebraMorphismClass A B) (g : AlgebraMorphismClass B C)
    (h : AlgebraMorphismClass C D) :
    (f ≫ₜ g) ≫ₜ h = f ≫ₜ g ≫ₜ h := by
  induction f using ind with | ofAlgebraClass F =>
  induction g using ind with | ofAlgebraClass G =>
  induction h using ind with | ofAlgebraClass H =>
  exact (ofMorphism_eq.mpr ⟨.assoc F G H⟩).symm

def id (A : Morita.DGAlgebra) : AlgebraMorphismClass A A := A.identity.algebraClass

lemma id_comp (f : AlgebraMorphismClass A B) : id A ≫ₜ f = f := by
  induction f using ind with | ofAlgebraClass F =>
  rw [id, ←ofMorphism_comp, ofMorphism_eq]
  exact ⟨F.bimodule.leftUnit, fun i => (F.bimodule.leftUnit_barPairing _ _).trans
      (one_leftAction _)⟩

lemma comp_id (f : AlgebraMorphismClass A B) : f ≫ₜ id B = f := by
  induction f using ind with | ofAlgebraClass F =>
  rw [id, ←ofMorphism_comp, ofMorphism_eq]
  exact ⟨F.bimodule.rightUnit, fun i => (F.bimodule.rightUnit_barPairing _ _).trans
      (rightAction_one _)⟩

def onCohomology (f : AlgebraMorphismClass A B) :
    CohomologyMap (A.homComplex () ()) (B.homComplex () ()) :=
  Quotient.lift (fun F => F.mapCohomology)
    (by rintro _ _ ⟨p⟩; exact DFunLike.ext _ _ p.map) f

def algebraMap (f : AlgebraMorphismClass A B) : AlgebraCohomology A →ₐ[ℂ] AlgebraCohomology B :=
  AlgHom.ofLinearMap f.onCohomology.toLinearMap
    (by induction f using ind with | ofAlgebraClass F => exact F.mapCohomology_one ())
    (by induction f using ind with | ofAlgebraClass F => exact F.mapCohomology_mul)

lemma ofMorphism_onCohomology (F : AlgebraMorphism A B) :
    F.algebraClass.onCohomology = F.mapCohomology := rfl

lemma ofMorphism_algebraMap (F : AlgebraMorphism A B) : F.algebraClass.algebraMap = F.ring := rfl

lemma algebraMap_cls (f : AlgebraMorphismClass A B) (x) :
    (f.algebraMap x).val = f.onCohomology x.val := rfl

lemma comp_onCohomology (f : AlgebraMorphismClass A B) (g : AlgebraMorphismClass B C) (x) :
    (f ≫ₜ g).onCohomology x = g.onCohomology (f.onCohomology x) := by
  induction f using ind with | ofAlgebraClass F =>
  induction g using ind with | ofAlgebraClass G => exact F.compose_h G x

lemma id_onCohomology (x) : (id A).onCohomology x = x :=
  (id_cohomComp _).symm.trans (A.identity.lift_mark x) |>.trans (cohomComp_id x)

lemma comp_algebraMap (f : AlgebraMorphismClass A B) (g : AlgebraMorphismClass B C) (x) :
    (f ≫ₜ g).algebraMap x = g.algebraMap (f.algebraMap x) := comp_onCohomology f g x

lemma id_algebraMap (x) : (id A).algebraMap x = x := id_onCohomology x

def IsIso (f : AlgebraMorphismClass A B) : Prop := Bijective f.onCohomology

lemma ofMorphism_isIso (F : AlgebraMorphism A B) : F.algebraClass.IsIso ↔ F.FullyFaithful :=
  ⟨fun b _ _ => b, fun b => b () ()⟩

def inverse (F : AlgebraMorphism A B) (ff : F.FullyFaithful) (r : RightAdjoint F) :
    AlgebraMorphism B A where
  bimodule := r.bimodule
  mark := r.generator
  degree_mark := r.generator_gr
  universal i j := by
    erw [←funext (r.generator_turn (i := j) (j := i))]
    exact ((r.generator_corepresentable j).bij i).comp (ff _ _)

lemma inverse_hom (F : AlgebraMorphism A B) (ff : F.FullyFaithful) (r : RightAdjoint F) :
    F.algebraClass ≫ₜ (inverse F ff r).algebraClass = id A ∧ (inverse F ff r).algebraClass ≫ₜ
      F.algebraClass = id B := by
  rw [←ofMorphism_comp, ←ofMorphism_comp, id, id, ofMorphism_eq, ofMorphism_eq]
  exact ⟨⟨(A.identity.pathOfMark (F.compose (inverse F ff r)) r.unit (by
    dsimp only [IndexedCategory.identity, QuasiFunctor.compose, inverse, _root_.id]; exact r.unit_point)).symm⟩,
    ⟨((inverse F ff r).compose F).pathOfMark B.identity r.counit (by
      dsimp only [IndexedCategory.identity, QuasiFunctor.compose, inverse, _root_.id]; exact r.generator_contract)⟩⟩

lemma isIso_iff (f : AlgebraMorphismClass A B) :
    f.IsIso ↔ ∃ g, f ≫ₜ g = id A ∧ g ≫ₜ f = id B := by
  constructor
  · induction f using ind with | ofAlgebraClass F =>
    intro hf
    exact ⟨_, inverse_hom F ((ofMorphism_isIso F).mp hf) F.rightAdjointData⟩
  · rintro ⟨g, left, right⟩
    have a : LeftInverse g.onCohomology f.onCohomology := fun x => by rw [←comp_onCohomology,left,id_onCohomology]
    have b : RightInverse g.onCohomology f.onCohomology := fun x => by rw [←comp_onCohomology,right,id_onCohomology]
    exact ⟨a.injective, b.surjective⟩

namespace IsIso

variable {f : AlgebraMorphismClass A B} (hf : f.IsIso)

def inv : AlgebraMorphismClass B A := Classical.choose ((isIso_iff f).mp hf)

lemma left : f ≫ₜ hf.inv = id A :=
  (Classical.choose_spec ((isIso_iff f).mp hf)).1

lemma right : hf.inv ≫ₜ f = id B :=
  (Classical.choose_spec ((isIso_iff f).mp hf)).2

lemma inv_isIso : hf.inv.IsIso := (isIso_iff _).mpr ⟨_, hf.right, hf.left⟩

include hf

lemma cancel_left {g g' : AlgebraMorphismClass B C} (e : f ≫ₜ g = f ≫ₜ g') : g = g' := by
  have := congrArg (fun x => hf.inv ≫ₜ x) e
  simpa only [←assoc, hf.right, id_comp] using this

lemma cancel_right {g g' : AlgebraMorphismClass C A} (e : g ≫ₜ f = g' ≫ₜ f) : g = g' := by
  have := congrArg (fun x => x ≫ₜ hf.inv) e
  simpa only [assoc, hf.left, comp_id] using this

lemma comp {g : AlgebraMorphismClass B C} (hg : g.IsIso) : (f ≫ₜ g).IsIso := by
  rw [IsIso, funext (comp_onCohomology f g)]
  exact Bijective.comp hg hf

lemma bijective : Bijective f.onCohomology := hf

lemma algebraMap_bijective : Bijective f.algebraMap := hf

end IsIso

lemma isIso_id (A) : (id A).IsIso :=
  (isIso_iff _).mpr ⟨_, id_comp (id A), id_comp _⟩

def ofFunctor (s : DGFunctor A B) : AlgebraMorphismClass A B :=
  QuasiFunctor.algebraClass (toQuasiFunctor s)

lemma ofFunctor_onCohomology (s : DGFunctor A B) :
    (ofFunctor s).onCohomology = CohomologyMap.ofMap (s.map () ()) :=
  DFunLike.ext _ _ (toQuasiFunctor_cohomology s () ())

lemma ofFunctor_isIso (s : DGFunctor A B) :
    (ofFunctor s).IsIso ↔ (s.map () ()).QuasiIso := by
  rw [IsIso, ofFunctor_onCohomology, quasi_iff_total]; rfl

lemma ofFunctor_id : ofFunctor (.id A.toCategory) = id A := rfl

lemma restrict (F : AlgebraMorphism B C) (s : DGFunctor A B) :
    QuasiFunctor.algebraClass (F.res s) = ofFunctor s ≫ₜ F.algebraClass :=
  ofMorphism_eq.mpr ⟨.mk (F.bimodule.asRestriction s)
    (fun i => F.bimodule.asRestriction_h s (i := i) (F.mark (s.obj i)))⟩

lemma ofFunctor_comp (s : DGFunctor A B) (t : DGFunctor B C) :
    ofFunctor (t.comp s) = ofFunctor s ≫ₜ ofFunctor t :=
  restrict (toQuasiFunctor t) s

lemma post (F : AlgebraMorphism A B) (G : AlgebraMorphism A D) (t : DGFunctor B D)
    (z : DerivedMap F.bimodule (G.bimodule.resR t)) (mark : z.cohomMap (F.mark ()) = G.mark ()) :
    F.algebraClass ≫ₜ ofFunctor t = G.algebraClass := by
  apply ofMorphism_eq.mpr
  refine ⟨(F.compose (toQuasiFunctor t)).pathOfMark G
    ((z.append _).trans (G.bimodule.returnMap t).toZigzag) ?_⟩
  rintro ⟨⟩
  change ((z.append (toQuasiFunctor t).bimodule).trans (G.bimodule.returnMap t).toZigzag).cohomMap
    (F.mark () ⋈ (toQuasiFunctor t).mark (_root_.id ())) = _
  rw [Zigzag.trans_cohomMap, Zigzag.append_barPairing (x := F.mark ()), BimoduleMap.toZigzag_h,
    Bimodule.returnMap_barPairing]
  exact mark

lemma square (F : AlgebraMorphism A B) (G : AlgebraMorphism C D) (s : DGFunctor A C)
    (t : DGFunctor B D)
    (z : DerivedMap F.bimodule (G.bimodule.res s t)) (mark : z.cohomMap (F.mark ()) =
        G.mark (s.obj ())) :
    F.algebraClass ≫ₜ ofFunctor t = ofFunctor s ≫ₜ G.algebraClass := by
  rw [←restrict]
  exact post _ _ _ z mark

end AlgebraMorphismClass

end

end OAI.CategoryTheory.BigradedDG.Morita
