import OAI.CategoryTheory.DG.DGCat.HomVectors
import OAI.CategoryTheory.DG.LocalizationModels
import OAI.CategoryTheory.DG.MatchingAcyclicity
import OAI.CategoryTheory.DG.SiftedTensor
import OAI.CategoryTheory.DG.SplitDiagram.AlgebraLocalization
import OAI.CategoryTheory.DG.TensorLocalization
import OAI.Geometry.ExoticSphere.BoundaryProjections

/-!
Isomorphic derived diagrams agree on labels. Denominators on individual colors propagate along
splittings, so localization can be checked on colors.
-/

namespace OAI.Geometry.ExoticSphere

noncomputable section

set_option genInjectivity false

namespace BigradedTrace
open _root_.CategoryTheory Category MonoidalCategory
open OAI.Algebra.BigradedComplex OAI.CategoryTheory.BigradedDG OAI.CategoryTheory.DG

set_option backward.isDefEq.respectTransparency false

open Incidence SlotAction

variable {σ : Bool} {v : Set Incidence.Seam} {A B C : VertexColor σ v → Morita.DGAlgebra}
variable {x y : LabeledDiagram A}

private def lift (x : LabeledDiagram A)
    {X : SplitDiagram (TermContext (VertexColor σ v)) Morita.DGAlgebra} (a : X ⟶ x.diagram)
      (wa : WeakEq a) : LabeledDiagram A where
  diagram := X
  segal := by
    intro d s t m n c
    apply ((wa s).tensor (wa t)).left.mp
    rw [← a.split]
    exact (wa d).comp (x.segal c)
  label c := ho (a.app _) ≫ x.label c
  iso c := by
    have : IsIso (ho (a.app ctx⟦c⟧)) := (wa _).isIso
    infer_instance

private def push (x : LabeledDiagram A)
    {X : SplitDiagram (TermContext (VertexColor σ v)) Morita.DGAlgebra} (a : x.diagram ⟶ X)
      (wa : WeakEq a) : LabeledDiagram A where
  diagram := X
  segal := by
    intro d s t m n c
    apply (wa d).right.mp
    rw [a.split]
    exact (x.segal c).comp ((wa s).tensor (wa t))
  label c := (wa _).isoHo.inv ≫ x.label c
  iso _ := by infer_instance

theorem derivedAgreement_iff :
    DerivedAgreement x y ↔ ∃ d : DerivedHom x.diagram y.diagram, IsIso d ∧
      ∀ c, SplitDiagram.derivedEval ctx⟦c⟧ d ≫ y.label c = x.label c := by
  constructor
  · intro r
    induction r with
    | refl => exact ⟨𝟙 _,by infer_instance, by simp⟩
    | step q w e =>
      refine ⟨ho q.f, w.isIso, fun c => ?_⟩
      replace e := e c
      unfold DiagramMap.run at e
      rw [SplitDiagram.derivedEval_ho]
      exact (IsIso.inv_comp_eq ..).mp e |>.trans (comp_id _)

    | symm _ h =>
      obtain ⟨d, i, r⟩ := h
      exact ⟨inv d, by infer_instance, fun c => by
        rw [← r c, ← assoc, ← HoAction.comp, IsIso.inv_hom_id, HoAction.id, id_comp]⟩
    | trans _ _ h k =>
      obtain ⟨d, i, r⟩ := h
      obtain ⟨d', i', r'⟩ := k
      exact ⟨d ≫ d', by infer_instance, fun c => by
        rw [HoAction.comp, assoc, r', r]⟩
  · rintro ⟨d, i, r⟩
    obtain ⟨_, a, _, g, b, wa, wb, e⟩ :=
      DGLocalization.detectsAlgebraLocalizations.hasThreeArrowFractions d
    have wg : WeakEq g := DGLocalization.detectsAlgebraLocalizations.sat g (by
      have := wa.isIso; have := wb.isIso
      rw [← e]; infer_instance)
    refine .trans (.symm (x := lift x a wa) ?_)
      (.trans (y := push y b wb) ?_ (.symm ?_))
    · refine DerivedAgreement.step ⟨a⟩ wa ?_
      intro c
      exact IsIso.inv_hom_id _
    · refine DerivedAgreement.step ⟨g⟩ wg ?_
      intro c
      unfold DiagramMap.run
      suffices SplitDiagram.derivedEval ctx⟦c⟧ (ho g) ≫ (push y b wb).label c =
          (lift x a wa).label c by
        rw [SplitDiagram.derivedEval_ho] at this
        rw [this, IsIso.inv_hom_id]
      rw [← e, HoAction.comp, HoAction.comp, SplitDiagram.derivedEval_ho,
          SplitDiagram.derivedEval_ho]
      dsimp only [push, lift]
      rw [assoc, assoc, ← (show WeakEq (b.app ctx⟦c⟧) from wb _).isoHo_hom, Iso.hom_inv_id_assoc, r]

    · refine DerivedAgreement.step ⟨b⟩ wb ?_
      intro c
      unfold DiagramMap.run
      change inv (y.label c) ≫ (show WeakEq (b.app ctx⟦c⟧) from wb _).isoHo.hom ≫
        (show WeakEq (b.app ctx⟦c⟧) from wb _).isoHo.inv ≫ _ = _
      rw [Iso.hom_inv_id_assoc, IsIso.inv_hom_id]

end BigradedTrace

end

end OAI.Geometry.ExoticSphere

/-! Localization via cohomology generators. -/

namespace OAI.Geometry.ExoticSphere

noncomputable section

set_option genInjectivity false

namespace BigradedTrace
open _root_.CategoryTheory Category MonoidalCategory
open OAI.Algebra.BigradedComplex OAI.CategoryTheory.BigradedDG OAI.CategoryTheory.DG

set_option backward.isDefEq.respectTransparency false

variable {A B C : Morita.DGAlgebra}

abbrev homologyMap (f : DerivedHom A B) := (DerivedBimodule.quasiFunctorClass f).algebraMap

theorem homologyMap_comp (f : DerivedHom A B) (g : DerivedHom B C) (x) :
    homologyMap (f ≫ g) x = homologyMap g (homologyMap f x) := by
  rw [homologyMap, DerivedBimodule.quasiFunctorClass_comp,
      Morita.AlgebraMorphismClass.comp_algebraMap]

theorem homologyMap_id (x : Morita.AlgebraCohomology A) :
    homologyMap (𝟙 (Ho.of A)) x = x := by
  rw [homologyMap, DerivedBimodule.quasiFunctorClass_id, Morita.AlgebraMorphismClass.id_algebraMap]

abbrev denominatorImages (S : AlgebraDenominators A) := HomogeneousClass.ringElement '' S

theorem inverts_denominatorImages (S : AlgebraDenominators A) (f : DerivedHom A B) :
    InvertsAlg S f ↔ ∀ x ∈ denominatorImages S, IsUnit (homologyMap f x) :=
  by rw [invertsAlg_iff,denominatorImages,Set.forall_mem_image]; rfl

variable {S : AlgebraDenominators A} {T : AlgebraDenominators B} {f : DerivedHom A B}

theorem maps_denominatorImages (h : Set.MapsTo (homologyMap f) (denominatorImages S)
      (denominatorImages T)) :
    MapsAlg S T f := by
  obtain ⟨_, g, hg⟩ := T.exists_localizes
  rw [MapsAlg.test hg, inverts_denominatorImages]
  intro x hx; rw [homologyMap_comp]
  exact (inverts_denominatorImages ..).mp hg.inverts _ (h hx)

theorem through_denominatorImages [IsIso f] {g : DerivedHom B C} (hg : LocalizesAlg T g)
    (h : homologyMap f '' denominatorImages S = denominatorImages T) : LocalizesAlg S (f ≫ g) := by
  refine localizesAlg_iff.mpr ⟨MapsAlg.post (maps_denominatorImages
        (Set.mapsTo_iff_image_subset.mpr h.le)) hg.inverts, ?_⟩
  intro D d hd
  have hi : MapsAlg T S (inv f) := by
    apply maps_denominatorImages
    rw [← h]
    rintro _ ⟨x, hx, rfl⟩
    rw [← homologyMap_comp, IsIso.hom_inv_id, homologyMap_id]; exact hx
  obtain ⟨a, ha, u⟩ := hg.lifts (hi.post hd)
  refine ⟨a, ?_, fun b hb => u b ?_⟩
  · beta_reduce; rw [assoc, ha, IsIso.hom_inv_id_assoc]
  · change (f ≫ g) ≫ b = d at hb
    rw [← hb, assoc, IsIso.inv_hom_id_assoc]

open OAI.CategoryTheory.DG.DGCat

private abbrev unitMap (A : Morita.DGAlgebra) : 𝟙_ Morita.DGAlgebra ⟶ A :=
  point (A := A.toCategory) ()

private theorem denominatorImages_first (s : HomogeneousClass A.toCategory) (B : Morita.DGAlgebra) :
    HomogeneousClass.ringElement ((s.map (rightPt _ (B := B.toCategory) ())).map
      (Morita.DGAlgebra.binary A B).hom) = Morita.tensorClass s.ringElement 1 := by
  rw [← HomogeneousClass.map_comp]
  have e : rightPt A.toCategory (B := B.toCategory) () ≫ (Morita.DGAlgebra.binary A B).hom =
      Morita.DGAlgebra.asCategory.map ((ρ_ A).inv ≫ A ◁ unitMap B) := rfl
  rw [e, denom_ringElement_map, ← DerivedBimodule.quasiFunctorClass_ho]
  exact RestorationSquare.pair_identity_left ..

private theorem denominatorImages_last (s : HomogeneousClass B.toCategory) (A : Morita.DGAlgebra) :
    HomogeneousClass.ringElement ((s.map (leftPt (A := A.toCategory) () _)).map
      (Morita.DGAlgebra.binary A B).hom) = Morita.tensorClass 1 s.ringElement := by
  rw [← HomogeneousClass.map_comp]
  have e : leftPt (A := A.toCategory) () B.toCategory ≫ (Morita.DGAlgebra.binary A B).hom =
      Morita.DGAlgebra.asCategory.map ((λ_ B).inv ≫ unitMap A ▷ B) := rfl
  rw [e, denom_ringElement_map, ← DerivedBimodule.quasiFunctorClass_ho]
  exact RestorationSquare.pair_identity_right ..

abbrev jointDenominators (L : Set (Morita.AlgebraCohomology A))
    (M : Set (Morita.AlgebraCohomology B)) :
    Set (Morita.AlgebraCohomology (A ⊗ B)) :=
  ((fun x => Morita.tensorClass x 1) '' L) ∪ (Morita.tensorClass 1 '' M)

theorem denominatorImages_pair (S : AlgebraDenominators A) (T : AlgebraDenominators B) :
    denominatorImages (S.pair T) = jointDenominators (denominatorImages S)
      (denominatorImages T) := by
  ext x
  simp only [denominatorImages, AlgebraDenominators.pair, Denominators.tensor, Denominators.image,
      Set.mem_image,
    Set.mem_iUnion, Set.mem_union, jointDenominators]
  constructor
  · rintro ⟨_,⟨_,(⟨⟨⟩,s,hs,rfl⟩|⟨⟨⟩,s,hs,rfl⟩),rfl⟩,rfl⟩
    · exact .inl ⟨_, ⟨s, hs, rfl⟩, (denominatorImages_first ..).symm⟩
    · exact .inr ⟨_, ⟨s, hs, rfl⟩, (denominatorImages_last ..).symm⟩
  · rintro (⟨_,⟨s,hs,rfl⟩,rfl⟩|⟨_,⟨s,hs,rfl⟩,rfl⟩)
    · exact ⟨_, ⟨_, .inl ⟨(), s, hs, rfl⟩, rfl⟩, denominatorImages_first ..⟩
    · exact ⟨_, ⟨_, .inr ⟨(), s, hs, rfl⟩, rfl⟩, denominatorImages_last ..⟩

end BigradedTrace

end

end OAI.Geometry.ExoticSphere

/-! Generators on colors propagate to marks admitting interpolation. -/

namespace OAI.Geometry.ExoticSphere

noncomputable section

set_option genInjectivity false

namespace BigradedTrace
open _root_.CategoryTheory Category MonoidalCategory
open OAI.Algebra.BigradedComplex OAI.CategoryTheory.BigradedDG OAI.CategoryTheory.DG

set_option backward.isDefEq.respectTransparency false

open Incidence SlotAction

variable {σ : Bool} {v : Set Incidence.Seam}
variable {A B C D : VertexColor σ v → Morita.DGAlgebra}

abbrev Denominators (A : VertexColor σ v → Morita.DGAlgebra) :=
  ∀ a, Set (Morita.AlgebraCohomology (A a))

def MapsDenominators {A B : VertexColor σ v → Morita.DGAlgebra} (S : BigradedTrace.Denominators A)
    (T : BigradedTrace.Denominators B)
    (L : ∀ a, DerivedHom (A a) (B a)) : Prop :=
  ∀ a, Set.MapsTo (homologyMap (L a)) (S a) (T a)

structure PreservesDegreeSets (S : BigradedTrace.Denominators A) (x : LabeledDiagram A) : Prop where
  gr (a) : HomogeneousSet (S a)
  op {a b} {f : ctx⟦a⟧ ⟶ ctx⟦b⟧} (hf : Active f) :
    Set.MapsTo (homologyMap (x.run hf)) (S a) (S b)

theorem PreservesDegreeSets.mk' {S : BigradedTrace.Denominators A} {x : LabeledDiagram A}
    (gr : ∀ a, HomogeneousSet (S a))
    (leg : ∀ i hi l, Set.MapsTo (homologyMap (x.leg i hi l)) (S .band) (S _))
    (rot : ∀ u h, Set.MapsTo (homologyMap (x.run (slotTurn_active v u h))) (S .band) (S .band)) :
    PreservesDegreeSets S x := by
  refine ⟨gr, ?_⟩
  intro a b f hf
  induction f, hf using unary_induction with
  | unit => rw [LabeledDiagram.run_id]; intro s h; rw [homologyMap_id]; exact h
  | rotate => exact rot ..
  | leg => exact leg ..
  | comp hf hg x y =>
    rw [LabeledDiagram.run_comp _ hf hg]
    intro s h; rw [homologyMap_comp]; exact y (x h)

theorem PreservesDegreeSets.unsigned {A : VertexColor false v → Morita.DGAlgebra}
    {S : BigradedTrace.Denominators A} {x : LabeledDiagram A}
    (gr : ∀ a, HomogeneousSet (S a))
    (leg : ∀ i hi l, Set.MapsTo (homologyMap (x.leg i hi l)) (S .band) (S _)) :
    PreservesDegreeSets S x := by
  refine mk' gr leg ?_
  intro u h
  obtain rfl := h rfl
  rw [x.run_congr (hg := Active.id _) (slotTurn_one false v), LabeledDiagram.run_id]
  intro s h; rw [homologyMap_id]; exact h

theorem PreservesDegreeSets.signed {A : VertexColor true v → Morita.DGAlgebra}
    {S : BigradedTrace.Denominators A} {x : LabeledDiagram A}
    (gr : ∀ a, HomogeneousSet (S a))
    (leg : ∀ i hi l, Set.MapsTo (homologyMap (x.leg i hi l)) (S .band) (S _))
    (rot : ∀ u, Set.MapsTo (homologyMap (x.turn u)) (S .band) (S .band)) :
    PreservesDegreeSets S x :=
  mk' gr leg (fun u _ => rot u)

variable {a : VertexColor σ v} {i j k : TermContext (VertexColor σ v)}

def reach (x : LabeledDiagram A) {f : ctx⟦a⟧ ⟶ i} (hf : Active f) :
    DerivedHom (A a) (x.diagram.obj i) :=
  inv (x.label a) ≫ ho (x.diagram.map hf)

def propagatedDenominators (S : BigradedTrace.Denominators A) (x : LabeledDiagram A)
    (i : TermContext (VertexColor σ v)) :
    Set (Morita.AlgebraCohomology (x.diagram.obj i)) :=
  {t | ∃ a f hf s, s ∈ S a ∧ homologyMap (reach x (f := f) hf) s = t}

abbrev generatedDenominators (S : BigradedTrace.Denominators A) (x : LabeledDiagram A) (i) :=
  algDenoms (propagatedDenominators S x i)

variable {S : BigradedTrace.Denominators A} {x : LabeledDiagram A}

theorem PreservesDegreeSets.foot (h : PreservesDegreeSets S x) (i) :
    denominatorImages (generatedDenominators S x i) = propagatedDenominators S x i := by
  apply HomogeneousSet.range
  rintro _ ⟨a, f, hf, s, hs, rfl⟩
  obtain ⟨d, g⟩ := h.gr _ _ hs
  exact ⟨d, (DerivedBimodule.quasiFunctorClass _).onCohomology.map_degree g⟩

theorem PreservesDegreeSets.singleton_denominators (h : PreservesDegreeSets S x) (a) :
    homologyMap (x.label a) '' denominatorImages (generatedDenominators S x ctx⟦a⟧) =
      denominatorImages (algDenoms (S a)) := by
  rw [h.foot, show denominatorImages (algDenoms (S a)) = _ from (h.gr a).range]
  ext s; constructor
  · rintro ⟨_, ⟨b, f, hf, t, ht, rfl⟩, rfl⟩
    rw [← homologyMap_comp, reach, assoc]
    exact h.op hf ht
  · intro hs
    refine ⟨_, ⟨a, 𝟙 _, Active.id _, s, hs, rfl⟩, ?_⟩
    rw [← homologyMap_comp, reach, x.diagram.map_id, ho_id, comp_id, IsIso.inv_hom_id,
        homologyMap_id]

theorem propagatedDenominators_active {f : i ⟶ j} (hf : Active f) :
    Set.MapsTo (homologyMap (ho (x.diagram.map hf))) (propagatedDenominators S x i)
      (propagatedDenominators S x j) := by
  rintro _ ⟨a, g, hg, s, hs, rfl⟩
  refine ⟨a, g ≫ f, hg.comp hf, s, hs, ?_⟩
  rw [← homologyMap_comp]
  simp only [reach, assoc, x.diagram.map_comp hg hf, ho_comp]

variable {p : i ⟶ j} {q : i ⟶ k} {f : ctx⟦a⟧ ⟶ i}

private theorem first_read (c : Cuts p q) (hf : Active f) (hp : Active (f ≫ p)) (s) :
    homologyMap (ho (x.diagram.split c)) (homologyMap (reach x hf) s) = Morita.tensorClass
      (homologyMap (reach x hp) s) 1 := by
  obtain ⟨m, e⟩ := shunt_left x.diagram c hf hp
  rw [← homologyMap_comp, reach, assoc, ← ho_comp, e, ho_comp (x.diagram.map hp),
    ← assoc, homologyMap_comp]
  exact RestorationSquare.pair_identity_left ..

private theorem last_read (c : Cuts p q) (hf : Active f) (hq : Active (f ≫ q)) (s) :
    homologyMap (ho (x.diagram.split c)) (homologyMap (reach x hf) s) = Morita.tensorClass 1
      (homologyMap (reach x hq) s) := by
  obtain ⟨m, e⟩ := shunt_right x.diagram c hf hq
  rw [← homologyMap_comp, reach, assoc, ← ho_comp, e, ho_comp (x.diagram.map hq),
    ← assoc, homologyMap_comp]
  exact RestorationSquare.pair_identity_right ..

theorem propagatedDenominators_split (c : Cuts p q) :
    homologyMap (ho (x.diagram.split c)) '' propagatedDenominators S x i =
      jointDenominators (propagatedDenominators S x j) (propagatedDenominators S x k) := by
  ext s; constructor
  · rintro ⟨_, ⟨a, g, hg, t, ht, rfl⟩, rfl⟩

    rcases active_shunt c hg (0 : Fin 1) (fun i => @Subsingleton.elim (Fin 1) _ _ _) with h|h
    · exact .inl ⟨_, ⟨a, g ≫ p, h, t, ht, rfl⟩, (first_read c hg h t).symm⟩
    · exact .inr ⟨_, ⟨a, g ≫ q, h, t, ht, rfl⟩, (last_read c hg h t).symm⟩
  · rintro (⟨_,⟨a,g,hg,t,ht,rfl⟩,rfl⟩|⟨_,⟨a,g,hg,t,ht,rfl⟩,rfl⟩)
    · obtain ⟨f, rfl⟩ := lift_project c.fst g
      exact ⟨_, ⟨a, f, active_first hg, t, ht, rfl⟩, first_read c _ hg t⟩
    · obtain ⟨f, rfl⟩ := lift_project c.snd g
      exact ⟨_, ⟨a, f, active_first hg, t, ht, rfl⟩, last_read c _ hg t⟩

theorem PreservesDegreeSets.admits (h : PreservesDegreeSets S x) :
    x.diagram.AdmitsAlgLoc (generatedDenominators S x) where
  blank blank _ hs := by
    obtain ⟨_, _, hf, _⟩ := hs
    exact (blank.false (hf (0 : Fin 1)).choose).elim
  active {i j f} hf := by
    obtain ⟨_, g, hg⟩ := (generatedDenominators S x j).exists_localizes
    refine ⟨_, g, hg, ?_⟩
    rw [ho_comp]
    refine MapsAlg.post (maps_denominatorImages ?_) hg.inverts
    rw [h.foot, h.foot]
    exact propagatedDenominators_active hf

  split {i j k p q} c := by
    obtain ⟨_, f, hf⟩ := (generatedDenominators S x j).exists_localizes
    obtain ⟨_, g, hg⟩ := (generatedDenominators S x k).exists_localizes
    refine ⟨_, _, f, g, hf, hg, ?_⟩
    rw [ho_comp, ← DerivedHom.tensor_ho]
    have := (x.segal c).isIso
    apply through_denominatorImages (hf.tensor hg)
    rw [denominatorImages_pair, h.foot, h.foot, h.foot, propagatedDenominators_split]

end BigradedTrace

end

end OAI.Geometry.ExoticSphere

namespace OAI.Geometry.ExoticSphere

noncomputable section

set_option genInjectivity false

namespace BigradedTrace
open _root_.CategoryTheory Category MonoidalCategory
open OAI.Algebra.BigradedComplex OAI.CategoryTheory.BigradedDG OAI.CategoryTheory.DG

set_option backward.isDefEq.respectTransparency false

open OAI.CategoryTheory.DG.SplitDiagram

section

private theorem context_induction {G : Type} [SubstitutionSystem.{0} G]
    {P : TermContext G → Prop}
    (blank : ∀ i, IsEmpty (Slot i) → P i)
    (single : ∀ a, P ctx⟦a⟧)
    (cuts : ∀ {i j k} {p : i ⟶ j} {q : i ⟶ k}, Cuts p q → P j → P k → P i)
    (i) : P i := by
  rcases i with ⟨n, c⟩
  induction n with
  | zero => exact blank _ ⟨fun i => Fin.elim0 i⟩
  | succ n ih =>
    let x : TermContext G := ⟨_, c⟩
    let r : Fin 1 → Fin (n+1) := fun _ => 0
    have hr : StrictMono r := fun a b lt => (lt.ne (Subsingleton.elim a b)).elim
    have hs : StrictMono (Fin.succ : Fin n → Fin (n+1)) := fun _ _ lt => Fin.succ_lt_succ_iff.mpr lt
    refine cuts (p := x.pick r hr.injective) (q := x.pick Fin.succ hs.injective)
      ⟨TermContext.projects_pick _ hr, TermContext.projects_pick _ hs, ?_⟩ ?_ (ih _)
    · rw [TermContext.pick_live, TermContext.pick_live]
      suffices Set.range (Fin.succ : Fin n → Fin _) = (Set.range r)ᶜ from this
      ext j; cases j using Fin.cases <;> simp [r]
    · rw [show x.pre r = ctx⟦c 0⟧ from (TermContext.pack_eq 1 (fun _ => c 0)).symm]
      exact single _

theorem view_pair {J : Type} [SmallCategory J] [HasProjections J]
    {X Y : SplitDiagram J Morita.DGAlgebra}
    (i j : J) (f : DerivedHom X Y) :
    derivedTensorEval i j f = DerivedHom.tensor (derivedEval i f) (derivedEval j f) := by
  let t : HoAction (fun X : SplitDiagram J Morita.DGAlgebra => X.obj i ⊗ X.obj j) :=
    ⟨fun f => DerivedHom.tensor (derivedEval i f) (derivedEval j f),
      fun _ => by rw [HoAction.id,HoAction.id,DerivedHom.tensor_id],
      fun _ _ => by rw [HoAction.comp,HoAction.comp,DerivedHom.tensor_comp]⟩
  have e : derivedTensorEval i j = t := by
    apply HoAction.ext
    intro X Y g
    rw [derivedTensorEval_ho]
    change _ = DerivedHom.tensor (derivedEval _ _) _
    rw [derivedEval_ho, derivedEval_ho, DerivedHom.tensor_ho]
  rw [e]

private theorem localizesAt_empty {A B : Morita.DGAlgebra} {S : AlgebraDenominators A}
    (empty : ∀ s ∈ S, False)
    (d : DerivedHom A B) [IsIso d] :
    LocalizesAlg S d := by
  rw [localizesAlg_iff, invertsAlg_iff]
  refine ⟨fun s hs => (empty s hs).elim, fun {C e} _ =>
    ⟨inv d ≫ e, IsIso.hom_inv_id_assoc d e, ?_⟩⟩
  rintro g rfl; rw [IsIso.inv_hom_id_assoc]

end

open Incidence SlotAction

variable {σ : Bool} {v : Set Incidence.Seam}
variable {A B C D : VertexColor σ v → Morita.DGAlgebra}

variable {S : BigradedTrace.Denominators A} {x : LabeledDiagram A} {y : LabeledDiagram B}

def LocalizesPointwise (S : BigradedTrace.Denominators A) (L : ∀ a, DerivedHom (A a) (B a)) :
    Prop :=
  ∀ a, LocalizesAlg (algDenoms (S a)) (L a)

def RespectsLabels (x : LabeledDiagram A) (y : LabeledDiagram B) (L : ∀ a, DerivedHom (A a) (B a))
    (f : DerivedHom x.diagram y.diagram) : Prop :=
  ∀ a, derivedEval ctx⟦a⟧ f ≫ y.label a = x.label a ≫ L a

variable {L : ∀ a, DerivedHom (A a) (B a)}

theorem DiagramMap.respectsLabels (q : DiagramMap x y) (e : ∀ a, q.run a = L a) :
    RespectsLabels x y L (ho q.f) := by
  intro a; rw [derivedEval_ho, ← e, DiagramMap.run, IsIso.hom_inv_id_assoc]

theorem PreservesDegreeSets.respectsLabels (h : PreservesDegreeSets S x)
    (l : LocalizesPointwise S L)
    {f : DerivedHom x.diagram y.diagram} (e : RespectsLabels x y L f) (i) :
    LocalizesAlg (generatedDenominators S x i) (derivedEval i f) := by
  induction i using context_induction with
  | single a =>
    rw [← localizesAlg_cancel_right _ _ (y.label a), e a]
    exact through_denominatorImages (l a) (h.singleton_denominators a)
  | blank i hi =>
    have := (WeakEq.iso (y.diagram.unit hi).hom).isIso
    rw [← localizesAlg_cancel_right _ _ (ho (y.diagram.unit hi).hom), derivedEval_unit]

    have := (WeakEq.iso (x.diagram.unit hi).hom).isIso
    refine localizesAt_empty ?_ _
    rintro s ⟨_, _, hf, _⟩
    exact hi.false (hf (0 : Fin 1)).choose
  | cuts c a b =>
    have := (x.segal c).isIso
    have := (y.segal c).isIso
    rw [← localizesAlg_cancel_right _ _ (ho (y.diagram.split c)), derivedEval_split, view_pair]
    refine through_denominatorImages (a.tensor b) ?_
    rw [denominatorImages_pair, h.foot, h.foot, h.foot, propagatedDenominators_split]

variable {x' : LabeledDiagram A} {y' : LabeledDiagram B}

theorem RespectsLabels.derivedAgreement (h : PreservesDegreeSets S x) (l : LocalizesPointwise S L)
    {f : DerivedHom x.diagram y.diagram} (e : RespectsLabels x y L f)
    {g : DerivedHom x.diagram y'.diagram} (k : RespectsLabels x y' L g) :
    DerivedAgreement y y' := by
  have u := h.respectsLabels l e
  have u' := h.respectsLabels l k
  have lift : ∃! d, f ≫ d = g :=
    DGLocalization.detectsAlgebraLocalizations.descent (fun i => ⟨generatedDenominators S x i, u i, (u' i).inverts⟩)
  obtain ⟨d, rfl⟩ := lift.exists
  refine derivedAgreement_iff.mpr ⟨d, DGLocalization.detectsAlgebraLocalizations.detectD d
      (fun i => ?_), fun a => ?_⟩
  · exact Localizes.isIso_of_fac (u i) (u' i) ((DGLocalization.evalAlg i).comp f d).symm
  · have := (u ctx⟦a⟧).epi
    rw [← cancel_epi (derivedEval ctx⟦a⟧ f), ← assoc, ← HoAction.comp, k a, e a]

theorem DerivedAgreement.localizesPointwise (r : DerivedAgreement x x')
    (h : PreservesDegreeSets S x) (l : LocalizesPointwise S L)
    (q : DiagramMap x y) (q' : DiagramMap x' y')
    (e : ∀ a, q.run a = L a) (e' : ∀ a, q'.run a = L a) :
    DerivedAgreement y y' := by
  obtain ⟨d, -, v⟩ := derivedAgreement_iff.mp r
  refine RespectsLabels.derivedAgreement h l (q.respectsLabels e) (g := d ≫ ho q'.f) ?_
  intro a; rw [HoAction.comp, assoc, q'.respectsLabels e' a, ← assoc, v]

end BigradedTrace

end

end OAI.Geometry.ExoticSphere

namespace OAI.Geometry.ExoticSphere

noncomputable section

set_option genInjectivity false

namespace BigradedTrace
open _root_.CategoryTheory Category MonoidalCategory
open OAI.Algebra.BigradedComplex OAI.CategoryTheory.BigradedDG OAI.CategoryTheory.DG

set_option backward.isDefEq.respectTransparency false

open Incidence SlotAction

variable {σ : Bool} {v : Set Incidence.Seam}
variable {A B C D : VertexColor σ v → Morita.DGAlgebra}

variable {S : BigradedTrace.Denominators A} {x : LabeledDiagram A}
variable {L : ∀ a, DerivedHom (A a) (C a)}

local instance : Limits.PreservesColimitsOfShape ℕ (MonoidalCategory.tensor DGCat) :=
  sifted_tensor ..

private structure Label (x : LabeledDiagram A) (L : ∀ a, DerivedHom (A a) (C a))
    {X : SplitDiagram (TermContext (VertexColor σ v)) Morita.DGAlgebra} (f : x.diagram ⟶ X) where
  segal : X.Segal
  label (a : VertexColor σ v) : DerivedHom (X.obj ctx⟦a⟧) (C a)
  iso (a) : IsIso (label a)
  eqn (a) : inv (x.label a) ≫ ho (f.app _) ≫ label a = L a

private def Label.labeledDiagram
    {X : SplitDiagram (TermContext (VertexColor σ v)) Morita.DGAlgebra} {f : x.diagram ⟶ X}
    (Q : Label x L f) : LabeledDiagram C :=
  ⟨X, Q.segal, Q.label, Q.iso⟩

private theorem relabel (h : PreservesDegreeSets S x) (l : LocalizesPointwise S L)
    {X : SplitDiagram (TermContext (VertexColor σ v)) Morita.DGAlgebra} {f : x.diagram ⟶ X}
    (e : ∀ i, LocalizesAlg (generatedDenominators S x i) (ho (f.app i))) :
    Nonempty (Label x L f) := by
  have w (a) : LocalizesAlg (generatedDenominators S x ctx⟦a⟧) (x.label a ≫ L a) :=
    through_denominatorImages (l a) (h.singleton_denominators a)
  choose d k using fun a => ((e _).lifts (w a).inverts).exists
  exact ⟨h.admits.segal e, d,
    fun a => (e _).isIso_of_fac (w a) (k a),
    fun a => by rw [k a, IsIso.inv_hom_id_assoc]⟩

theorem PreservesDegreeSets.realize (h : PreservesDegreeSets S x) (l : LocalizesPointwise S L) :
    ∃ (z : LabeledDiagram C) (r : DiagramMap x z), ∀ a, r.run a = L a := by
  obtain ⟨_, f, e⟩ := h.admits.realize
  obtain ⟨Q⟩ := BigradedTrace.relabel h l e
  exact ⟨Q.labeledDiagram, ⟨f⟩, Q.eqn⟩

variable {T : BigradedTrace.Denominators B} {y : LabeledDiagram B} {M : ∀ a, DerivedHom (B a) (D a)}

theorem DiagramMap.maps (q : DiagramMap x y)
    (h : PreservesDegreeSets S x) (k : PreservesDegreeSets T y) (p : MapsDenominators S T q.run)
    (i) : MapsAlg (generatedDenominators S x i) (generatedDenominators T y i) (ho (q.f.app i)) := by
  apply maps_denominatorImages
  rw [h.foot, k.foot]
  rintro _ ⟨a, f, hf, s, hs, rfl⟩
  refine ⟨a, f, hf, _, p a hs, ?_⟩
  rw [← homologyMap_comp, ← homologyMap_comp]
  unfold reach DiagramMap.run
  rw [assoc, assoc, assoc, IsIso.hom_inv_id_assoc,
    ← ho_comp, ← ho_comp, q.f.natural]

private theorem not_reverse (f : true ⟶ false) : False :=
  (by decide : ¬ true ≤ false) (leOfHom f)

private def route (q : DiagramMap x y) :
    Bool ⥤ SplitDiagram (TermContext (VertexColor σ v)) Morita.DGAlgebra where
  obj
    | false => x.diagram
    | true => y.diagram
  map {a b} f := match a,b,f with
    | false,false,_ => 𝟙 _
    | false,true,_ => q.f
    | true,false,f => (not_reverse f).elim
    | true,true,_ => 𝟙 _
  map_id := by intro a; cases a <;> rfl
  map_comp := by
    intro a b c f g
    cases a <;> cases b <;> cases c <;>
      first | exact (not_reverse f).elim | exact (not_reverse g).elim |
              exact (id_comp _).symm

theorem DiagramMap.realize (q : DiagramMap x y)
    (h : PreservesDegreeSets S x) (k : PreservesDegreeSets T y)
    (l : LocalizesPointwise S L) (m : LocalizesPointwise T M)
    (p : MapsDenominators S T q.run) :
    ∃ (z : LabeledDiagram C) (w : LabeledDiagram D)
      (q' : DiagramMap z w) (r : DiagramMap x z) (s : DiagramMap y w),
      q.comp s = r.comp q' ∧ (∀ a, r.run a = L a) ∧ (∀ a, s.run a = M a) := by
  let W : ∀ b i, AlgebraDenominators (((route q).obj b).obj i)
    | false => generatedDenominators S x
    | true => generatedDenominators T y
  have adm : ∀ b, ((route q).obj b).AdmitsAlgLoc (W b)
    | false => h.admits
    | true => k.admits
  have marks : ∀ {a b} (u : a ⟶ b) i,
      MapsAlg (W a i) (W b i) (ho (((route q).map u).app i)) := by
    rintro (_|_) (_|_) u i
    · change MapsAlg _ _ (ho (𝟙 _))
      rw [ho_id]; exact MapsAlg.id _
    · exact q.maps h k p i
    · exact (not_reverse u).elim
    · change MapsAlg _ _ (ho (𝟙 _))
      rw [ho_id]; exact MapsAlg.id _
  obtain ⟨Z, f, e⟩ := SplitDiagram.realize_diagram_alg adm marks
  obtain ⟨c⟩ := BigradedTrace.relabel h l (e false)
  obtain ⟨d⟩ := BigradedTrace.relabel k m (e true)

  let u : false ⟶ true := homOfLE (by decide)
  exact ⟨c.labeledDiagram, d.labeledDiagram, ⟨Z.map u⟩, ⟨f.app false⟩, ⟨f.app true⟩,
    DiagramMap.eq _ _ (f.naturality u), c.eqn, d.eqn⟩

end BigradedTrace

end

end OAI.Geometry.ExoticSphere
