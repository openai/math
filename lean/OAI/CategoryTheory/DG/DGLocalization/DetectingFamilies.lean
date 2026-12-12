import OAI.CategoryTheory.DG.DerivedLocalization
import OAI.CategoryTheory.DG.JointPushout
import OAI.CategoryTheory.DG.ProjectiveCofibrations

/-!
Families of functors to DG categories detect localization and assemble objectwise localizations into
a diagram.
-/

/-! Descent along pointwise localizations in categories admitting a factorization read
pointwise. -/

namespace OAI.CategoryTheory.DG

noncomputable section

open _root_.CategoryTheory Category MonoidalCategory
open OAI.Algebra.BigradedComplex BigradedDG

set_option backward.isDefEq.respectTransparency false

open Limits MorphismProperty

variable [Relative DG.DGCat] [HasCofFactorization DG.DGCat]

variable {C : Type*} [Category C] [Relative C]
variable {I : Type*} {X Y Z : C}

namespace DGLocalization

abbrev JointCof (F : I → C ⥤ DG.DGCat) : MorphismProperty C :=
  fun _ _ f => ∀ i, cof DG.DGCat ((F i).map f)

/-- Pointwise detection and factorization hypothesis. -/
structure DetectingFamily (F : I → C ⥤ DG.DGCat) : Prop where
  detect {X Y : C} (f : X ⟶ Y) : WeakEq f ↔ ∀ i, WeakEq ((F i).map f)
  push (i : I) : PreservesColimitsOfShape WalkingSpan (F i)
  factor : Nonempty (FunctorialFactorizationData (JointCof F) (equivs C))

namespace DetectingFamily

variable {F : I → C ⥤ DG.DGCat} (L : DetectingFamily F)

noncomputable def factorization (L : DetectingFamily F) :
    FunctorialFactorizationData (JointCof F) (equivs C) :=
  L.factor.some

variable [HasFiniteColimits C]

private abbrev data (L : DetectingFamily F) (r : RightRoof X Z) :=
  L.factorization.factorizationData r.joint

private def refineCospan (r : RightRoof X Z) : RightRoof X Z where
  tip := (L.data r).Z
  left := coprod.inl ≫ (L.data r).i
  right := coprod.inr ≫ (L.data r).i
  weakEq := WeakEq.left (L.data r).hp |>.mp (by
    rw [assoc, (L.data r).fac, RightRoof.joint, coprod.inr_desc]
    exact r.weakEq)

private theorem refineCospan_le (r : RightRoof X Z) : (L.refineCospan r).Refines r :=
  ⟨(L.data r).p,
   by simp only [refineCospan, assoc, (L.data r).fac, RightRoof.joint, coprod.inl_desc],
   by simp only [refineCospan, assoc, (L.data r).fac, RightRoof.joint, coprod.inr_desc]⟩

private theorem refineCospan_mono {r s : RightRoof X Z} (e : r.Refines s) :
    (L.refineCospan r).Refines (L.refineCospan s) := by
  obtain ⟨u, l, k⟩ := e
  let a : CategoryTheory.Arrow.mk r.joint ⟶ CategoryTheory.Arrow.mk s.joint :=
    CategoryTheory.Arrow.homMk (𝟙 _) u (by
      change 𝟙 _ ≫ s.joint = r.joint ≫ u
      ext <;> simp [RightRoof.joint, l, k])
  refine ⟨L.factorization.mapZ a, ?_, ?_⟩
  all_goals
    dsimp only [refineCospan]
    rw [assoc, L.factorization.i_mapZ]
    simp [a, data]

private theorem jointCof_refined (hz : JointCof F (initial.to Z)) (r : RightRoof X Z) :
    JointCof F (L.refineCospan r).left := by
  intro i
  dsimp only [refineCospan]
  rw [Functor.map_comp]
  have := L.push i
  exact (cof DG.DGCat).comp_mem _ _
    (of_isPushout ((IsPushout.of_hasBinaryCoproduct' X Z).map (F i)) (hz i))
    ((L.data r).hi i)

variable [LeftProper DG.DGCat]

open RightRoof

theorem stable (L : DetectingFamily F) (hz : JointCof F (initial.to Z)) :
    AdmitsFractions Z := by
  intro X Y f hf
  have w (r : RightRoof X Z) : WeakEq (pushout.inl (L.refineCospan r).left f) := by
    apply (L.detect _).mpr
    intro i
    have := L.push i
    exact LeftProper.cobase ((IsPushout.of_hasPushout ..).map (F i))
      (L.jointCof_refined hz r i) ((L.detect f).mp hf i)
  let inv (r : RightRoof X Z) := (L.refineCospan r).push f (w r)
  let g : Class X Z → Class Y Z :=
    Quot.lift (fun r => (inv r).cls) (fun _ _ h =>
      (push_refines _ ((L.refineCospan_mono h).trans (refines_pre_push _ _ _))).cls)
  have hg : Function.LeftInverse g (Class.pre f) :=
    Quot.ind (fun _ => (push_refines _ (L.refineCospan_le _)).cls)
  refine ⟨hg.injective, Quot.ind (fun r =>
    ⟨g r.cls, ((refines_pre_push _ _ _).cls.symm.trans (L.refineCospan_le _).cls)⟩)⟩

theorem stable_iso (L : DetectingFamily F) (Z : C) :
    ∃ W, AdmitsFractions W ∧ Nonempty (Ho.of Z ≅ Ho.of W) := by
  let a := L.factorization.factorizationData (initial.to Z)
  exact ⟨a.Z,
    L.stable (by rw [Subsingleton.elim (initial.to _) a.i]; exact a.hi),
    ⟨(WeakEq.isoHo a.hp).symm⟩⟩

theorem strict_cof (L : DetectingFamily F) (d : DerivedHom X Y) :
    ∃ (W : C) (f : X ⟶ W) (e : DerivedHom W Y),
      JointCof F f ∧ IsIso e ∧ ho f ≫ e = d := by
  obtain ⟨V, h, ⟨j⟩⟩ := L.stable_iso Y
  obtain ⟨r, hr⟩ := h.roof (d ≫ j.hom)
  let a := L.factorization.factorizationData r.left
  have := WeakEq.isIso a.hp
  refine ⟨_, a.i, ho a.p ≫ r.weakEq.isoHo.inv ≫ j.inv, a.hi, inferInstance, ?_⟩
  rw [← ho_comp_assoc, a.fac, ← assoc, ← RightRoof.toHomotopy, ← hr, assoc, Iso.hom_inv_id, comp_id]

variable [HasColimitsOfSize.{0, 0} DG.DGCat] [CofCategory DG.DGCat] [HasDGLocalization]

/-- Pointwise localization descent under the `DetectingFamily` hypothesis. -/
theorem descent (L : DetectingFamily F)
    (ev : ∀ i, HoAction (F i).obj)
    (strict : ∀ i {X Y} (f : X ⟶ Y), ev i (ho f) = ho ((F i).map f)) :
    HasLocDescent ev := by
  intro X Y Z d g hd
  obtain ⟨W, f, e, hf, he, rfl⟩ := L.strict_cof d
  obtain ⟨V, hv, ⟨j⟩⟩ := L.stable_iso Z
  have main : ∃! k : DerivedHom W V, ho f ≫ k = g ≫ j.hom := by
    apply hv.extend
    intro r hr
    apply (L.detect _).mpr
    intro i
    obtain ⟨S, hl, hg⟩ := hd i
    rw [HoAction.comp, strict, localizes_cancel_right] at hl

    have := L.push i
    refine hl.weakEq_push (hf i) ((IsPushout.of_hasPushout ..).flip.map (F i)) ?_
    rw [← invertsDerived_ho, ← strict, ← r.triangle, hr, assoc, HoAction.comp]
    exact hg.post _
  obtain ⟨k, hk, un⟩ := main
  change ho f ≫ k = _ at hk
  refine ⟨inv e ≫ k ≫ j.inv, ?_, ?_⟩
  · change _ ≫ (inv e ≫ _) = g
    rw [assoc, IsIso.hom_inv_id_assoc, ← assoc, hk, assoc, Iso.hom_inv_id, comp_id]
  · intro h hh
    change _ ≫ h = g at hh
    rw [← un (e ≫ h ≫ j.hom) (by dsimp only; rw [← assoc, ← assoc, hh])]
    simp

end DetectingFamily
end DGLocalization

end

end OAI.CategoryTheory.DG

/-! Diagram localization by joint pushout. Compatibility requires that at every vertex there is
a localization, inverting also the marks from every incoming arrow. -/

namespace OAI.CategoryTheory.DG

noncomputable section

open _root_.CategoryTheory Category MonoidalCategory
open OAI.Algebra.BigradedComplex BigradedDG

open Limits MorphismProperty
set_option backward.isDefEq.respectTransparency false

namespace DGLocalization

variable {C : Type*} [Category C] [HasColimitsOfSize.{0, 0} C]
    {J : Type} [SmallCategory J] {X : J ⥤ C} {Y : J → C}
    {f : ∀ j, X.obj j ⟶ Y j}

variable [Relative DG.DGCat]

variable [HasCofFactorization DG.DGCat] [HasColimitsOfSize.{0, 0} DG.DGCat] [CofCategory DG.DGCat]
  [LeftProper DG.DGCat] [HasDGLocalization]

private theorem localizes_jointPushout {F : C ⥤ DG.DGCat} (st : PreservesConnectedColimits F)
    (S : ∀ j, Denominators (F.obj (X.obj j)))
    (hc : ∀ j, cof DG.DGCat (F.map (f j)))
    (hl : ∀ j, Localizes (S j) (ho (F.map (f j))))
    (hi : ∀ {k j} (u : k ⟶ j), InvertsClasses (S k) (F.map (X.map u ≫ f j)))
    {j} (r : JointPushoutAt f j) :
    Localizes (S j) (ho (F.map r.a)) := by
  have := st WalkingSpan
  have sq := IsPushout.of_hasPushout r.a (f j)
  have v := r.comm (𝟙 j)
  rw [X.map_id, id_comp] at v
  have eq : InvertsClasses (S j) (F.map r.a) := by
    rw [v, F.map_comp]
    exact (invertsDerived_ho.mp (hl j).inverts).post _
  have := ((hl j).weakEq_push (hc j) (sq.flip.map F) eq).isIso

  let M := (cof DG.DGCat ⊓ equivs DG.DGCat).inverseImage F
  have step {k} (u : k ⟶ j) :
      M (pushout.inr (f k) (X.map u ≫ f j)) := by
    have s := (IsPushout.of_hasPushout (f k) (X.map u ≫ f j)).map F
    exact ⟨of_isPushout s.flip (hc k),
      (hl k).weakEq_push (hc k) s (hi u)⟩
  have hb : M (pushout.inr r.a (f j)) := by
    have rr := r.jointPushout.cobased sq
    apply rr.cellular_of_pushouts
    · exact cellular_trivial.pull st
    · exact fun p => step p.2
  have := WeakEq.isIso hb.2
  rw [← localizes_cancel_right _ (ho (F.map (pushout.inl r.a (f j)))),
    ← ho_comp, (sq.map F).w, ho_comp]
  exact (hl j).post _

variable [Relative C] {I : Type*} {F : I → C ⥤ DG.DGCat}

theorem DetectingFamily.existsDiagramLocalization (L : DetectingFamily F)
    (st : ∀ i, PreservesConnectedColimits (F i))
    {S : ∀ j i, Denominators ((F i).obj (X.obj j))}
    (vertex : ∀ j, ∃ (Y : C) (f : X.obj j ⟶ Y),
      ∀ i, Localizes (S j i) (ho ((F i).map f)))
    (maps : ∀ {j k} (u : j ⟶ k) i,
      MapsMarks (S j i) (S k i) (ho ((F i).map (X.map u)))) :
    ∃ (Z : J ⥤ C) (a : X ⟶ Z), ∀ j i, Localizes (S j i) (ho ((F i).map (a.app j))) := by
  choose Y g hg using vertex
  let p j := L.factorization.factorizationData (g j)
  let r j := (JointPushoutAt.make (fun j => (p j).i) j).some
  refine ⟨_, JointPushoutAt.inclusion r, fun j i => ?_⟩
  have key (k) : Localizes (S k i) (ho ((F i).map (p k).i)) := by
    have := ((L.detect _).mp (p k).hp i).isIso
    rw [← localizes_cancel_right _ (ho ((F i).map (p k).p)),
      ← ho_comp, ← Functor.map_comp, (p k).fac]
    exact hg k i
  exact localizes_jointPushout (st i) (fun j => S j i)
    (fun k => (p k).hi i) key
    (fun u => by rw [Functor.map_comp]; exact (MapsMarks.test_ho (key _)).mp (maps u i)) (r j)

end DGLocalization

end

end OAI.CategoryTheory.DG

namespace OAI.CategoryTheory.DG

noncomputable section

open _root_.CategoryTheory Category MonoidalCategory
open OAI.Algebra.BigradedComplex BigradedDG

set_option backward.isDefEq.respectTransparency false

open Limits MorphismProperty

variable [Relative DG.DGCat] [HasCofFactorization DG.DGCat]

variable {C : Type*} [Category C] [Relative C]
variable {I : Type*} {F : I → C ⥤ DG.DGCat}

namespace DGLocalization.DetectingFamily

theorem dgCat [CofCategory DG.DGCat] : DetectingFamily (fun _ : Unit => 𝟭 DG.DGCat) where
  detect _ := ⟨fun h _ => h, fun h => h ()⟩
  push _ := inferInstance
  factor := ⟨(functorialFactorizationData (cof DG.DGCat) (trivialFib DG.DGCat)).ofLE
    (fun _ _ _ h _ => h) CofCategory.trivial⟩

theorem diagram [HasPushouts C] (L : DetectingFamily F) (J : Type) [SmallCategory J] :
    DetectingFamily (fun p : J × I => (evaluation J C).obj p.1 ⋙ F p.2) where
  detect f := ⟨fun h p => (L.detect _).mp (h p.1) p.2,
    fun h j => (L.detect (f.app j)).mpr (fun i => h ⟨j, i⟩)⟩
  push p := by have := L.push p.2; infer_instance
  factor := ⟨(L.factorization.functorCategory J).ofLE (fun _ _ _ h p => h p.1 p.2) le_rfl⟩

private def underData (L : DetectingFamily F) (x : C) :
    FunctorialFactorizationData (JointCof (fun i => Under.forget x ⋙ F i))
      (equivs (Under x)) := by
  let π := (Under.forget x).mapArrow
  let d := L.factorization
  exact {
    Z := {
      obj a := Under.mk (a.left.hom ≫ d.i.app (π.obj a))
      map {a b} φ := Under.homMk (d.Z.map (π.map φ)) (by
        change (a.left.hom ≫ _) ≫ _ = _
        rw [assoc, ← d.i.naturality, ← assoc]
        exact congrArg (· ≫ d.i.app _) (Under.w φ.left))
      map_id a := Under.UnderMorphism.ext
        ((π ⋙ d.Z).map_id a)
      map_comp φ ψ := Under.UnderMorphism.ext
        ((π ⋙ d.Z).map_comp φ ψ)
    }
    i := {
      app a := Under.homMk (d.i.app (π.obj a)) rfl
      naturality _ _ φ := Under.UnderMorphism.ext (d.i.naturality (π.map φ))
    }
    p := {
      app a := Under.homMk (d.p.app (π.obj a)) (by
        change (a.left.hom ≫ _) ≫ _ = _
        rw [assoc, d.fac_app]
        exact Under.w a.hom)
      naturality _ _ φ := Under.UnderMorphism.ext (d.p.naturality (π.map φ))
    }
    fac := NatTrans.ext (funext fun a =>
      Under.UnderMorphism.ext (NatTrans.congr_app d.fac (π.obj a)))
    hi a := d.hi (π.obj a)
    hp a := d.hp (π.obj a)
  }

theorem under (L : DetectingFamily F) (x : C) :
    DetectingFamily (fun i => Under.forget x ⋙ F i) where
  detect f := L.detect f.right
  push i := by have := L.push i; infer_instance
  factor := ⟨underData L x⟩

end DGLocalization.DetectingFamily

end

end OAI.CategoryTheory.DG

namespace OAI.CategoryTheory.DG

noncomputable section

open _root_.CategoryTheory Category MonoidalCategory
open OAI.Algebra.BigradedComplex BigradedDG

set_option backward.isDefEq.respectTransparency false

open Limits

namespace DGLocalization

def HasThreeArrowFractions (C : Type*) [Category C] [Relative C] : Prop :=
  ∀ {x y : C} (f : DerivedHom x y),
    ∃ (x' : C) (p : x' ⟶ x) (z : C) (g : x' ⟶ z) (i : y ⟶ z),
      WeakEq p ∧ WeakEq i ∧ ho p ≫ f ≫ ho i = ho g

variable {C D : Type*} [Category C] [Relative C] [Category D] [Relative D]

set_option genInjectivity false in
/-- Retraction data suppressing backward functor. -/
structure HomotopicalRetract (F : C ⥤ D) where
  back : D ⥤ C
  forward : Homotopical F
  backward : Homotopical back
  unitIso : 𝟭 C ≅ F ⋙ back

namespace HomotopicalRetract

variable {F : C ⥤ D} (R : HomotopicalRetract F)

abbrev unitComponent (x : C) : x ≅ R.back.obj (F.obj x) := R.unitIso.app x

def retractHom {x y : C} (k : DerivedHom (F.obj x) (F.obj y)) : DerivedHom x y :=
  ho ((R.unitComponent x).hom) ≫ R.backward.map k ≫ ho ((R.unitComponent y).inv)

variable {x y z : C}

theorem natural (d : DerivedHom x y) :
    d ≫ ho ((R.unitComponent y).hom) =
      ho ((R.unitComponent x).hom) ≫ R.backward.map (R.forward.map d) := by
  refine Ho.naturality (𝟭 _) (R.forward.lift ⋙ R.backward.lift)
    (fun x => ho ((R.unitComponent x).hom)) ?_ d
  intro a b f
  change ho f ≫ _ = _ ≫ R.backward.map (R.forward.map (ho f))
  rw [Homotopical.map_ho, Homotopical.map_ho, ← ho_comp, ← ho_comp]
  exact congrArg ho (R.unitIso.hom.naturality f)

theorem retract (d : DerivedHom x y) : R.retractHom (R.forward.map d) = d := by
  rw [retractHom, ← assoc, ← R.natural, assoc, ← ho_comp, Iso.hom_inv_id, ho_id, comp_id]

theorem retractHom_comp (k : DerivedHom (F.obj x) (F.obj y)) (l : DerivedHom (F.obj y) (F.obj z)) :
    R.retractHom (k ≫ l) = R.retractHom k ≫ R.retractHom l := by
  simp only [retractHom, Homotopical.map_comp, assoc]
  rw [← ho_comp_assoc, Iso.inv_hom_id, ho_id, id_comp]

theorem descent [Relative DG.DGCat] {I : Type*} {M : I → D → DG.DGCat} {ev : ∀ i, HoAction (M i)}
    (h : HasLocDescent ev) :
    HasLocDescent (fun i => R.forward.hoAction.trans (ev i)) := by
  intro X Y Z d g w
  obtain ⟨k, hk, un⟩ := h (d := R.forward.map d) (g := R.forward.map g) w
  refine ⟨R.retractHom k, ?_, ?_⟩
  · change d ≫ R.retractHom k = _
    rw [← R.retract d, ← R.retractHom_comp, hk, R.retract]
  · intro l hl
    rw [← un (R.forward.map l) ((R.forward.map_comp ..).symm.trans
      (congrArg R.forward.map hl)), R.retract]

include R in
theorem hasThreeArrowFractions (h : HasThreeArrowFractions D) : HasThreeArrowFractions C := by
  intro x y d
  obtain ⟨_, p, _, g, i, hp, hi, e⟩ := h (R.forward.map d)
  refine ⟨_, R.back.map p ≫ (R.unitComponent x).inv, _, R.back.map g,
    (R.unitComponent y).hom ≫ R.back.map i,
    (R.backward hp).comp (WeakEq.iso _),
    (WeakEq.iso _).comp (R.backward hi), ?_⟩
  rw [ho_comp_assoc, ho_comp, ← assoc d, R.natural, assoc, ← ho_comp_assoc (R.unitComponent x).inv,
    Iso.inv_hom_id, ho_id, id_comp]
  simp only [← R.backward.map_ho, ← R.backward.map_comp, e]

open _root_.CategoryTheory.Functor

def diagram (R : HomotopicalRetract F) (J : Type) [SmallCategory J] :
    HomotopicalRetract ((whiskeringRight J _ _).obj F) where
  back := (whiskeringRight J _ _).obj R.back
  forward _ _ _ h j := R.forward (h j)
  backward _ _ _ h j := R.backward (h j)
  unitIso := (whiskeringRight J _ _).mapIso R.unitIso

end HomotopicalRetract

namespace DetectingFamily

variable {I : Type*} [Relative DG.DGCat] [HasCofFactorization DG.DGCat] [CofCategory DG.DGCat]

open MorphismProperty

theorem cofibrationAxioms {F : I → C ⥤ DG.DGCat} (L : DetectingFamily F) :
    CofibrationAxioms (JointCof F) where
  mult := {
    id_mem := by
      intro X i
      rw [(F i).map_id]
      exact (cof DG.DGCat).id_mem _
    comp_mem := by
      intro _ _ _ f g hf hg i
      rw [Functor.map_comp]
      exact (cof DG.DGCat).comp_mem _ _ (hf i) (hg i)
  }
  push := by
    constructor
    intro _ _ _ _ _ _ _ _ sq hf i
    have := L.push i
    exact of_isPushout (sq.map (F i)) (hf i)

  trivial := by
    have := CofCategory.push (C := DG.DGCat)
    constructor
    intro _ _ _ _ _ _ _ _ sq hf
    have k (i : I) := by
      letI := L.push i
      exact of_isPushout (P := cof DG.DGCat ⊓ equivs DG.DGCat) (sq.map (F i))
        ⟨hf.1 i, (L.detect _).mp hf.2 i⟩
    exact ⟨fun i => (k i).1, (L.detect _).mpr (fun i => (k i).2)⟩
  factor := ⟨fun f => ⟨L.factorization.factorizationData f⟩⟩

theorem hasThreeArrowFractions [HasFiniteColimits C] {F : I → C ⥤ DG.DGCat}
    (L : DetectingFamily F) :
    HasThreeArrowFractions C := fun f => L.cofibrationAxioms.zig f

end DetectingFamily
end DGLocalization

end

end OAI.CategoryTheory.DG

namespace OAI.CategoryTheory.DG

noncomputable section

open _root_.CategoryTheory Category MonoidalCategory
open OAI.Algebra.BigradedComplex BigradedDG

open Limits
set_option backward.isDefEq.respectTransparency false

namespace DGLocalization

variable [Relative DG.DGCat]
variable {C D : Type*} [Category C] [Relative C] [Category D] [Relative D]
    {I : Type*} {M : I → C → DG.DGCat}

/-- Combined descent properties. -/
structure DetectsLocalizations (ev : ∀ i, HoAction (M i)) : Prop where
  hasThreeArrowFractions : HasThreeArrowFractions C
  detect {x y : C} (f : x ⟶ y) : (∀ i, IsIso (ev i (ho f))) → WeakEq f
  descent : HasLocDescent ev

/-- Descent also in diagram categories. -/
structure DetectsDiagramLocalizations (ev : ∀ i, HoAction (M i)) :
    Prop extends DetectsLocalizations ev where
  diagram (J : Type) [SmallCategory J] :
    DetectsLocalizations (fun p : J × I => (hoEval p.1).trans (ev p.2))

variable {ev : ∀ i, HoAction (M i)}

theorem DetectsLocalizations.sat (m : DetectsLocalizations ev) {x y : C} (f : x ⟶ y)
    (iso : IsIso (ho f)) : WeakEq f :=
  m.detect _ (fun _ => inferInstance)

theorem DetectsLocalizations.detectD (m : DetectsLocalizations ev) {x y : C} (d : DerivedHom x y)
    (iso : ∀ i, IsIso (ev i d)) : IsIso d := by
  obtain ⟨_, p, _, g, k, hp, hk, e⟩ := m.hasThreeArrowFractions d
  have := hp.isIso
  have := hk.isIso
  have : IsIso (ho p ≫ d ≫ ho k) := by
    rw [e]
    exact (m.detect g (fun i => by rw [← e, HoAction.comp, HoAction.comp]; infer_instance)).isIso
  have := IsIso.of_isIso_comp_left (ho p) (d ≫ ho k)
  exact IsIso.of_isIso_comp_right d (ho k)

namespace HomotopicalRetract

variable {F : D ⥤ C} (R : HomotopicalRetract F)
include R

omit [Relative DG.DGCat] in
theorem reflect_weakEq {x y} {f : x ⟶ y} (h : WeakEq (F.map f)) : WeakEq f := by
  apply (WeakEq.iso (R.unitIso.hom.app y)).left.mp
  change WeakEq ((𝟭 _).map f ≫ _)
  rw [R.unitIso.hom.naturality]
  exact (WeakEq.iso _).comp (R.backward h)

theorem detectsLocalizations (m : DetectsLocalizations ev) :
    DetectsLocalizations (fun i => R.forward.hoAction.trans (ev i)) where
  hasThreeArrowFractions := R.hasThreeArrowFractions m.hasThreeArrowFractions
  detect f h := R.reflect_weakEq (m.detect _ (fun i => by rw [← R.forward.map_ho]; exact h i))
  descent := R.descent m.descent

theorem detectsDiagramLocalizations (m : DetectsDiagramLocalizations ev) :
    DetectsDiagramLocalizations (fun i => R.forward.hoAction.trans (ev i)) where
  toDetectsLocalizations := R.detectsLocalizations m.toDetectsLocalizations
  diagram J _ := by
    have e : (fun p : J × I => (hoEval p.1).trans (R.forward.hoAction.trans (ev p.2))) =
        (fun p : J × I => (R.diagram J).forward.hoAction.trans ((hoEval p.1).trans (ev p.2))) := by
      funext p
      apply HoAction.ext
      intro _ _ _
      simp
    rw [e]
    exact (R.diagram J).detectsLocalizations (m.diagram J)

end HomotopicalRetract

namespace DetectingFamily

variable [HasCofFactorization DG.DGCat] [HasColimitsOfSize.{0, 0} DG.DGCat] [CofCategory DG.DGCat]
  [LeftProper DG.DGCat] [HasDGLocalization]

variable [HasColimitsOfSize.{0, 0} C]
    {F : I → C ⥤ DG.DGCat}
    (L : DetectingFamily F)
    (ev : ∀ i, HoAction (F i).obj)
    (strict : ∀ i {X Y} (f : X ⟶ Y), ev i (ho f) = ho ((F i).map f))

include L strict

theorem detectsLocalizations : DetectsLocalizations ev where
  hasThreeArrowFractions := L.hasThreeArrowFractions
  descent := L.descent ev strict
  detect f h := (L.detect _).mpr (fun i => CofCategory.sat _ (by rw [← strict]; exact h i))

theorem detectsDiagramLocalizations : DetectsDiagramLocalizations ev where
  toDetectsLocalizations := L.detectsLocalizations ev strict
  diagram J _ := (L.diagram J).detectsLocalizations _ (by
    intros
    rw [HoAction.trans_apply, hoEval_ho, strict]
    rfl)

end DetectingFamily
end DGLocalization

end

end OAI.CategoryTheory.DG
