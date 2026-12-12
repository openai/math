import OAI.CategoryTheory.DG.PointedIteration

/-!
Equivariant objects for a weak involution form a category whose forgetful functor creates colimits.
-/

namespace OAI.CategoryTheory.DG

noncomputable section

set_option backward.isDefEq.respectTransparency false

open _root_.CategoryTheory Category Limits

universe v v' v'' u u' u''
variable {C : Type u} [Category.{v} C]
variable {D : Type u'} [Category.{v'} D]
variable {E : Type u''} [Category.{v''} E]

/-- Weak involution on a category. -/
structure InvolutionData (C : Type u) [Category.{v} C] where
  R : C ⥤ C
  step (X : C) : X ⟶ R.obj (R.obj X)
  [iso (X : C) : IsIso (step X)]
  natural {X Y : C} (f : X ⟶ Y) :
    f ≫ step Y = step X ≫ R.map (R.map f)
  map_step (X : C) : R.map (step X) = step (R.obj X)

attribute [instance] InvolutionData.iso
attribute [reassoc] InvolutionData.natural

namespace InvolutionData
variable (r : InvolutionData C) (s : InvolutionData D) (t : InvolutionData E)
variable {X Y Z : C}

def stepIso : 𝟭 C ≅ r.R ⋙ r.R :=
  NatIso.ofComponents (fun X => (asIso (r.step X) : X ≅ r.R.obj (r.R.obj X))) (fun f => r.natural f)

instance : r.R.IsEquivalence :=
  Functor.IsEquivalence.mk' _ r.stepIso r.stepIso.symm

def strict (R : C ⥤ C) (e : R ⋙ R = 𝟭 _) : InvolutionData C where
  R := R
  step X := eqToHom (congrArg (fun F => Functor.obj F X) e.symm)
  natural {X Y : C} f := by
    have h := (eqToHom e.symm).naturality f
    simp only [Functor.id_map, eqToHom_app] at h
    exact h
  map_step X := eqToHom_map ..

/-- Equivariant structure on X. -/
@[ext] structure Equivariant (X : C) where
  hom : X ⟶ r.R.obj X
  law : hom ≫ r.R.map hom = r.step X

attribute [reassoc] Equivariant.law

namespace Equivariant
variable {r}
variable (a : r.Equivariant X) (b : r.Equivariant Y)

instance : IsIso a.hom := by
  refine ⟨r.R.map a.hom ≫ inv (r.step X),
    by rw [law_assoc, IsIso.hom_inv_id], ?_⟩
  rw [← cancel_mono (r.step _), id_comp,
      assoc, r.natural, assoc, IsIso.inv_hom_id_assoc,
      ← Functor.map_comp, a.law, r.map_step]

/-- Equivariance of a morphism. -/
def Intertwines (f : X ⟶ Y) : Prop :=
  f ≫ b.hom = a.hom ≫ r.R.map f

@[reassoc] lemma Intertwines.eq {a b} {f : X ⟶ Y} (e : Intertwines (r := r) a b f) :
    f ≫ b.hom = a.hom ≫ r.R.map f := e

lemma equivariant_id : Intertwines a a (𝟙 _) := by
  unfold Intertwines; rw [id_comp, _root_.CategoryTheory.Functor.map_id, comp_id]

lemma Intertwines.comp {a b} {c : r.Equivariant Z} {f : X ⟶ Y} {g : Y ⟶ Z}
    (e : Intertwines a b f) (d : Intertwines b c g) :
    Intertwines a c (f ≫ g) := by
  unfold Intertwines
  rw [assoc, d.eq, e.eq_assoc, Functor.map_comp]

lemma Intertwines.inv {a b} {f : X ⟶ Y} [IsIso f] (e : Intertwines (r := r) a b f) :
    Intertwines b a (inv f) := by
  unfold Intertwines
  rw [← cancel_epi f, IsIso.hom_inv_id_assoc, e.eq_assoc,
    ← Functor.map_comp, IsIso.hom_inv_id, _root_.CategoryTheory.Functor.map_id, comp_id]

def initial (h : IsInitial X) : r.Equivariant X where
  hom := h.to _
  law := h.hom_ext ..

lemma equivariant_initial (h : IsInitial X) (f : X ⟶ Y) :
    Intertwines (initial h) b f :=
  h.hom_ext ..

variable {I : Type*} [Category* I] {F : I ⥤ C}
variable (w : ∀ i, r.Equivariant (F.obj i))
variable (nat : ∀ {i j} (f : i ⟶ j), Intertwines (w i) (w j) (F.map f))
variable {c : Cocone F}

include nat in
private lemma lifts (h : IsColimit c) :
    ∃ k : c.pt ⟶ r.R.obj c.pt, ∀ i, c.ι.app i ≫ k =
      (w i).hom ≫ r.R.map (c.ι.app i) := by
  let d : Cocone F := Cocone.mk _ {
    app i := (w i).hom ≫ r.R.map (c.ι.app i)
    naturality _ _ f := by
      rw [(nat f).eq_assoc, ← Functor.map_comp, c.w]
      exact (comp_id _).symm
  }
  exact ⟨h.desc d, h.fac d⟩

def colimit (h : IsColimit c) : r.Equivariant c.pt where
  hom := (lifts w nat h).choose
  law := by
    refine h.hom_ext fun i => ?_
    rw [← assoc, (lifts w nat h).choose_spec, assoc,
      ← Functor.map_comp, (lifts w nat h).choose_spec, Functor.map_comp,
      law_assoc, ← r.natural]
    rfl

lemma equivariant_inj (h : IsColimit c) (i : I) :
    Intertwines (w i) (colimit w nat h) (c.ι.app i) :=
  (lifts w nat h).choose_spec i

end Equivariant

/-- Intertwining structure on a functor. -/
structure Intertwiner (F : C ⥤ D) where
  app (X : C) : F.obj (r.R.obj X) ⟶ s.R.obj (F.obj X)
  natural {X Y : C} (f : X ⟶ Y) :
    F.map (r.R.map f) ≫ app Y = app X ≫ s.R.map (F.map f)
  law (X : C) :
    F.map (r.step X) ≫ app _ ≫ s.R.map (app X) = s.step (F.obj X)

attribute [reassoc] Intertwiner.natural Intertwiner.law

namespace Intertwiner
variable {r s t}
variable {F : C ⥤ D} {G : D ⥤ E}
variable (a : r.Intertwiner s F) (b : s.Intertwiner t G)

instance (X : C) : IsIso (a.app X) := by
  refine ⟨s.R.map (F.map (r.step X) ≫ a.app _) ≫ inv (s.step _), ?_, ?_⟩
  · rw [Functor.map_comp_assoc, ← a.natural_assoc (r.step X), r.map_step,
      a.law_assoc, IsIso.hom_inv_id]
  · rw [← cancel_mono (s.step _), assoc, s.natural, assoc,
      IsIso.inv_hom_id_assoc, ← Functor.map_comp, assoc, a.law,
      s.map_step, id_comp]

def fixed (x : r.Equivariant X) : s.Equivariant (F.obj X) where
  hom := F.map x.hom ≫ a.app X
  law := by
    rw [assoc, Functor.map_comp, ← a.natural_assoc,
      ← Functor.map_comp_assoc, x.law, a.law]

lemma equivariant {x : r.Equivariant X} {y : r.Equivariant Y} {f : X ⟶ Y}
    (h : x.Intertwines y f) :
    (a.fixed x).Intertwines (a.fixed y) (F.map f) := by
  unfold Equivariant.Intertwines; dsimp only [fixed]
  rw [← Functor.map_comp_assoc, h.eq, Functor.map_comp_assoc,
    a.natural, assoc]

variable {L : D ⥤ C} (adj : L ⊣ F)

private def trans (Y : D) :
    L.obj (s.R.obj Y) ⟶ r.R.obj (L.obj Y) :=
  (adj.homEquiv _ _).symm (s.R.map (adj.unit.app Y) ≫ inv (a.app _))

@[reassoc] private lemma trans_unit (Y : D) :
    adj.unit.app (s.R.obj Y) ≫ F.map (a.trans adj Y) ≫ a.app _ =
      s.R.map (adj.unit.app Y) := by
  erw [← assoc, ← adj.homEquiv_unit]
  unfold trans
  erw [Equiv.apply_symm_apply, assoc, IsIso.inv_hom_id, comp_id]

def mate : s.Intertwiner r L where
  app := a.trans adj
  natural {Y Z} f := by
    apply (adj.homEquiv _ _).injective
    rw [adj.homEquiv_unit, adj.homEquiv_unit,
      ← cancel_mono (a.app (L.obj Z))]
    erw [assoc, F.map_comp_assoc, adj.unit_naturality_assoc, a.trans_unit,
      ← s.R.map_comp, ← adj.unit_naturality]
    erw [assoc, F.map_comp_assoc, a.natural, a.trans_unit_assoc,
      s.R.map_comp]
  law Y := by
    apply (adj.homEquiv _ _).injective
    rw [adj.homEquiv_unit, adj.homEquiv_unit,
      ← cancel_mono (a.app (r.R.obj (L.obj Y)) ≫ s.R.map (a.app _))]

    erw [assoc, F.map_comp_assoc, adj.unit_naturality_assoc, F.map_comp_assoc,
      a.natural_assoc, a.trans_unit_assoc,
      ← s.R.map_comp, ← s.R.map_comp, a.trans_unit]
    erw [assoc, a.law, s.natural]

@[reassoc] lemma mate_app (Y : D) :
    adj.unit.app (s.R.obj Y) ≫
        F.map ((a.mate adj).app Y) ≫ a.app _ =
      s.R.map (adj.unit.app Y) :=
  a.trans_unit adj Y

lemma mate_equivariant_unit {Y : D} (x : s.Equivariant Y) :
    x.Intertwines (a.fixed ((a.mate adj).fixed x)) (adj.unit.app Y) := by
  unfold Equivariant.Intertwines; dsimp only [fixed]
  erw [F.map_comp_assoc, adj.unit_naturality_assoc, mate_app]

lemma mate_equivariant {Y : D} (x : s.Equivariant Y) (z : r.Equivariant Z)
    (f : L.obj Y ⟶ Z) :
    ((a.mate adj).fixed x).Intertwines z f ↔
      x.Intertwines (a.fixed z) (adj.homEquiv _ _ f) := by
  rw [adj.homEquiv_unit]
  refine ⟨fun h => (a.mate_equivariant_unit adj x).comp (a.equivariant h), fun h => ?_⟩
  unfold Equivariant.Intertwines at *
  apply (adj.homEquiv _ _).injective
  erw [adj.homEquiv_unit, adj.homEquiv_unit,
    ← cancel_mono (a.app Z), assoc, F.map_comp_assoc, ← assoc]
  calc
    _ = _ := h
    _ = _ := by
      erw [assoc, F.map_comp_assoc, a.natural]
      dsimp only [fixed]
      erw [F.map_comp_assoc, adj.unit_naturality_assoc, a.mate_app_assoc,
        ← s.R.map_comp]

lemma mate_equivariant_counit (x : r.Equivariant X) :
    ((a.mate adj).fixed (a.fixed x)).Intertwines x (adj.counit.app X) := by
  rw [a.mate_equivariant, adj.homEquiv_unit]
  erw [adj.right_triangle_components]
  exact (a.fixed x).equivariant_id

end Intertwiner

def conjugate : (C ⥤ D) ⥤ C ⥤ D :=
  (Functor.whiskeringLeft _ _ _).obj r.R ⋙
    (Functor.whiskeringRight _ _ _).obj s.R

def diagramStep (F : C ⥤ D) :
    F ⟶ (r.conjugate s).obj ((r.conjugate s).obj F) where
  app X := F.map (r.step X) ≫ s.step _
  naturality _ _ f := by
    erw [← F.map_comp_assoc, r.natural, F.map_comp_assoc, s.natural, assoc]
    rfl

def diagramInvolution : InvolutionData (C ⥤ D) where
  R := r.conjugate s
  step := diagramStep r s
  iso F := by
    rw [NatTrans.isIso_iff_isIso_app]
    intro X
    exact inferInstanceAs (IsIso (F.map (r.step X) ≫ s.step _))
  natural {F G} f := by
    ext X
    exact (f.naturality_assoc (r.step X) _).symm.trans (by rw [s.natural, ← assoc]; rfl)
  map_step F := by
    ext X
    change s.R.map (F.map (r.step _) ≫ s.step _) =
      s.R.map (F.map (r.R.map (r.step X))) ≫ s.step _
    rw [Functor.map_comp, s.map_step, r.map_step]

variable {r s t}
variable {F G : C ⥤ D}

/-- Build equivariance on a diagram by component arrows. -/
def fixedDiagram (p : ∀ X, F.obj X ⟶ s.R.obj (F.obj (r.R.obj X)))
    (natural : ∀ ⦃X Y⦄ (f : X ⟶ Y),
      F.map f ≫ p Y = p X ≫ s.R.map (F.map (r.R.map f)))
    (law : ∀ X, p X ≫ s.R.map (p (r.R.obj X)) =
      F.map (r.step X) ≫ s.step _) :
    (r.diagramInvolution s).Equivariant F where
  hom := {
    app := p
    naturality _ _ f := natural f
  }
  law := by
    ext X
    exact law X

def Intertwiner.asFixed (a : r.Intertwiner s F) :
    (r.diagramInvolution s).Equivariant F :=
  fixedDiagram (fun X => F.map (r.step X) ≫ a.app _)
    (fun _ _ f => by rw [← F.map_comp_assoc, r.natural, F.map_comp_assoc, a.natural, assoc])
    (fun X => by
      rw [assoc, s.R.map_comp, ← a.natural_assoc, r.map_step, a.law])

lemma equivariant_diagramInvolution_iff (x : (r.diagramInvolution s).Equivariant F)
    (y : (r.diagramInvolution s).Equivariant G)
    (f : F ⟶ G) :
    x.Intertwines y f ↔ ∀ X, f.app X ≫ y.hom.app X =
      x.hom.app X ≫ s.R.map (f.app (r.R.obj X)) :=
  ⟨fun h X => NatTrans.congr_app h.eq X,
    fun h => by unfold Equivariant.Intertwines; ext X; exact h X⟩

lemma law_app (x : (r.diagramInvolution s).Equivariant F) (X : C) :
    x.hom.app X ≫ s.R.map (x.hom.app (r.R.obj X)) =
      F.map (r.step X) ≫ s.step _ :=
  NatTrans.congr_app x.law X

def constant (r : InvolutionData C) (s : InvolutionData D) :
    s.Intertwiner (r.diagramInvolution s) (CategoryTheory.Functor.const C) where
  app X := {
    app _ := 𝟙 _
    naturality _ _ _ := by
      change 𝟙 _ ≫ 𝟙 _ = 𝟙 _ ≫ s.R.map (𝟙 _)
      erw [_root_.CategoryTheory.Functor.map_id]
  }
  natural f := by
    ext Y
    change s.R.map f ≫ 𝟙 _ = 𝟙 _ ≫ s.R.map f
    erw [comp_id, id_comp]
  law X := by
    ext Y
    change s.step X ≫ 𝟙 _ ≫ s.R.map (𝟙 _) = 𝟙 _ ≫ s.step X
    erw [_root_.CategoryTheory.Functor.map_id, id_comp, comp_id, id_comp]

/-- Colimit of an equivariant diagram. -/
def sum [HasColimitsOfShape C D] (x : (r.diagramInvolution s).Equivariant F) :
    s.Equivariant (colimit F) :=
  ((r.constant s).mate colimConstAdj).fixed x

@[reassoc] lemma sum_ι [HasColimitsOfShape C D] (x : (r.diagramInvolution s).Equivariant F)
    (X : C) :
    colimit.ι F X ≫ (sum x).hom =
      x.hom.app X ≫ s.R.map (colimit.ι F (r.R.obj X)) := by
  have h :=
    (equivariant_diagramInvolution_iff ..).mp ((r.constant s).mate_equivariant_unit colimConstAdj x)
      X
  change colimit.ι F X ≫ (sum x).hom ≫ 𝟙 _ =
    x.hom.app X ≫ s.R.map (colimit.ι F (r.R.obj X)) at h
  rwa [comp_id] at h

end InvolutionData

end

end OAI.CategoryTheory.DG

/-! The category of equivariant objects. The forgetful functor creates colimits. -/

namespace OAI.CategoryTheory.DG

noncomputable section

set_option backward.isDefEq.respectTransparency false

open _root_.CategoryTheory Functor Category Limits

namespace InvolutionData

universe v v' u u'
variable {C : Type u} [Category.{v} C] {D : Type u'} [Category.{v'} D]
  (r : InvolutionData C) (s : InvolutionData D)

/-- Category of fixed structures. -/
structure EquivariantObj where
  obj : C
  fixed : r.Equivariant obj

namespace EquivariantObj
variable {r}

@[ext] structure Hom (X Y : r.EquivariantObj) where
  hom : X.obj ⟶ Y.obj
  equivariant : X.fixed.Intertwines Y.fixed hom

instance : Category r.EquivariantObj where
  Hom := Hom
  id X := ⟨𝟙 _, X.fixed.equivariant_id⟩
  comp f g := ⟨f.hom ≫ g.hom, f.equivariant.comp g.equivariant⟩
  id_comp _ := Hom.ext (Category.id_comp _)
  comp_id _ := Hom.ext (Category.comp_id _)
  assoc _ _ _ := Hom.ext (Category.assoc ..)

end EquivariantObj

@[simps]
def forget : r.EquivariantObj ⥤ C where
  obj X := X.obj
  map f := f.hom

instance : r.forget.Faithful :=
  ⟨EquivariantObj.Hom.ext⟩

instance : r.forget.ReflectsIsomorphisms where
  reflects {X Y} f h := by
    have : IsIso f.hom := h
    exact ⟨⟨_, f.equivariant.inv⟩,
      EquivariantObj.Hom.ext (IsIso.hom_inv_id _), EquivariantObj.Hom.ext (IsIso.inv_hom_id _)⟩

section
variable {I : Type*} [Category* I]

private def reflects {F : I ⥤ r.EquivariantObj} {c : Cocone F}
    (h : IsColimit (r.forget.mapCocone c)) : IsColimit c where
  desc d := ⟨h.desc (r.forget.mapCocone d), h.hom_ext fun i => by
    change (c.ι.app i).hom ≫ _ = (c.ι.app i).hom ≫ _
    erw [(c.ι.app i).equivariant.eq_assoc, ← r.R.map_comp, ← Category.assoc]
    have e : (c.ι.app i).hom ≫ h.desc (r.forget.mapCocone d) =
        (d.ι.app i).hom := h.fac _ _
    erw [e]
    exact (d.ι.app i).equivariant⟩
  fac _ _ := EquivariantObj.Hom.ext (h.fac ..)
  uniq d _ w := EquivariantObj.Hom.ext (h.uniq (r.forget.mapCocone d) _
    (fun i => congrArg EquivariantObj.Hom.hom (w i)))

instance (F : I ⥤ r.EquivariantObj) : CreatesColimit F r.forget where
  reflects h := ⟨reflects r h⟩
  lifts c h := by
    let d : Cocone F := {
      pt := ⟨c.pt, Equivariant.colimit (fun i => (F.obj i).fixed) (fun g => (F.map g).equivariant) h⟩
      ι := {
        app i := ⟨c.ι.app i, Equivariant.equivariant_inj _ (fun g => (F.map g).equivariant) h i⟩
        naturality _ _ f := EquivariantObj.Hom.ext (c.ι.naturality f)
      }
    }
    exact ⟨d, Iso.refl _⟩

end

universe w w'

instance [HasColimitsOfSize.{w, w'} C] : HasColimitsOfSize.{w, w'} r.EquivariantObj where
  has_colimits_of_shape _ _ := {
    has_colimit _ := hasColimit_of_created _ r.forget }

instance [HasColimitsOfSize.{w, w'} C] : PreservesColimitsOfSize.{w, w'} r.forget where
  preservesColimitsOfShape := {
    preservesColimit := inferInstance }

variable {r s}

def Intertwiner.equivariantFunctor {F : C ⥤ D} (b : r.Intertwiner s F) :
    r.EquivariantObj ⥤ s.EquivariantObj where
  obj X := ⟨F.obj X.obj, b.fixed X.fixed⟩
  map f := ⟨F.map f.hom, b.equivariant f.equivariant⟩
  map_id _ := EquivariantObj.Hom.ext (F.map_id _)
  map_comp _ _ := EquivariantObj.Hom.ext (F.map_comp ..)

def Intertwiner.equivariantFunctorAdjunction {L : D ⥤ C} {F : C ⥤ D} (b : r.Intertwiner s F)
    (adj : L ⊣ F) :
    (b.mate adj).equivariantFunctor ⊣ b.equivariantFunctor where
  unit := {
    app X := ⟨_, b.mate_equivariant_unit adj X.fixed⟩
    naturality _ _ f := EquivariantObj.Hom.ext (adj.unit.naturality f.hom) }
  counit := {
    app X := ⟨_, b.mate_equivariant_counit adj X.fixed⟩
    naturality _ _ f := EquivariantObj.Hom.ext (adj.counit.naturality f.hom) }
  left_triangle_components X := EquivariantObj.Hom.ext (adj.left_triangle_components X.obj)
  right_triangle_components X := EquivariantObj.Hom.ext (adj.right_triangle_components X.obj)

end InvolutionData

end

end OAI.CategoryTheory.DG

namespace OAI.CategoryTheory.DG

noncomputable section

set_option backward.isDefEq.respectTransparency false

open _root_.CategoryTheory Functor Category Limits

namespace InvolutionData
universe v u
variable {C : Type u} [Category.{v} C] [HasBinaryCoproducts C]
  (r : InvolutionData C)

def pair (X : C) : r.Equivariant (X ⨿ r.R.obj X) where
  hom := coprod.desc (r.step X ≫ r.R.map coprod.inr) (r.R.map coprod.inl)
  law := by
    apply coprod.hom_ext
    · rw [coprod.inl_desc_assoc, Category.assoc, ← r.R.map_comp, coprod.inr_desc, r.natural]
    · rw [coprod.inr_desc_assoc, ← r.R.map_comp, coprod.inl_desc, r.natural,
          r.R.map_comp, r.map_step]

lemma pair_map {X Y : C} (f : X ⟶ Y) :
    (r.pair X).Intertwines (r.pair Y) (coprod.map f (r.R.map f)) := by
  apply coprod.hom_ext
  all_goals dsimp only [pair]
  · rw [coprod.inl_map_assoc, coprod.inl_desc, r.natural_assoc, ← r.R.map_comp,
        coprod.inl_desc_assoc, Category.assoc, ← r.R.map_comp, coprod.inr_map]
  · rw [coprod.inr_map_assoc, coprod.inr_desc, ← r.R.map_comp,
        coprod.inr_desc_assoc, ← r.R.map_comp, coprod.inl_map]

def free : C ⥤ r.EquivariantObj where
  obj X := ⟨_, r.pair X⟩
  map f := ⟨_, r.pair_map f⟩
  map_id X := by
    apply EquivariantObj.Hom.ext
    change coprod.map (𝟙 X) (r.R.map (𝟙 X)) = 𝟙 _
    apply coprod.hom_ext <;> simp
  map_comp f g := by
    apply EquivariantObj.Hom.ext
    change coprod.map (f ≫ g) (r.R.map (f ≫ g)) =
      coprod.map f (r.R.map f) ≫ coprod.map g (r.R.map g)
    apply coprod.hom_ext <;> simp

def counit : r.forget ⋙ r.free ⟶ 𝟭 _ where
  app X := ⟨coprod.desc (𝟙 X.obj) (inv X.fixed.hom), by
    change coprod.desc _ _ ≫ X.fixed.hom = (r.pair X.obj).hom ≫ _
    apply coprod.hom_ext
    all_goals dsimp only [pair]
    · rw [coprod.inl_desc_assoc, Category.id_comp, coprod.inl_desc_assoc,
          Category.assoc, ← r.R.map_comp, coprod.inr_desc, ← X.fixed.law,
          Category.assoc, ← r.R.map_comp, IsIso.hom_inv_id, r.R.map_id,
          Category.comp_id]
    · rw [coprod.inr_desc_assoc, IsIso.inv_hom_id, coprod.inr_desc_assoc,
          ← r.R.map_comp, coprod.inl_desc, r.R.map_id]⟩

  naturality X Y f := by
    apply EquivariantObj.Hom.ext
    change coprod.map f.hom (r.R.map f.hom) ≫ coprod.desc _ (inv Y.fixed.hom) =
      coprod.desc _ (inv X.fixed.hom) ≫ f.hom
    apply coprod.hom_ext
    · simp
    · rw [coprod.inr_map_assoc, coprod.inr_desc, coprod.inr_desc_assoc,
          ← cancel_epi X.fixed.hom, IsIso.hom_inv_id_assoc, ← f.equivariant.eq_assoc,
          IsIso.hom_inv_id, Category.comp_id]

def freeAdj : r.free ⊣ r.forget where
  unit := {
    app _ := coprod.inl
    naturality _ _ f := (coprod.inl_map f (r.R.map f)).symm }
  counit := r.counit
  left_triangle_components X := by
    apply EquivariantObj.Hom.ext
    change coprod.map coprod.inl (r.R.map coprod.inl) ≫
      coprod.desc (𝟙 _) (inv (r.pair X).hom) = 𝟙 _
    apply coprod.hom_ext
    · simp
    · rw [coprod.inr_map_assoc, coprod.inr_desc, Category.comp_id,
          ← cancel_mono (r.pair X).hom, Category.assoc, IsIso.inv_hom_id,
          Category.comp_id]
      exact (coprod.inr_desc ..).symm
  right_triangle_components _ := coprod.inl_desc ..

end InvolutionData

end

end OAI.CategoryTheory.DG

namespace OAI.CategoryTheory.DG

noncomputable section

set_option backward.isDefEq.respectTransparency false

open _root_.CategoryTheory Functor Category Limits

open MorphismProperty
universe v v' u u'
variable {C : Type u} [Category.{v} C] [HasColimitsOfSize.{0, 0} C]
  {M N : MorphismProperty C}

lemma Cellular.coprod_map (h : Cellular M)
    {W X Y Z : C} {f : W ⟶ Y} {g : X ⟶ Z}
    (hf : M f) (hg : M g) : M (coprod.map f g) := by
  have := h.coprod
  refine MorphismProperty.colimMap (W := M) _ ?_
  rintro ⟨_|_⟩
  · exact hf
  · exact hg

variable (J : Type u') [Category.{v'} J]

def SequentiallyClosedArrows {C : Type u} [Category.{v} C] (M : MorphismProperty C) :=
  SeqColimitClosed (fun f : Arrow C => M f.hom)

namespace InvolutionData
variable (r : InvolutionData C)

def Preserves {C : Type u} [Category.{v} C] (r : InvolutionData C) (M : MorphismProperty C) :=
  M ≤ M.inverseImage r.R

omit [HasColimitsOfSize.{0, 0} C] in
lemma Preserves.diagramInvolution {r : InvolutionData C} (h : r.Preserves M)
    (s : InvolutionData J) :
    (s.diagramInvolution r).Preserves (M.functorCategory J) :=
  fun _ _ _ hf j => h _ (hf (s.R.obj j))

omit [HasColimitsOfSize.{0, 0} C] in
lemma Preserves.inf {r : InvolutionData C} (h : r.Preserves M) (k : r.Preserves N) :
    r.Preserves (M ⊓ N) :=
  fun _ _ f hf => ⟨h f hf.1, k f hf.2⟩

def freeFamily : AdjunctionFamily r.EquivariantObj (fun _ : Unit => C) where
  R _ := r.forget
  L _ := r.free
  adj _ := r.freeAdj

lemma cellular (h : Cellular M) : Cellular (M.inverseImage r.forget) :=
  h.pull (fun _ _ _ => inferInstance)

lemma preserves_free (h : Cellular M) (t : r.Preserves M) :
    M ≤ (M.inverseImage r.forget).inverseImage r.free :=
  fun _ _ f hf => h.coprod_map hf (t f hf)

lemma preservesFree (h : Cellular M) (t : r.Preserves M) :
    r.freeFamily.LeftPreserves (fun _ => M) (M.inverseImage r.forget) :=
  fun _ => r.preserves_free h t

instance : PreservesColimitsOfShape ℕ (r.freeFamily.R ()) :=
  inferInstanceAs (PreservesColimitsOfShape ℕ r.forget)

end InvolutionData

end

end OAI.CategoryTheory.DG

namespace OAI.CategoryTheory.DG

noncomputable section

set_option backward.isDefEq.respectTransparency false

open _root_.CategoryTheory Functor Category Limits

open MorphismProperty
universe v v' u u'
variable {C : Type u} [Category.{v} C] [HasColimitsOfSize.{0, 0} C]
  {M N : MorphismProperty C}

lemma PointedEndofunctor.iterate_factors (A : PointedEndofunctor C) (X : C) :
    ∃ g, A.point.app X ≫ g = A.iterate.point.app X := by
  refine ⟨(colimit.ι A.chain 1).app X, ?_⟩
  have e := congr_app (colimit.w A.chain (homOfLE (Nat.le_succ 0))) X
  rw [NatTrans.comp_app, A.chain_step] at e
  exact e

namespace InvolutionData
variable (r : InvolutionData C) (A : PointedEndofunctor C)

def attachOnce : PointedEndofunctor r.EquivariantObj := r.freeFamily.attach (fun _ => A)

lemma attachOnce_factors (X : r.EquivariantObj) :
    ∃ g, A.point.app X.obj ≫ g = ((r.attachOnce A).point.app X).hom :=
  r.freeFamily.attach_factors (fun _ => A) X ()

lemma attachOnce_cell (m : Cellular M) (s : r.Preserves M)
    {X : r.EquivariantObj} (h : M (A.point.app X.obj)) :
    M (((r.attachOnce A).point.app X).hom) :=
  r.freeFamily.attach_cell (fun _ => A) (r.cellular m) X (fun _ => r.preserves_free m s _ h)

def iterateAttachment : PointedEndofunctor r.EquivariantObj := (r.attachOnce A).iterate

lemma iterateAttachment_factors (X : r.EquivariantObj) :
    ∃ g, A.point.app X.obj ≫ g = ((r.iterateAttachment A).point.app X).hom := by
  obtain ⟨f, e⟩ := r.attachOnce_factors A X
  obtain ⟨g, w⟩ := (r.attachOnce A).iterate_factors X
  refine ⟨f ≫ g.hom, ?_⟩
  rw [← Category.assoc, e]
  exact congrArg EquivariantObj.Hom.hom w

lemma iterateAttachment_finishes {Q : C → Prop} (q : SeqColimitClosed Q)
    (h : ∀ X, Q (A.functor.obj X)) (X : r.EquivariantObj) :
    Q (((r.iterateAttachment A).functor.obj X).obj) := by
  refine (r.attachOnce A).factorsThrough_stage r.forget q X ?_
  suffices ∀ Y :
      r.EquivariantObj, FactorsThrough Q ((r.attachOnce A).point.app Y).hom from fun _ => this _
  intro Y
  obtain ⟨g, w⟩ := r.attachOnce_factors A Y
  exact ⟨_, _, g, h _, w⟩

lemma iterateAttachment_cell (m : Cellular M) (s : r.Preserves M)
    (P : C → Prop) (p : ∀ {X Y} {f : X ⟶ Y}, M f → P X → P Y)
    (h : ∀ {X}, P X → M (A.point.app X))
    {X : r.EquivariantObj} (hx : P X.obj) :
    M ((r.iterateAttachment A).point.app X).hom := by
  refine (r.attachOnce A).point_stage r.forget m X (fun n =>
    r.attachOnce_cell A m s (h ?_))
  exact (r.attachOnce A).induction (fun Y => P Y.obj)
    (fun _ hy => p (r.attachOnce_cell A m s (h hy)) hy) hx n

end InvolutionData

end

end OAI.CategoryTheory.DG
