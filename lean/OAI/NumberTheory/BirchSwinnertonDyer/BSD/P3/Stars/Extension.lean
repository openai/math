module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Stars.Sections

/-!
# Extensions of star systems
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Stars

open CategoryTheory Limits

universe v v' u u'
variable {ι G : Type} [Group G]
variable {p q : Aster ι G → Prop} {b b' : Base ι G} {C : Type u} [Category.{v} C]

/-- An extension satisfying subdivision; the original system is identified
with its restriction. -/
structure Extension (X : Subtype p ⥤ C) (le : p ≤ q) where
  wide : Subtype q ⥤ C
  subdiv : Subdivision wide
  iso : (restrict le).obj wide ≅ X

variable {le : p ≤ q}
variable {X Y : Subtype p ⥤ C}

/-- Comparison morphism between extensions. -/
def Extension.descend (E : Extension X le) (H : Extension Y le)
    (f : E.wide ⟶ H.wide) : X ⟶ Y :=
  E.iso.inv ≫ (restrict le).map f ≫ H.iso.hom

/-- The universal property for morphisms into an extended system.
(It depends only on that extended system, not the identification.) -/
def MorphismUP (Y : Subtype q ⥤ C) (le : p ≤ q) : Prop :=
  ∀ Z, Function.Bijective (fun f : Z ⟶ Y => (restrict le).map f)

namespace Extension

def self (h : Subdivision X) : Extension X (le_refl p) where
  wide := X
  subdiv := h
  iso := Iso.refl X

def transport (E : Extension X le) (e : X ≅ Y) : Extension Y le where
  wide := E.wide
  subdiv := E.subdiv
  iso := E.iso ≪≫ e

def shrink (E : Extension X le) {r} (h : r ≤ p) :
    Extension ((restrict h).obj X) (h.trans le) where
  wide := E.wide
  subdiv := E.subdiv
  iso := (restrict h).mapIso E.iso

end Extension

lemma Subdivision.transport (h : Subdivision X) (e : X ≅ Y) : Subdivision Y where
  empty A k := (h.empty A k).of_iso (e.symm.app A)
  pullback c u := by
    refine (h.pullback c u).of_iso (e.app _) (e.app _) (e.app _) (e.app _) ?_ ?_ ?_ ?_
    all_goals exact e.hom.naturality _

lemma Extension.subdivision (E : Extension X le) : Subdivision X := by
  refine Subdivision.transport ?_ E.iso
  exact
    { empty := fun A => E.subdiv.empty (widen le A)
      pullback := fun c h =>
        E.subdiv.pullback c ⟨le _ h.parent,le _ h.left,le _ h.right,le _ h.meet⟩ }

section

variable {D : Type u'} [Category.{v'} D]
variable [HasZeroMorphisms C] [HasZeroMorphisms D]

lemma Subdivision.post (h : Subdivision X) (F : C ⥤ D) [F.PreservesZeroMorphisms]
    [PreservesLimitsOfShape WalkingCospan F] : Subdivision (X ⋙ F) where
  empty A k := F.map_isZero (h.empty A k)
  pullback c u := (h.pullback c u).map F

def Extension.post (E : Extension X le) (F : C ⥤ D) [F.PreservesZeroMorphisms]
    [PreservesLimitsOfShape WalkingCospan F] : Extension (X ⋙ F) le where
  wide := E.wide ⋙ F
  subdiv := E.subdiv.post F
  iso := Functor.isoWhiskerRight E.iso F

end

/-- Section over all small tests receiving from a given star. -/
def receiving (Y : Subtype q ⥤ C) (le : p ≤ q) (A) :
    Section ((restrict le).obj Y) (fun B => A.val ≤ B.val) (Y.obj A) where
  proj B h := Y.map (homOfLE h : A ⟶ widen le B)
  w f ha _ := (Y.map_comp (homOfLE ha) ((widenFunctor le).map f)).symm

def ReceivingUP (Y : Subtype q ⥤ C) (le : p ≤ q) : Prop :=
  ∀ A, (receiving Y le A).Represents

namespace MorphismUP

variable {Y Z : Subtype q ⥤ C}

lemma of_receiving (h : ReceivingUP Y le) : MorphismUP Y le := by
  intro W
  constructor
  · intro f g eq
    ext A
    refine (h A).hom_ext ?_
    intro B k
    let u : A ⟶ widen le B := homOfLE k
    have hk : f.app (widen le B) = g.app (widen le B) :=
      congrArg (fun z => z.app B) eq
    exact (f.naturality u).symm.trans (hk ▸ g.naturality u)
  · intro a
    let s (A) := (receiving W le A).map a
    let m (A) := (h A).lift (s A)
    have hm (A B) (k : A.val ≤ B.val) :
        m A ≫ Y.map (homOfLE k : A ⟶ widen le B) =
          W.map (homOfLE k : A ⟶ widen le B) ≫ a.app B :=
      (h A).lift_proj (s A) B k
    refine ⟨⟨m,?_⟩,?_⟩
    · intro A A' f
      refine (h A').hom_ext ?_
      intro B k
      let u : A' ⟶ widen le B := homOfLE k
      change (_ ≫ _) ≫ Y.map u = (_ ≫ _) ≫ Y.map u
      rw [Category.assoc, Category.assoc, hm A' B k, ← Y.map_comp]
      refine (W.map_comp_assoc f u (a.app B)).symm.trans ?_
      exact (hm A B (leOfHom (f ≫ u))).symm
    · ext A
      change m (widen le A) = _
      simpa using hm (widen le A) A le_rfl

def lift (h : MorphismUP Y le) (f : (restrict le).obj Z ⟶ (restrict le).obj Y) :
    Z ⟶ Y :=
  ((h Z).surjective f).choose

lemma map_lift (h : MorphismUP Y le)
    (f : (restrict le).obj Z ⟶ (restrict le).obj Y) :
    (restrict le).map (h.lift f) = f :=
  ((h Z).surjective f).choose_spec

def liftIso (h : MorphismUP Y le) (k : MorphismUP Z le)
    (f : (restrict le).obj Z ≅ (restrict le).obj Y) : Z ≅ Y where
  hom := h.lift f.hom
  inv := k.lift f.inv
  hom_inv_id := by
    apply (k _).injective
    simp only [Functor.map_comp,map_lift,Iso.hom_inv_id]
    exact ((restrict le).map_id _).symm
  inv_hom_id := by
    apply (h _).injective
    simp only [Functor.map_comp,map_lift,Iso.inv_hom_id]
    exact ((restrict le).map_id _).symm

end MorphismUP

namespace Extension

variable (E : Extension X le) (H : Extension Y le)

lemma descend_bijective (hh : MorphismUP H.wide le) :
    Function.Bijective (E.descend H) := by
  constructor
  · intro f g h
    unfold descend at h
    exact (hh _).injective ((cancel_mono H.iso.hom).mp ((cancel_epi E.iso.inv).mp h))
  · intro f
    obtain ⟨g,k⟩ := (hh _).surjective (E.iso.hom ≫ f ≫ H.iso.inv)
    refine ⟨g,?_⟩
    unfold descend
    beta_reduce at k
    rw [k]; simp

lemma descend_id : E.descend E (𝟙 _) = 𝟙 _ := by
  simp [descend]

lemma descend_comp {Z : Subtype p ⥤ C} (K : Extension Z le)
    (f : E.wide ⟶ H.wide) (g : H.wide ⟶ K.wide) :
    E.descend K (f ≫ g) = E.descend H f ≫ H.descend K g := by
  simp only [descend,Functor.map_comp,Category.assoc,Iso.hom_inv_id_assoc]

@[reassoc]
lemma map_descend (f : E.wide ⟶ H.wide) :
    (restrict le).map f ≫ H.iso.hom = E.iso.hom ≫ E.descend H f := by
  simp [descend]

end Extension
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Stars
