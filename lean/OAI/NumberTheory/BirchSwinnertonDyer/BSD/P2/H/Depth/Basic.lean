module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.H.ShiftDefs

/-!
# Reduction at a depth
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory

namespace BSD.P2.H

universe u

variable {A : Arith.{u}}

namespace Depth

variable {X Y Z : A.C}
variable (d e : Depth A)

@[reassoc]
lemma naturality (f : X ⟶ Y) : d.tr X ≫ f = (f ▷ d.obj) ≫ d.tr Y :=
  (d.transition.naturality f).symm

def lift (X : A.C) : X ⊗ d.obj ⟶ d.down X :=
  factorThruImageSubobject _

@[reassoc (attr := simp)]
lemma lift_arrow (X : A.C) : d.lift X ≫ (d.down X).arrow = d.tr X :=
  imageSubobject_arrow_comp _

instance : Epi (d.lift X) :=
  inferInstanceAs (Epi (factorThruImageSubobject _))

instance [Bundle X] : Mono (d.tr X) := by unfold tr; infer_instance

instance [Bundle X] : IsIso (d.lift X) := by
  have : Mono (d.lift X) := by
    have : Mono (d.lift X ≫ (d.down X).arrow) := by rw [lift_arrow]; infer_instance
    exact mono_of_mono _ (d.down X).arrow
  exact isIso_of_mono_of_epi _

@[reassoc (attr := simp)]
lemma tr_π (X : A.C) : d.tr X ≫ d.π X = 0 := by
  rw [← lift_arrow, Category.assoc, cokernel.condition, comp_zero]

def desc (f : X ⟶ Y) (h : d.tr X ≫ f = 0) : d.red X ⟶ Y :=
  cokernel.desc _ f (by rw [← cancel_epi (d.lift X), lift_arrow_assoc, h, comp_zero])

@[reassoc (attr := simp)]
lemma π_desc (f : X ⟶ Y) (h : d.tr X ≫ f = 0) :
    d.π X ≫ d.desc f h = f := cokernel.π_desc _ f _

/-- Reduction of a morphism. -/
def redMap (f : X ⟶ Y) : d.red X ⟶ d.red Y :=
  d.desc (f ≫ d.π Y) (by rw [naturality_assoc, tr_π, comp_zero])

@[reassoc (attr := simp)]
lemma π_redMap (f : X ⟶ Y) : d.π X ≫ d.redMap f = f ≫ d.π Y := d.π_desc _ _

@[simp] lemma redMap_id (X : A.C) : d.redMap (𝟙 X) = 𝟙 _ := by
  rw [← cancel_epi (d.π X)]
  simp

@[reassoc (attr := simp)]
lemma redMap_comp (f : X ⟶ Y) (g : Y ⟶ Z) :
    d.redMap (f ≫ g) = d.redMap f ≫ d.redMap g := by
  rw [← cancel_epi (d.π X)]
  simp

@[simp] lemma redMap_add (f g : X ⟶ Y) :
    d.redMap (f + g) = d.redMap f + d.redMap g := by
  rw [← cancel_epi (d.π X)]
  simp

instance (f : X ⟶ Y) [Epi f] : Epi (d.redMap f) := by
  have : Epi (d.π X ≫ d.redMap f) := by rw [π_redMap]; infer_instance
  exact epi_of_epi (d.π X) _

/-- Reduction functor. -/
def R : A.C ⥤ A.C where
  obj := d.red
  map := d.redMap

instance : d.R.Additive where
  map_add := d.redMap_add _ _

variable {d e} {c : Depth A}

/-- Transition arrow between depths on X. -/
def inc (h : d ≤ e) (X : A.C) : X ⊗ e.obj ⟶ X ⊗ d.obj :=
  X ◁ e.sub.ofLE d.sub h

@[reassoc (attr := simp)]
lemma inc_tr (h : d ≤ e) (X : A.C) : inc h X ≫ d.tr X = e.tr X := by
  rw [inc, tr, ← whiskerLeft_comp_assoc, tr]
  congr 2
  exact Subobject.ofLE_arrow h

/-- Projection to shorter reduction. -/
def proj (h : d ≤ e) (X : A.C) : e.red X ⟶ d.red X :=
  e.desc (d.π X) (by rw [← inc_tr h X, Category.assoc, tr_π, comp_zero])

@[reassoc (attr := simp)]
lemma π_proj (h : d ≤ e) (X : A.C) : e.π X ≫ proj h X = d.π X :=
  e.π_desc _ _

instance (h : d ≤ e) : Epi (proj h X) := by
  have : Epi (e.π X ≫ proj h X) := by rw [π_proj]; infer_instance
  exact epi_of_epi (e.π X) _

@[simp] lemma proj_refl (d : Depth A) (X : A.C) : proj (d := d) le_rfl X = 𝟙 _ := by
  rw [← cancel_epi (d.π X)]
  simp

@[reassoc (attr := simp)]
lemma proj_comp (h : c ≤ d) (h' : d ≤ e) (X : A.C) :
    proj h' X ≫ proj h X = proj (h.trans h') X := by
  rw [← cancel_epi (e.π X)]
  simp

@[reassoc]
lemma proj_naturality (h : d ≤ e) (f : X ⟶ Y) :
    e.redMap f ≫ proj h Y = proj h X ≫ d.redMap f := by
  rw [← cancel_epi (e.π X)]
  simp

variable (d e)

/-- Canonical isomorphism comparing two shifts to shift by the sum. -/
def compIso (X : A.C) :
    (X ⊗ d.obj) ⊗ e.obj ≅ X ⊗ (d+e).obj :=
  α_ _ _ _ ≪≫ whiskerLeftIso _ (addIso d e).symm

@[reassoc (attr := simp)]
lemma compIso_hom_tr (X : A.C) :
    (compIso d e X).hom ≫ (d+e).tr X =
      e.tr (X ⊗ d.obj) ≫ d.tr X := by
  unfold compIso tr
  simp only [Iso.trans_hom, whiskerLeftIso_hom, Iso.symm_hom, Category.assoc]
  rw [← whiskerLeft_comp_assoc, addIso_inv_ι, tensorHom_def']
  monoidal

/-- The prefix interval inclusion into the full reduction. -/
def band (X : A.C) : e.red (X ⊗ d.obj) ⟶ (d+e).red X :=
  e.desc (d.tr X ≫ (d+e).π X)
    (by rw [← compIso_hom_tr_assoc, tr_π, comp_zero])

@[reassoc (attr := simp)]
lemma π_band (X : A.C) :
    e.π _ ≫ band d e X = d.tr X ≫ (d+e).π X :=
  e.π_desc _ _

@[reassoc]
lemma band_naturality (f : X ⟶ Y) :
    e.redMap (f ▷ d.obj) ≫ band d e Y = band d e X ≫ (d+e).redMap f := by
  rw [← cancel_epi (e.π _)]
  simp [naturality_assoc]

/-- Specialization of a rational cut. -/
def spec (S : Cut X) : Subobject (d.red X) :=
  (sat S).push (d.π X)

end Depth

end BSD.P2.H

end OAI.NumberTheory.BirchSwinnertonDyer
