module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Support.Core
import OAI.NumberTheory.BirchSwinnertonDyer.CategoryTheory.Subobject.PushPull

/-!
# Endomorphisms preserving PP relations
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits
open BSD.SharedCat

namespace BSD.P3.Support

attribute [local instance] Abelian.hasFiniteBiproducts

variable {C : Type*} [Category* C] [Abelian C] {X Y Z : C}
variable {I J : Type} [Finite I] [Finite J]

/-- Parallel application. -/
def powerMap (I : Type) [Finite I] (f : X ⟶ Y) : Power X I ⟶ Power Y I :=
  biproduct.map (fun _ => f)

@[reassoc (attr := simp)] lemma powerMap_π (f : X ⟶ Y) (i : I) :
    powerMap I f ≫ biproduct.π _ i = biproduct.π _ i ≫ f := by simp [powerMap]

@[reassoc (attr := simp)] lemma ι_powerMap (f : X ⟶ Y) (i : I) :
    biproduct.ι _ i ≫ powerMap I f = f ≫ biproduct.ι (fun _ => Y) i := by simp [powerMap]

@[simp] lemma powerMap_id : powerMap I (𝟙 X) = 𝟙 _ := by ext; simp

lemma powerMap_comp (f : X ⟶ Y) (g : Y ⟶ Z) :
    powerMap I (f ≫ g) = powerMap I f ≫ powerMap I g := by ext; simp

@[reassoc] lemma powerMap_nat {f : X ⟶ Y}
    (a : Power X I ⟶ Power X J) (b : Power Y I ⟶ Power Y J)
    (h : ∀ i j, biproduct.components a i j ≫ f = f ≫ biproduct.components b i j) :
    a ≫ powerMap J f = powerMap I f ≫ b := by
  apply biproduct.hom_ext
  intro j
  apply biproduct.hom_ext'
  intro i
  simpa [biproduct.components] using h i j

lemma image_le_graphRel (f : X ⟶ X) (g : Y ⟶ Power X Bool) :
    imageSubobject g ≤ graphRel f ↔
      g ≫ biproduct.π _ false ≫ f = g ≫ biproduct.π _ true := by
  constructor
  · intro h
    rw [← sub_eq_zero, ← Preadditive.comp_sub, ← Subobject.image_le_kernel_iff]
    refine h.trans (Subobject.image_le_kernel_iff.mpr ?_)
    simp
  · intro h
    have hg : g = (g ≫ biproduct.π _ false) ≫ graphMap f := by
      apply biproduct.hom_ext
      rintro (_|_) <;> simp [h]
    simp only [show imageSubobject g = _ from congrArg (fun a => imageSubobject a) hg]
    rw [Subobject.image_comp]
    exact Subobject.push_le_image _ _

lemma graphRel_le_graphRel (f g : X ⟶ X) : graphRel f ≤ graphRel g ↔ f = g := by
  rw [graphRel, image_le_graphRel]
  simp [eq_comm]

lemma graphRel_injective : Function.Injective (graphRel (X := X)) :=
  fun _ _ h => (graphRel_le_graphRel _ _).mp h.le

lemma push_graphRel_le {a : X ⟶ X} {b : Y ⟶ Y} (f : X ⟶ Y) :
    (graphRel a).push (powerMap Bool f) ≤ graphRel b ↔ f ≫ b = a ≫ f := by
  rw [graphRel, ← Subobject.image_comp, image_le_graphRel]
  simp

lemma graphRel_naturality {a : X ⟶ X} {b : Y ⟶ Y} (f : X ⟶ Y) [Epi f]
    (h : a ≫ f = f ≫ b) :
    (graphRel a).push (powerMap Bool f) = graphRel b := by
  have hg : graphMap a ≫ powerMap Bool f = f ≫ graphMap b := by
    apply biproduct.hom_ext
    rintro (_|_) <;> simp [h]
  simp only [graphRel, ← Subobject.image_comp, hg]
  rw [Subobject.image_comp, Subobject.image_eq_top_iff.mpr inferInstance,
    Subobject.push_top]

instance (f : X ⟶ X) : Mono (graphMap f) :=
  mono_of_mono_fac (show graphMap f ≫ biproduct.π _ false = 𝟙 _ by simp)

/-- Preservation by parallel application. -/
def Preserves (f : X ⟶ X) (R : Subobject (Power X I)) : Prop :=
  R.push (powerMap I f) ≤ R

@[simp] lemma preserves_graphRel (f g : X ⟶ X) :
    Preserves f (graphRel g) ↔ f ≫ g = g ≫ f := push_graphRel_le f

lemma Preserves.push {f : X ⟶ X} {g : Y ⟶ Y} {R : Subobject (Power X I)}
    (h : Preserves f R) (a : Power X I ⟶ Power Y J)
    (ha : a ≫ powerMap J g = powerMap I f ≫ a) :
    Preserves g (R.push a) := by
  unfold Preserves
  rw [← Subobject.push_comp, ha, Subobject.push_comp]
  exact Subobject.push_mono a h

lemma Preserves.pull {f : X ⟶ X} {g : Y ⟶ Y} {R : Subobject (Power Y J)}
    (h : Preserves g R) (a : Power X I ⟶ Power Y J)
    (ha : a ≫ powerMap J g = powerMap I f ≫ a) :
    Preserves f (R.pull a) := by
  rw [Preserves, Subobject.push_le_iff_le_pull] at *
  rw [← Subobject.pull_comp, ← ha, Subobject.pull_comp]
  exact Subobject.pull_mono a h

lemma preserves_sInf [SubobjectComplete C] {f : X ⟶ X} {s : Set (Subobject (Power X I))}
    (h : ∀ R ∈ s, Preserves f R) : Preserves f (sInf s) :=
  le_sInf fun R hR => (Subobject.push_mono _ (sInf_le hR)).trans (h R hR)

lemma preserves_sSup [SubobjectComplete C] {f : X ⟶ X} {s : Set (Subobject (Power X I))}
    (h : ∀ R ∈ s, Preserves f R) : Preserves f (sSup s) :=
  Subobject.push_le_iff_le_pull.mpr (sSup_le fun R hR =>
    Subobject.push_le_iff_le_pull.mp ((h R hR).trans (le_sSup hR)))

namespace PPSystem

variable [SubobjectComplete C]

/-- Relations preserved by `f`. -/
def preserved (f : X ⟶ X) : PPSystem X where
  Good := Preserves f
  zero' := by simp
  id' := by simp
  neg' := by simp
  sInf' := preserves_sInf
  sSup' := preserves_sSup
  push' a ha _ h := h.push a (powerMap_nat _ _ fun i j =>
    ((preserves_graphRel _ _).mp (ha i j)).symm)
  pull' a ha _ h := h.pull a (powerMap_nat _ _ fun i j =>
    ((preserves_graphRel _ _).mp (ha i j)).symm)

@[simp] lemma preserved_good (f : X ⟶ X) (R : Subobject (Power X I)) :
    (preserved f).Good R ↔ Preserves f R := .rfl

@[simp] lemma preserved_admits (f g : X ⟶ X) :
    (preserved f).Admits g ↔ f ≫ g = g ≫ f := preserves_graphRel _ _

lemma preserved_maps (f g : End X) :
    g ∈ (preserved f.asHom).maps ↔ Commute g f := preserved_admits _ _

lemma commute_of_le_preserved {P : PPSystem X} {f g : End X}
    (h : P ≤ preserved f.asHom) (hg : g ∈ P.maps) : Commute g f :=
  (preserved_maps _ _).mp (maps_mono h hg)

lemma ofOps_le_preserved {s : Set (End X)} {f : End X}
    (h : ∀ g ∈ s, Commute g f) : ofOps s ≤ preserved f.asHom :=
  ofOps_le.mpr (fun g hg => (preserved_maps _ _).mpr (h g hg))

/-- Operators commuting with generators also commute with every admitted operator. -/
lemma ofOps_commute {s : Set (End X)} {f g : End X}
    (h : ∀ g ∈ s, Commute g f) (hg : g ∈ (ofOps s).maps) : Commute g f :=
  commute_of_le_preserved (ofOps_le_preserved h) hg

lemma ofOps_commute_ofOps {s t : Set (End X)} {f g : End X}
    (h : ∀ f ∈ s, ∀ g ∈ t, Commute f g)
    (hf : f ∈ (ofOps s).maps) (hg : g ∈ (ofOps t).maps) : Commute f g :=
  ofOps_commute (fun f hf => (ofOps_commute (fun g hg => (h f hf g hg).symm) hg).symm) hf

end PPSystem

end BSD.P3.Support

end OAI.NumberTheory.BirchSwinnertonDyer
