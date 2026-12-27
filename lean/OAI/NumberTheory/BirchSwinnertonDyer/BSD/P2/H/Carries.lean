module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.H.Depth.Length
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.H.Coprm
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.H.Depth.Tensor

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory

namespace BSD.P2.H

universe u

variable {A : Arith.{u}}


variable {W X Y Z : A.C} {c d e : Depth A}

abbrev GenHom (X Y : A.C) := A.η.obj X ⟶ A.η.obj Y

/-- Generic arrow carries one lattice into another. -/
def Carries (d e : Depth A) (f : GenHom X Y) : Prop :=
  ∃ φ : X ⊗ d.obj ⟶ Y ⊗ e.obj, A.η.map (φ ≫ e.tr _) = A.η.map (d.tr X) ≫ f

namespace Carries

variable {f : GenHom X Y}

lemma zero : Carries d e (0 : GenHom X Y) :=
  ⟨0, by simp⟩

lemma add {g : GenHom X Y} (hf : Carries d e f) (hg : Carries d e g) :
    Carries d e (f+g) := by
  obtain ⟨φ, h⟩ := hf
  obtain ⟨ψ, h'⟩ := hg
  exact ⟨φ+ψ, by rw [Preadditive.add_comp, Functor.map_add, h, h', Preadditive.comp_add]⟩

lemma neg (hf : Carries d e f) : Carries d e (-f) := by
  obtain ⟨φ,h⟩ := hf
  exact ⟨-φ, by rw [Preadditive.neg_comp, Functor.map_neg, h, Preadditive.comp_neg]⟩

lemma id : Carries d d (𝟙 (A.η.obj X)) := ⟨𝟙 _, by simp⟩

lemma inclusion (h : e ≤ d) : Carries d e (𝟙 (A.η.obj X)) :=
  ⟨Depth.inc h _, by simp⟩

lemma map (φ : X ⟶ Y) : Carries d d (A.η.map φ) :=
  ⟨φ ▷ _, by rw [← d.naturality, Functor.map_comp]⟩

lemma comp {g : GenHom Y Z} (hf : Carries c d f) (hg : Carries d e g) :
    Carries c e (f ≫ g) := by
  obtain ⟨φ,h⟩ := hf
  obtain ⟨ψ,h'⟩ := hg
  exact ⟨φ ≫ ψ, by rw [Category.assoc, Functor.map_comp, h', ← Category.assoc,
    ← Functor.map_comp, h, Category.assoc]⟩

lemma weaken {d' e' : Depth A} (hf : Carries d e f) (hd : d ≤ d') (he : e' ≤ e) :
    Carries d' e' f := by
  simpa using ((inclusion hd).comp hf).comp (inclusion he)

lemma to_zero_iff :
    Carries d 0 f ↔ ∃ φ, A.η.map φ = A.η.map (d.tr X) ≫ f := by
  constructor
  · rintro ⟨φ,h⟩; exact ⟨_,h⟩
  · rintro ⟨φ,h⟩
    exact ⟨φ ≫ inv ((0 : Depth A).tr Y), by simpa⟩

lemma from_zero_iff :
    Carries 0 e f ↔ ∃ φ, A.η.map (φ ≫ e.tr Y) = f := by
  constructor
  · rintro ⟨φ,h⟩
    exact ⟨inv ((0 : Depth A).tr X) ≫ φ, by rw [Category.assoc, Functor.map_comp, h]; simp⟩
  · rintro ⟨φ,h⟩
    exact ⟨(0 : Depth A).tr X ≫ φ, by rw [Category.assoc, Functor.map_comp, h]⟩

lemma both_zero_iff :
    Carries 0 0 f ↔ ∃ φ, A.η.map φ = f :=
  ⟨fun h => by obtain ⟨φ,h⟩ := from_zero_iff.mp h; exact ⟨_,h⟩,
    by rintro ⟨φ,rfl⟩; exact map _⟩

private lemma both_iff (c : Depth A) :
    Carries (d+c) (e+c) f ↔
    ∃ (φ : (X ⊗ d.obj) ⊗ c.obj ⟶ (Y ⊗ e.obj) ⊗ c.obj),
      A.η.map (φ ≫ c.tr _ ≫ e.tr _) = A.η.map (c.tr _ ≫ d.tr X) ≫ f := by
  constructor
  · rintro ⟨φ,h⟩
    refine ⟨(d.compIso c X).hom ≫ φ ≫ (e.compIso c Y).inv, ?_⟩
    rw [← e.compIso_hom_tr, Category.assoc, Category.assoc, Iso.inv_hom_id_assoc,
      Functor.map_comp, h, ← Category.assoc, ← Functor.map_comp, d.compIso_hom_tr]
  · rintro ⟨φ,h⟩
    refine ⟨(d.compIso c X).inv ≫ φ ≫ (e.compIso c Y).hom, ?_⟩
    rw [Category.assoc, Category.assoc, e.compIso_hom_tr, Functor.map_comp, h,
      ← Category.assoc, ← Functor.map_comp, ← d.compIso_hom_tr, Iso.inv_hom_id_assoc]

lemma shift_iff (c : Depth A) :
    Carries (d+c) (e+c) f ↔ Carries d e f := by
  rw [both_iff]
  constructor
  · rintro ⟨φ,h⟩
    refine ⟨c.functor.preimage φ, ?_⟩
    have hm : c.functor.preimage φ ▷ _ = φ := c.functor.map_preimage φ
    rw [← cancel_epi (A.η.map (c.tr (X ⊗ d.obj))), ← Functor.map_comp,
      c.naturality_assoc, hm, h, Functor.map_comp, Category.assoc]
  · rintro ⟨φ,h⟩
    exact ⟨φ ▷ _, by rw [← c.naturality_assoc, Functor.map_comp, h,
      ← Category.assoc, ← Functor.map_comp]⟩

end Carries

open CategoryTheory.Functor

def genTensor (f : GenHom X Y) (g : GenHom W Z) : GenHom (X ⊗ W) (Y ⊗ Z) :=
  (Monoidal.μIso A.η _ _).inv ≫ (f ⊗ₘ g) ≫ (Monoidal.μIso A.η _ _).hom

variable {f : GenHom X Y}

@[reassoc] lemma genTensor_comp {U V : A.C} (f : GenHom X Y) (g : GenHom W Z)
    (f' : GenHom Y U) (g' : GenHom Z V) :
    genTensor f g ≫ genTensor f' g' = genTensor (f ≫ f') (g ≫ g') := by
  unfold genTensor
  rw [Category.assoc, Category.assoc, Iso.hom_inv_id_assoc, tensorHom_comp_tensorHom_assoc]

lemma genTensor_map (f : X ⟶ Y) (g : W ⟶ Z) :
    genTensor (A.η.map f) (A.η.map g) = A.η.map (f ⊗ₘ g) :=
  (Monoidal.map_tensor ..).symm

@[reassoc] lemma genTensor_braiding (f : GenHom X Y) (g : GenHom W Z) :
    genTensor f g ≫ A.η.map (β_ _ _).hom =
      A.η.map (β_ _ _).hom ≫ genTensor g f := by
  simp [genTensor, A.η.map_braiding]

lemma map_whiskerLeft_genTensor (X : A.C) (g : W ⟶ Z) :
    A.η.map (X ◁ g) = genTensor (𝟙 _) (A.η.map g) := by
  simpa using (genTensor_map (𝟙 X) g).symm

namespace Carries

lemma left (hf : Carries d e f) (Z : A.C) :
    Carries d e (genTensor (𝟙 (A.η.obj Z)) f) := by
  obtain ⟨φ,h⟩ := hf
  refine ⟨(α_ _ _ _).hom ≫ (Z ◁ φ) ≫ (α_ _ _ _).inv, ?_⟩
  rw [e.tr_tensor, Category.assoc, Category.assoc, Iso.inv_hom_id_assoc,
    ← MonoidalCategory.whiskerLeft_comp, d.tr_tensor, Functor.map_comp, Functor.map_comp, Category.assoc,
    map_whiskerLeft_genTensor, map_whiskerLeft_genTensor, genTensor_comp, h, Category.id_comp]

lemma right (hf : Carries d e f) (Z : A.C) :
    Carries d e (genTensor f (𝟙 (A.η.obj Z))) := by
  have h := ((map (β_ X Z).hom).comp (hf.left Z)).comp (map (β_ Y Z).inv)
  rwa [← genTensor_braiding, Category.assoc, ← Functor.map_comp, Iso.hom_inv_id,
    A.η.map_id, Category.comp_id] at h

lemma tensor {d' e' : Depth A} {g : GenHom W Z}
    (hf : Carries d e f) (hg : Carries d' e' g) :
    Carries (d+d') (e+e') (genTensor f g) := by
  have h := (shift_iff d').mpr (hf.right W)
  have h' := (shift_iff e).mpr (hg.left Y)
  rw [add_comm d' e, add_comm e' e] at h'
  have k := h.comp h'
  rwa [genTensor_comp, Category.comp_id, Category.id_comp] at k

end Carries

variable {v : Depth A} {F : v.red X ⟶ v.red Y}

/-- A specialization of a generic-fiber arrow with denominator prime to `v`. -/
def Locates (v : Depth A) (f : GenHom X Y) (F : v.red X ⟶ v.red Y) : Prop :=
  ∃ d : Depth A, v.Coprm d ∧ ∃ φ,
    A.η.map φ = A.η.map (d.tr X) ≫ f ∧
      v.redMap φ = v.redMap (d.tr X) ≫ F


lemma Depth.Coprm.isIso_redMap_tr (h : v.Coprm d) (X : A.C) [Bundle X] :
    IsIso (v.redMap (d.tr X)) := by
  have := h.epi_redMap (d.tr X) le_rfl
  exact isIso_of_epi_of_deg_le _ ((Torsion.mass_zero inferInstance).trans
    (Torsion.mass_zero inferInstance).symm) (by simp [Depth.deg_red])

@[simp] lemma Depth.redMap_zero :
    v.redMap (0 : X ⟶ Y) = 0 := v.R.map_zero _ _

@[simp] lemma Depth.redMap_neg (φ : X ⟶ Y) :
    v.redMap (-φ) = -v.redMap φ := v.R.map_neg

@[simp] lemma Depth.redMap_tr_self : v.redMap (v.tr X) = 0 := by
  rw [← cancel_epi (v.π _), Depth.π_redMap, Depth.tr_π, comp_zero]

lemma Carries.exists_locates [Bundle X] (hf : Carries d 0 f) (h : v.Coprm d) :
    ∃ F, Locates v f F := by
  obtain ⟨φ,hφ⟩ := to_zero_iff.mp hf
  have := h.isIso_redMap_tr X
  exact ⟨inv (v.redMap (d.tr X)) ≫ v.redMap φ,d,h,φ,hφ,by simp⟩

lemma Carries.locates_zero (hf : Carries d v f) (h : v.Coprm d) :
    Locates v f 0 := by
  obtain ⟨φ,hφ⟩ := hf
  exact ⟨d,h,_,hφ,by simp⟩

namespace Locates


lemma map (φ : X ⟶ Y) :
    Locates v (A.η.map φ) (v.redMap φ) :=
  ⟨0,v.coprm_zero,_ ,A.η.map_comp _ φ,v.redMap_comp _ φ⟩

lemma id : Locates v (𝟙 (A.η.obj X)) (𝟙 _) := by
  simpa using (map (v := v) (𝟙 X))

lemma zero : Locates v (0 : GenHom X Y) 0 := by
  simpa using (map (v := v) (0 : X ⟶ Y))

lemma redMap_eq [Bundle Y] (hf : Locates v f F)
    {φ : W ⟶ X} {ψ : W ⟶ Y} (h : A.η.map ψ = A.η.map φ ≫ f) :
    v.redMap ψ = v.redMap φ ≫ F := by
  obtain ⟨d,hd,g,hg,hg'⟩ := hf
  have he : d.tr W ≫ ψ = (φ ▷ d.obj) ≫ g := by
    apply generic_map_injective
    rw [Functor.map_comp, h, ← Category.assoc, ← Functor.map_comp, d.naturality φ,
      Functor.map_comp, Category.assoc, ← hg, ← Functor.map_comp]
  have := hd.epi_redMap (d.tr W) le_rfl
  rw [← cancel_epi (v.redMap (d.tr W)), ← v.redMap_comp, he, v.redMap_comp, hg',
    ← Category.assoc, ← v.redMap_comp, ← d.naturality, v.redMap_comp, Category.assoc]

lemma unique [Bundle Y] {G} (hf : Locates v f F) (hg : Locates v f G) : F = G := by
  obtain ⟨d,hd,g,hg,hg'⟩ := hg
  have := hd.epi_redMap (d.tr X) le_rfl
  rw [← cancel_epi (v.redMap (d.tr X)), ← hg', ← hf.redMap_eq hg]

lemma comp {g : GenHom Y Z} {G : v.red Y ⟶ v.red Z}
    (hf : Locates v f F) (hg : Locates v g G) :
    Locates v (f ≫ g) (F ≫ G) := by
  obtain ⟨d,hd,φ,hφ,hφ'⟩ := hf
  obtain ⟨e,he,ψ,hψ,hψ'⟩ := hg
  refine ⟨_,hd.add_right he,(d.compIso e X).inv ≫ (φ ▷ _) ≫ ψ,?_,?_⟩
  · rw [Functor.map_comp, Functor.map_comp, hψ, ← Category.assoc (A.η.map (φ ▷ _)),
      ← Functor.map_comp, ← e.naturality, Functor.map_comp, hφ]
    simp only [← Category.assoc]
    rw [← Functor.map_comp, ← Functor.map_comp, Category.assoc (d.compIso e X).inv, ← d.compIso_hom_tr,
      Iso.inv_hom_id_assoc]
  · rw [Depth.redMap_comp, Depth.redMap_comp, hψ', ← Category.assoc (v.redMap (φ ▷ _)),
      ← v.redMap_comp, ← e.naturality, Depth.redMap_comp, hφ']
    simp only [← Category.assoc]
    rw [← v.redMap_comp, ← v.redMap_comp, Category.assoc (d.compIso e X).inv, ← d.compIso_hom_tr,
      Iso.inv_hom_id_assoc]

lemma neg (hf : Locates v f F) : Locates v (-f) (-F) := by
  obtain ⟨d,h,φ,hφ,hφ'⟩ := hf
  exact ⟨d,h,-φ,by simp [hφ],by simp [hφ']⟩

lemma add {g : GenHom X Y} {G : v.red X ⟶ v.red Y}
    (hf : Locates v f F) (hg : Locates v g G) :
    Locates v (f+g) (F+G) := by
  obtain ⟨d,hd,φ,hφ,hφ'⟩ := hf
  obtain ⟨e,he,ψ,hψ,hψ'⟩ := hg
  have h : d ≤ d+e := le_add_of_nonneg_right e.nonneg
  have h' : e ≤ d+e := le_add_of_nonneg_left d.nonneg
  refine ⟨_,hd.add_right he,(Depth.inc h X ≫ φ) + (Depth.inc h' X ≫ ψ),?_,?_⟩
  · rw [Functor.map_add, Functor.map_comp, hφ, ← Category.assoc, ← Functor.map_comp,
      Depth.inc_tr, Functor.map_comp, hψ, ← Category.assoc, ← Functor.map_comp,
      Depth.inc_tr, Preadditive.comp_add]
  · rw [Depth.redMap_add, Depth.redMap_comp, hφ', ← Category.assoc, ← v.redMap_comp,
      Depth.inc_tr, Depth.redMap_comp, hψ', ← Category.assoc, ← v.redMap_comp,
      Depth.inc_tr, Preadditive.comp_add]

lemma sub {g : GenHom X Y} {G : v.red X ⟶ v.red Y}
    (hf : Locates v f F) (hg : Locates v g G) :
    Locates v (f-g) (F-G) := by
  simpa [sub_eq_add_neg] using hf.add hg.neg

lemma sum {ι : Type*} {s : Finset ι} {f : ι → GenHom X Y} {F : ι → (v.red X ⟶ v.red Y)}
    (hf : ∀ i ∈ s, Locates v (f i) (F i)) :
    Locates v (∑ i ∈ s, f i) (∑ i ∈ s, F i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [zero]
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact (hf i (by simp)).add (ih (fun j hj => hf j (by simp [hj])))

end Locates

end BSD.P2.H

end OAI.NumberTheory.BirchSwinnertonDyer
