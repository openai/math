module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.H.PoleBasic

/-!
# Pole of a tensor product
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
open BSD.SharedCat

namespace BSD.P2.H

attribute [-simp] End.one_def End.mul_def

universe u
variable {A : Arith.{u}} {U V W X Y Z X' Y' Z' : A.C}

open Subobject
namespace RHom

/-- Dual witness to rationality. -/
lemma cospan [Bundle Y] (f : RHom X Y) :
    ∃ (Z : A.C) (_ : Bundle Z) (p : X ⟶ Z) (i : Y ⟶ Z),
      IsIso (A.η.map i) ∧ map p = f ≫ᵣ map i := by
  let T := pushout f.dom.arrow f.forth
  let S := sat (⊥ : Cut T)
  have : Mono (A.η.map S.proj) := by
    rw [← kernel_eq_bot_iff, ← pull_bot]
    change pullCut S.proj ⊥ = _
    rw [pullCut_proj_bot]
    exact (rational_bot T).liftCut_sat
  have := isIso_of_mono_of_epi (A.η.map S.proj)
  refine ⟨S.quot, (rational_bot T).saturated.bundle,
    pushout.inl _ _ ≫ S.proj, pushout.inr _ _ ≫ S.proj, ?_, ?_⟩
  · rw [Functor.map_comp, ← inr_comp_pushoutComparison]
    infer_instance
  · ext
    rw [gen_comp, gen_map, gen_map,
      ← cancel_epi (A.η.map f.dom.arrow), ← Category.assoc, ← gen_forth,
      ← Functor.map_comp, ← Functor.map_comp, pushout.condition_assoc]

lemma eq_of_cospan {f : RHom X Y} {p : X ⟶ Z} {i : Y ⟶ Z} [IsIso (A.η.map i)]
    (h : map p = f ≫ᵣ map i) : f = map p ≫ᵣ (RIso.mkIso i).inv := by
  rw [h, assoc, show map i = (RIso.mkIso i).hom from rfl, RIso.hom_inv, comp_one]

lemma dom_of_cospan [Bundle Y] [Bundle Z] {f : RHom X Y}
    {p : X ⟶ Z} {i : Y ⟶ Z} [IsIso (A.η.map i)]
    (h : map p = f ≫ᵣ map i) :
    f.dom = (imageSubobject i).pull p := by
  rw [eq_of_cospan h, dom_map_comp, (RIso.mkIso i).dom_inv_of_map (p := i) rfl]

lemma dom_left (X : A.C) [Bundle X] [Bundle Z] (f : RHom Y Z) :
    (f.left X).dom = f.dom.fmap (tensorLeft X) := by
  obtain ⟨W,_,p,i,_,h⟩ := f.cospan
  have : IsIso (A.η.map (X ◁ i)) := by
    rw [← id_tensorHom, ← genTensor_map]
    unfold genTensor
    infer_instance
  rw [dom_of_cospan h, fmap_pull, fmap_image]
  exact dom_of_cospan (p := X ◁ p) (i := X ◁ i)
    (by rw [map_whiskerLeft, map_whiskerLeft, h, left_comp])

lemma dom_right [Bundle Y] (f : RHom X Y) (Z : A.C) [Bundle Z] :
    (f.right Z).dom = f.dom.fmap (tensorRight Z) := by
  obtain ⟨W,_,p,i,_,h⟩ := f.cospan
  have : IsIso (A.η.map (i ▷ Z)) := by
    rw [← tensorHom_id, ← genTensor_map]
    unfold genTensor
    infer_instance
  rw [dom_of_cospan h, fmap_pull, fmap_image]
  exact dom_of_cospan (p := p ▷ Z) (i := i ▷ Z)
    (by rw [map_whiskerRight, map_whiskerRight, h, right_comp])

variable (m : Meter A)

@[simp] lemma pole_left (X : A.C) [Bundle X] [Bundle Z] (f : RHom Y Z) :
    (f.left X).pole m = mass X * f.pole m := by
  rw [pole_def, dom_left]
  exact m.index_tensorLeft X f.lift_dom

@[simp] lemma pole_right [Bundle Y] (f : RHom X Y) (Z : A.C) [Bundle Z] :
    (f.right Z).pole m = f.pole m * mass Z := by
  rw [pole_def, dom_right]
  exact m.index_tensorRight f.lift_dom Z

lemma mass_image_forth [Bundle Y] (f : RHom X Y) :
    mass (imageSubobject f.forth : A.C) = f.rank := by
  rw [← rank_map, map_forth]
  have : Epi (map f.dom.arrow).gen := inferInstanceAs (Epi (A.η.map _))
  rw [rank_epi_comp]

/-- Corestriction through a saturated subobject does not change domain. -/
lemma dom_sat_arrow [Bundle Y] {S : Subobject Y} (hs : Saturated S)
    (f : RHom X (S : A.C)) : (f ≫ᵣ map S.arrow).dom = f.dom := by
  refine eq_of_forall_le_iff fun T => ?_
  rw [le_dom_iff, le_dom_iff]
  constructor
  · rintro ⟨q,h⟩
    have hq : imageSubobject q ≤ S := by
      rw [hs.le_iff, liftCut_image, ← gen_map, h, ← assoc, gen_comp, gen_map,
        image_comp, ← pushCut_arrow_top]
      exact pushCut_mono _ le_top
    let p := S.factorThru q (image_le_iff.mp hq)
    have hp : p ≫ S.arrow = q := factorThru_arrow ..
    refine ⟨p, ?_⟩
    ext
    rw [← cancel_mono (A.η.map S.arrow), gen_map, ← Functor.map_comp, hp,
      ← gen_map, h, ← assoc]
    rfl
  · rintro ⟨q,h⟩
    exact ⟨q ≫ S.arrow, by rw [map_comp, h, assoc]⟩

lemma factor_sat [Bundle Y] {S : Subobject Y} (hs : Saturated S)
    (f : RHom X Y) (h : f.push ⊤ ≤ liftCut S) :
    ∃ g, f = g ≫ᵣ map S.arrow := by
  have le : imageSubobject f.forth ≤ S := by
    rw [hs.le_iff, liftCut_image, gen_forth, image_comp]
    exact (push_mono _ le_top).trans h
  let p := S.factorThru f.forth (image_le_iff.mp le)
  have hp : p ≫ S.arrow = f.forth := factorThru_arrow ..
  refine ⟨(RIso.mkIso f.dom.arrow).inv ≫ᵣ map p, ?_⟩
  rw [assoc, ← map_comp, hp, map_forth]
  exact (RIso.inv_hom_assoc ..).symm

/-- Factor through bundle of generic mass equal to rank, at target. -/
lemma factor_target [Bundle Y] (f : RHom X Y) :
    ∃ (I : A.C) (_ : Bundle I) (g : RHom X I) (i : I ⟶ Y),
      f = g ≫ᵣ map i ∧ mass I = f.rank ∧ g.dom = f.dom := by
  have h := (rational_top X).push_r f
  obtain ⟨g,hg⟩ := f.factor_sat h.saturated h.liftCut_sat.ge
  refine ⟨_, inferInstance, g, _, hg, h.mass_sat.trans (size_push_top f), ?_⟩
  exact (dom_sat_arrow h.saturated g).symm.trans (congrArg dom hg.symm)

/-- Factor through bundle of generic mass equal to rank, at source. -/
lemma factor_source [Bundle Y] (f : RHom X Y) :
    ∃ (Q : A.C) (_ : Bundle Q) (q : X ⟶ Q) (g : RHom Q Y),
      f = map q ≫ᵣ g ∧ mass Q = f.rank ∧ Epi q := by
  obtain ⟨W,_,p,i,_,h⟩ := f.cospan
  refine ⟨_, inferInstance, factorThruImageSubobject p,
    map (imageSubobject p).arrow ≫ᵣ (RIso.mkIso i).inv, ?_, ?_, inferInstance⟩
  · rw [← assoc, ← map_comp]
    simpa using eq_of_cospan h
  · have : Mono (map i).gen := inferInstanceAs (Mono (A.η.map _))
    rw [← rank_map, h, rank_comp_mono]

/-- Tensor pole bound with actual ranks, not ambient ranks. -/
lemma pole_tensor_le [Bundle Y] [Bundle Y'] (f : RHom X Y) (g : RHom X' Y') :
    (f.tensor g).pole m ≤ f.pole m * g.rank + f.rank * g.pole m := by
  obtain ⟨I,_,f',i,hf,hi,hdom⟩ := f.factor_target
  obtain ⟨Q,_,q,g',hg,hq,he⟩ := g.factor_source
  have fact : f.tensor g =
      map (X ◁ q) ≫ᵣ (f'.right Q ≫ᵣ g'.left I) ≫ᵣ map (i ▷ Y') := by
    rw [hf,hg,right_comp_left,map_whiskerLeft,map_whiskerRight]
    simp [left,right,tensor_comp]
  rw [fact]
  refine (pole_map_comp_le ..).trans ((pole_comp_map_le ..).trans ((pole_comp_le ..).trans ?_))
  have hp : f'.pole m = f.pole m := congrArg m.index hdom
  have hg' : g'.pole m = g.pole m := by rw [hg, pole_map_comp_of_epi]
  rw [pole_left,pole_right,hi,hq,hp,hg']

namespace Valid

variable {m} [Bundle Y] {f : RHom X Y}

lemma tensor [Bundle Y'] {g : RHom X' Y'} (hf : f.Valid m) (hg : g.Valid m) :
    (f.tensor g).Valid m := by
  refine of_nonpos ((pole_tensor_le ..).trans ?_)
  simp [hf.pole_eq,hg.pole_eq]

lemma left (hf : f.Valid m) (Z : A.C) [Bundle Z] : (f.left Z).Valid m :=
  tensor (one _) hf

lemma right (hf : f.Valid m) (Z : A.C) [Bundle Z] : (f.right Z).Valid m :=
  tensor hf (one _)

end Valid
end RHom

namespace RIso.Valid

variable {m : Meter A} [Bundle X] [Bundle Y] {e : RIso X Y}

lemma tensor [Bundle X'] [Bundle Y'] {g : RIso X' Y'} (he : e.Valid m) (hg : g.Valid m) :
    (e.tensor g).Valid m :=
  ⟨he.hom.tensor hg.hom, he.inv.tensor hg.inv⟩

lemma left (he : e.Valid m) (Z : A.C) [Bundle Z] : (e.left Z).Valid m :=
  tensor (refl ..) he

lemma right (he : e.Valid m) (Z : A.C) [Bundle Z] : (e.right Z).Valid m :=
  tensor he (refl ..)

end RIso.Valid
end BSD.P2.H

end OAI.NumberTheory.BirchSwinnertonDyer
