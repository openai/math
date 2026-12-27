module

public import OAI.NumberTheory.BirchSwinnertonDyer.CategoryTheory.ExactPairLimit
public import Mathlib.CategoryTheory.Abelian.CommSq


@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rect

open _root_.OAI.NumberTheory.BirchSwinnertonDyer
open _root_.CategoryTheory CategoryTheory Limits

universe v

open CategoryTheory.Category

variable {I : Type} [Preorder I] {C : Type*} [Category.{v} C]
    {X Y Z : C} {F G H : I → C}

structure PreReel (x : ∀ i, X ⟶ F i) : Prop where
  epi (i) : Epi (x i)
  factors {i j} (f : i ≤ j) : ∃ k, x i ≫ k = x j

structure IsReel (x : ∀ i, X ⟶ F i) : Prop extends PreReel x where
  joint {S} {f g : S ⟶ X} : (∀ i, f ≫ x i = g ≫ x i) → f = g

variable {x : ∀ i, X ⟶ F i} {y : ∀ i, Y ⟶ G i} {z : ∀ i, Z ⟶ H i}

namespace PreReel

variable (r : PreReel x) {i j : I}

def step (f : i ≤ j) : F i ⟶ F j := (r.factors f).choose

@[reassoc]
lemma π_step (f : i ≤ j) : x i ≫ r.step f = x j := (r.factors f).choose_spec

@[instance_reducible]
def diagram : I ⥤ C where
  obj := F
  map f := r.step f.le
  map_id i := by
    have := r.epi i
    rw [← cancel_epi (x i), r.π_step, comp_id]
  map_comp {i j k} f g := by
    have := r.epi i
    rw [← cancel_epi (x i), r.π_step, r.π_step_assoc, r.π_step]

@[instance_reducible]
def cone : Cone r.diagram :=
  ⟨X, ⟨x, fun _ _ f => (id_comp _).trans (r.π_step f.le).symm⟩⟩

variable (s : PreReel y) {f : X ⟶ Y} {a : ∀ i, F i ⟶ G i}

@[reassoc]
lemma step_natural (h : ∀ i, f ≫ y i = x i ≫ a i) (g : i ≤ j) :
    r.step g ≫ a j = a i ≫ s.step g := by
  have := r.epi i
  rw [← cancel_epi (x i), r.π_step_assoc, ← assoc (x i), ← h i,
    assoc, s.π_step, h]

@[instance_reducible]
def hom (h : ∀ i, f ≫ y i = x i ≫ a i) :
    r.diagram ⟶ s.diagram :=
  ⟨a, fun _ _ g => r.step_natural s h g.le⟩

end PreReel

section
variable [IsCofilteredOrEmpty I]
    [Abelian C] [HasLimitsOfSize.{0,0} C] [AB5StarOfSize.{0,0} C]

variable (I C) in
lemma exact_limits_cofilteredOrEmpty : HasExactLimitsOfShape I C := by
  rcases isEmpty_or_nonempty I with h | h
  · have z (F : I ⥤ C) : IsZero (limit F) := by
      rw [IsZero.iff_id_eq_zero]
      apply limit.hom_ext
      exact isEmptyElim
    refine ⟨⟨fun _ _ _ => ⟨fun {F} => ⟨fun {c} _ => ⟨?_⟩⟩⟩⟩⟩
    exact
      { desc := fun _ => 0
        fac := fun _ j => (z (F.obj j)).eq_of_src _ _
        uniq := fun _ _ _ => (z c.pt).eq_of_src _ _ }
  · have : IsCofiltered I := .mk
    exact AB5StarOfSize.ofShape I

lemma PreReel.comparison_epi (r : PreReel x) : Epi (limit.lift _ r.cone) := by
  have := exact_limits_cofilteredOrEmpty I C
  have : ∀ i, Epi (r.cone.π.app i) := r.epi
  have := NatTrans.epi_of_epi_app r.cone.π
  have : Epi (limMap r.cone.π) := inferInstanceAs (Epi (lim.map r.cone.π))
  let D := (Functor.const I).obj X
  obtain ⟨p, hp⟩ : ∃ p : limit D ⟶ X, ∀ i, p = limit.π D i := by
    rcases isEmpty_or_nonempty I with h | ⟨⟨j⟩⟩
    · exact ⟨0, isEmptyElim⟩
    · refine ⟨limit.π D j, fun i => ?_⟩
      exact (limit.w D (IsCofiltered.minToLeft j i)).symm.trans
        (limit.w D (IsCofiltered.minToRight j i))
  refine epi_of_epi_fac (show p ≫ _ = limMap r.cone.π from ?_)
  apply limit.hom_ext
  intro i
  rw [assoc, limit.lift_π, limMap_π, hp i]
  rfl

namespace IsReel

def isLimit (r : IsReel x) : IsLimit r.cone := by
  have := r.comparison_epi
  have : Mono (limit.lift _ r.cone) := ⟨fun _ _ h => r.joint fun i => by
    have := h =≫ limit.π r.diagram i
    rw [assoc, assoc, limit.lift_π] at this
    exact this⟩
  have := isIso_of_mono_of_epi (limit.lift _ r.cone)
  exact @IsLimit.ofPointIso _ _ _ _ _ _ _ (limit.isLimit r.diagram) this

variable {f : X ⟶ Y} {g : Y ⟶ Z}

lemma ses (r : IsReel x) (s : IsReel y) (t : IsReel z)
    (a : ∀ i, F i ⟶ G i) (b : ∀ i, G i ⟶ H i)
    (h : ∀ i, IsSES (a i) (b i))
    (hf : ∀ i, f ≫ y i = x i ≫ a i)
    (hg : ∀ i, g ≫ z i = y i ≫ b i) : IsSES f g :=
  have := exact_limits_cofilteredOrEmpty I C
  IsSES.of_isLimit r.isLimit s.isLimit t.isLimit
    (r.hom s.toPreReel hf) (s.hom t.toPreReel hg) h hf hg

lemma cok (r : IsReel x) (s : IsReel y)
    (h : ExactPair f g) (hg : Epi g)
    (a : ∀ i, F i ⟶ G i) (b : ∀ i, G i ⟶ H i)
    (k : ∀ i, ExactPair (a i) (b i)) (hb : ∀ i, Epi (b i))
    (fa : ∀ i, f ≫ y i = x i ≫ a i)
    (gb : ∀ i, g ≫ z i = y i ≫ b i) : IsReel z := by
  have t : PreReel z := by
    refine ⟨fun i => ?_, fun {i j} le => ?_⟩
    · have := s.epi i
      exact epi_of_epi_fac (gb i)
    · have w : a i ≫ s.step le ≫ b j = 0 := by
        rw [← r.step_natural_assoc s.toPreReel fa le, (k j).zero, comp_zero]
      refine ⟨(k i).desc _ w, ?_⟩
      rw [← cancel_epi g, ← assoc, gb i, gb j, assoc, (k i).g_desc, s.π_step_assoc]
  have := exact_limits_cofilteredOrEmpty I C
  let q : Z ⟶ limit t.diagram := limit.lift _ t.cone
  have : Epi q := t.comparison_epi
  have qp (i) : q ≫ limit.π t.diagram i = z i := limit.lift_π t.cone i
  have l : ExactPair f (g ≫ q) := ExactPair.of_isLimit r.isLimit s.isLimit
    (limit.isLimit _) (r.hom s.toPreReel fa) (s.hom t gb) k fa <| fun i => by
      change (g ≫ q) ≫ limit.π t.diagram i = y i ≫ b i
      rw [assoc, qp, gb]
  have : Mono q := by
    refine mono_of_mono_fac (show q ≫ l.desc _ h.zero = 𝟙 _ from ?_)
    rw [← cancel_epi g, ← assoc, l.g_desc, comp_id]
  refine ⟨t,fun e => ?_⟩
  rw [← cancel_mono q]
  refine limit.hom_ext fun i => ?_
  rw [assoc, assoc, qp, e]

lemma map {D : Type*} [Category* D]
    (r : IsReel x) (A : C ⥤ D)
    [A.PreservesEpimorphisms] [PreservesLimitsOfShape I A] :
    IsReel (fun i => A.map (x i)) where
  epi i := by
    have := r.epi i
    infer_instance
  factors e := ⟨A.map (r.step e), by rw [← A.map_comp, r.π_step]⟩
  joint h := (isLimitOfPreserves A r.isLimit).hom_ext h

end IsReel
end

namespace IsReel

lemma reflect {D : Type*} [Category* D]
    (A : C ⥤ D) [A.Full] [A.Faithful] (r : IsReel (fun i => A.map (x i))) :
    IsReel x where
  epi i := by
    have := r.epi i
    exact A.epi_of_epi_map inferInstance
  factors e := ⟨A.preimage (r.step e), A.map_injective (by
    rw [A.map_comp, A.map_preimage, r.π_step])⟩
  joint h := A.map_injective (r.joint fun i => by rw [← A.map_comp, h, A.map_comp])

lemma iso (r : IsReel x) (e : X ≅ Y) (k : ∀ i, F i ≅ G i)
    (h : ∀ i, e.hom ≫ y i = x i ≫ (k i).hom) : IsReel y where
  epi i :=
    have := r.epi i
    epi_of_epi_fac (h i)
  factors {i j} g := ⟨(k i).inv ≫ r.step g ≫ (k j).hom, by
    rw [← cancel_epi e.hom, ← assoc, h, assoc, Iso.hom_inv_id_assoc, r.π_step_assoc, h]⟩
  joint q := by
    rw [← cancel_mono e.inv]
    refine r.joint fun i => ?_
    rw [← cancel_mono (k i).hom]
    simp only [assoc, ← h, e.inv_hom_id_assoc, q]

variable [Abelian C]
attribute [local instance] Abelian.hasFiniteBiproducts

lemma biprod (r : IsReel x) (s : IsReel y) :
    IsReel (fun i => biprod.map (x i) (y i)) where
  epi i := by
    have := r.epi i
    have := s.epi i
    infer_instance
  factors e := ⟨biprod.map (r.step e) (s.step e), by ext <;> simp [r.π_step, s.π_step]⟩
  joint h := by
    ext
    · refine r.joint fun i => ?_
      simpa using h i =≫ biprod.fst
    · refine s.joint fun i => ?_
      simpa using h i =≫ biprod.snd

variable [IsCofilteredOrEmpty I]
    [HasLimitsOfSize.{0,0} C] [AB5StarOfSize.{0,0} C]

lemma pushout {W : C} {D : I → C} {w : ∀ i, W ⟶ D i}
    (r : IsReel x) (s : IsReel y) (t : IsReel z)
    {f : X ⟶ Y} {g : X ⟶ Z} {l : Y ⟶ W} {m : Z ⟶ W}
    (h : IsPushout f g l m)
    (a : ∀ i, F i ⟶ G i) (b : ∀ i, F i ⟶ H i)
    (c : ∀ i, G i ⟶ D i) (d : ∀ i, H i ⟶ D i)
    (k : ∀ i, IsPushout (a i) (b i) (c i) (d i))
    (fa : ∀ i, f ≫ y i = x i ≫ a i) (gb : ∀ i, g ≫ z i = x i ≫ b i)
    (lc : ∀ i, l ≫ w i = y i ≫ c i) (md : ∀ i, m ≫ w i = z i ≫ d i) :
    IsReel w := by
  refine r.cok (f := biprod.lift f (-g)) (g := biprod.desc l m) (s.biprod t)
    h.exact_shortComplex.pair h.epi_shortComplex_g
    (fun i => biprod.lift (a i) (-b i)) (fun i => biprod.desc (c i) (d i))
    (fun i => (k i).exact_shortComplex.pair)
    (fun i => (k i).epi_shortComplex_g)
    (fun i => ?_) (fun i => ?_)
  · ext <;> simp [fa, gb]
  · ext <;> simp [lc, md]

end IsReel
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rect
