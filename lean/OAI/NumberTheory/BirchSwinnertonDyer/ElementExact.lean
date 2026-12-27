module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Probe.Element
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Probe.Abelian
public import Mathlib.Algebra.Homology.ShortComplex.Ab
public import Mathlib.CategoryTheory.Limits.Types.Pullbacks

import Mathlib.Algebra.Homology.ShortComplex.ExactFunctor

/-!
# Elements detect exactness

Analogous to (and adapted from) `OAI.NumberTheory.BirchSwinnertonDyer.FMExact` and `OAI.NumberTheory.BirchSwinnertonDyer.Limits`, but using the elements supporting
Part membership.
-/

@[expose] public section

noncomputable section
universe u

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory Limits

namespace BSD.Probe.Element

def eltFunctor (P : Probe.{u}) : P.RAb ⥤ Ab.{u+1} where
  obj X := .of (Elt X)
  map f := AddCommGrpCat.ofHom (act f)
  map_id _ := by ext; apply act_id
  map_comp _ _ := by ext; apply act_comp

variable {P : Probe.{u}} {X Y Z : P.RAb}

instance : (eltFunctor P).Additive where
  map_add := by intros; ext; apply act_add
instance : (eltFunctor P).Faithful where
  map_injective h := act_ext (ConcreteCategory.congr_hom h)

theorem injective_act (f : X ⟶ Y) [Mono f] : Function.Injective (act f) := by
  have h : (⊥ : Y.Part).preimage f ≤ ⊥ := by
    intro U x hx
    exact RAb.injective f ((show f x = 0 from hx).trans (by simp))
  intro x y e
  apply sub_eq_zero.mp
  apply emem_bot.mp
  apply ele.mp h
  simp [e]

theorem surjective_act (f : X ⟶ Y) [Epi f] : Function.Surjective (act f) := by
  have h : ⊤ ≤ (⊤ : X.Part).image f :=
    fun U y _ => (RAb.loc_surj f y).mono fun _ ⟨x,e⟩ => ⟨x,trivial,e⟩
  intro y
  simpa using ele.mp h (emem_top y)

private theorem elt_exact :
    PreservesFiniteLimits (eltFunctor P) ∧ PreservesFiniteColimits (eltFunctor P) := by
  apply ((eltFunctor P).exact_tfae.out 4 1).mpr
  intro S hS
  have := hS.mono_f
  have := hS.epi_g
  refine {
    mono_f := (AddCommGrpCat.mono_iff_injective _).mpr (injective_act S.f)
    epi_g := (AddCommGrpCat.epi_iff_surjective _).mpr (surjective_act S.g)
    exact := ?_
  }
  have h : (⊥ : S.X₃.Part).preimage S.g ≤ (⊤ : S.X₁.Part).image S.f := by
    intro U y hy
    have e := ((RAb.eval U).preservesFiniteLimits_iff_forall_exact_map_and_mono).mp
      (by infer_instance) S hS
    obtain ⟨x,hx⟩ := (ShortComplex.ab_exact_iff _).mp e.1 y hy
    rw [← show S.f x = y from hx]
    exact RAb.Part.mem_image _ trivial
  rw [ShortComplex.ab_exact_iff]
  change ∀ y, act S.g y = 0 → ∃ x, act S.f x = y
  simpa using ele.mp h

instance : PreservesFiniteLimits (eltFunctor P) := elt_exact.1
instance : PreservesFiniteColimits (eltFunctor P) := elt_exact.2

theorem mono_iff_act (f : X ⟶ Y) : Mono f ↔ Function.Injective (act f) :=
  ((eltFunctor P).mono_map_iff_mono f).symm.trans (AddCommGrpCat.mono_iff_injective _)
theorem epi_iff_act (f : X ⟶ Y) : Epi f ↔ Function.Surjective (act f) :=
  ((eltFunctor P).epi_map_iff_epi f).symm.trans (AddCommGrpCat.epi_iff_surjective _)
theorem isIso_iff_act (f : X ⟶ Y) : IsIso f ↔ Function.Bijective (act f) := by
  rw [isIso_iff_mono_and_epi, mono_iff_act, epi_iff_act]
  rfl
instance : (eltFunctor P).ReflectsIsomorphisms where
  reflects f _ := (isIso_iff_mono_and_epi f).mpr ⟨((eltFunctor P).mono_of_mono_map inferInstance),
    ((eltFunctor P).epi_of_epi_map inferInstance)⟩

theorem isZero_iff_elt (X : P.RAb) : IsZero X ↔ ∀ x : Elt X, x = 0 := by
  rw [IsZero.iff_id_eq_zero, act_ext_iff]
  simp

lemma exact_iff_act (s : ShortComplex P.RAb) :
    s.Exact ↔ ∀ y, act s.g y = 0 → ∃ x, act s.f x = y :=
  (s.exact_map_iff_of_faithful (eltFunctor P)).symm.trans
    (ShortComplex.ab_exact_iff _)

lemma exact_mk_iff_act (f : X ⟶ Y) (g : Y ⟶ Z) (w : f ≫ g = 0) :
    (ShortComplex.mk f g w).Exact ↔ ∀ y, act g y = 0 → ∃ x, act f x = y :=
  exact_iff_act _

lemma exact_iff_act_function_exact (s : ShortComplex P.RAb) :
    s.Exact ↔ Function.Exact (act s.f) (act s.g) :=
  (s.exact_map_iff_of_faithful (eltFunctor P)).symm.trans
    (ShortComplex.ab_exact_iff_function_exact _)

@[simp] lemma act_g_f (s : ShortComplex P.RAb) (x : Elt s.X₁) :
    act s.g (act s.f x) = 0 := by
  rw [← act_comp, s.zero, act_zero]

lemma _root_.OAI.NumberTheory.BirchSwinnertonDyer.CategoryTheory.ShortComplex.Exact.ex_act
    {s : ShortComplex P.RAb} (h : s.Exact) (y : Elt s.X₂) (hy : act s.g y = 0) :
    ∃ x, act s.f x = y :=
  (exact_iff_act s).mp h y hy

lemma shortExact_iff_act (s : ShortComplex P.RAb) :
    s.ShortExact ↔ Function.Injective (act s.f) ∧
      (∀ y, act s.g y = 0 → ∃ x, act s.f x = y) ∧ Function.Surjective (act s.g) := by
  rw [← exact_iff_act s, ← mono_iff_act, ← epi_iff_act]
  exact ⟨fun h => ⟨h.mono_f, h.exact, h.epi_g⟩, fun ⟨_,h,_⟩ => ⟨h⟩⟩

lemma shortExact_mk_iff_act (f : X ⟶ Y) (g : Y ⟶ Z) (w : f ≫ g = 0) :
    (ShortComplex.mk f g w).ShortExact ↔ Function.Injective (act f) ∧
      (∀ y, act g y = 0 → ∃ x, act f x = y) ∧ Function.Surjective (act g) :=
  shortExact_iff_act _

lemma kernel_iff_act (f : X ⟶ Y) (x : Elt X) :
    act f x = 0 ↔ ∃ z, act (kernel.ι f) z = x :=
  (exact_iff_act_function_exact _).mp (ShortComplex.kernelSequence_exact f) x

lemma cokernel_iff_act (f : X ⟶ Y) (y : Elt Y) :
    act (cokernel.π f) y = 0 ↔ ∃ x, act f x = y :=
  (exact_iff_act_function_exact _).mp (ShortComplex.cokernelSequence_exact f) y

@[simp] lemma act_kernel_ι (f : X ⟶ Y) (z : Elt (kernel f)) :
    act f (act (kernel.ι f) z) = 0 :=
  (kernel_iff_act f _).mpr ⟨z, rfl⟩

@[simp] lemma act_cokernel_π (f : X ⟶ Y) (x : Elt X) :
    act (cokernel.π f) (act f x) = 0 :=
  (cokernel_iff_act f _).mpr ⟨x, rfl⟩

@[simp] lemma act_kernel_ι_lift (f : X ⟶ Y) (g : Y ⟶ Z) (w : f ≫ g = 0) (x : Elt X) :
    act (kernel.ι g) (act (kernel.lift g f w) x) = act f x := by
  rw [← act_comp, kernel.lift_ι]

@[simp] lemma act_cokernel_desc_π (f : X ⟶ Y) (g : Y ⟶ Z) (w : f ≫ g = 0) (y : Elt Y) :
    act (cokernel.desc f g w) (act (cokernel.π f) y) = act g y := by
  rw [← act_comp, cokernel.π_desc]

@[simp] lemma act_image_ι (f : X ⟶ Y) (x : Elt X) :
    act (image.ι f) (act (factorThruImage f) x) = act f x := by
  rw [← act_comp, image.fac]

lemma image_iff_act (f : X ⟶ Y) (y : Elt Y) :
    (∃ z, act (image.ι f) z = y) ↔ ∃ x, act f x = y := by
  constructor
  · rintro ⟨z, rfl⟩
    obtain ⟨x, rfl⟩ := surjective_act (factorThruImage f) z
    exact ⟨x, (act_image_ι f x).symm⟩
  · rintro ⟨x, rfl⟩
    exact ⟨_, act_image_ι f x⟩

variable {W : P.RAb}

section Biprod

@[simp] lemma act_fst_inl (x : Elt X) :
    act biprod.fst (act biprod.inl x : Elt (X ⊞ Y)) = x := by
  rw [← act_comp, biprod.inl_fst, act_id]
@[simp] lemma act_snd_inl (x : Elt X) :
    act biprod.snd (act biprod.inl x : Elt (X ⊞ Y)) = 0 := by
  rw [← act_comp, biprod.inl_snd, act_zero]
@[simp] lemma act_fst_inr (y : Elt Y) :
    act biprod.fst (act biprod.inr y : Elt (X ⊞ Y)) = 0 := by
  rw [← act_comp, biprod.inr_fst, act_zero]
@[simp] lemma act_snd_inr (y : Elt Y) :
    act biprod.snd (act biprod.inr y : Elt (X ⊞ Y)) = y := by
  rw [← act_comp, biprod.inr_snd, act_id]

/-- Element of a biproduct. -/
def ebiPair (x : Elt X) (y : Elt Y) : Elt (X ⊞ Y) :=
  act biprod.inl x + act biprod.inr y

@[simp] lemma act_fst_ebiPair (x : Elt X) (y : Elt Y) :
    act biprod.fst (ebiPair x y) = x := by simp [ebiPair]

@[simp] lemma act_snd_ebiPair (x : Elt X) (y : Elt Y) :
    act biprod.snd (ebiPair x y) = y := by simp [ebiPair]

@[simp] lemma ebiPair_eta (x : Elt (X ⊞ Y)) :
    ebiPair (act biprod.fst x) (act biprod.snd x) = x := by
  rw [ebiPair, ← act_comp, ← act_comp, ← act_add, biprod.total, act_id]

lemma ebiPair_ext {x y : Elt (X ⊞ Y)} (h₁ : act biprod.fst x = act biprod.fst y)
    (h₂ : act biprod.snd x = act biprod.snd y) : x = y := by
  rw [← ebiPair_eta x, h₁, h₂, ebiPair_eta]

lemma ebiPair_surjective (z : Elt (X ⊞ Y)) : ∃ x y, ebiPair x y = z :=
  ⟨_, _, ebiPair_eta z⟩

@[simp] lemma act_biprod_lift (f : X ⟶ Y) (g : X ⟶ Z) (x : Elt X) :
    act (biprod.lift f g) x = ebiPair (act f x) (act g x) := by
  apply ebiPair_ext
  · rw [← act_comp, biprod.lift_fst, act_fst_ebiPair]
  · rw [← act_comp, biprod.lift_snd, act_snd_ebiPair]

@[simp] lemma act_biprod_desc (f : X ⟶ Z) (g : Y ⟶ Z) (x : Elt (X ⊞ Y)) :
    act (biprod.desc f g) x = act f (act biprod.fst x) + act g (act biprod.snd x) := by
  obtain ⟨x, y, rfl⟩ := ebiPair_surjective x
  rw [act_fst_ebiPair, act_snd_ebiPair, ebiPair, map_add,
    ← act_comp, ← act_comp, biprod.inl_desc, biprod.inr_desc]

lemma act_biprod_map (f : W ⟶ Y) (g : X ⟶ Z) (x : Elt (W ⊞ X)) :
    act (biprod.map f g) x = ebiPair (act f (act biprod.fst x)) (act g (act biprod.snd x)) := by
  apply ebiPair_ext
  · rw [← act_comp, biprod.map_fst, act_comp, act_fst_ebiPair]
  · rw [← act_comp, biprod.map_snd, act_comp, act_snd_ebiPair]

@[simp] lemma act_fst_map (f : W ⟶ Y) (g : X ⟶ Z) (x : Elt (W ⊞ X)) :
    act biprod.fst (act (biprod.map f g) x) = act f (act biprod.fst x) := by
  rw [act_biprod_map, act_fst_ebiPair]
@[simp] lemma act_snd_map (f : W ⟶ Y) (g : X ⟶ Z) (x : Elt (W ⊞ X)) :
    act biprod.snd (act (biprod.map f g) x) = act g (act biprod.snd x) := by
  rw [act_biprod_map, act_snd_ebiPair]

@[simp] lemma act_biprod_map_ebiPair (f : W ⟶ Y) (g : X ⟶ Z) (w : Elt W) (x : Elt X) :
    act (biprod.map f g) (ebiPair w x) = ebiPair (act f w) (act g x) := by
  rw [act_biprod_map, act_fst_ebiPair, act_snd_ebiPair]

end Biprod

section Pullback

lemma isPullback_iff_act (t : W ⟶ X) (l : W ⟶ Y) (r : X ⟶ Z) (b : Y ⟶ Z) :
    IsPullback t l r b ↔ t ≫ r = l ≫ b ∧
      (∀ x y, act t x = act t y ∧ act l x = act l y → x = y) ∧
      (∀ x y, act r x = act b y → ∃ w, act t w = x ∧ act l w = y) := by
  by_cases hc : t ≫ r = l ≫ b
  · let F := eltFunctor P ⋙ forget _
    have : ReflectsLimit (cospan r b) F := reflectsLimit_of_reflectsIsomorphisms _ _
    rw [← IsPullback.map_iff F hc, Types.isPullback_iff,
      ← F.map_comp, ← F.map_comp]
    simp only [hc]
    rfl
  · exact ⟨fun h => (hc h.w).elim, fun h => (hc h.1).elim⟩

lemma _root_.OAI.NumberTheory.BirchSwinnertonDyer.CategoryTheory.IsPullback.ex_elt {t : W ⟶ X} {l : W ⟶ Y}
    {r : X ⟶ Z} {b : Y ⟶ Z} (pb : IsPullback t l r b)
    (x : Elt X) (y : Elt Y) (h : act r x = act b y) :
    ∃ w, act t w = x ∧ act l w = y :=
  ((isPullback_iff_act ..).mp pb).2.2 _ _ h

lemma _root_.OAI.NumberTheory.BirchSwinnertonDyer.CategoryTheory.IsPullback.elt_ext {t : W ⟶ X} {l : W ⟶ Y}
    {r : X ⟶ Z} {b : Y ⟶ Z} (pb : IsPullback t l r b)
    {x y : Elt W} (ht : act t x = act t y) (hl : act l x = act l y) :
    x = y :=
  ((isPullback_iff_act ..).mp pb).2.1 _ _ ⟨ht, hl⟩

lemma elt_pullback_ex (r : X ⟶ Z) (b : Y ⟶ Z) (x : Elt X) (y : Elt Y)
    (h : act r x = act b y) :
    ∃ w, act (pullback.fst r b) w = x ∧ act (pullback.snd r b) w = y :=
  (IsPullback.of_hasPullback r b).ex_elt x y h

lemma elt_pullback_ext {r : X ⟶ Z} {b : Y ⟶ Z} {x y : Elt (pullback r b)}
    (ht : act (pullback.fst r b) x = act (pullback.fst r b) y)
    (hl : act (pullback.snd r b) x = act (pullback.snd r b) y) : x = y :=
  (IsPullback.of_hasPullback r b).elt_ext ht hl

lemma act_pullback_condition {r : X ⟶ Z} {b : Y ⟶ Z} (x : Elt (pullback r b)) :
    act r (act (pullback.fst r b) x) = act b (act (pullback.snd r b) x) := by
  rw [← act_comp, ← act_comp, pullback.condition]

end Pullback

end BSD.Probe.Element

end OAI.NumberTheory.BirchSwinnertonDyer
