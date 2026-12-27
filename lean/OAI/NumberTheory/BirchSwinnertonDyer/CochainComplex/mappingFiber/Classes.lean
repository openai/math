module
public import OAI.NumberTheory.BirchSwinnertonDyer.CochainComplex.mappingFiber.LES
public import OAI.NumberTheory.BirchSwinnertonDyer.CochainComplex.mappingFiber.Module
public import OAI.NumberTheory.BirchSwinnertonDyer.ClassesHom

/-!
# Classes in the mapping fiber

The boundary of the class of a cocycle is represented by it in the
second summand of the fiber, with plus sign.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.CochainComplex.mappingFiber

open _root_.OAI.NumberTheory.BirchSwinnertonDyer
open _root_.CochainComplex

open _root_.CategoryTheory CategoryTheory Limits _root_.HomologicalComplex HomologicalComplex

section
variable {C : Type*} [Category* C] [Abelian C]
  {X Y : CochainComplex C ℤ} (φ : X ⟶ Y) {A : C}

lemma cycleHom_inr (i j : ℤ) (hij : i + 1 = j)
    (y : A ⟶ Y.X i) (hy : y ≫ Y.d i (i+1) = 0) :
    (y ≫ inr φ j i hij) ≫ (mappingFiber φ).d j (j+1) = 0 := by
  subst j
  rw [Category.assoc, inr_d _ _ _ _ rfl, Preadditive.comp_neg,
    ← Category.assoc, hy, zero_comp, neg_zero]

@[reassoc]
lemma clsHom_loopH (i j : ℤ) (hij : i + 1 = j)
    (y : A ⟶ Y.X i) (hy : y ≫ Y.d i (i+1) = 0) :
    Y.clsHom i y hy ≫ loopH Y i j hij =
      (loop Y).clsHom j (y ≫ inr _ j i hij) (cycleHom_inr _ i j hij y hy) := by
  subst j
  refine (ses (𝟙 Y)).clsHom_δ' i _ rfl y hy (y ≫ inl _ i) (by simp) _ ?_
  rw [Category.assoc, inr_ι_f, Category.assoc, inl_d _ _ _ rfl,
    Preadditive.comp_add, ← Category.assoc, hy]
  simp

@[reassoc]
lemma clsHom_δ' (i j : ℤ) (hij : i + 1 = j)
    (y : A ⟶ Y.X i) (hy : y ≫ Y.d i (i+1) = 0) :
    Y.clsHom i y hy ≫ δ' φ i j hij =
      (mappingFiber φ).clsHom j (y ≫ inr φ j i hij) (cycleHom_inr φ i j hij y hy) := by
  rw [δ', clsHom_loopH_assoc, clsHom_homologyMap]
  apply clsHom_congr
  rw [Category.assoc, inr_ι_f]

@[reassoc]
lemma clsHom_δ (i : ℤ) (y : A ⟶ Y.X i) (hy : y ≫ Y.d i (i+1) = 0) :
    Y.clsHom i y hy ≫ δ φ i =
      (mappingFiber φ).clsHom (i+1) (y ≫ inr φ _ i rfl) (cycleHom_inr φ i _ rfl y hy) :=
  clsHom_δ' φ i _ rfl y hy

lemma cycleHom_liftX_iff (i j : ℤ) (h : j + 1 = i)
    (x : A ⟶ X.X i) (y : A ⟶ Y.X j) :
    liftX φ i j h x y ≫ (mappingFiber φ).d i (i+1) = 0 ↔
      x ≫ X.d i (i+1) = 0 ∧ x ≫ φ.f i = y ≫ Y.d j i := by
  constructor
  · intro H
    have h₁ := H =≫ fst φ (i+1)
    have h₂ := H =≫ snd φ (i+1) i rfl
    exact ⟨by simpa using h₁, by simpa [d_snd _ _ _ _ rfl h, sub_eq_zero] using h₂⟩
  · rintro ⟨hx,hy⟩
    apply hom_ext _ i rfl <;> simp [hx, d_snd _ _ _ _ rfl h, hy]

lemma clsHom_eq_δ'_of_fst (i j : ℤ) (hij : i + 1 = j)
    (z : A ⟶ (mappingFiber φ).X j)
    (hz : z ≫ (mappingFiber φ).d j (j+1) = 0)
    (x : A ⟶ X.X i) (hx : x ≫ X.d i j = z ≫ fst φ j)
    (y : A ⟶ Y.X i) (hy : y ≫ Y.d i (i+1) = 0)
    (he : y = z ≫ snd φ j i hij - x ≫ φ.f i) :
    (mappingFiber φ).clsHom j z hz = Y.clsHom i y hy ≫ δ' φ i j hij := by
  rw [clsHom_δ']
  refine clsHom_eq_of_sub (mappingFiber φ) j z hz _ (cycleHom_inr φ i j hij y hy) i
    (x ≫ inl φ i) ?_
  rw [Category.assoc, inl_d _ _ _ hij]
  apply hom_ext _ i hij
  · simp [hx]
  · simp [he]

end

universe u v
variable {R : Type u} [Ring R]
  {X Y : CochainComplex (ModuleCat.{v} R) ℤ} (φ : X ⟶ Y)

lemma cycle_inr (i j : ℤ) (hij : i + 1 = j)
    (y : Y.X i) (hy : Y.d i (i+1) y = 0) :
    (mappingFiber φ).d j (j+1) (inr φ j i hij y) = 0 := by
  subst j
  rw [← ModuleCat.comp_apply, inr_d _ _ _ _ rfl]
  simp [hy]

lemma δ'_cls (i j : ℤ) (hij : i + 1 = j)
    (y : Y.X i) (hy : Y.d i (i+1) y = 0) :
    δ' φ i j hij (Y.cls i y hy) =
      (mappingFiber φ).cls j (inr φ j i hij y) (cycle_inr φ i j hij y hy) := by
  rw [cls, ← ModuleCat.comp_apply, ← clsHom_iCycles, clsHom_δ', clsHom_apply]
  apply cls_congr
  simp

lemma δ_cls (i : ℤ) (y : Y.X i) (hy : Y.d i (i+1) y = 0) :
    δ φ i (Y.cls i y hy) =
      (mappingFiber φ).cls (i+1) (inr φ _ i rfl y) (cycle_inr φ i _ rfl y hy) :=
  δ'_cls φ i _ rfl y hy

lemma cycle_pair_iff (i j : ℤ) (h : j + 1 = i)
    (x : X.X i) (y : Y.X j) :
    (mappingFiber φ).d i (i+1) (pair φ i j h x y) = 0 ↔
      X.d i (i+1) x = 0 ∧ φ.f i x = Y.d j i y := by
  rw [d_pair _ _ _ _ rfl, pair_eq_zero, sub_eq_zero]

lemma cls_eq_δ'_of_fst (i j : ℤ) (hij : i + 1 = j)
    (z : (mappingFiber φ).X j)
    (hz : (mappingFiber φ).d j (j+1) z = 0)
    (x : X.X i) (hx : X.d i j x = fst φ j z)
    (y : Y.X i) (hy : Y.d i (i+1) y = 0)
    (he : y = snd φ j i hij z - φ.f i x) :
    (mappingFiber φ).cls j z hz = δ' φ i j hij (Y.cls i y hy) := by
  rw [δ'_cls, (mappingFiber φ).cls_eq_iff' (j := i) (h := hij)]
  refine ⟨inl φ i x, ?_⟩
  apply element_ext φ j i hij
  · simp [hx]
  · rw [snd_d _ i j (i-1) hij (by omega)]
    simp [he]

end OAI.NumberTheory.BirchSwinnertonDyer.CochainComplex.mappingFiber
