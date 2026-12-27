module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.SAC.ComparatorSACRiemannRoch
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Synthetic.Stat.Frame
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Exterior.Rigidity
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Rect.SubArrow
import OAI.NumberTheory.BirchSwinnertonDyer.CategoryTheory.Subobject.Quotient
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Subdivision
import OAI.NumberTheory.BirchSwinnertonDyer.Extension
import OAI.NumberTheory.BirchSwinnertonDyer.CategoryTheory.Subobject.Functor

/-! Sections after imposing seams in any arity. -/

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.SAC

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open BSD

open _root_.CategoryTheory CategoryTheory Limits MonoidalCategory

attribute [local instance 2000] Preorder.smallCategory

variable {C : Type 1} [SmallCategory C] [Abelian C] [MonoidalCategory C]
  [SharedCat.TensorExact C] [SharedCat.Length C]
  [SharedCat.Length.Multiplicative C] [SharedCat.Length.Complete C]

open SharedCat P2.Synthetic

section

open BirchSwinnertonDyer.CategoryTheory.Subobject
open _root_.CategoryTheory.Subobject hiding inf inf_le_left inf_le_right le_inf sup sInf sInf_le le_sInf sSup sSup_le le_sSup

variable {W : P2.Wire C} (S : Systems W) {n : ℕ}

private abbrev hzero := (S n).stat.H 0

-- Transport a subobject in Ind to the smallest containing
-- subobject back in C.
private def hull {A : C} (X : Subobject (Ind.yoneda.obj A)) : Subobject A :=
  ⨆ T : Subobject A, ⨆ (_ : fmap Ind.yoneda T ≤ X), T

omit [MonoidalCategory C] [TensorExact C] [SharedCat.Length.Multiplicative C] in
private lemma le_fmap {A : C} (X : Subobject (Ind.yoneda.obj A)) (B : Subobject A) :
    X ≤ fmap Ind.yoneda B ↔ hull X ≤ B := by
  simp only [hull, iSup_le_iff]
  refine ⟨fun h T t => (fmap_le_fmap_iff Ind.yoneda T B).mp (t.trans h),fun h => ?_⟩
  rw [← Subobject.kernel_proj (fmap Ind.yoneda B), le_kernel_iff]
  apply Ind.obj_hom_ext (𝟭 _)
  intro Z z
  change Ind.yoneda.obj Z ⟶ X at z
  change z ≫ X.arrow ≫ (fmap Ind.yoneda B).proj = z ≫ 0
  rw [comp_zero, ← Category.assoc, ← image_le_kernel_iff, Subobject.kernel_proj]
  obtain ⟨f,e⟩ := Ind.yoneda.map_surjective (z ≫ X.arrow)
  rw [← e, ← fmap_image, fmap_le_fmap_iff]
  apply h
  rw [fmap_image,e]
  exact (imageSubobject_comp_le ..).trans (image_arrow _).le

private def back (D : Divisor n) :
    sections (cohomology S) D ≅ Ind.yoneda.obj ((hzero S).obj (twist D)) :=
  ((S n).stat.atIso _ _).symm

private lemma pushImage {D E : Divisor n} (h : D ≤ E) :
    push (back S E).hom (imageSubobject (sectionsMap (cohomology S) h)) =
      fmap Ind.yoneda (imageSubobject ((hzero S).go (twist_mono h))) := by
  have e : sectionsMap (cohomology S) h ≫ (back S E).hom =
      (back S D).hom ≫ Ind.yoneda.map ((hzero S).go (twist_mono h)) :=
    ((S n).stat.iso 0).inv.naturality (homOfLE (twist_mono h))
  rw [← image_comp,e,image_comp_epi,fmap_image]

open P2.Rect P2.Exterior

private lemma pushLower (D : Divisor n) (i : Fin n) (x : Test) :
    push (back S D).hom (lowerSections (cohomology S) D i x) =
      fmap Ind.yoneda (cut (row (hzero S) (twist D).seam) (twist D).pole i (ticks x).nonneg) := by
  rw [lowerSections, pushImage]
  have e : twist (D - unary i x.drop.pole) =
      ⟨P2.Rect.lower (twist D).pole i (ticks x).pole, (twist D).seam⟩ := by
    rw [twist_sub,twist_unary,ticks_pole]
    apply P2.Twist.ext
    · funext j
      by_cases h : j = i <;> simp [h]
    · simp
  congr 1
  exact image_go_eq (hzero S) e

private lemma le_test (D : Divisor n) (X : Subobject (sections (cohomology S) D))
    (i j : Fin n) (x y : Test) :
    X ≤ lowerSections (cohomology S) D i x ⊔ lowerSections (cohomology S) D j y ↔
      hull (push (back S D).hom X) ≤ test (row (hzero S) (twist D).seam)
        (twist D).pole i j (ticks x) (ticks y) := by
  let q i x : Subobject ((hzero S).obj (twist D)) :=
    cut (row (hzero S) (twist D).seam) (twist D).pole i (ticks x).nonneg
  have e i x : push (back S D).hom (lowerSections (cohomology S) D i x) =
      fmap Ind.yoneda (q i x) := pushLower ..
  rw [← push_le_push_iff (back S D).hom, push_sup, e, e, ← fmap_sup, le_fmap]
  rfl

private lemma margin_iff (s : Seam) (x y : Test) :
    margin s x y ↔ (seams s).Qual (ticks x) (ticks y) := by
  rw [margin_ticks, P2.Profile.qual_raw_iff (seams s).continuous]
  rfl

private lemma null_twist (B : Fin n → Pole) (t : Edge n → Seam)
    (z : ∀ e, weights.energy (t e) = 0) :
    (twist (B,t)).seam.Null := by
  intro i j
  rcases eq_or_ne i j with rfl | e
  · simp
  rw [← P2.RREnergy.eq_zero,twist_energy _ e]
  exact z _

omit [MonoidalCategory C] [TensorExact C] [SharedCat.Length.Multiplicative C] in
private lemma le_seam {V : (Fin n → P2.Pole) ⥤ C}
    {B} {T : Subobject (V.obj B)} (p : Row (Fin n))
    {q : Edge n → Seam} (pq : ∀ e : Edge n, p e.l e.r = seams (q e)) :
    T ≤ seamKernel V B p ↔
      ∀ e x y, margin (q e) x y → T ≤ test V B e.l e.r (ticks x) (ticks y) := by
  have step (e : Edge n) :
      T ≤ pairKernel V B e.l e.r (p e.l e.r) ↔
        ∀ x y, margin (q e) x y → T ≤ test V B e.l e.r (ticks x) (ticks y) := by
    rw [le_pairKernel,pq]
    simp_rw [margin_iff,ticks.surjective.forall]
  simp_rw [← step]
  rw [le_seamKernel]
  refine ⟨fun h e => h _ _ e.lt.ne, fun h i j ij => ?_⟩
  rcases ij.lt_or_gt with l | l
  · exact h ⟨(i,j),l⟩
  · rw [← p.symm]
    rw [show (P2.rev (p j i)).toProfile = (p j i).toProfile.transpose by rfl,pairKernel_transpose]
    exact h ⟨(j,i),l⟩

public theorem imposing : Imposing weights (cohomology S) := by
  intro n B s t h z X
  simp_rw [le_test]
  rw [← push_le_push_iff (back S _).hom, pushImage, le_fmap]
  let p := (twist (B,t)).seam - (twist (B,s)).seam
  have ih := (S n).stat.law.impose
    (null_twist B t z)
    (twist_mono (show (B,s) ≤ (B,t) from ⟨le_rfl,h⟩)).2 (twist (B,t)).pole
  change imageSubobject ((hzero S).go (twist_mono (show (B,s) ≤ (B,t) from ⟨le_rfl,h⟩))) =
    seamKernel (row (hzero S) (twist (B,t)).seam) (twist (B,t)).pole p at ih
  rw [ih]
  refine le_seam (V := row (hzero S) (twist (B,t)).seam) (B := (twist (B,t)).pole)
    (T := hull (push (back S (B,t)).hom X)) p (q := t-s) ?_
  intro e
  simp [p, twist_seam]

end

end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.SAC
