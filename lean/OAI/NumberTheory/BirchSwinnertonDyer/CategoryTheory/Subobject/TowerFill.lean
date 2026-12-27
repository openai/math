module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Tower.Contractible
public import OAI.NumberTheory.BirchSwinnertonDyer.CategoryTheory.Subobject.SubobjectFill
import OAI.NumberTheory.BirchSwinnertonDyer.CategoryTheory.Subobject.Quotient

/-!
# Complete filtrations via contractible towers

Consequences: pushforward, series inversion.
-/

public section
noncomputable section

universe v u

namespace OAI.NumberTheory.BirchSwinnertonDyer.CategoryTheory.Subobject

open _root_.OAI.NumberTheory.BirchSwinnertonDyer
open _root_.CategoryTheory _root_.CategoryTheory.Subobject
open Category Limits Opposite BSD.SharedCat

variable {C : Type u} [Category.{v} C] [Abelian C]
variable {X Y : C} {U : ℕ → Subobject X}

@[expose] def subTowerMap (h : Antitone U) :
    subTower h ⟶ (Functor.const ℕᵒᵖ).obj X where
  app n := (U n.unop).arrow
  naturality _ _ f := (ofLE_arrow (h (leOfHom f.unop))).trans (comp_id _).symm

variable [HasCountableLimits C]

lemma subTower_limit_zero (h : Antitone U)
    (sep : ∀ S, (∀ n, S ≤ U n) → S = ⊥) :
    IsZero (limit (subTower h)) := by
  let f (n : ℕ) : limit (subTower h) ⟶ X :=
    limit.π _ (op n) ≫ (U n).arrow
  have eq (n : ℕ) : f 0 = f n := by
    rw [show f 0 = limit.π (subTower h) (op 0) ≫ (U 0).arrow from rfl,
      ← limit.w _ (homOfLE (Nat.zero_le n)).op, assoc]
    exact congrArg (limit.π (subTower h) (op n) ≫ ·) (ofLE_arrow (h (Nat.zero_le n)))
  have z : f 0 = 0 := by
    rw [← image_eq_bot_iff]
    apply sep
    intro n
    rw [eq n]
    dsimp only [f]
    rw [image_comp]
    exact (push_le_image _ _).trans_eq (image_arrow _)
  rw [IsZero.iff_id_eq_zero]
  apply limit.hom_ext
  rintro ⟨n⟩
  rw [id_comp, zero_comp]
  exact (cancel_mono (U n).arrow).mp (((eq n).symm.trans z).trans (zero_comp ..).symm)

variable [CountableAB4Star C]

lemma fill_iff_contractible (h : Antitone U) :
    Fill U ↔ Tower.Contractible (subTower h) := by
  rw [Tower.contractible_iff_isLimit (quotCone h) (subTowerMap h) ?_]
  · exact ⟨fun k => k.lim, fun k => ⟨h,k⟩⟩
  · intro n
    exact ⟨cokernel.condition (U n).arrow, (U n).subSC_shortExact⟩

namespace Fill

lemma contractible (h : Fill U) : Tower.Contractible (subTower h.anti) :=
  (fill_iff_contractible _).mp h

section

variable {T : ℕᵒᵖ ⥤ C} (f : ∀ n : ℕ, T.obj (op n) ⟶ X)
    (hf : ∀ n, Tower.step T n ≫ f n = f (n+1))

omit [HasCountableLimits C] [CountableAB4Star C] in
include hf in
private lemma image_anti :
    Antitone (fun n => imageSubobject (f n)) := by
  apply antitone_nat_of_succ_le
  intro n
  rw [← hf n, image_comp]
  exact push_le_image _ _

private def imageQuot : T ⟶ subTower (image_anti f hf) :=
  NatTrans.ofOpSequence (fun n => factorThruImageSubobject (f n)) (by
    intro n
    let h := image_anti f hf (Nat.le_succ n)
    change Tower.step T n ≫ _ = _ ≫ ofLE _ _ h
    rw [← cancel_mono (imageSubobject (f n)).arrow,
      assoc, imageSubobject_arrow_comp, hf, assoc, ofLE_arrow, imageSubobject_arrow_comp])

include hf

lemma of_image (h : Tower.Contractible T)
    (N : ℕ) (mono : ∀ n ≥ N, Mono (f n)) :
    Fill (fun n => imageSubobject (f n)) := by
  rw [fill_iff_contractible (image_anti f hf)]
  refine h.of_epi_eventually_mono (imageQuot f hf)
    (fun n => inferInstanceAs (Epi (factorThruImageSubobject (f n)))) N ?_
  intro n hn
  have := mono n hn
  exact mono_of_mono_fac (imageSubobject_arrow_comp (f n))

lemma of_image_sep (h : Tower.Acyclic T)
    (sep : ∀ S, (∀ n, S ≤ imageSubobject (f n)) → S = ⊥) :
    Fill (fun n => imageSubobject (f n)) := by
  rw [fill_iff_contractible (image_anti f hf), Tower.contractible_iff]
  have : ∀ i, Epi ((imageQuot f hf).app i) :=
    fun i => inferInstanceAs (Epi (factorThruImageSubobject (f i.unop)))
  have := NatTrans.epi_of_epi_app (imageQuot f hf)
  exact ⟨h.of_epi (imageQuot f hf), subTower_limit_zero _ sep⟩

end

lemma push_sep (h : Fill U) (f : X ⟶ Y)
    (sep : ∀ S, (∀ n, S ≤ (U n).push f) → S = ⊥) :
    Fill (fun n => (U n).push f) :=
  of_image_sep (T := subTower h.anti) (fun n => (U n).arrow ≫ f)
    (fun n => ofLE_arrow_assoc (h.anti (Nat.le_succ n)) f)
    h.contractible.acyclic sep

lemma push_of_mono (h : Fill U) (f : X ⟶ Y) [Mono f] :
    Fill (fun n => (U n).push f) :=
  of_image (T := subTower h.anti) (fun n => (U n).arrow ≫ f)
    (fun n => ofLE_arrow_assoc (h.anti (Nat.le_succ n)) f)
    h.contractible 0 (fun n _ => inferInstanceAs (Mono ((U n).arrow ≫ f)))

lemma neumann (h : Fill U) (g : X ⟶ X)
    (hg : ∀ n, MapsTo (𝟙 X - g) (U n) (U (n+1)))
    (h₀ : MapsTo g (U 0) (U 0)) : IsIso h₀.restrict := by
  have eq : h₀.restrict = 𝟙 _ - (hg 0).restrict ≫ ofLE _ _ (h.anti (Nat.le_succ 0)) := by
    rw [← cancel_mono (U 0).arrow, h₀.restrict_arrow, Preadditive.sub_comp,
      id_comp, assoc, ofLE_arrow, MapsTo.restrict_arrow,
      Preadditive.comp_sub, comp_id, sub_sub_cancel]
  rw [eq]
  apply h.contractible.isIso_id_sub (fun n => (hg n).restrict)
  intro n
  change ofLE _ _ (h.anti (Nat.le_succ n)) ≫ (hg n).restrict =
    (hg (n+1)).restrict ≫ ofLE _ _ (h.anti (Nat.le_succ (n+1)))
  rw [← cancel_mono (U (n+1)).arrow, assoc, MapsTo.restrict_arrow,
    ofLE_arrow_assoc, assoc, ofLE_arrow, MapsTo.restrict_arrow]

omit [HasCountableLimits C] [CountableAB4Star C] in
lemma shift (h : Fill U) (n : ℕ) : Fill (fun i => U (n+i)) :=
  h.cofinal (fun _ _ k => h.anti (Nat.add_le_add_left k _))
    (fun j => ⟨j,h.anti (Nat.le_add_left _ _)⟩) (fun i => ⟨n+i,le_rfl⟩)

lemma neumann_at (h : Fill U) (g : X ⟶ X)
    (hg : ∀ n, MapsTo (𝟙 X - g) (U n) (U (n+1))) (n : ℕ) :
    ∃ h₀ : MapsTo g (U n) (U n), IsIso h₀.restrict := by
  have h₀ : MapsTo g (U n) (U n) := by
    simpa only [sub_sub_cancel] using
      (MapsTo.id (U n)).sub ((hg n).mono_right (h.anti (Nat.le_succ n)))
  exact ⟨h₀,(h.shift n).neumann g (fun i => hg (n+i)) h₀⟩

lemma neumann_surj (h : Fill U) (g : X ⟶ X)
    (hg : ∀ n, MapsTo (𝟙 X - g) (U n) (U (n+1))) (n : ℕ) :
    (U n).push g = U n := by
  obtain ⟨m, hm⟩ := h.neumann_at g hg n
  exact m.epi_restrict_iff.mp inferInstance

end Fill

omit [HasCountableLimits C] [CountableAB4Star C]

variable {J : Type*}

lemma quot_ext_of_test {S : Subobject X}
    {Z : J → C} {p : ∀ j, X ⟶ Z j} {T : ∀ j, Subobject (Z j)}
    (m : ∀ j, MapsTo (p j) S (T j))
    (test : ∀ S', (∀ j, MapsTo (p j) S' (T j)) → S' ≤ S)
    {f g : Y ⟶ S.quot}
    (h : ∀ j, f ≫ (m j).quot = g ≫ (m j).quot) :
    f = g := by
  rw [← sub_eq_zero, ← image_eq_bot_iff, ← le_bot_iff,
    ← pull_le_pull_iff S.proj, pull_proj_bot]
  apply test
  intro j
  have H : imageSubobject (f - g) ≤ kernelSubobject (m j).quot :=
    image_le_kernel_iff.mpr (by rw [Preadditive.sub_comp, h, sub_self])
  rw [mapsTo_iff_le_pull]
  apply (pull_mono S.proj H).trans
  rw [← kernel_comp, (m j).proj_quot, kernel_comp, kernel_proj]

section

variable [Category J] {F : J ⥤ C} {p : Cone F} {V : ∀ j, ℕ → Subobject (F.obj j)}

set_option backward.isDefEq.respectTransparency false in
/-- Arbitrary limit of complete filtrations is complete (with levelwise
induced filtration), provided the diagram arrows are continuous. -/
lemma Fill.of_limit (hp : IsLimit p) (h : ∀ j, Fill (V j))
    (cont : ∀ ⦃i j⦄ (f : i ⟶ j) n, ∃ m, MapsTo (F.map f) (V i m) (V j n))
    {U : ℕ → Subobject p.pt}
    (test : ∀ n S, S ≤ U n ↔ ∀ j, MapsTo (p.π.app j) S (V j n)) :
    Fill U := by
  have r n := (test n _).mp le_rfl
  have ha : Antitone U :=
    fun _ _ e => (test _ _).mpr fun j => (r _ j).mono_right ((h j).anti e)
  refine Fill.of_lift ha ?_ ?_
  · intro Y f g he
    refine hp.hom_ext fun j => (h j).hom_ext fun n => ?_
    rw [assoc, assoc, ← (r n j).proj_quot, ← assoc, he, assoc]
  intro Y f hf
  choose g hg using fun j => (h j).transfer ha (p.π.app j)
    (fun n => ⟨n,r n j⟩) f hf
  have nat (i j : J) (a : i ⟶ j) : 𝟙 Y ≫ g j = g i ≫ F.map a := by
    rw [id_comp]
    refine (h j).hom_ext fun n => ?_
    obtain ⟨m,hm⟩ := cont a n
    have hm' : MapsTo (p.π.app j) (U m) (V j n) := p.w a ▸ (r m i).comp hm
    have qq : (r m i).quot ≫ hm.quot = hm'.quot := by
      rw [← cancel_epi (U m).proj, MapsTo.proj_quot_assoc, MapsTo.proj_quot,
        MapsTo.proj_quot, ← assoc, p.w]
    rw [assoc, ← hm.proj_quot, ← assoc, hg i (r m i), assoc, qq, hg j hm']
  let c : Cone F := ⟨Y, ⟨g,nat⟩⟩
  refine ⟨hp.lift c,fun n => quot_ext_of_test (r n)
    (fun S => (test n S).mpr) (fun j => ?_)⟩
  rw [assoc, MapsTo.proj_quot, ← assoc, hp.fac]
  exact hg j (r n j)

lemma Fill.limit [SubobjectComplete C] (hp : IsLimit p) (h : ∀ j, Fill (V j))
    (cont : ∀ ⦃i j⦄ (f : i ⟶ j) n, ∃ m, MapsTo (F.map f) (V i m) (V j n)) :
    Fill (fun n => ⨅ j, (V j n).pull (p.π.app j)) :=
  Fill.of_limit hp h cont (fun n S => by simp only [le_iInf_iff, mapsTo_iff_le_pull])

end

lemma Fill.fan [SubobjectComplete C]
    {Z : J → C} {p : ∀ j, X ⟶ Z j} (hp : IsLimit (Fan.mk X p))
    {V : ∀ j, ℕ → Subobject (Z j)}
    (h : ∀ j, Fill (V j)) :
    Fill (fun n => ⨅ j, (V j n).pull (p j)) := by
  refine Fill.of_limit (V := fun i => V i.as) hp (fun i => h i.as) ?_ ?_
  · intro i j f n
    have eq : i = j := by cases i; cases j; congr; exact Discrete.eq_of_hom f
    subst j
    refine ⟨n,?_⟩
    rw [show f = 𝟙 _ from Subsingleton.elim _ _, (Discrete.functor Z).map_id]
    exact MapsTo.id _
  · intro n S
    change Subobject X at S
    change ((S : Subobject X) ≤ ⨅ j, (V j n).pull (p j)) ↔ _
    simp only [le_iInf_iff, mapsTo_iff_le_pull]
    exact ⟨fun g i => g i.as, fun g i => g ⟨i⟩⟩

end OAI.NumberTheory.BirchSwinnertonDyer.CategoryTheory.Subobject
