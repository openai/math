module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.InfMetric
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Obj
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Reps
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.ProbeHigh
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Kernels
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Products

/-!
# Closure under rank limits after slicing

Let `A` be the ranked category. Vanishing after base change
persists under rank limits if base change preserves countable
limits and colimits (in particular, products and coproducts,
kernels and cokernels). No rank on the target needed!
Transfer this to a base change on representatives.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rigid

open _root_.CategoryTheory CategoryTheory Limits SharedCat P2 Filter
open scoped Topology ERankMetric


section Slice
variable {A D : Type*} [Category* A] [Abelian A] [LengthInf A]
  [Category* D] [Preadditive D] (B : A ⥤ D) [B.Additive]
variable {X : A} {u : ℕ → (X ⟶ X)} {a : X ⟶ X} {Z : D}

private lemma on_left [HasColimitsOfSize.{0,0} A] [PreservesColimitsOfSize.{0,0} B]
    (t : Tendsto u atTop (𝓝 a)) (f : B.obj X ⟶ Z) (h : ∀ i, B.map (u i) ≫ f = 0) :
    B.map a ≫ f = 0 := by
  let q := cokernel.π (Sigma.desc u)
  have qa : a ≫ q = 0 := by
    apply tendsto_nhds_unique_of_eventuallyEq (ERankMetric.tendsto_post t q) tendsto_const_nhds
    filter_upwards with i
    exact (_root_.CategoryTheory.Limits.Sigma.ι_comp_desc_assoc u i q).symm.trans (by simp [q])
  have k : B.map (Sigma.desc u) ≫ f = 0 := by
    apply Cofan.IsColimit.hom_ext (isColimitOfHasCoproductOfPreservesColimit B (fun _ : ℕ => X))
    intro i
    change B.map (Sigma.ι (fun _ => X) i) ≫ _ = B.map (Sigma.ι (fun _ => X) i) ≫ 0
    rw [← Category.assoc, ← B.map_comp, _root_.CategoryTheory.Limits.Sigma.ι_comp_desc, comp_zero, h]
  obtain ⟨g,(e : B.map q ≫ g = f)⟩ := CokernelCofork.IsColimit.desc'
    (isColimitOfHasCokernelOfPreservesColimit B _) f k
  change B.obj (cokernel _) ⟶ Z at g
  change B.map q ≫ g = f at e
  rw [← e, ← Category.assoc, ← B.map_comp, qa, B.map_zero, zero_comp]

private lemma on_right [HasLimitsOfSize.{0,0} A] [PreservesLimitsOfSize.{0,0} B]
    (t : Tendsto u atTop (𝓝 a)) (f : Z ⟶ B.obj X) (h : ∀ i, f ≫ B.map (u i) = 0) :
    f ≫ B.map a = 0 := by
  let q := kernel.ι (Pi.lift u)
  have qa : q ≫ a = 0 := by
    apply tendsto_nhds_unique_of_eventuallyEq (ERankMetric.tendsto_pre t q) tendsto_const_nhds
    filter_upwards with i
    rw [← Pi.lift_comp_π u i, ← Category.assoc, kernel.condition, zero_comp]
  have k : f ≫ B.map (Pi.lift u) = 0 := by
    apply Fan.IsLimit.hom_ext (isLimitOfHasProductOfPreservesLimit B (fun _ : ℕ => X))
    intro i
    change _ ≫ B.map (Pi.π (fun _ => X) i) = 0 ≫ B.map (Pi.π (fun _ => X) i)
    rw [Category.assoc, ← B.map_comp, Pi.lift_comp_π, zero_comp, h]
  obtain ⟨g,(e : g ≫ B.map q = f)⟩ := KernelFork.IsLimit.lift'
    (isLimitOfHasKernelOfPreservesLimit B _) f k
  change Z ⟶ B.obj (kernel _) at g
  change g ≫ B.map q = f at e
  rw [← e, Category.assoc, ← B.map_comp, qa, B.map_zero, comp_zero]

end Slice

private lemma on_image {P C D : Type*} [Category* P] [Category* C] [Category* D]
    {L : P ⥤ C} [L.Full] {F G : C ⥤ D}
    (e : L ⋙ F ≅ L ⋙ G) {X} (x : L.essImage X) :
    ∃ i : F.obj X ≅ G.obj X, ∀ a : X ⟶ X, F.map a ≫ i.hom = i.hom ≫ G.map a := by
  obtain ⟨X',⟨j⟩⟩ := x
  let k : F.obj (L.obj X') ≅ G.obj (L.obj X') := e.app X'
  refine ⟨F.mapIso j.symm ≪≫ k ≪≫ G.mapIso j, fun a => ?_⟩
  obtain ⟨a',eq⟩ := L.map_surjective (j.hom ≫ a ≫ j.inv)
  have h := e.hom.naturality a'
  change F.map (L.map a') ≫ k.hom = k.hom ≫ G.map (L.map a') at h
  rw [eq] at h
  have h' := congrArg (fun b => F.map j.inv ≫ b ≫ G.map j.hom) h
  rw [Category.assoc, ← F.map_comp_assoc, j.inv_hom_id_assoc, F.map_comp,
    Category.assoc k.hom, ← G.map_comp, Category.assoc, Category.assoc, Category.assoc a,
    j.inv_hom_id, Category.comp_id, G.map_comp] at h'
  simpa only [Iso.trans_hom, Category.assoc] using! h'

variable {P A D : Type*} [Category* P] [Preadditive P]
  [Category* A] [Abelian A] [Category* D] [Preadditive D]
variable (L : Obj P ⥤ A) (B : A ⥤ D) {F : Obj P ⥤ Obj D}

variable [LengthInf A] [B.Additive]
  [HasLimitsOfSize.{0,0} A] [PreservesLimitsOfSize.{0,0} B]
  [HasColimitsOfSize.{0,0} A] [PreservesColimitsOfSize.{0,0} B]

lemma through_rank (e : reps P ⋙ F ≅ reps P ⋙ L ⋙ B ⋙ reps D)
    {X Y} (x : (reps P).essImage X) (y : (reps P).essImage Y)
    {u : ℕ → (X ⟶ X)} {a} (l : Tendsto (fun i => L.map (u i)) atTop (𝓝 (L.map a)))
    {v : ℕ → (Y ⟶ Y)} {b} (r : Tendsto (fun i => L.map (v i)) atTop (𝓝 (L.map b)))
    (f : F.obj X ⟶ F.obj Y) (h : ∀ i j, F.map (u i) ≫ f ≫ F.map (v j) = 0) :
    F.map a ≫ f ≫ F.map b = 0 := by
  obtain ⟨i,hi⟩ := on_image e x
  obtain ⟨j,hj⟩ := on_image e y
  change _ ≅ (reps D).obj (B.obj (L.obj X)) at i
  change _ ≅ (reps D).obj (B.obj (L.obj Y)) at j
  change ∀ c, F.map c ≫ i.hom = i.hom ≫ (reps D).map (B.map (L.map c)) at hi
  change ∀ c, F.map c ≫ j.hom = j.hom ≫ (reps D).map (B.map (L.map c)) at hj
  obtain ⟨g,hg⟩ := (reps D).map_surjective (i.inv ≫ f ≫ j.hom)
  have eq : f ≫ j.hom = i.hom ≫ (reps D).map g := by rw [hg, i.hom_inv_id_assoc]
  have transfer (c : X ⟶ X) (d : Y ⟶ Y) :
      F.map c ≫ f ≫ F.map d = 0 ↔ B.map (L.map c) ≫ g ≫ B.map (L.map d) = 0 := by
    rw [← cancel_mono j.hom, Category.assoc, Category.assoc, hj, ← Category.assoc f, eq,
      Category.assoc, ← Category.assoc, hi, Category.assoc, zero_comp, ← comp_zero (f := i.hom),
      cancel_epi, ← (reps D).map_comp _ (B.map (L.map d)), ← (reps D).map_comp,
      Functor.map_eq_zero_iff]
  rw [transfer]
  apply on_left B l
  intro k
  rw [← Category.assoc]
  apply on_right B r
  intro m
  rw [Category.assoc, ← transfer]
  exact h k m

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rigid
