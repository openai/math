module
public import Mathlib.CategoryTheory.Preadditive.AdditiveFunctor

/-!
# Finite kernel family

A Hom-wise description of a split SES with kernel a finite direct sum
in a category not assumed to have sums. Used with
1. the specific Laurent splitting on stars,
2. closure under products splitting degreewise,
3. passage through additive realizations,
4. assembly by a Yoneda argument on a tower.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Delta

open CategoryTheory Limits Preadditive

variable {ι : Type*} [Fintype ι] {C : Type*} [Category* C] [Preadditive C]
variable {X : ι → C} {Y Z : C}

structure FamilySplit (f : ∀ i, X i ⟶ Y) (g : Y ⟶ Z) : Prop where
  zero (i) : f i ≫ g = 0
  inj {W : C} {x x' : ∀ i, W ⟶ X i} :
    ∑ i, x i ≫ f i = ∑ i, x' i ≫ f i → x = x'
  lift {W : C} (y : W ⟶ Y) (w : y ≫ g = 0) :
    ∃ x : ∀ i, W ⟶ X i, ∑ i, x i ≫ f i = y
  split : IsSplitEpi g

variable (f : ∀ i, X i ⟶ Y) (g : Y ⟶ Z)

structure FamilyLaws (r : ∀ i, Y ⟶ X i) (s : Z ⟶ Y) : Prop where
  zero (i) : f i ≫ g = 0
  self (i) : f i ≫ r i = 𝟙 _
  other {i j} (e : i ≠ j) : f i ≫ r j = 0
  sect : s ≫ g = 𝟙 _
  total : (∑ i, r i ≫ f i) + g ≫ s = 𝟙 _

variable {f g}
lemma FamilyLaws.split {r s} (h : FamilyLaws f g r s) : FamilySplit f g where
  zero := h.zero
  inj {W} x x' e := by
    funext i
    have read (z : ∀ i, W ⟶ X i) : (∑ j, z j ≫ f j) ≫ r i = z i := by
      rw [sum_comp,Finset.sum_eq_single i]
      · rw [Category.assoc,h.self,Category.comp_id]
      · intro j _ ne
        rw [Category.assoc,h.other ne,comp_zero]
      · simp
    rw [← read x,← read x',e]
  lift y w := by
    refine ⟨fun i => y ≫ r i,?_⟩
    simp only [Category.assoc, ← comp_sum]
    rw [eq_sub_of_add_eq h.total,comp_sub,← Category.assoc,w,
      zero_comp,sub_zero,Category.comp_id]
  split := .mk' ⟨s,h.sect⟩

lemma FamilySplit.laws (h : FamilySplit f g) : ∃ r s, FamilyLaws f g r s := by
  classical
  have := h.split
  obtain ⟨r,hr⟩ := h.lift (𝟙 _ - g ≫ section_ g)
    (by simp [sub_comp])
  have comp (i) : (fun j => f i ≫ r j) =
      (fun j => if e : i = j then eqToHom (congrArg X e) else 0) := by
    apply h.inj
    simp only [Category.assoc, ← comp_sum,hr,comp_sub,Category.comp_id]
    rw [← Category.assoc,h.zero,zero_comp,sub_zero,Finset.sum_eq_single i]
    · simp
    · intro j _ e
      rw [_root_.dite_eq_right (Ne.symm e),zero_comp]
    · simp
  refine ⟨r,_,h.zero,fun i => ?_,fun {i j} e => ?_,IsSplitEpi.id g,eq_sub_iff_add_eq.mp hr⟩
  · simpa using congrFun (comp i) i
  · simpa [e] using congrFun (comp i) j

variable {D : Type*} [Category* D] [Preadditive D] (F : C ⥤ D) [F.Additive]

lemma FamilyLaws.map {r s} (h : FamilyLaws f g r s) :
    FamilyLaws (fun i => F.map (f i)) (F.map g) (fun i => F.map (r i)) (F.map s) where
  zero i := by rw [← F.map_comp,h.zero,F.map_zero]
  self i := by rw [← F.map_comp,h.self,F.map_id]
  other e := by rw [← F.map_comp,h.other e,F.map_zero]
  sect := by rw [← F.map_comp,h.sect,F.map_id]
  total := by simp only [← F.map_comp,← F.map_sum,← F.map_add,h.total,F.map_id]

lemma FamilyLaws.reflect [F.Faithful] {r s}
    (h : FamilyLaws (fun i => F.map (f i)) (F.map g) (fun i => F.map (r i)) (F.map s)) :
    FamilyLaws f g r s where
  zero i := F.map_injective (by rw [F.map_comp,F.map_zero,h.zero])
  self i := F.map_injective (by rw [F.map_comp,F.map_id,h.self])
  other e := F.map_injective (by rw [F.map_comp,F.map_zero,h.other e])
  sect := F.map_injective (by rw [F.map_comp,F.map_id,h.sect])
  total := F.map_injective (by simp only [F.map_add,F.map_sum,F.map_comp,F.map_id,h.total])

lemma FamilySplit.map (h : FamilySplit f g) :
    FamilySplit (fun i => F.map (f i)) (F.map g) :=
  let ⟨_,_,k⟩ := h.laws
  (k.map F).split

lemma FamilySplit.of_zero (x : ∀ i, IsZero (X i)) (y : IsZero Y) (z : IsZero Z) :
    FamilySplit f g :=
  FamilyLaws.split (r := fun _ => 0) (s := 0)
    ⟨fun _ => z.eq_of_tgt ..,fun i => (x i).eq_of_src ..,
      fun _ => (x _).eq_of_src ..,z.eq_of_src ..,y.eq_of_src ..⟩

/-- Relative lifting across a split epimorphism of the kernel families. -/
lemma FamilySplit.fill (h : FamilySplit f g) {X' : ι → C} {Y' Z' : C}
    {f' : ∀ i, X' i ⟶ Y'} {g' : Y' ⟶ Z'} (k : FamilySplit f' g')
    (α : ∀ i, X i ⟶ X' i) {β : Y ⟶ Y'} {γ : Z ⟶ Z'}
    (e : ∀ i, IsSplitEpi (α i))
    (l : ∀ i, α i ≫ f' i = f i ≫ β) (r : β ≫ g' = g ≫ γ)
    {W : C} (z : W ⟶ Z) (y : W ⟶ Y') (w : y ≫ g' = z ≫ γ) :
    ∃ t : W ⟶ Y, t ≫ g = z ∧ t ≫ β = y := by
  have := h.split
  obtain ⟨x,hx⟩ := k.lift (y - z ≫ section_ g ≫ β)
    (by simp [sub_comp,w,r])
  refine ⟨(∑ i, x i ≫ section_ (α i) ≫ f i) + z ≫ section_ g,?_,?_⟩
  · simp [add_comp,sum_comp,h.zero]
  · simp [add_comp,sum_comp,← l,hx]

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Delta
