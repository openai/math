module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Raw.Tinge
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Raw.Lens

/-!
# Testing a label formula by spots
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Raw.Sheet
open _root_.CategoryTheory CategoryTheory P2 P4

variable {C : Context} {v : Place ℚ}
variable (D : Sheet C) (a : Wheel C (.laur v))

abbrev patchTest (M : FAb) (U : Zones v) :=
  D.act a (spot M v U a.val.root)

variable {M N : FAb} {f : PlaceOver v → (M ⟶ N)}

@[reassoc]
lemma patchTest_tint (hf : IsLocallyConstant f)
    {U : Zones v} {c : M ⟶ N} (h : ∀ t ∈ U, f t = c) :
    D.patchTest a M U ≫ D.tint a f = D.patchTest a M U ≫ (D.V a).map c := by
  have q := spot_label M v U a.val.root_mem
  rw [patchTest,tint,← act_const,act_act D a q (a.label_tinge hf),
    act_act D a q (.const c)]
  refine congrArg _ (funext fun x => ?_)
  rw [spot]
  split
  · rw [h _ ‹_›]
  · simp

private lemma add_up {ι : Type*} (s : Finset ι) {q : ι → Paint → (M ⟶ N)}
    (h : ∀ i, (Node.laur v).Label a.val.face (q i)) :
    (Node.laur v).Label a.val.face (fun x => ∑ i ∈ s, q i x) ∧
    D.act a (fun x => ∑ i ∈ s, q i x) = ∑ i ∈ s, D.act a (q i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact ⟨.const _, by rw [act_const,Functor.map_zero]⟩
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact ⟨(h i).zip ih.1 (· + ·),by rw [act_add _ _ (h i) ih.1, ih.2]⟩

lemma patchTest_ext {ι : Type*} {w : PlaceOver v → ι}
    (h : IsLocallyConstant w) {Z : Curr C} {m n : (D.V a).obj M ⟶ Z}
    (e : ∀ (U : Zones v) (t : PlaceOver v), (∀ r ∈ U, w r = w t) →
      D.patchTest a M U ≫ m = D.patchTest a M U ≫ n) : m = n := by
  classical
  let u i := (⟨_,h.isClopen_fiber i⟩ : Zones v)
  have s : ∑ i ∈ h.range_finite.toFinset, D.patchTest a M (u i) = 𝟙 _ := by
    rw [← (D.add_up a _ (fun i => spot_label M v (u i) a.val.root_mem)).2,
      ← (D.V a).map_id,← act_const]
    refine congrArg _ (funext fun x => ?_)
    change ∑ i ∈ _, (if w (a.tinge x) = i then 𝟙 M else 0) = _
    simp
  rw [← Category.id_comp m, ← Category.id_comp n, ← s, Preadditive.sum_comp, Preadditive.sum_comp]
  refine Finset.sum_congr rfl (fun i hi => ?_)
  obtain ⟨t,rfl⟩ := h.range_finite.mem_toFinset.mp hi
  exact e _ t (fun _ => id)

lemma eq_tint_comp (hf : IsLocallyConstant f)
    {Z : Curr C} {m : (D.V a).obj M ⟶ Z} {n : (D.V a).obj N ⟶ Z}
    (e : ∀ (U : Zones v) (t : PlaceOver v), (∀ r ∈ U, f r = f t) →
      D.patchTest a M U ≫ m = D.patchTest a M U ≫ (D.V a).map (f t) ≫ n) :
    m = D.tint a f ≫ n :=
  D.patchTest_ext a hf fun U t h => by rw [patchTest_tint_assoc _ _ hf h,e U t h]

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Raw.Sheet
