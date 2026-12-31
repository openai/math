module

public import OAI.CategoryTheory.Langlands.HarmGP
public import OAI.NumberTheory.Langlands.AbelShear

/-!
An arrow family moves well if it can be read through
a moving shear and a fixed projection of the input.
-/

public section

namespace OAI.CategoryTheory.Langlands.HarmGP

open NumberTheory.Langlands

open scoped Ac
open bip

variable {C : Ac} {X Y Z : C}

section

variable {D : Ac} [Abel D] (F : AF C D)

@[expose]
noncomputable def area (f : Mor X Y) (u : Sb (F X)) :=
  (F.map (shear f).hom).push (F.prodSb u ⊥)

lemma pair_area (f : Mor X Y) (u : Sb (F X)) (x y) :
    F.pair x y ∈ area F f u ↔ x ∈ u ∧ F.map f x = y := by
  rw [area,Mor.mem_push,F.exists_pair]
  simp [shear,F.map_lift_apply]

variable [Measured D]

lemma change_domain (d : Mor X Z) (f : Mor X Y) (g : Mor (F Z) (F Y))
    (u : Sb (F X)) (onto : (F.map d).push u = ⊤)
    (mono : ∀ x, x ∈ u → F.map d x = 0 → x = 0)
    (comm : ∀ x, x ∈ u → g (F.map d x) = F.map f x) :
    (F.map (lift (fst ≫ₐ d) snd)).push (area F f u) = F.graphSb g ∧
    (len D).sb (area F f u) = len D (F Z) := by
  let h := F.map (lift (fst ≫ₐ d) (snd (Y := Y)))
  have hp x y : h (F.pair x y) = F.pair (F.map d x) y := by
    simp [h,F.map_lift_apply]
  have eq : h.push (area F f u) = F.graphSb g := by
    ext z
    obtain ⟨a,b,rfl⟩ : ∃ a b, F.pair a b = z := ⟨_,_,F.pair_eta z⟩
    rw [Mor.mem_push,F.exists_pair,F.pair_mem_graphSb]
    simp only [hp,F.pair_inj,pair_area]
    constructor
    · rintro ⟨x,y,⟨hx,rfl⟩,rfl,rfl⟩
      exact comm _ hx
    · rintro rfl
      obtain ⟨x,hx,rfl⟩ := Mor.mem_push.mp (show a ∈ (F.map d).push u by rw [onto]; trivial)
      exact ⟨x,_,⟨hx,(comm x hx).symm⟩,rfl,rfl⟩
  refine ⟨eq,(len_of_image h _ _ eq ?_).trans (len_graph F g)⟩
  rw [F.forall_pair]
  intro x y hx ha
  rw [pair_area] at hx
  rw [hp, ← F.pair_zero_zero, F.pair_inj] at ha
  rw [mono _ hx.1 ha.1, ha.2, F.pair_zero_zero]

end

variable {I : Type*} {D : I → Ac} [∀ i, Abel (D i)] [∀ i, Measured (D i)]
  {F : ∀ i, AF C (D i)} {H : Submodule ℝ (I → ℝ)} (P : HarmGP F H)

lemma via_area (d : Mor X Z) (f : I → Mor X Y) (u : ∀ i, Sb (F i X))
    (good : P.Good (fun i => area (F i) (f i) (u i)))
    (onto : ∀ i, ((F i).map d).push (u i) = ⊤)
    (mono : ∀ i x, x ∈ u i → (F i).map d x = 0 → x = 0)
    {g : ∀ i, Mor (F i Z) (F i Y)}
    (comm : ∀ i x, x ∈ u i → g i ((F i).map d x) = (F i).map (f i) x) :
    P.Arrow g := by
  have k i := change_domain (F i) d (f i) (g i) (u i) (onto i) (mono i) (comm i)
  refine P.congr (P.push (P.map (lift (fst ≫ₐ d) snd)) good ?_ ?_) (fun i => (k i).1)
  · simp only [fun i => (k i).2]
    exact P.mass _
  · simp only [fun i => (k i).1,len_graph]
    exact P.mass _

end OAI.CategoryTheory.Langlands.HarmGP
