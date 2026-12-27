module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.TintPeel
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Cell.Matrices
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.FaceMap

/-!
# Color-preserving cellular matrix operations
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory Limits

namespace BSD.SharedCat.Cell

variable {ι κ : Type*} [Preorder ι] [Preorder κ]
  {C : Type*} [Category* C] [Preadditive C] {k m n : ℤ}
  {B : Type*} {T : B → C}
  (c : Cell ι) (d : Cell κ)
  [c.HasCochain C] [d.HasCochain C]

section

variable {X : ι ⥤ C} {Y : κ ⥤ C} (x : Tint T X) (y : Tint T Y)
  {A : C} {a : Color T A}

lemma good_iff_π' {f : A ⟶ (c.cochain X).X n} :
    Color.Good a ((c.palette x).app n) f ↔
      ∀ i, c.deg i = n → Color.Good a (x.app i) (f ≫ c.π X n i) := by
  rw [good_iff_π]
  refine ⟨fun h i _ => h i, fun h i => ?_⟩
  by_cases hi : c.deg i = n
  · exact h i hi
  · rw [π_zero _ _ hi, comp_zero]
    exact Color.Good.zero

lemma good_ι (n i) :
    Color.Good (x.app i) ((c.palette x).app n) (c.ι X n i) := by
  rw [good_iff_π']
  intro j hj
  by_cases e : i = j
  · subst j; rw [ι_π _ _ hj]; exact Color.Good.id
  · rw [ι_π_ne _ _ _ e]; exact Color.Good.zero

variable [Finite {i // c.deg i = m}]

lemma good_iff_ι' {f : (c.cochain X).X m ⟶ A} :
    Color.Good ((c.palette x).app m) a f ↔
      ∀ i, c.deg i = m → Color.Good (x.app i) a (c.ι X m i ≫ f) := by
  refine ⟨fun h i _ => (c.good_ι x m i).comp h, fun h => ?_⟩
  let := Fintype.ofFinite {i // c.deg i = m}
  rw [← Category.id_comp f, ← c.sum_π_ι', Preadditive.sum_comp]
  apply Color.Good.sum
  rintro ⟨i,hi⟩ _
  rw [Category.assoc]
  exact (c.good_π x m i).comp (h i hi)

lemma good_iff_entry {f : (c.cochain X).X m ⟶ (d.cochain Y).X n} :
    Color.Good ((c.palette x).app m) ((d.palette y).app n) f ↔
      ∀ i, c.deg i = m → ∀ j, d.deg j = n →
        Color.Good (x.app i) (y.app j) (c.ι X m i ≫ f ≫ d.π Y n j) := by
  rw [good_iff_ι']
  simp only [good_iff_π', Category.assoc]

end

namespace FaceMap

variable {c d} (F : FaceMap c d) {Y : κ ⥤ C} (y : Tint T Y)

lemma good_res (n) :
    Color.Good ((d.palette y).app n)
      ((c.palette (y.pull F.functor)).app n) ((F.res Y).f n) := by
  rw [good_iff_π]
  intro i
  rw [res_π]
  exact d.good_π y n (F i)

lemma strict_res (hs : Function.Surjective F) (n) :
    Color.Strict ((d.palette y).app n)
      ((c.palette (y.pull F.functor)).app n) ((F.res Y).f n) := by
  intro _ g
  refine ⟨fun h j => ?_, fun h => F.good_res y n h⟩
  obtain ⟨i,rfl⟩ := hs j
  have := h i
  rw [Category.assoc, res_π] at this
  exact this

lemma good_inv_res (hs : Function.Surjective F) [IsIso (F.res Y)] (n) :
    Color.Good ((c.palette (y.pull F.functor)).app n)
      ((d.palette y).app n) ((inv (F.res Y)).f n) := by
  apply (F.strict_res y hs n).cancel
  rw [← HomologicalComplex.comp_f, IsIso.inv_hom_id, HomologicalComplex.id_f]
  exact Color.Good.id

end FaceMap

section

variable {X X' Y Y' : ι ⥤ C}
  {x : Tint T X} {x' : Tint T X'} {y : Tint T Y} {y' : Tint T Y'}

lemma null_factor {f : X ⟶ Y} {f' : X' ⟶ Y'}
    (h : c.Null k x y f) (i : X' ⟶ X) (p : Y ⟶ Y')
    (hi : Tint.Good x' x i) (hp : Tint.Good y y' p)
    (e : i ≫ f ≫ p = f') :
    c.Null k x' y' f' := by
  refine Contracts.of_factor h _ _ (c.good_cochainMap hi) (c.good_cochainMap hp) ?_
  rw [← e]
  exact ((c.cochainFunctor.map_comp _ _).trans
    (congrArg (_ ≫ ·) (c.cochainFunctor.map_comp f p))).symm

lemma null_zero : c.Null k x y 0 := by
  have e : c.cochainMap (0 : X ⟶ Y) = 0 := c.cochainFunctor.map_zero _ _
  simp [Null, Contracts, e]

lemma null_add {f g} (hf : c.Null k x y f) (hg : c.Null k x y g) :
    c.Null k x y (f+g) := by
  have e : c.cochainMap (f+g) = c.cochainMap f + c.cochainMap g :=
    c.cochainFunctor.map_add
  simpa [Null, Contracts, e] using PMor.Same.add hf hg

variable {J : Type*}

lemma null_sum {s : Finset J} {f : J → (X ⟶ Y)}
    (h : ∀ j ∈ s, c.Null k x y (f j)) :
    c.Null k x y (∑ j ∈ s, f j) :=
  Finset.sum_induction _ _ (fun _ _ => c.null_add) (c.null_zero) h

/-- Contractible if a finite sum of contractible pieces. -/
lemma contractible_sum [Fintype J]
    {Z : J → (ι ⥤ C)} (z : ∀ j, Tint T (Z j))
    (p : ∀ j, X ⟶ Z j) (i : ∀ j, Z j ⟶ X)
    (hp : ∀ j, Tint.Good x (z j) (p j)) (hi : ∀ j, Tint.Good (z j) x (i j))
    (e : ∑ j, p j ≫ i j = 𝟙 _)
    (h : ∀ j, c.Contractible k (z j)) :
    c.Contractible k x := by
  rw [← null_id_iff, ← e]
  exact c.null_sum fun j _ => c.null_factor ((c.null_id_iff).mpr (h j)) _ _ (hp j) (hi j) (by simp)

end

section

variable {X : ι ⥤ C} {Y : κ ⥤ C} (x : Tint T X) (y : Tint T Y)
  (f : PMor k (c.cochain X) (d.cochain Y))

lemma good_entry_of_good
    (hf : f.Good (c.palette x) (d.palette y)) (n i j) :
    Color.Good (x.app i) (y.app j) (c.ι X n i ≫ f.f n ≫ d.π Y n j) :=
  (c.good_ι x n i).comp ((hf n).comp (d.good_π y n j))

variable [Finite ι]

lemma good_pMor_iff_entry :
    f.Good (c.palette x) (d.palette y) ↔
      ∀ n i, c.deg i = n → ∀ j, d.deg j = n →
        Color.Good (x.app i) (y.app j) (c.ι X n i ≫ f.f n ≫ d.π Y n j) :=
  forall_congr' fun _ => c.good_iff_entry d x y

lemma finite_support_cochain (X : ι ⥤ C) : {n | ¬ IsZero ((c.cochain X).X n)}.Finite := by
  refine (Set.finite_range c.deg).subset (fun n hn => ?_)
  by_contra h
  exact hn (c.isZero_cochain_X X n (fun i e => (h ⟨i,e⟩).elim))

end

end BSD.SharedCat.Cell

end OAI.NumberTheory.BirchSwinnertonDyer
