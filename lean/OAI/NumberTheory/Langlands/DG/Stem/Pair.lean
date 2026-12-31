module

public import OAI.NumberTheory.Langlands.DG.StableDiag
public import OAI.NumberTheory.Langlands.DG.Stem.Director.Seats

/-!
# Elementwise evaluation up to iso
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.DG.Stem

open CategoryTheory DGCat Filter


open Director
variable {I : Type} {A B C : I → DGCat.{0}} {l : Filter I}

/-- Elementwise evaluation up to simultaneous isomorphism. -/
structure TwoSeats (f : ∀ i, Dir (A i) (B i) (C i))
    (g : Dir (Stem l A) (Stem l B) (Stem l C)) where
  step (x : (Stem l A).Obj) (y : (Stem l B).Obj) (i) :
    (item g x y) i ⟶ item (f i) (x i) (y i)
  iso (x y) : ∀ᶠ i in l, IsIso (step x y i)
  left {x z} (a : x ⟶ z) (y) : ∀ᶠ i in l,
    year (itemL g a y) i ≫ step z y i = step x y i ≫ itemL (f i) (year a i) (y i)
  right (x) {y z} (a : y ⟶ z) : ∀ᶠ i in l,
    year (itemR g x a) i ≫ step x z i = step x y i ≫ itemR (f i) (x i) (year a i)

lemma enough_year {X Y : (Stem l C).Obj} {W Z : (pi C).Obj}
    {x y : (pi C).Obj}
    (m : X ⟶ (project l C).obj W) (n : Y ⟶ (project l C).obj Z)
    (u : ∀ i, W i ⟶ x i) (v : ∀ i, Z i ⟶ y i)
    (a : X ⟶ Y) (b : W ⟶ Z) (c : ∀ i, x i ⟶ y i)
    (e : a ≫ n = m ≫ (project l C).h.map b)
    (d : ∀ᶠ i in l, piEval b i ≫ v i = u i ≫ c i) :
    ∀ᶠ i in l, year a i ≫ year n i ≫ v i = (year m i ≫ u i) ≫ c i := by
  filter_upwards [d,year_comp a n,year_comp m ((project l C).h.map b),year_project (l := l) b]
    with i k p q r
  erw [← Category.assoc, ← p, e, q, Category.assoc, Category.assoc]
  exact congrArg _ ((congrArg (fun t => t ≫ v i) r).trans k)

-- Definitional comparisons between nested diagram projections
set_option backward.isDefEq.lazyProjDelta false in
lemma seats [RoofLaw] [∀ i, Stable (A i)] [∀ i, Stable (B i)] [∀ i, Stable (C i)]
    (l : Filter I) (f : ∀ i, Dir (A i) (B i) (C i)) :
    ∃ g, Nonempty (TwoSeats (l := l) f g) := by
  obtain ⟨g,k,⟨e⟩,h⟩ := harvest l f
  let m (x : (Stem l A).Obj) (y : (Stem l B).Obj) :
      item g x y ≅ (project l C).obj (item k (tuple x) (tuple y)) :=
    stair e (tuple x) (tuple y)
  let n (x : (Stem l A).Obj) (y : (Stem l B).Obj) i :
      item k (tuple x) (tuple y) i ≅ item (f i) (x i) (y i) :=
    stair (h i).some (tuple x) (tuple y)
  refine ⟨g,⟨⟨(fun x y i => year (m x y).hom i ≫ (n x y i).hom),?_,?_,?_⟩⟩⟩

  · intro x y
    filter_upwards [iso_year (f := (m x y).hom)] with i hi
    have hi' : IsIso (n x y i).hom := inferInstance
    exact @IsIso.comp_isIso _ _ _ _ _ _ _ hi hi'

  · intro x z a y
    obtain ⟨a,rfl⟩ := out_surj _ _ a
    refine enough_year (x := fun i => item (f i) (x i) (y i))
      (y := fun i => item (f i) (z i) (y i)) (m x y).hom (m z y).hom
      (fun i => (n x y i).hom) (fun i => (n z y i).hom) _ (itemL k a (tuple y)) _ ?_ ?_
    · have p := stair_l e a (tuple y)
      unfold edge at p
      rw [l_preR,l_preL,l_post] at p
      exact p
    · filter_upwards [year_out a] with i hi
      have p := stair_l (h i).some a (tuple y)
      unfold margins at p
      rw [l_post,l_preR,l_preL] at p
      exact p.trans (congrArg (fun t => (n x y i).hom ≫ itemL (f i) t (y i)) hi.symm)
  · intro x y z a
    obtain ⟨a,rfl⟩ := out_surj _ _ a
    refine enough_year (x := fun i => item (f i) (x i) (y i))
      (y := fun i => item (f i) (x i) (z i)) (m x y).hom (m x z).hom
      (fun i => (n x y i).hom) (fun i => (n x z i).hom) _ (itemR k (tuple x) a) _ ?_ ?_
    · have p := stair_r e (tuple x) a
      unfold edge at p
      rw [r_preR,r_preL,r_post] at p
      exact p
    · filter_upwards [year_out a] with i hi
      have p := stair_r (h i).some (tuple x) a
      unfold margins at p
      rw [r_post,r_preR,r_preL] at p
      exact p.trans (congrArg (fun t => (n x y i).hom ≫ itemR (f i) (x i) t) hi.symm)

section Evaluation

variable [RoofLaw]

/-- Evaluation of a two-level diagram of relative operations. -/
def eval (l : Filter I) (A B : I → DGCat.{0}) [∀ i, Stable (A i)] [∀ i, Stable (B i)] :
    (Stem l (fun i => A i ⇉ B i) ⇉ (Stem l A ⇉ Stem l B)).Obj :=
  (seats l (fun i => Director.self (A i) (B i))).choose

def reads (l : Filter I) (A B : I → DGCat.{0}) [∀ i, Stable (A i)] [∀ i, Stable (B i)] :
    TwoSeats (fun i => Director.self (A i) (B i)) (eval l A B) :=
  (seats l (fun i => Director.self (A i) (B i))).choose_spec.some

end Evaluation

end OAI.NumberTheory.Langlands.DG.Stem
