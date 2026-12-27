module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.BoxSections
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.TensorPrimary

/-!
# Lifting stalk elements

Auxiliary locality lemmas used in box constructions via sections.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon

open Plate CategoryTheory

variable {X Y : Land}

section

variable {stalk : X.Pt → DG}

/-- A subfamily of stalk elements is realized (after arbitrary pullback).
Here Gl describes which sections are allowed. -/
def Realizes (Gl : ∀ ⦃Y⦄ (f : Y ⟶ X), (∀ y, stalk (f y)) → Prop)
    (S : ∀ x, stalk x → Prop) : Prop :=
  ∀ ⦃Y⦄ (f : Y ⟶ X) (P : ∀ y, stalk (f y) → Prop),
    (∀ ⦃Z⦄ (g : Z ⟶ Y), Et g → ∀ s, Gl (g ≫ f) s → ∀ z, P (g z) (s z)) →
    ∀ y a, S (f y) a → P y a

theorem Realizes.span
    {Gl : ∀ ⦃Y⦄ (f : Y ⟶ X), (∀ y, stalk (f y)) → Prop}
    {S : ∀ x, stalk x → Prop} (h : Realizes Gl S)
    (add : ∀ ⦃Y⦄ (f : Y ⟶ X) s t, Gl f s → Gl f t → Gl f (fun y => s y + t y))
    (res : ∀ ⦃Y⦄ (f : Y ⟶ X) s, Gl f s → ∀ ⦃Z⦄ (g : Z ⟶ Y),
      Gl (g ≫ f) (fun z => s (g z)))
    (gen : ∀ x (P : stalk x → Prop), (∀ a, S x a → P a) →
      (∀ a b, P a → P b → P (a+b)) → ∀ a, P a)
    ⦃Y⦄ (f : Y ⟶ X) (P : ∀ y, stalk (f y) → Prop)
    (k : ∀ ⦃Z⦄ (g : Z ⟶ Y), Et g → ∀ s, Gl (g ≫ f) s → ∀ z, P (g z) (s z)) :
    ∀ y a, P y a := by
  have hall : ∀ x a, ∃ T, Realizes Gl T ∧ T x a := by
    intro x
    refine gen x _ (fun _ hx => ⟨S,h,hx⟩) ?_
    rintro a b ⟨S,h,ha⟩ ⟨T,j,hb⟩
    refine ⟨(fun x c => ∃ a b, S x a ∧ T x b ∧ c = a+b), ?_, a,b,ha,hb,rfl⟩
    rintro Y f P k y _ ⟨a,b,ha,hb,rfl⟩
    refine h f (fun y a => ∀ b, T (f y) b → P y (a+b)) ?_ y a ha b hb
    intro Z g hg s hs
    refine j (g ≫ f) (fun z b => P (g z) (s z + b)) ?_
    intro W i hi t ht
    exact k (i ≫ g) (hi.comp hg) _ (add _ _ _ (res _ _ hs i) ht)
  intro y a
  obtain ⟨T,e,ha⟩ := hall (f y) a
  exact e f P k y a ha

end

namespace Box

variable {A B : Box X}

/-- To show a stalkwise additive map preserves sections, suffice to realize
an additive generating family by sections whose images are also sections. -/
theorem gl_map_of_realizes (u : ∀ x, A.stalk x → B.stalk x)
    (add : ∀ x a b, u x (a+b) = u x a + u x b)
    (S : ∀ x, A.stalk x → Prop)
    (gen : ∀ x (P : A.stalk x → Prop), (∀ a, S x a → P a) →
      (∀ a b, P a → P b → P (a+b)) → ∀ a, P a)
    (h : Realizes (stalk := A.stalk)
      (fun _ f s => A.Gl f s ∧ B.Gl f (fun y => u (f y) (s y))) S)
    ⦃Y⦄ (f : Y ⟶ X) (s) (hs : A.Gl f s) :
    B.Gl f (fun y => u (f y) (s y)) := by
  refine B.descent _ ⟨?_⟩
  intro Z g R k z
  refine h.span ?_ ?_ gen (g ≫ f) (fun z b => s (g z) = b → R z) ?_ z _ rfl
  · rintro _ _ _ _ ⟨ha,ea⟩ ⟨hb,eb⟩
    exact ⟨ha.add hb, (ea.add eb).congr fun _ => (add ..).symm⟩
  · rintro _ _ _ ⟨ha,ea⟩ _ i
    exact ⟨ha.res i, ea.res i⟩
  · rintro W i hi t ⟨ht,et⟩
    refine (hs.res (i ≫ g)).sep_eq ht (fun w => R (i w)) ?_
    intro V j hj eq
    exact k (j ≫ i) (hj.comp hi)
      ((et.res j).congr fun v => congrArg (u _) (eq v).symm)

/-- Realization by sections killed at the same level. -/
theorem realizeKilled (A : Box X) (p : Nat.Primes) (n : ℕ) (P : ∀ x, A.stalk x → Prop)
    (k : ∀ ⦃Y⦄ (f : Y ⟶ X), Et f → ∀ s : (pull f A).sec, Killed p n s → ∀ y, P (f y) (s y)) :
    ∀ x a, Killed p n a → P x a := by
  refine A.realizeSec (fun x a => Killed p n a → P x a) ?_
  intro Y f hf s
  refine (p.val ^ n • s).gl.sep (fun y => P (f y) (s y)) ?_
  intro Z g hg e
  exact k (g ≫ f) (hg.comp hf) ((pull f A).res g s) (sec.ext e)

/-- Joint realization of two killed elements. -/
theorem realizeKilled₂ (A B : Box X) (p : Nat.Primes) (n : ℕ)
    (P : ∀ x, A.stalk x → B.stalk x → Prop)
    (k : ∀ ⦃Y⦄ (f : Y ⟶ X), Et f → ∀ (s : (pull f A).sec) (t : (pull f B).sec),
      Killed p n s → Killed p n t → ∀ y, P (f y) (s y) (t y)) :
    ∀ x a b, Killed p n a → Killed p n b → P x a b := by
  intro x a b ha
  refine A.realizeKilled p n (fun x a => ∀ b, Killed p n b → P x a b) ?_ x a ha b
  intro Y f hf s hs
  refine (pull f B).realizeKilled p n (fun y b => P (f y) (s y) b) ?_
  intro Z g hg t ht
  exact k (g ≫ f) (hg.comp hf) _ t (hs.map ((pull f A).res g)) ht

/-- Shrink to kill finitely many sections vanishing at one point. -/
theorem shrink_zero (S : Set A.sec) (hs : S.Finite) (x : X.Pt) (hx : ∀ s ∈ S, s x = 0) :
    ∃ (Y : Land) (f : Y ⟶ X) (y : Y.Pt), Et f ∧ f y = x ∧
      ∀ s ∈ S, A.res f s = 0 := by
  induction S,hs using Set.Finite.induction_on with
  | empty => exact ⟨_,𝟙 X,x,.id _,rfl,by simp⟩
  | @insert s S _ _ ih =>
    obtain ⟨Y,f,y,hf,rfl,h⟩ := ih (fun t ht => hx t (Set.mem_insert_of_mem _ ht))
    have key := (A.res f s).gl.sep
      (fun y => ∃ (Z : Land) (g : Z ⟶ Y) (z : Z.Pt), Et g ∧ g z = y ∧
        A.res (g ≫ f) s = 0)
      (fun _ g hg e z => ⟨_,g,z,hg,rfl,sec.ext e⟩)
    obtain ⟨Z,g,z,hg,rfl,hz⟩ := key y (hx s (Set.mem_insert ..))
    refine ⟨Z,g ≫ f,z,hg.comp hf,rfl,?_⟩
    rintro t (rfl|ht)
    · exact hz
    change (pull f A).res g (A.res f t) = 0
    rw [h t ht,map_zero]

end Box
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon
