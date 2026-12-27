module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Box.CompactCore
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.BoxPrimary
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Box.ExactDefs
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Box.Show.Cut

public section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory
namespace BSD.Moon.Box

variable {X Y U Z : Land} {p : Nat.Primes}
  {f : X ⟶ Y} {j : U ⟶ X} {i : Z ⟶ X}
  {A : Box X}

/-- The open-closed triangle for compact pushforward,
with compatibility with endomorphisms. -/
theorem exists_K_triangle_endo
    (v : Y.Inv p) (hf : Compact f) (hj : Op j) (hi : Cl i)
    (e : Set.range i = (Set.range j)ᶜ)
    (hA : Primary p A) :
    ∃ (a : K! (j ≫ f) (pull j A) ⟶ K! f A)
      (b : K! f A ⟶ K! (i ≫ f) (pull i A)) (c : _),
      Triangle a b c ∧ ∀ t : A ⟶ A, Deg 0 t →
        km (j ≫ f) (pb j t) ≫ a = a ≫ km f t ∧
        km f t ≫ b = b ≫ km (i ≫ f) (pb i t) ∧
        km (i ≫ f) (pb i t) ≫ c = c ≫ km (j ≫ f) (pb j t) := by
  exact Show.cut v hf hj hi e Show.good_self ⟨A,hA⟩

/-- The open-closed triangle for compact pushforward. -/
theorem exists_K_triangle
    (v : Y.Inv p) (hf : Compact f) (hj : Op j) (hi : Cl i)
    (e : Set.range i = (Set.range j)ᶜ)
    (hA : Primary p A) :
    ∃ (a : K! (j ≫ f) (pull j A) ⟶ K! f A)
      (b : K! f A ⟶ K! (i ≫ f) (pull i A)) (c : _),
      Triangle a b c := by
  obtain ⟨a,b,c,h,-⟩ := exists_K_triangle_endo v hf hj hi e hA
  exact ⟨a,b,c,h⟩

end BSD.Moon.Box

end OAI.NumberTheory.BirchSwinnertonDyer
