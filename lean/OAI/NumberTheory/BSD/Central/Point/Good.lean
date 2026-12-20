module
public import OAI.NumberTheory.BSD.Central.Point.Core
public import OAI.NumberTheory.BSD.C03.Place.Defs

/-!
# Good points for a set of places

An interface enabling a uniform treatment of generic and local geometry. Once two
cuts specialize together, i.e., the sum or equivalently intersection specializes
as such, we call the pair rigid. A point is good when it inherits all such
two-cut facts common to the specified places.
-/

@[expose] public section
namespace OAI.NumberTheory.BSD.AC

variable {A : AC} [A.Tensor] {ι : Type*} {κ : Type*}

namespace Point

/-- Inherit rigidity relations common to the specified places. -/
def Good (P : A.Point) (v : ι → A.Place) : Prop :=
  ∀ (B : A.Bundle) (X Y : B.Cut),
    (∀ i t, 0 < t →
      (v i).spec t B X ⊔ (v i).spec t B Y = (v i).spec t B (X ⊔ Y)) →
      P.Rigid B X Y

theorem Inherits.good {P Q : A.Point} (h : Q.Inherits P) {v : ι → A.Place}
    (hP : P.Good v) : Q.Good v :=
  fun _ _ _ hr => h _ _ _ (hP _ _ _ hr)

theorem Good.mono {P : A.Point} {v : ι → A.Place} (h : P.Good v)
    {w : κ → A.Place} (hle : Set.range v ⊆ Set.range w) : P.Good w := by
  intro B X Y hr
  apply h
  intro i
  obtain ⟨k, hk⟩ := hle (Set.mem_range_self i)
  rw [← hk]
  exact hr k

end Point

theorem genPoint_good (A : AC) [A.Tensor] (v : ι → A.Place) :
    A.genPoint.Good v := fun _ _ _ _ => rfl

end OAI.NumberTheory.BSD.AC
