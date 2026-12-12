module

public import OAI.AlgebraicGeometry.ZilberPink.Grid.Lattice.Isogeny

/-! Push and pull equalities together. -/

@[expose] public section
noncomputable section
namespace OAI.AlgebraicGeometry.ZilberPink.Availability

open Grid Nonstandard ValuedLattice
variable [M : World] [Arith M] [ExactWireKit M]
variable {ρ : ★ℝ} {b : ValuedLattice ρ} {A B C : Wire}

structure Along (f : Hom A B) (x : b.Obj A) (y : b.Obj B) : Prop where
  push : ValuedLattice.push f x = y
  pull : ValuedLattice.pull f y = x

namespace Along

variable {f : Hom A B} {x : b.Obj A} {y : b.Obj B} {z : b.Obj C}

lemma arr (h : Along f x y) : Arr f x y := push_le.mp h.push.le

lemma self {f : Hom A A} (h : Arr f x x) (e : f.kernel.mass ρ = 0) :
    Along f x x := by
  have p := eq_of_size_le (push_le.mpr h) (size_push_iso e x).ge
  exact ⟨p,by simpa only [p] using pull_push_iso e x⟩

lemma comp {g : Hom B C} (h : Along g y z) (k : Along f x y) :
    Along (g.comp f) x z :=
  ⟨by rw [push_comp,k.push,h.push], by rw [pull_comp,h.pull,k.pull]⟩

lemma both {g : Hom B A} (h : Arr f x y) (k : Arr g y x)
    (e : Along (g.comp f) x x) (d : Along (f.comp g) y y) :
    Along f x y :=
  ⟨(push_le.mpr h).antisymm (d.push.ge.trans (by rw [push_comp]; exact push_mono _ (push_le.mpr k))),
    le_antisymm (le_trans (pull_mono _ (le_pull.mpr k)) (by rw [← pull_comp,e.pull]))
      (le_pull.mpr h)⟩

end Along
end OAI.AlgebraicGeometry.ZilberPink.Availability
