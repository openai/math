module

public import OAI.Analysis.VectorCalculus.Definition

/-!
# Periodizing initial data

`periodize Γ a` sums the translates of `a` by the periods in Γ.
For compactly supported data and sufficiently separated periods, near every
point the sum agrees with one translate. All resulting fields live on ℝ³,
the covering space of the torus.
-/

open OAI.Analysis.VectorCalculus

@[expose] public noncomputable section

namespace OAI.MathematicalPhysics.NavierStokes.Periodization

open Set

/-- The sum over a subgroup of translations. -/
def periodize (Γ : AddSubgroup R3) (a : R3 → R3) (x : R3) : R3 :=
  ∑' g : Γ, a (x - g)

/-- Lattice of a cubic torus of side L. -/
def cubicLattice (L : ℝ) : AddSubgroup R3 where
  carrier := {x | ∀ i, ∃ n : ℤ, x i = (n : ℝ) * L}
  zero_mem' := fun _ => ⟨0, by simp⟩
  add_mem' {x y} hx hy i := by
    obtain ⟨m, hm⟩ := hx i
    obtain ⟨n, hn⟩ := hy i
    exact ⟨m + n, by simp [hm, hn, add_mul]⟩
  neg_mem' {x} hx i := by
    obtain ⟨m, hm⟩ := hx i
    exact ⟨-m, by simp [hm]⟩

end OAI.MathematicalPhysics.NavierStokes.Periodization
