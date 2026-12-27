module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.World.Geometry
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.World.Swap

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad

open H.Row CAT _root_.Filter Filter Topology
open scoped ENNReal

namespace World

variable {S : World} {A B C D : Slot} [Live A] [Live B] [Live C] [Live D]


namespace Space

/-- The split test. A state where exchanging A-registers between two copies
is free is a tensor product. -/
theorem split (x : S.Space (A*B))
    (h : twin A B ◂ₛ (x ⊗ₛ x) = x ⊗ₛ x) :
    ∃ (y : S.Space A) (z : S.Space B), x = y ⊗ₛ z := by
  exact split_aux x h

/-- Swap with a fresh tensor factor. -/
theorem fresh_strip (x : S.Space (A*B)) (y : S.Space A)
    (h : tailSwap A B ◂ₛ (x ⊗ₛ y) = x ⊗ₛ y) :
    ∃ z : S.Space B, x = y ⊗ₛ z := by
  exact fresh_strip_aux x y h

end Space

namespace Neb
variable {p : S.Space A} {q : S.Space B}

theorem split (x : S.Neb (p ⊗ₛ q))
    (h : twin A B ◂ₛ (x.val ⊗ₛ x.val) = x.val ⊗ₛ x.val) :
    ∃ (y : S.Neb p) (z : S.Neb q), x = y ⊗ₛ z := by
  obtain ⟨y,z,e⟩ := x.val.split h
  have h' := x.same
  rw [e, Space.same_ten] at h'
  exact ⟨⟨y,h'.1⟩,⟨z,h'.2⟩,Neb.ext e⟩

theorem fresh_strip (x : S.Neb (p ⊗ₛ q)) (y : S.Neb p)
    (h : tailSwap A B ◂ₛ (x.val ⊗ₛ y.val) = x.val ⊗ₛ y.val) :
    ∃ z : S.Neb q, x = y ⊗ₛ z := by
  obtain ⟨z,e⟩ := x.val.fresh_strip y.val h
  have h' := x.same
  rw [e, Space.same_ten] at h'
  exact ⟨⟨z,h'.2⟩,Neb.ext e⟩

end Neb

end World
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad
