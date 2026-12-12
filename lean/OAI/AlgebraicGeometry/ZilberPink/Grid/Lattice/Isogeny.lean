module

public import OAI.AlgebraicGeometry.ZilberPink.Grid.Lattice.Bijection

/-!
This follows the Hodge grid (§§L1–3) and wire calculus (§F) of the Zilber–Pink
manuscript and uses the formalization of *Arithmetic estimates*.
-/

@[expose] public noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.Grid.ValuedLattice
open OAI.NumberTheory.Transcendence.PeriodBounds

open Nonstandard
variable [M : World] [Arith M] [ExactWireKit M] {ρ : ★ ℝ} {b : ValuedLattice ρ}
variable {A B C : Wire}
variable {f : Hom A B}

lemma size_pull_bot : size (pull (b := b) f ⊥) = f.kernel.mass ρ := by simp [size_pull]

lemma pull_bot_iff : pull (b := b) f ⊥ = ⊥ ↔ f.kernel.mass ρ = 0 := by
  rw [← size_pull_bot (b:=b)]
  exact ⟨fun h => by simp [h],
    fun h => (eq_of_size_le bot_le (by simp [h])).symm⟩

lemma size_push_top : size (push (b := b) f ⊤) = B.mass ρ - f.cokernel.mass ρ := by
  simp only [size_push,pull_top,size_top]
  linarith only [(Hom.kernel_seq f).mass ρ,(Hom.cokernel_seq f).mass ρ]

lemma push_top_iff : push (b := b) f ⊤ = ⊤ ↔ f.cokernel.mass ρ = 0 := by
  constructor
  · intro h
    have e := size_push_top (b:=b) (f:=f)
    rw [h,size_top] at e
    linarith only [e]
  · exact fun h => eq_of_size_le le_top (by simp [size_push_top,h])

lemma gap_push_iso (h : f.kernel.mass ρ = 0) (x y : b.Obj A) :
    gap (push f x) (push f y) = gap x y := by
  rw [gap_adj,pull_push_iso h]

lemma gap_pull_iso (h : f.cokernel.mass ρ = 0) (x y : b.Obj B) :
    gap (pull f x) (pull f y) = gap x y := by
  rw [← gap_adj,push_pull_iso h]

lemma room_pull_iso (h : f.cokernel.mass ρ = 0) (x : b.Obj B) :
    A.mass ρ - size (pull f x) = B.mass ρ - size x := by
  simpa using gap_pull_iso h ⊤ x

end OAI.AlgebraicGeometry.ZilberPink.Grid.ValuedLattice
