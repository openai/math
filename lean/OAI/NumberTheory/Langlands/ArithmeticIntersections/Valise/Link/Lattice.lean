module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Valise.Link
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Cut

/-!
# Lattice laws
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Valise

open Arith Set Filter Topology Cardinal
open scoped Ac

variable {U : UFrame ℕ} {R S : Arith} {p : Passage U (fun _ => R) S} {m : Map R S}
variable (δ : Diagonal p m) {κ} (b : ReturnFilter m κ)

variable {δ b}
variable {A : R.Bundle} {X Y : ℕ → A.Cut} {x y : Return m → A.Cut}
variable (h : Link δ b A X x) (k : Link δ b A Y y)
include h k

theorem Link.sup : Link δ b A (fun n => X n ⊔ Y n) (fun r => x r ⊔ y r) := by
  obtain ⟨_, cu, u⟩ := h
  obtain ⟨_, cv, v⟩ := k
  refine ⟨_, cu.sup cv, ?_⟩
  filter_upwards [u, v] with r u v
  rw [r.backCut_sup, u, v]

theorem Link.inf : Link δ b A (fun n => X n ⊓ Y n) (fun r => x r ⊓ y r) := by
  obtain ⟨_, cu, u⟩ := h
  obtain ⟨_, cv, v⟩ := k
  refine ⟨_, cu.inf cv, ?_⟩
  filter_upwards [u, v, b.backCutHom A] with r u v o
  obtain ⟨f, -, e⟩ := o
  rw [← u, ← v, ← e]
  exact map_inf f.toBoundedLatticeHom _ _

theorem Link.gap_eq (seq : U.f ≤ atTop) {c}
    (hc : Tendsto (fun n => gap (X n) (Y n)) atTop (𝓝 c)) :
    ∀ᶠ r in b.l, gap (x r) (y r) = c := by
  obtain ⟨_, cu, u⟩ := h
  obtain ⟨_, cv, v⟩ := k
  filter_upwards [u, v, b.backCut_rk A] with r u v g
  rw [← tendsto_nhds_unique (cu.tendsto_gap cv) (hc.mono_left seq), ← u, ← v]
  rw [Langlands.gap_eq, Langlands.gap_eq, ← r.backCut_sup, g, g]

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Valise
