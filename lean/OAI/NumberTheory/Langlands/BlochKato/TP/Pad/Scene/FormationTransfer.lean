module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Pad.Scene
import OAI.NumberTheory.Langlands.BlochKato.TP.Point.Transfer.UltraStone

/-!
# Transfer additive subgroups
-/

@[expose] public section
noncomputable section

open Filter
open scoped Topology
namespace OAI.NumberTheory.Langlands.BlochKato.TP.Pad

variable {P : Type} [AddCommGroup P] [Lattice P] [Module ℝ P]

namespace Scene
variable {A : Chart P} {w : Widths} {l : Script P} (S : Scene A w l)

def group (G : ∀ i, AddSubgroup (S.X i).R) : AddSubgroup S.R where
  carrier := {x | ∀ᶠ ω in S.T.env, S.rep x ω ∈ G (S.T.idx ω)}
  zero_mem' := S.zero.mono fun _ h => h.symm ▸ (G _).zero_mem
  add_mem' := by
    intro x y hx hy
    simp only [Set.mem_ofPred_eq] at hx hy ⊢
    filter_upwards [hx, hy, S.add x y] with ω hx hy e
    exact e.symm ▸ (G _).add_mem hx hy
  neg_mem' := by
    intro x hx
    simp only [Set.mem_ofPred_eq] at hx ⊢
    filter_upwards [hx, S.neg x] with ω hx e
    exact e.symm ▸ (G _).neg_mem hx

theorem stone : S.E.Stone S.R :=
  S.T.stone _ (.of_forall fun _ => le_rfl)

variable {G : ∀ i, AddSubgroup (S.X i).R} (hg : ∀ i, (S.X i).E.Stable (G i : Set (S.X i).R))
include hg

theorem compact : S.E.Compact (S.group G : Set S.R) :=
  (S.T.full (.of_forall fun _ => le_rfl)).compact (.of_forall hg)

theorem size_tendsto :
    Tendsto (fun i => ENNReal.ofReal (w.mult (S.n i)) * (S.X i).E.size (G i)) S.u
      (𝓝 (S.E.size (S.group G))) := by
  have h := S.T.tendsto_h (.of_forall hg) (.of_forall fun _ => (Point.compact_zero _).stable)
  rw [S.T.set_zero] at h
  exact h

end Scene

end OAI.NumberTheory.Langlands.BlochKato.TP.Pad
