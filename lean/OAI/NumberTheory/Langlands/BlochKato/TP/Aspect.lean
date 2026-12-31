module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Pad.Aspect
public import OAI.NumberTheory.Langlands.BlochKato.TP.Slot.Output
public import Mathlib.Data.Fin.VecNotation

/-!
# Triple widths on a plate
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.BlochKato.TP

open Slot Pad

variable {V P : Type}

namespace Slot.Turn

variable (g : Turn V)

def activePair : Bool ↪ ℕ :=
  ⟨fun b => cond b g.y g.x, by
    rintro (_|_) (_|_) <;> simp [g.xy,g.xy.symm]⟩

def placed : Fin 3 ↪ ℕ :=
  ⟨![g.x,g.y,g.z], by
    intro i j
    fin_cases i <;> fin_cases j <;>
      simp [g.xy,g.xy.symm,g.xz,g.xz.symm,g.yz,g.yz.symm]⟩

theorem row_activePair : row g.activePair = {.inl g.x,.inl g.y} := by
  ext
  simp [mem_row, activePair, eq_comm]

theorem axes_pair : g.axes = insert (.inl g.z) (row g.activePair) := by
  rw [g.row_activePair]
  ext
  simp only [axes, Finset.mem_insert, Finset.mem_singleton]
  tauto

theorem axes_placed : g.axes = row g.placed := by
  ext
  simp [axes, mem_row, Fin.exists_fin_succ, placed, eq_comm]

theorem card_placed : g.axes.card = 3 := by simp [g.axes_placed]

theorem activePair_subset : row g.activePair ⊆ g.axes :=
  g.axes_pair ▸ Finset.subset_insert _ _

theorem activePair_not_z : (.inl g.z) ∉ row g.activePair := by
  simp [g.row_activePair, g.xz.symm, g.yz.symm]

end Slot.Turn

namespace Pad.Aspect

variable [AddCommGroup P] [Lattice P] [Module ℝ P]
variable {A : Chart P} (v : Aspect A) (g : Turn V) (h : V → ℝ)

/-- Widths as a Rim in the given context.
For standard aspect this is `g.rim`. -/
def rim (p : Cost P) : Rim where
  x := v.side g.x p
  y := v.side g.y p
  z := v.side g.z p
  hx := h g.u
  hy := h g.v
  hz := h g.w
  f := v.rest g.axes p

variable {v g}

namespace Has
variable (hg : v.Has g.axes)
include hg

theorem pair : v.Has (row g.activePair) := fun _ hi => hg _ (g.activePair_subset hi)

theorem x : v.active (.inl g.x) := hg _ (by simp [Turn.axes])
theorem y : v.active (.inl g.y) := hg _ (by simp [Turn.axes])
theorem z : v.active (.inl g.z) := hg _ (by simp [Turn.axes])

end Has

namespace Valid
variable (k : v.Valid)
include k

theorem rest_pair (hg : v.Has g.axes) (p : Cost P) :
    v.rest (row g.activePair) p = v.rest g.axes p * max (v.side g.z p) 0 := by
  rw [g.axes_pair]
  exact (k.insert hg.z g.activePair_not_z p).symm

theorem vol_rim (hg : v.Has g.axes) (p : Cost P) :
    v.vol p = (v.rim g h p).vol := by
  rw [k.vol_pair hg.x hg.y g.xy, ← g.row_activePair,
      k.rest_pair hg, mul_right_comm _ (max (v.side g.z p) 0), mul_right_comm]
  rfl

theorem rim_sub_x (g : Turn V) (p : Cost P) (a : P) :
    v.rim g h (p - poi g.x a) = (v.rim g h p).after (A.width a) := by
  simp only [rim, Rim.after]
  rw [k.side_sub, k.side_sub_of_ne g.xy.symm, k.side_sub_of_ne g.xz.symm,
    k.sub (on_poi _ _)]
  simp [Turn.axes]

theorem rim_add_x (g : Turn V) (p : Cost P) (a : P) :
    v.rim g h (p + poi g.x a) =
    { v.rim g h p with x := (v.rim g h p).x + A.width a } := by
  simp only [rim]
  rw [k.side_add, k.side_add_of_ne g.xy.symm, k.side_add_of_ne g.xz.symm,
    k.add (on_poi _ _)]
  simp [Turn.axes]

theorem rim_add_y (g : Turn V) (p : Cost P) (a : P) :
    v.rim g h (p + poi g.y a) =
    { v.rim g h p with y := (v.rim g h p).y + A.width a } := by
  simp only [rim]
  rw [k.side_add, k.side_add_of_ne g.xy, k.side_add_of_ne g.yz.symm,
    k.add (on_poi _ _)]
  simp [Turn.axes]

theorem rim_good {h : V → ℝ} (hn : ∀ u, 0 ≤ h u) (hz : 0 < h g.w) (p : Cost P) :
    (v.rim g h p).Good :=
  ⟨hn _, hn _, hz, k.nonneg ..⟩

end Valid
end Pad.Aspect

end OAI.NumberTheory.Langlands.BlochKato.TP
