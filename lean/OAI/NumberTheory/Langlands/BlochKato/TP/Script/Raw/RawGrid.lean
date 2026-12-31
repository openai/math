module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Script.Raw.Coding.CodingWire
import OAI.NumberTheory.Langlands.SbFactor
import OAI.NumberTheory.Langlands.ULPlan.Eventually

/-!
# Wire grid of a sound raw model
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Script

open Filter
open scoped Ac

variable {I : Type} {C : I → Ac.{0}} [∀ i, Abel (C i)] [∀ i, Measured (C i)]
variable {U : UFrame I}
variable {P : Type}

namespace Raw

section
variable {D : Ac.{0}} [Abel D] (b : Raw D P) {p q r : P}

open Classical in
/-- Would-be inclusion (zero when not comparable). -/
@[no_expose] def move (p q : P) : Mor (b.w p).obj (b.w q).obj :=
  if h : b.w p ≤ b.w q then Sb.ofLE h else 0

theorem move_incl (h : b.w p ≤ b.w q) :
    b.move p q ≫ₐ (b.w q).incl = (b.w p).incl := by
  rw [move, dite_eq_left h, Sb.ofLE_incl]

theorem move_monic (h : b.w p ≤ b.w q) :
    (b.move p q).Monic := by
  rw [move, dite_eq_left h]
  exact Sb.ofLE_monic _

theorem move_seq (h : b.w p ≤ b.w q) (k : b.w q ≤ b.w r) :
    b.move p q ≫ₐ b.move q r = b.move p r := by
  apply (b.w r).incl_monic.cancel.mp
  rw [Mor.seq_assoc, b.move_incl k, b.move_incl h, b.move_incl (h.trans k)]

end

namespace Sound

variable [Lattice P]
variable {v : P → ℝ} {a : ∀ i, Raw (C i) P} (ha : Sound U v a)
include ha

theorem ok (p : P) : (U.ranked C).ok (fun i => ((a i).w p).obj) := by
  obtain ⟨b, hb⟩ := exists_gt (v p)
  rw [U.ranked_ok]
  exact ⟨b, (ha.vol p).eventually (ge_mem_nhds hb)⟩

variable [Serre.Available.{0}] [Nonempty P]

/-- Ultralimit grid. -/
@[instance_reducible] def grid : Grid (U.ranked C).cat P where
  obj p := (U.ranked C).obj _ (ha.ok p)
  inc {p q} _ := (U.ranked C).map _ _ (fun i => (a i).move p q)
  monic h := by
    apply ULPlan.map_monic
    filter_upwards [ha.mono h] with i hi
    exact (a i).move_monic hi
  trans h k := by
    rw [← ULPlan.map_seq]
    apply ULPlan.map_congr_ae
    filter_upwards [ha.mono h, ha.mono k] with i hi ki
    exact (a i).move_seq hi ki

theorem inc {p q : P} (h : p ≤ q) :
    ha.grid.inc h = (U.ranked C).map _ _ (fun i => (a i).move p q) := rfl

/-- Canonical coding. -/
def coding : Coding a ha.grid where
  out p i := ((a i).w p).incl
  onto _ := Eventually.of_forall fun _ => ⟨Sb.incl_monic _, Sb.range_incl _⟩
  map h := ⟨_, (ha.inc h).symm, (ha.mono h).mono fun i => (a i).move_incl⟩

theorem out (p : P) (i : I) :
    ha.coding.out p i = ((a i).w p).incl := rfl

theorem meet : ha.grid.Meet := ha.coding.meet ha

theorem len_eq (p : P) : len _ (ha.grid.obj p) = v p :=
  ha.coding.len_eq ha p

end Sound
end Raw

end OAI.NumberTheory.Langlands.BlochKato.TP.Script
