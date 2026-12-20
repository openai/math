module

public import OAI.NumberTheory.EllipticRank.Geo.Tower
public import OAI.NumberTheory.EllipticRank.Geo.Lanes
public import OAI.NumberTheory.EllipticRank.Geo.Occupancy

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Geo

open FW Housing
open scoped Stage Layer Shape Rise Classical

variable {p : Stage}

abbrev Phase (p : Stage) := Fin p.half
abbrev Grid (s : Board p) := Pad p.e.d s.gridN
abbrev FloorPop (s : Board p) := Lane s × Phase p × Grid s

/-- Stage slots within one batch (all states). -/
abbrev Node (p : Stage) := Σ s : Board p, FloorPop s

namespace Node

variable (x : Node p)

abbrev s := x.1
abbrev lane := x.2.1
abbrev tape := x.lane.val
abbrev phase := x.2.2.1
abbrev grid := x.2.2.2

abbrev run (s : Board p) (l : Lane s) (k : Phase p) (g : Grid s) : Node p :=
  ⟨s,l,k,g⟩

theorem on : On x.s x.tape := x.lane.property

end Node

/-- Hub share. -/
abbrev Share (p : Stage) := Σ x : Node p, Fin x.s.shares

/-- Layer plus replica within the layer. -/
abbrev Fork (p : Stage) := Σ j : Layer p, Fin j.echo

/-- Fork and copy index (`Stage.copies` batches per fork). -/
abbrev Batch (p : Stage) := Fork p × Fin p.copies

/-- Slots. Hub (left) vs stage (right). -/
abbrev Slot (p : Stage) := (Fork p × Share p) ⊕ (Batch p × Node p)

def Slot.node : Slot p → Node p := Sum.elim (fun u => u.2.1) Prod.snd
def Slot.fork : Slot p → Fork p := Sum.elim Prod.fst (fun u => u.1.1)
def Slot.layer (t : Slot p) : Layer p := t.fork.1

abbrev hub (f : Fork p) (s : Share p) : Slot p := .inl (f,s)
abbrev stageSlot (b : Batch p) (x : Node p) : Slot p := .inr (b,x)

instance (s : Board p) : Nonempty (Lane s) :=
  Fintype.card_pos_iff.mp (by rw [card_lane]; exact s.lanes_pos)

instance : Nonempty (Node p) := ⟨Node.run p.blank (Classical.ofNonempty) 0 0⟩
instance : Nonempty (Share p) := ⟨⟨Classical.ofNonempty,0⟩⟩
instance : Nonempty (Fork p) := ⟨⟨0,0⟩⟩
instance : Nonempty (Slot p) := by infer_instance

theorem card_sigma_le {ι : Type} [Fintype ι] {X : ι → Type} [∀ i, Fintype (X i)]
    (w : ℝ) (h : ∀ i, (Fintype.card (X i) : ℝ) ≤ w) :
    (Fintype.card (Σ i, X i) : ℝ) ≤ Fintype.card ι * w := by
  rw [Fintype.card_sigma,Nat.cast_sum]
  simpa using Finset.sum_le_sum (s := Finset.univ) (fun i _ => h i)

theorem Stage.card_pad_le {n : ℕ} (h : (n:ℝ) ≤ 1/p.e.s^10000) :
    (Fintype.card (Pad p.e.d n) : ℝ) ≤ p.e.zmin := by
  rw [card_pad,Nat.cast_pow]
  exact (pow_le_pow_left₀ (by positivity) h _).trans p.grid_budget

namespace Stage

@[scoped lcash_rule lhs] theorem card_grid (s : Board p) :
    (Fintype.card (Grid s) : ℝ) ≤ p.e.zmin :=
  card_pad_le (by grows)

@[scoped lcash_rule lhs] theorem card_node (p : Stage) :
    (Fintype.card (Node p) : ℝ) ≤ p.e.zmin^10 := by
  apply le_trans (card_sigma_le (p.e.zmin^5) (fun s => ?_)) (by grows)
  rw [Fintype.card_prod,card_lane,Fintype.card_prod,Fintype.card_fin]
  grows

@[scoped lcash_rule lhs] theorem card_share (p : Stage) :
    (Fintype.card (Share p) : ℝ) ≤ p.e.zmin^20 := by
  apply le_trans (card_sigma_le (p.e.zmin^3) (fun x => ?_)) (by grows)
  rw [Fintype.card_fin]
  grows

@[scoped lcash_rule lhs] theorem card_fork (p : Stage) :
    (Fintype.card (Fork p) : ℝ) ≤ p.e.zmin^400 := by
  refine le_trans (card_sigma_le (p.e.zmin^350) ?_) ?_
  · intro j
    rw [Fintype.card_fin]
    grows
  · rw [Fintype.card_fin]
    grows

@[scoped lcash_rule lhs] theorem card_batch (p : Stage) :
    (Fintype.card (Batch p) : ℝ) ≤ p.e.zmin^450 := by
  rw [Fintype.card_prod,Fintype.card_fin]
  grows

@[scoped lcash_rule lhs] theorem card_slot (p : Stage) :
    (Fintype.card (Slot p) : ℝ) ≤ p.e.zmin^500 := by
  rw [Fintype.card_sum,Fintype.card_prod,Fintype.card_prod]
  grows

end Stage
end OAI.NumberTheory.EllipticRank.Geo
