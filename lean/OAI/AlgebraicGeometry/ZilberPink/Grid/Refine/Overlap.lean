module

public import OAI.AlgebraicGeometry.ZilberPink.Grid.Refine.Subgrid
public import OAI.AlgebraicGeometry.ZilberPink.Grid.Refine.Endpoint

/-!
This follows the Hodge grid (§§L1–3) and wire calculus (§F) of the Zilber–Pink
manuscript and uses the formalization of *Arithmetic estimates*.
-/

@[expose] public noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.Grid.GridRefinement
open OAI.NumberTheory.Transcendence.PeriodBounds

open Nonstandard PadCalculus ValuedLattice
variable [Nonempty Arena]

open RealAPI

namespace Base.Subgrid

variable [M : World] [Arith M] [BandRules M] {e : ★ Engine} {b : Base e}
variable (m : b.Subgrid)
include m

theorem eta_x {β} (h : Listen β) (p q : ℤ) :
    gap (scale (pulse (engineK e) β) (b.N (p+1) q)) (b.N p q) = b.eta β := by
  have c := pulse_soft b.huge_k β
  let f := fun p q => gap (scale (pulse (engineK e) β) (b.N (p+1) q)) (b.N p q)
  have corner i j : f i j = gap (scale (pulse (engineK e) β) (b.N (i+1) j)) (b.N i (j+1)) := by
    dsimp only [f]
    rw [← (m.block i j).inf,inf_comm,gap_inf_right_eq (c.le _)]
  have move j : f p j = f p (j+1) := by
    rw [corner]
    dsimp only [f]
    rw [← (m.block p j).sup,scale_sup c.ne,gap_sup_left_eq (c.le _)]
  have under : β < 1 := h.limited.lt_of_st_lt Limited.one (by simpa using h.upper)
  have price : |engineK e ^ β| ≤ engineK e := by
    rw [abs_of_pos (rpow_pos_of_pos b.huge_k.pos _)]
    exact (rpow_le_rpow_of_exponent_le b.huge_k.one_le under.le).trans_eq (rpow_one _)
  change f p q = f 0 0
  rw [along _ move q (1-(p+1)),corner,corner, show 1-(p+1)+1 = 1-p by omega]
  exact m.toMid.neighbor p _ price

theorem eta_y {β} (h : Listen β) (p q : ℤ) :
    gap (scale (pulse (engineK e) β) (b.node (p,q+1))) (b.node (p,q)) = b.eta β := by
  rw [← gap_conj,conj_scale (pulse_ne _ _),m.turn_node,m.turn_node]
  exact m.eta_x h q p

end Base.Subgrid

def Base.Mute [M : World] [Arith M] [BandRules M] {e : ★ Engine} (b : Base e) : Prop :=
  ∀ {z : ★ ℂ}, z ≠ 0 → cnorm z ≤ sExp (-((rate + 2 : ★ ℝ) * engineK e)) →
    ∀ i j, scale z (b.node i) ≤ b.node j

theorem finale : ∀ᵂ M, ∀ [BandRules M] {e} (b : Base e), b.Subgrid → b.Mute →
    ∃ m : Full e, m.W = b.W := by
  eventually M =>
  intro _ e b g hush
  refine ⟨{
    toGridFrame := b.toGridFrame
    marker := ?_
    node_inf := fun i j => (g.exact_cell i j).1.symm
    node_sup := fun i j => (g.exact_cell i j).2.symm
    ht_node := g.weight
    conj_node := g.turn_node
    focused_node := g.focus
    exp_small := hush
    eta_lo := g.eta_lo
    eta_x := g.eta_x
    eta_y := g.eta_y
  },rfl⟩
  exact ‡marker b _ (g.z_eq ▸ b.rep 0 0)

end OAI.AlgebraicGeometry.ZilberPink.Grid.GridRefinement
