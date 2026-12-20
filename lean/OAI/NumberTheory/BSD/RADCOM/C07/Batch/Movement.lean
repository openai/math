module
public import OAI.NumberTheory.BSD.RADCOM.C07.Batch.Extern
public import OAI.NumberTheory.BSD.RADCOM.C07.A.Loom.Theory
import OAI.NumberTheory.BSD.RADCOM.C03.Coh.Tensor
import OAI.NumberTheory.BSD.RADCOM.Cat.Length.Product
import OAI.NumberTheory.BSD.RADCOM.Pencil.Wall.WallPD
import OAI.NumberTheory.BSD.RADCOM.HMat.Det

/-!
# The trial clocks and loom

-/

@[expose] public section
noncomputable section
set_option autoImplicit false
namespace OAI.NumberTheory.BSD.RADCOM.Trials

open Sheet Pen Cones Eul

variable {T : Tower} {W : Coh} [W.Coords] {P : GoodSet} [W.RRegular P]
open OAI.NumberTheory.HeckeWeil.AR
set_option linter.unusedSectionVars false

abbrev Arena.shape (L : Arena T W P) (D : Finset Draw) :=
  Shape.diag L.v.y (legs D) L.A (scan D)

theorem grid_disj {L : Type*} [Lattice L] {g : Grid L} {B b b' : Box} (h : g.Basic B)
    (hb : b ≤ B) (hb' : b' ≤ B) (hd : b.band.Disj b'.band) :
    g.box b ⊔ g.box b' = g.hi := by
  refine le_antisymm (sup_le (h.bound hb).2 (h.bound hb').2) ?_
  have aux {b b' : Box} (hb : b ≤ B) (hb' : b' ≤ B) (hd : b.hi ≤ b'.lo) :
      g.hi ≤ g.box b ⊔ g.box b' := by
    have h1 := hb.1.1.trans_lt b.lo_lt_hi
    have h2 := hd.trans_lt (b'.lo_lt_hi.trans_le hb'.1.2)
    let l : Box := ⟨⟨_,_,h1,(sub_le_sub_right h2.le B.lo).trans B.small⟩,_,B.h_nonneg⟩
    let r : Box := ⟨⟨_,_,h2,(sub_le_sub_left h1.le B.hi).trans B.small⟩,_,B.h_nonneg⟩
    have bin : B.Bin l r := ⟨⟨rfl,rfl,rfl⟩,rfl,rfl⟩
    rw [← h.split_sup le_rfl bin]
    exact sup_le_sup (h.anti ⟨⟨hb.1.1,le_rfl⟩,hb.2⟩ bin.left)
      (h.anti ⟨⟨hd,hb'.1.2⟩,hb'.2⟩ bin.right)
  exact hd.elim (aux hb hb') fun hg => sup_comm (g.box b') (g.box b) ▸ (aux hb' hb hg)

namespace Arena
variable (L : Arena T W P)

theorem rf : (L.v.q.rf L.A).IsRF P := W.isRF _

theorem slot_bundle : W.Bundle L.slot := L.rf.bundle_S _ _

theorem slot_rank : W.r L.slot = L.ρ * L.B.mass := L.rf.rank_S _ _

end Arena

namespace Kit
variable {k : Kit T W P} {L : Arena T W P} {D : Finset Draw}

namespace Active
variable (h : k.Active L D)
include h

theorem compat : Compatible D := h.plays.compatible

theorem dp : L.A.DP L.v.y := h.plays.dp

theorem rho : L.ρ = (L.A.restr L.v.y).detP := by
  change (W.rf _).ρ = _
  rw [W.rho_rf, h.ready.full.wall.rk h.dp.wallPD.valid]
  exact one_mul _

theorem rho_pos : 0 < L.ρ :=
  h.rho ▸ HMat.detP_pos.mpr h.dp.pd.restr

theorem loom [W.TorComplete] [LoomTheory] :
    (L.desk D).Law P (L.shape D) (batchPair D) :=
  LoomTheory.law _ _ h.ready.full k.good (fun _ => color_leg) h.dp (scan_dp D)
    h.plays.batchPair_valid (batchPair_signed D)

theorem net_law [W.TorComplete] [LoomTheory] :
    (L.net D).Law L.B (L.shape D) len (L.desk D).mult (batchPair D) :=
  h.loom.generic _ _

end Active

variable [T.CoreBridge]

section
variable (k L D)

theorem mult_passive : k.mult L D = (L.desk D).mult * W.r (k.passive D) := by
  change L.ρ * W.r (litSeat T W D * _) = _
  rw [W.r_mul, ← mul_assoc]
  rfl

theorem host_passive : k.host L D = (L.desk D).obj L.B L.w * k.passive D :=
  (mul_assoc _ _ _).symm

theorem ghost_full :
    (k.ghost L D).full = (L.net D).hi * (W.η.ob (k.passive D)).full := by
  change (W.η.ob (k.host L D)).full = _
  rw [k.host_passive, W.η.ob_mulT, Ob.full_mul]
  rfl

theorem clock (b) :
    k.engine.clock L D b = (L.net D).box b * (W.η.ob (k.passive D)).full := by
  change L.clk b * (W.η.ob (litSeat T W D * _)).full = _
  rw [W.η.ob_mulT, Ob.full_mul, ← mul_assoc]
  rfl

end

namespace Active
variable [W.Scaled] [Coh.HorizontalAPI]
variable (h : k.Active L D)
include h

theorem bundle : W.Bundle (k.host L D) :=
  L.slot_bundle.mul (k.ext_neutral h.compat).bundle

variable [T.Laws]

theorem mult_pos : 0 < k.mult L D := mul_pos h.rho_pos (k.ext_pos h.compat)

theorem timed [W.TorComplete] [LoomTheory] : k.engine.Timed L D where
  bundle := h.bundle
  pos := h.mult_pos
  rank := by
    change W.r (L.slot * _) = L.ρ * W.r (k.ext D) * L.B.mass
    rw [W.r_mul, L.slot_rank]
    exact mul_right_comm _ _ _
  clock_mass {b} hb := by
    refine (div_eq_iff h.mult_pos.ne').mpr ?_
    have hn : (L.net D).hi ≤ (W.η.ob ((L.desk D).obj L.B L.w)).full := le_rfl
    rw [← Ob.len_full, k.ghost_full, k.clock, Cut.len_mul hn le_rfl,
      Cut.len_mul ((h.net_law.grid.bound hb).2.trans hn) le_rfl,
      ← sub_mul, h.net_law.mass.mass hb, Ob.len_full, k.mult_passive,
      mul_comm (L.desk D).mult b.mass, mul_assoc]
    rfl
  clock_le hb hb' := by
    rw [k.clock, k.clock, ← sup_eq_right, ← Cut.sup_mul_cut,
      sup_eq_right.mpr (h.net_law.grid.anti hb hb')]
  clock_disj hb hb' hd := by
    rw [k.clock, k.clock, ← Cut.sup_mul_cut, grid_disj h.net_law.grid hb hb' hd, k.ghost_full]

end Active
end Kit
end OAI.NumberTheory.BSD.RADCOM.Trials
