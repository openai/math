module

public import OAI.NumberTheory.BSD.C07.Melt.Rank.Marks
public import OAI.NumberTheory.BSD.C07.Trial.Rig
public import OAI.NumberTheory.BSD.C07.Pair.Plus.Width
import OAI.NumberTheory.BSD.AG.Widths.Scale
import OAI.NumberTheory.BSD.AG.Widths.Cross

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxSynthPendingDepth 2

open OAI.NumberTheory.RankCircuits.EC (Geo)

namespace OAI.NumberTheory.BSD.C07.Trial

def Dial.hotCQ (d : Dial) := (1 + 2*δ) * d.cq

lemma rig_infl_pos : 0 < 1 + 2*δ := add_pos one_pos (mul_pos (by decide) δ_pos)

lemma Dial.hotCQ_pos (d : Dial) : 0 < d.hotCQ := mul_pos rig_infl_pos d.cq_pos

namespace Rig

open scoped ComplexOrder
open Rank

variable (r : Rig)

lemma diag_rat (a c : ℚ) : r.diag a c = r.y.w a + r.z.w c := by
  rw [diag, Rat.cast_smul_eq_qsmul, Rat.cast_smul_eq_qsmul]; rfl

lemma tip_rat (x y : ℚ) : r.tip x y = r.u.w x + r.v.w y := by
  rw [tip, Rat.cast_smul_eq_qsmul, Rat.cast_smul_eq_qsmul]; rfl

lemma shaft_rat : r.shaft = r.u.w 1 + r.v.w 1 := by
  rw [shaft_eq, Axis.w_one, Axis.w_one]

lemma valid_diag (a c : ℚ) : GoodWidthIn r.base (r.diag a c) := by
  rw [diag_rat]
  exact .add (.w r.y_mem r.div_y) (.w r.z_mem r.div_z)

lemma valid_tip (x y : ℚ) : GoodWidthIn r.probe (r.tip x y) := by
  rw [tip_rat]
  exact .add (.w r.u_mem r.div_u) (.w r.v_mem r.div_v)

lemma valid_shaft : GoodWidthIn r.probe r.shaft := by
  rw [shaft_rat]
  exact .add (.w r.u_mem r.div_u) (.w r.v_mem r.div_v)

variable (d : Dial)

def start : Width := r.diag d.a d.c + r.shaft

def read (σ : Bool) : Width := r.diag d.a d.c + r.step d σ

lemma valid_start : GoodWidthIn r.scope (r.start d) :=
  .add ((r.valid_diag d.aq d.cq).mono r.base_subset) (r.valid_shaft.mono r.probe_subset)

lemma pd_start : (r.start d).PD r.scope := by
  rw [start, Dial.a, Dial.c, diag_rat, shaft_rat]
  apply FMat.PD.add_union
  · rw [base, ← Finset.singleton_union]
    exact (Axis.w_pd.mpr d.aq_pos).add_union (Axis.w_pd.mpr d.cq_pos)
  · rw [probe, ← Finset.singleton_union]
    exact (Axis.w_pd.mpr one_pos).add_union (Axis.w_pd.mpr one_pos)

/-! ### Rays -/

open FMat (outer)

lemma rayY_rat (σ : Bool) :
    r.rayY d σ = δ • outer (d.r • r.y.row - qsign σ • r.v.row) := by
  simp only [rayY, ← cast_qsign, Rat.cast_smul_eq_qsmul]

lemma rayZ_rat (σ : Bool) :
    r.rayZ d σ = δ • outer (d.s • r.z.row + qsign σ • r.u.row) := by
  simp only [rayZ, ← cast_qsign, Rat.cast_smul_eq_qsmul]

private lemma para (i j : Axis) (t : ℚ) :
    δ • outer (t • i.row + j.row) + δ • outer (t • i.row - j.row) =
      (2 * δ) • (i.w (t ^ 2) + j.w 1) := by
  rw [outer_add, outer_sub, FMat.outer_smul_of_trivial, smul_add, smul_sub,
    two_mul, add_smul, j.w_one]
  rw [sub_eq_add_neg, add_add_add_comm, add_neg_cancel, add_zero]
  rfl

lemma rayY_pair (σ : Bool) :
    r.rayY d σ + r.rayY d (!σ) = (2 * δ) • (r.y.w d.aq + r.v.w 1) := by
  rw [rayY_rat, rayY_rat]
  cases σ
  · simp only [Bool.not_false, qsign_false, qsign_true, neg_smul, one_smul, sub_neg_eq_add]
    exact para ..
  · rw [add_comm]
    simp only [Bool.not_true, qsign_false, qsign_true, neg_smul, one_smul, sub_neg_eq_add]
    exact para ..

lemma rayZ_pair :
    r.rayZ d true + r.rayZ d false = (2 * δ) • (r.z.w d.cq + r.u.w 1) := by
  rw [rayZ_rat, rayZ_rat, qsign_true, qsign_false, neg_smul, one_smul, ← sub_eq_add_neg]
  exact para ..

def spout (σ ρ : Bool) : Spout := ⟨r.rayY d σ, r.rayZ d ρ⟩

def pour (σ : Bool) : Pour := ⟨r.spout d σ true, r.spout d (!σ) false⟩

lemma read_eq (σ : Bool) : r.read d σ = r.start d + (r.pour d σ).front.inc :=
  (add_assoc ..).symm

lemma pour_inc (σ : Bool) : (r.pour d σ).inc = (2 * δ) • r.start d := by
  change (r.rayY d σ + r.rayZ d true) + (r.rayY d (!σ) + r.rayZ d false) = _
  rw [add_add_add_comm, rayY_pair, rayZ_pair, ← smul_add, start, Dial.a, Dial.c, diag_rat,
    shaft_rat, add_add_add_comm, add_comm (r.v.w 1)]

private lemma spout_valid [MarkAPI] (E : Geo) (σ ρ : Bool) :
    (r.spout d σ ρ).Valid E r.scope := by
  have hy : GoodRowIn r.scope .E (d.r • r.y.row - qsign σ • r.v.row) :=
    ((r.good_y.mono r.base_subset).qsmul _).sub ((r.good_v.mono r.probe_subset).qsmul _)
  have hz : GoodRowIn r.scope .E (d.s • r.z.row + qsign ρ • r.u.row) :=
    ((r.good_z.mono r.base_subset).qsmul _).add ((r.good_u.mono r.probe_subset).qsmul _)
  have up {x : MarkRow} (hx : GoodRowIn r.scope .E x) : Up r.scope (δ • outer x) := by
    refine ⟨hx.outer.qsmul r.uniform_scope.2 _, ?_⟩
    rw [← Rat.cast_smul_eq_qsmul ℝ]
    exact smul_nonneg (Rat.cast_nonneg.mpr δ_pos.le) (FMat.outer_nonneg _)
  rw [spout, rayY_rat, rayZ_rat]
  exact ⟨up hy, up hz, pen_spec E hy.1 δ_pos, pen_spec E hz.1 δ_pos⟩

/-! ### Low and high diagonals -/

def halfB : Width := r.diag (↑(d.aq / 2) : ℝ) (↑(d.cq / 2) : ℝ)
def halfP : Width := r.tip (↑(1/2 : ℚ) : ℝ) (↑(1/2 : ℚ) : ℝ)
def half : Width := r.halfB d + r.halfP

def highB : Width := r.diag (↑((1+2*δ)*d.aq) : ℝ) d.hotCQ
def highP : Width := r.tip (↑(1+2*δ) : ℝ) (↑(1+2*δ) : ℝ)
def high : Width := r.highB d + r.highP

lemma valid_halfB : GoodWidthIn r.base (r.halfB d) := r.valid_diag _ _
lemma valid_halfP : GoodWidthIn r.probe r.halfP := r.valid_tip _ _
lemma valid_highB : GoodWidthIn r.base (r.highB d) := r.valid_diag _ _
lemma valid_highP : GoodWidthIn r.probe r.highP := r.valid_tip _ _

private lemma diag_scale (x : ℚ) :
    x • r.start d =
      r.diag (↑(x * d.aq) : ℝ) (↑(x * d.cq) : ℝ) + r.tip x x := by
  rw [start, Dial.a, Dial.c, diag_rat, shaft_rat, diag_rat, tip_rat, smul_add, smul_add,
    smul_add, ← Axis.w_mul, ← Axis.w_mul, ← Axis.w_mul, ← Axis.w_mul, mul_one]

lemma half_scale : r.half d = (1/2 : ℚ) • r.start d := by
  rw [half, halfB, halfP, diag_scale, one_div_mul_eq_div, one_div_mul_eq_div]

lemma high_scale : r.high d = (1+2*δ) • r.start d :=
  (r.diag_scale d _).symm

lemma loaded [MarkAPI] (E : Geo) (σ : Bool) :
    (r.pour d σ).Ready E r.scope (r.half d) (r.start d) (r.read d σ) (r.high d) :=
  Pour.ready (r.spout_valid d E _ _) (r.spout_valid d E _ _)
    (r.valid_start d) (r.pd_start d) (r.pour_inc d σ) (by norm_num [δ])
    (r.half_scale d) (r.read_eq d σ) (r.high_scale d)

def inkY : Width := r.y.w ((1+2*δ)*d.aq - d.aq)
def inkZ : Width := r.z.w (d.hotCQ - d.cq)
def inkP : Width := r.highP - r.shaft

lemma inkB : r.inkY d + r.inkZ d = r.highB d - r.diag d.a d.c := by
  rw [inkY, inkZ, Axis.w_sub, Axis.w_sub, highB, diag_rat, Dial.a, Dial.c, diag_rat,
    add_sub_add_comm]

lemma ink_all : r.inkY d + r.inkZ d + r.inkP = r.high d - r.start d := by
  rw [inkB, inkP, high, start, add_sub_add_comm]

lemma valid_inkY : GoodWidthIn {r.y} (r.inkY d) := .w (by simp) r.div_y
lemma valid_inkZ : GoodWidthIn {r.z} (r.inkZ d) := .w (by simp) r.div_z
lemma valid_inkP : GoodWidthIn r.probe r.inkP := r.valid_highP.sub r.valid_shaft

variable (E : Geo)

def paper (σ : Bool) (α β : Index₂) : List Slip :=
  slips E (r.inkY d) (r.inkZ d) r.inkP ((r.pour d σ).ink E α β)

lemma paper_spec [MarkAPI] (σ : Bool) (α β : Index₂) :
    Ink E (r.inkY d) (r.inkZ d) r.inkP ((r.pour d σ).ink E α β) (r.paper d E σ α β) := by
  refine slips_spec (r.valid_inkY d) (r.valid_inkZ d) r.valid_inkP (by simp) ?_ ?_
  · rw [Finset.singleton_union]
    exact r.disj
  · have ready := r.loaded d E σ
    rw [ink_all, ready.sub]
    exact ready.mem α β

end Rig

end OAI.NumberTheory.BSD.C07.Trial
