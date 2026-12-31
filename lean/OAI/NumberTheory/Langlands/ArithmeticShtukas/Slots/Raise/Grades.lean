module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Slots.Raise.Act
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Slots.Raise.Rank
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Slots.Raise.Rates
import Mathlib.Tactic.Linarith

/-! On each grade, the small-slot action again, including radix. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Slots.Raise

open scoped Ac

open Filter Topology
variable [Serre.Available.{0}] [Brew]
variable {I : Type} {U : UFrame I} {B : Cloud}
local notation "E" => U.brew (fun _ => B)
local notation "K" => Wires.coeff (Cloud.W E)
local notation "R" => Active.wr (Wires.Running.active (Cloud.R E))
local notation "F" => U.bconst B
variable {D : DiskChart} {G : Pod.Gens B D} {S : Seed U G}

namespace Kit
variable [B.Central] (k : Kit S)
variable {c a b s : ℝ} {w : Wave D I}
variable {X Y Z : B.N} {n : ℕ}
local notation "rk" => Wires.crk (Cloud.W E)
local notation "ℓ" => Length.sb (len (Cloud.C E))

lemma grade_range (hw : High w c) (hb : 0 < b) (ha : b < a) (d : ℝ) :
    (K (k.ins c w (a-b) a) d).range = (K (k.cut c w a b) d).ker := by
  rw [k.ins_range hw (sub_pos.mpr ha) (by linarith : a-b < a) d, sub_sub_cancel]

omit [B.Central] in
lemma cfSquare {X Y Z W : (E).N}
    {p : (E).W.Mat X Y} {g : (E).W.Mat Y Z}
    {f : (E).W.Mat X W} {p' : (E).W.Mat W Z}
    (d : ℝ) (h : p ≫ₐ g = f ≫ₐ p') :
    K p d ≫ₐ K g d = K f d ≫ₐ K p' d := by
  rw [← (E).W.coeff_seq, h, (E).W.coeff_seq]

lemma adds_rad (hw : High w c) (hs : 0 ≤ s) (d : ℝ) :
    Adds (fun a => rk d (k.rad c w s a)) := by
  intro b a hb ha
  have ht := sub_pos.mpr ha
  have e : a-b < a := by linarith
  exact grade_le (k.cut_epic hw hb ha.le d) (k.grade_range hw hb ha d)
    (k.ins_monic hw ht e d) (cfSquare d (k.ins_rad hw hs ht e))
    (cfSquare d (k.cut_rad hw hs hb ha.le))

lemma adds_act (hw : High w c) (f : G.Expr n X Y) (d : ℝ) :
    Adds (fun a => rk d (k.act c w a f)) := by
  intro b a hb ha
  have ht := sub_pos.mpr ha
  have e : a-b < a := by linarith
  exact grade_le (epi_shift (k.cut_epic hw hb ha.le d) _)
    (exact_shift (k.grade_range hw hb ha d) _)
    (mono_shift (k.ins_monic hw ht e d) _)
    (cfSquare d (k.ins_act hw ht e f))
    (cfSquare d (k.cut_act hw hb ha.le f))

lemma act_inc (hw : High w c) (hb : 0 < b) (ha : b < a) (f : G.Expr n X Y) (d : ℝ) :
    rk d (k.act c w a f) - rk d (k.act c w (a-b) f) =
      len (E).C ((E).W.eval d (S.T b ⊗ₒ F X)) -
      ℓ ((K (R (k.cut c w a b) (F X)) d).push (K (k.act c w a f) d).ker) := by
  have ht := sub_pos.mpr ha
  have e : a-b < a := by linarith
  exact increment (epi_shift (k.cut_epic hw hb ha.le d) _)
    (exact_shift (k.grade_range hw hb ha d) _)
    (mono_shift (k.ins_monic hw ht e d) _)
    (cfSquare d (k.ins_act hw ht e f))

/-- Radix reaches the edge of every slot at exact positive valuation slope. -/
lemma rad_full {z : D.Pt} (hc : 0 < c) (hz : D.val z = c)
    (hs : 0 ≤ s) (ha : 0 < a) (d : ℝ) :
    (K (k.rad c (.fixed z) s a) d).Epic := by
  rw [(len_faithful _).epic_iff]
  refine ((len _).rk_le_tgt _).antisymm ?_
  rw [(E).W.len_eval, k.rank ha, mul_comm, ← Wires.crk]
  apply (k.adds_rad (.fixed hc hz.ge) hs d).extend ha
  intro ε he
  have pos := mul_pos (show (0:ℝ)<2 by linarith) hc
  filter_upwards [Ioo_mem_nhdsGT (div_pos he pos)] with b hb
  have e := crk_reach (mul_pos pos hb.1).le (k.rad_reach hc hz hs hb.1) d
  rw [k.rank hb.1, mul_comm _ b] at e
  exact (mul_le_mul_of_nonneg_left (by
    linarith only [(lt_div_iff₀ pos).mp hb.2] :
      max d 0 - ε ≤ max d 0 - 2*c*b) hb.1.le).trans e

end Kit
end OAI.NumberTheory.Langlands.ArithmeticShtukas.Slots.Raise
