module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Slots.Raise.Kernel
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Slots.Raise.Return
import OAI.NumberTheory.Langlands.Active.ActiveBasic
import Mathlib.Tactic.Linarith

/-! A two-shift return circuit. -/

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
variable {c q a b l : ℝ} {w : Wave D I}
variable {X Y Z : B.N} {n : ℕ}
local notation "ℓ" => Length.sb (len (Cloud.C E))

variable {d : ℝ}

/-- Transport origin radial exactness via an epi crossing. -/
lemma transport (hw : High w c) (e : Wave.Close .origin w q) (hq : c < q)
    (ha : 0 < a) (hl : a < l) (cap : d ≤ (q-c)*(l-a)) :
    (K (k.rad c w a l) d).range = (K (k.cut c .origin l a) d).ker := by
  obtain ⟨b,hb,hcap⟩ := pad hq l (d+c*a)
  have h0 := High.origin (D := D) (I := I) hw.pos
  have hl0 := ha.trans hl
  refine through_epi (u := K (k.rad c .origin a b) d) (k.cut_epic hw hl0 hb.le d) ?_ ?_
  · rw [← (E).W.coeff_seq, k.cut_cross hw h0 e.swap ha hl.le hb.le cap]
    exact k.rad_range hw.pos ha (hl.trans hb) d
  · rw [← (E).W.coeff_seq, ← (E).W.coeff_seq, ← (E).W.delay_sub_iff]
    exact (k.rad_cross h0 hw hq.le e ha.le hl0 hb.le).mono (by linarith)

theorem backward (hw : High w c) (e : Wave.Close .origin w q)
    (hq : c < q) (hd : 0 < d) (hb : 0 < b) (ha : b < a) (hl : a < l)
    (cap : d ≤ (q-c)*(a-b)) (cap' : d ≤ (q-c)*(l-a))
    (f : G.Expr n X Y) :
    (K (R (k.ins c w l (l+b)) (F Y)) d).Monic ∧
    ∃ Z, Z ≫ₐ K (R (k.ins c w l (l+b)) (F Y)) d =
        K (R (k.incl c b (l+b) ≫ₐ k.rad c w a (l+b)) (F Y)) d ∧
      let p := (Z ≫ₐ K (R (k.cut c .origin l a) (F Y)) d).pull (K (k.act c .origin a f) d).range
      (K (k.act c w b f) d).range ≤ p ∧ ℓ p ≤ b * G.pod.gauss c d f.eval := by
  have h0 := High.origin (D := D) (I := I) hw.pos
  have ha0 := hb.trans ha
  have hl0 := ha0.trans hl
  have lt : l < l+b := by linarith
  have at' := hl.trans lt
  have bt := ha.trans at'
  have cap'' : d ≤ (q-c)*(l+b-a) :=
    cap'.trans (mul_le_mul_of_nonneg_left (by linarith) (sub_nonneg.mpr hq.le))
  have ep (Z : (E).N) :
      K (R (k.cut c .origin (l+b) a) Z) d ≫ₐ K (R (k.cut c w a b) Z) d =
        K (R (k.cut c w (l+b) b) Z) d := by
    rw [← (E).W.coeff_seq, ← Active.wr_seq]
    exact coeff_shift (k.cut_cross h0 hw e hb ha.le at'.le cap) _
  have rt (Z : (E).N) :
      Return
        (K (R (k.ins c w l (l+b)) Z) d)
        (K (R (k.cut c .origin l a) Z) d)
        (K (R (k.cut c .origin (l+b) a) Z) d)
        (K (R (k.cut c w a b) Z) d)
        (K (R (k.rad c w a l) Z) d)
        (K (R (k.rad c w a (l+b)) Z) d) := by
    refine ⟨mono_shift (k.ins_monic hw hl0 lt d) Z,
      epi_shift (k.cut_epic h0 ha0 hl.le d) Z,
      epi_shift (k.cut_epic h0 ha0 at'.le d) Z,
      epi_shift (k.cut_epic hw hb ha.le d) Z, ?_,
      exact_shift (k.transport hw e hq ha0 hl cap') Z,
      exact_shift (k.transport hw e hq ha0 at' cap'') Z, ?_⟩
    · rw [ep]
      apply exact_shift
      rw [k.ins_range hw hl0 lt d, add_sub_cancel_left]
    · apply cfSquare
      rw [← Active.wr_seq, ← Active.wr_seq, k.ins_rad hw ha0.le hl0 lt]
  refine ⟨(rt _).V_mono, ?_⟩
  have sec :
      K (R (k.incl c b (l+b)) (F Y)) d ≫ₐ
        K (R (k.cut c .origin (l+b) a) (F Y)) d ≫ₐ K (R (k.cut c w a b) (F Y)) d =
      aid _ := by
    rw [ep, ← (E).W.coeff_seq, ← Active.wr_seq, k.incl_cut hw hb bt.le,
      Active.wr_aid, (E).W.coeff_aid]
  have p := k.cross_act h0 hw e hb ha.le cap f
  have q := k.cross_act hw h0 e.swap ha0 hl.le cap' f
  have z := k.cross_act hw h0 e.swap ha0 at'.le cap'' f
  rw [(E).W.coeff_seq, (E).W.coeff_seq] at p q z
  obtain ⟨z,hz,lo,len_eq⟩ :=
    (rt (F X)).read (rt (F Y)) sec
      (cfSquare d (k.ins_act hw hl0 lt f)) q z p
      (cfSquare d (k.rad_act hw ha0.le (hl0.trans lt) f))
  refine ⟨z, ?_, lo, ?_⟩
  · rw [Active.wr_seq, (E).W.coeff_seq, hz]
  · rw [len_eq, k.slot_len hb, max_eq_left hd.le, ← push]
    linarith only [k.cross_kernel h0 hw e hb ha.le cap f]

end Kit
end OAI.NumberTheory.Langlands.ArithmeticShtukas.Slots.Raise
