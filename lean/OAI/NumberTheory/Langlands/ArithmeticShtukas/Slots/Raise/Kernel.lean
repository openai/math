module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Slots.Raise.Gauss
import Mathlib.Tactic.Linarith

/-! Pushing word kernels. -/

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
variable {c q a b l : ℝ} {w w' : Wave D I}
variable {X Y : B.N} {n : ℕ}
local notation "rk" => Wires.crk (Cloud.W E)
local notation "ℓ" => Length.sb (len (Cloud.C E))

variable {d : ℝ}

def push (c : ℝ) (w v : Wave D I) (a b d : ℝ) (f : G.Expr n X Y) :=
  ℓ ((K (R (k.cut c v a b) (F X)) d).push (K (k.act c w a f) d).ker)

private lemma push_smaller {u : Wave D I} {l : ℝ} (f : G.Expr n X Y)
    (e : K (k.cut c w l a ≫ₐ k.cut c w' a b) d = K (k.cut c w' l b) d)
    (comm : K (R (k.cut c w l a) (F X) ≫ₐ k.act c w a f) d =
      K (k.act c u l f ≫ₐ R (k.cut c w l a) (F Y)) d) :
    k.push c u w' l b d f ≤ k.push c w w' a b d f := by
  rw [(E).W.coeff_seq, (E).W.coeff_seq] at comm
  unfold push
  rw [← coeff_shift e, Active.wr_seq, (E).W.coeff_seq, Mor.seq_push]
  exact (len _).sb_mono (Mor.push_mono _ (cut_push comm))

include k in
lemma slot_len (ha : 0 < a) (X : B.N) (d : ℝ) :
    len (E).C ((E).W.eval d (S.T a ⊗ₒ F X)) = max d 0 * (a * B.W.rank X) := by
  rw [(E).W.len_eval, (E).R.rank_tensor, k.rank ha, rank_F]

theorem cut_kernel (hw : High w c) (hb : 0 < b) (ha : b ≤ a) (d : ℝ) (f : G.Expr n X Y) :
    b * (d * B.W.rank X - G.pod.gauss c d f.eval) ≤ k.push c w w a b d f := by
  have ha0 := hb.trans_le ha
  have lo : b * (d * B.W.rank X) - k.push c w w a b d f ≤ b * G.pod.gauss c d f.eval := by
    apply telescope (a := a) hb.le (fun x => rk d (k.act c w x f))
      (fun _ hx => k.upper hw (ha0.trans_le hx) f d)
    intro x hx
    have hl : a ≤ x+b := by linarith
    have e := k.act_inc hw hb (show b < x+b by linarith) f d
    rw [add_sub_cancel_right, k.slot_len hb, ← push] at e
    rw [e]
    refine sub_le_sub ?_ (k.push_smaller f
      (by rw [k.cut_cut hw hb ha hl]) (by rw [k.cut_act hw ha0 hl]))
    rw [← mul_assoc, mul_comm b d, mul_assoc]
    exact mul_le_mul_of_nonneg_right (le_max_left ..)
      (mul_nonneg hb.le (B.W.rank_nonneg X))
  linarith

omit [Serre.Available] [Brew] in
lemma pad {q c : ℝ} (hq : c < q) (a d : ℝ) : ∃ l, a < l ∧ d ≤ (q-c)*(l-a) := by
  obtain ⟨x,e⟩ := exists_gt (max 0 (d/(q-c)))
  rw [max_lt_iff, div_lt_iff₀ (sub_pos.mpr hq)] at e
  exact ⟨a+x, by linarith, by linarith⟩

theorem cross_kernel (hw : High w c) (hv : High w' c) (e : w.Close w' q)
    (hb : 0 < b) (ha : b ≤ a) (cap : d ≤ (q-c)*(a-b)) (f : G.Expr n X Y) :
    b * (d * B.W.rank X - G.pod.gauss c d f.eval) ≤ k.push c w w' a b d f := by
  -- Enough space to cross back first.
  obtain ⟨l,hl,cap'⟩ : ∃ l, a ≤ l ∧ d ≤ (q-c)*(l-a) := by
    -- repeat the capacity once
    exact ⟨a+(a-b), by linarith, by rwa [add_sub_cancel_left]⟩
  exact (k.cut_kernel hv hb (ha.trans hl) d f).trans
    (k.push_smaller f (k.cut_cross hw hv e hb ha hl cap)
      (k.cross_act hv hw e.swap (hb.trans_le ha) hl cap' f))

end Kit
end OAI.NumberTheory.Langlands.ArithmeticShtukas.Slots.Raise
