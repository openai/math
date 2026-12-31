module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Slots.Raise.Flag
import OAI.NumberTheory.Langlands.AbelSbBasic
import Mathlib.Tactic.Linarith

/-!
# Radial estimates

Preserving strength after radix (so integral after raising), and
quantifying reach of a negative-priced endomorphism.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Slots.Raise

open scoped Ac

variable {B : Cloud}
variable {X : B.N}

local notation "Δ" => B.W.Delay
local notation "K" => B.W.coeff

variable [B.Central]

lemma Flag.Controls.rad {T : ℝ → B.N} {F : Flag T} {a c : ℝ}
    {G : Gauge (T a)} (h : F.Controls c G) (r : ℝ)
    (u : ∀ l, B.W.Mat (T l) (T l))
    (cut : ∀ l, 0 < l → l ≤ a → F.C a l ≫ₐ u l = u a ≫ₐ F.C a l)
    (base : ∀ l, 0 < l → Δ (u l) (r - c*l))
    (grade : ∀ l b, 0 < b → b < l →
      ∃ v : B.W.Mat (T b) (T l), v ≫ₐ u l = u b ≫ₐ v ∧
        ∀ d, (K v d).range = (K (F.C l (l-b)) d).ker) :
    Raised G G (-r) (u a) (rise G G (-r) (u a)) := by
  apply rise_ok
  rw [← Mor.seq_assoc, h.iff]
  intro l hl ha
  rw [Mor.seq_assoc, ← cut l hl ha, sub_neg_eq_add, add_sub_assoc]
  apply h.high.test h.pos h.size _ (dL (base l hl) _)
  intro j hj hja
  rw [← Mor.seq_assoc]
  rcases le_or_gt l j with e|e
  · rw [F.mute hl e hja, Mor.zero_seq]
    exact dNil
  obtain ⟨v,hv,range⟩ := grade l (l-j) (by linarith) (by linarith)
  have late : Δ (v ≫ₐ u l) (r-c*l+c*j) := by
    rw [hv]
    exact (dR (base _ (sub_pos.mpr e)) _).mono (by linarith)
  rw [delay_seq, range, sub_sub_cancel] at late
  rw [delay_seq]
  refine le_trans ?_ late
  rw [← delay_seq, Mor.seq_assoc, F.trans hj e.le ha, F.off hj hja]
  exact dNil

lemma Raised.reaches {G : Gauge X} {t r : ℝ} (ht : 0 ≤ t) (hr : 0 ≤ r)
    {a f : B.W.Mat X X} (h : Raised G G (-r) a f)
    (e : B.W.Reaches a (r+t)) : B.W.Reaches f (t+G.k) := by
  have both := e.seq G.rg (add_nonneg hr ht) G.nonneg
  rw [add_assoc] at both
  have sc := B.W.period_scalar (r+(t+G.k)) X
  obtain ⟨k,hk⟩ := both.factor rfl
    ((sc.delay.range_le _).trans (both _))
  rw [raised_clear hr (le_refl 0) (neg_add_cancel r), B.W.scalar_zero, Mor.aid_seq] at h
  rw [← h, ← Mor.seq_assoc, ← B.W.scalar_seq, Mor.seq_assoc,
    B.W.scalar_add hr (add_nonneg ht G.nonneg)] at hk
  replace hk := (B.W.period_scalar r X).reaches.cancel hk
  intro d
  have m := (B.W.period_scalar (t+G.k) X).reaches d
  rw [← hk, ← Mor.seq_assoc, B.W.coeff_seq, Mor.range_seq] at m
  exact m.trans (Mor.push_le_range ..)

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Slots.Raise
