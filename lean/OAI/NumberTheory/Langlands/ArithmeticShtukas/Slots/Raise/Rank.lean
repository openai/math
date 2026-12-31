module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Slots.Raise.Spans
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Slots.Raise.Gauge
import Mathlib.Tactic.Linarith

/-! Through-rank estimates. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Slots.Raise

open scoped Ac

variable {B : Cloud}
variable {X Y Z : B.N}

local notation "K" => B.W.coeff
local notation "rk" => B.W.crk
local notation "ρ" => B.W.rank
local notation "ℓ" => Length.sb (len B.C)

lemma crk_pre (f : B.W.Mat X Y) (g : B.W.Mat Y Z) (d : ℝ) :
    rk d (f ≫ₐ g) ≤ rk d g := by
  rw [Wires.crk, B.W.coeff_seq]
  exact (len _).rk_seq_le_right ..

lemma crk_post (f : B.W.Mat X Y) (g : B.W.Mat Y Z) (d : ℝ) :
    rk d (f ≫ₐ g) ≤ rk d f := by
  rw [Wires.crk, B.W.coeff_seq]
  exact (len _).rk_seq_le_left ..

lemma crk_add (f g : B.W.Mat X Y) (d : ℝ) :
    rk d (f+g) ≤ rk d f + rk d g := by
  rw [Wires.crk, B.W.coeff_add]
  exact (len _).rk_add_le ..

lemma crk_zero (d : ℝ) : rk d (0 : B.W.Mat X Y) = 0 := by
  rw [Wires.crk, B.W.coeff_zero, Length.rk_zero]

lemma crk_nonpos (f : B.W.Mat X Y) {d : ℝ} (hd : d ≤ 0) : rk d f = 0 := by
  have e : K f d = 0 := Wires.delay_nonpos hd
  rw [Wires.crk, e, Length.rk_zero]

lemma crk_reach {f : B.W.Mat X Y} {t} (ht : 0 ≤ t) (h : B.W.Reaches f t) (d : ℝ) :
    (max d 0 - t) * ρ Y ≤ rk d f := by
  rcases le_total t d with e|e
  · rw [← max_eq_left ht, ← h.crk_sub e]
    exact sub_le_self _ (B.W.crk_nonneg ..)
  · exact (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (max_le e ht))
      (B.W.rank_nonneg _)).trans (B.W.crk_nonneg ..)

variable [B.Central]

lemma Gauge.ker_h (G : Gauge X) (d : ℝ) : ℓ (K G.h d).ker ≤ G.k * ρ X := by
  have e := (len _).ker_add_rk (K G.h d)
  rw [← Wires.crk, B.W.len_eval] at e
  linarith [crk_reach G.nonneg G.rh d]

lemma Raised.crk {G : Gauge X} {H : Gauge Y} {a f : B.W.Mat X Y}
    (h : Raised G H 0 a f) (d : ℝ) :
    rk d f ≤ rk d a + G.k * ρ X := by
  have e := (len _).le_rk_seq_add (K G.g d) (K f d)
  rw [← B.W.coeff_seq, raised_zero.mp h, ← Wires.crk, ← Wires.crk, ← Wires.crk,
    B.W.len_eval] at e
  linarith [crk_post a H.g d, crk_reach G.nonneg G.rg d]

lemma Raised.unraise {G : Gauge X} {H : Gauge Y} {a f : B.W.Mat X Y}
    (h : Raised G H 0 a f) (e : G.k = H.k) : f ≫ₐ H.h = G.h ≫ₐ a := by
  apply G.rg.cancel
  rw [← Mor.seq_assoc, raised_zero.mp h, Mor.seq_assoc, H.gh, ← Mor.seq_assoc,
    G.gh, e, B.W.scalar_seq]

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Slots.Raise
