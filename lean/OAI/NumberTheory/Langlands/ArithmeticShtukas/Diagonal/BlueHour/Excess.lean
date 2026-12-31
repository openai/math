module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Diagonal.BlueHour
public import OAI.NumberTheory.Langlands.Reach
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Diagonal.BlueHour.Sail
import OAI.NumberTheory.Langlands.Length.LengthBasic
import OAI.NumberTheory.Langlands.Length.H

/-!
# A near-optimal period bounds the grade excess
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Diagonal.BlueHour

open Filter
open scoped Ac Topology

variable {A : Cloud} {L X Y : A.N} {t d : ℝ}

local notation "I" => tUnit A.N
local notation "ℓ" => len A.C
local notation "cf" f:max => A.W.coeff f t
local notation "act" => A.R.active

private theorem loss (g : A.W.Mat X Y) (hd : 0 ≤ d) (ht : d ≤ t)
    (delay : A.W.Delay g d) {r : ℝ} (cost : (t-d) * A.W.rank X - r ≤ A.W.crk t g)
    (x : Sb (A.W.eval t X)) :
    (ℓ).sb x - (ℓ).sb (x ⊓ Depths.D (t-d) _) ≤
      (ℓ).sb ((cf g).push x) + r := by
  have := A.W.balanced
  rw [← A.W.K_eval]
  let z := Depths.K d (A.W.eval t X)
  have loss : (ℓ).sb (cf g).ker ≤ (ℓ).sb z + r := by
    have ker := (ℓ).ker_add_rk (cf g)
    rw [A.W.len_eval, max_eq_left (hd.trans ht)] at ker
    unfold z
    rw [(ℓ).sb_K, A.W.h_eval, min_eq_left ht, max_eq_left hd]
    unfold Wires.crk at cost
    linarith only [ker,cost]
  have zero : (cf g).push z = ⊥ :=
    le_bot_iff.mp (Mor.push_le_iff.mpr (by rw [Mor.pull_bot]; exact delay.le_ker t))
  have p := (ℓ).sb_push_add (cf g) (x ⊔ z)
  rw [Mor.push_sup, zero, sup_bot_eq] at p
  linarith only [p, (ℓ).modular x z,
    ((ℓ).sb_mono (inf_le_right (a := x ⊔ z))).trans loss]

private abbrev un (X : A.N) := (A.W.wire.iso (tLUnit X)).symm

private theorem band (g : A.W.Mat X Y) : Band (un X) (un Y) g ((act).wl I g) :=
  Band.flip (i := (un X).symm) (j := (un Y).symm) ((act).wl_unit g).symm

variable (s : Span A L) (f : A.W.Mat (tUnit A.N) (tUnit A.N)) (h : A.W.Mat ((tUnit A.N) ⊗ₒ L) ((tUnit A.N) ⊗ₒ L))

private theorem flaw_eq (zero : cf h = 0) (k : ℕ) :
    s.flaw t f h k = (ℓ).sb
      ((cf ((un (s.V k)).hom ≫ₐ (act).wr f (s.V k))).push (s.grade t k)) := by
  unfold Span.flaw
  dsimp only
  have sub (a b : A.W.Mat (I ⊗ₒ L) (I ⊗ₒ s.V k)) : cf (a-b) = cf a - cf b :=
    (A.W.win t).map_sub _ _
  rw [sub, A.W.coeff_seq, zero, Mor.zero_seq, zero_sub, Mor.neg_push,
    A.W.coeff_seq, A.W.coeff_seq, Mor.seq_push, Mor.seq_push]
  have x : s.onLeft t I (k+1) = blown (un L) (s.cut t (k+1)) :=
    ((band _).ker_coeff t).symm
  rw [x, ← (band _).push_coeff]
  rfl

theorem excess (zero : cf h = 0) (hd : 0 ≤ d) (ht : d ≤ t)
    (delay : A.W.Delay f d) {r} (cost : t-d-r ≤ A.W.crk t f) (k : ℕ) :
    s.excess t d k ≤ s.flaw t f h k + r * A.W.rank (s.V k) := by
  rw [flaw_eq _ _ _ zero]
  refine loss _ hd ht ?_ ?_ _
  · rw [Wires.Delay] at *
    rw [A.W.coeff_seq, A.R.coeff_wr, delay, Active.wr_zero, Mor.seq_zero]
  · rw [← sub_mul, Wires.crk, A.W.coeff_seq, (ℓ).rk_epic_seq, A.R.coeff_wr, A.R.rk_wr]
    · exact mul_le_mul_of_nonneg_right cost (A.W.rank_nonneg _)
    · exact ((A.W.win t).iso (un _)).hom_epic

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Diagonal.BlueHour
