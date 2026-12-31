module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Compiler.Stock.Branch.Twig

/-!
# Planting a binomial tree: inputs and size bounds
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.BlochKato.TP.Compiler.Stock
open Binomial MPoly

lemma env_arch {ι : Type} {x y : ℝ} (read : ι → Axis ℕ)
    (hx : x ≤ y) (hy : 0 ≤ y) :
    env read (arch x) ≤ pad y := by
  intro i
  change envelope _ _ _ _ ≤ _
  unfold envelope
  cases read i with
  | main => exact ⟨hx,hy⟩
  | _ => exact ⟨hy,hy⟩

variable {g : Speed}

lemma Speed.log_n (g : Speed) : Real.log g.n + 1 ≤ g.H := by
  unfold Speed.H
  apply add_le_add_left
  rw [← Real.exp_le_exp, Real.exp_log g.n_pos']
  exact g.n_le'.trans (Branch.two_exp _)

variable {ι R : Type} [CommRing R] {B : Bench g ι R}

/-- A pair of operands about to undergo an addition tree.
Use common rates for operand tokens. -/
structure Plant (B : Bench g ι R) where
  l : Film
  r : Film
  il : Integral l
  ir : Integral r
  X : Label
  raw_l : rawCost l ≤ X
  raw_r : rawCost r ≤ X
  size : env B.read X ≤ pad g.H
  F : ℝ
  deg : 0 ≤ F

namespace Plant

variable (p : Plant B) (b : Branch g.n)

def feeds : Goal ι R :=
  B.row p.l p.X p.F 1 ⊓ B.row p.r p.X p.F 1

def node : Goal ι R :=
  B.row (b.poly p.l p.r) (b.tight p.X) (b.ask p.F) b.bonus

lemma nonneg : 0 ≤ p.X := (raw_nonneg _).trans p.raw_l

lemma ready : B.Ready (b.poly p.l p.r) (b.tight p.X) (b.ask p.F) := by
  refine ⟨b.integral_poly p.il p.ir,b.raw_poly p.raw_l p.raw_r,
    b.tight_nonneg p.nonneg, ?_, b.ask_nonneg p.deg⟩
  rw [Branch.tight,map_add,map_smul,two_mul,add_mul,pad_add]
  refine add_le_add ?_ (env_arch _ ?_ (mul_nonneg g.N_pos'.le g.H_pos.le))
  · rw [pad_mul]
    exact (smul_le_smul_of_nonneg_left p.size (Nat.cast_nonneg _)).trans
      (smul_le_smul_of_nonneg_right (Nat.cast_le.mpr (b.m_le.trans g.n_le))
        (pad_nonneg g.H_pos.le))
  · exact (sub_le_self _ (Real.log_nonneg (Nat.one_le_cast.mpr b.d_pos))).trans
      (g.n_le'.trans (le_mul_of_one_le_right g.N_pos'.le g.H_one))

lemma quick : env B.read (b.quick p.X) ≤ pad (b.m * (2*g.H)) := by
  rw [Branch.quick,map_smul,map_add,pad_mul,two_mul,pad_add]
  exact smul_le_smul_of_nonneg_left (add_le_add p.size
    (env_arch _ g.log_n g.H_pos.le)) (Nat.cast_nonneg _)

lemma tail_eq (x y : Film) (a : ℚ) (d : ℕ) :
    (tailFee x y a d, tailWidth x y a d) =
      (a:ℝ) • (arch 1 + (gap d:ℝ) • (rawCost x ⊔ rawCost y)) := by
  refine Prod.ext rfl ?_
  change _ = (a:ℝ) • (0 + (gap d:ℝ) • (width x ⊔ width y))
  rw [zero_add, ← mul_smul]; rfl

lemma tiny (h : b.s ≠ 0) :
    let x := b.piece p.l p.r h false
    let y := b.piece p.l p.r h true
    env B.read (tailFee x y g.pulse b.cuts, tailWidth x y g.pulse b.cuts) ≤ pad g.err := by
  intro x y
  have raw : rawCost x ⊔ rawCost y ≤ b.quick p.X :=
    sup_le (b.raw_piece p.raw_l p.raw_r g.n_pos h _)
      (b.raw_piece p.raw_l p.raw_r g.n_pos h _)
  have gap0 : 0 ≤ (gap b.cuts:ℝ) := Rat.cast_nonneg.mpr (gap_pos _).le
  rw [tail_eq,map_smul,map_add,map_smul]
  apply le_trans (smul_le_smul_of_nonneg_left
    (add_le_add (env_arch _ le_rfl zero_le_one)
      (smul_le_smul_of_nonneg_left ((env_mono _ raw).trans (p.quick b)) gap0))
    g.pulse_pos'.le)
  rw [← pad_mul,← pad_add,← pad_mul]
  apply pad_mono
  have h₁ : (gap b.cuts:ℝ) * b.m ≤ 1 :=
    (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right zero_le_one) gap0).trans_eq b.gap_cuts
  have h₂ : (gap b.cuts:ℝ) * (b.m * (2*g.H)) ≤ 2*g.H := by
    rw [← mul_assoc]
    exact mul_le_of_le_one_left (by linarith only [g.H_pos]) h₁
  rw [Speed.err, div_eq_mul_one_div, mul_comm (g.H^2)]
  exact mul_le_mul_of_nonneg_left (show 1 + _ ≤ g.H ^ 2 by nlinarith only [g.deep', h₂])
      g.pulse_pos'.le |>.trans (mul_le_mul_of_nonneg_right g.pulse_le (sq_nonneg _))

end Plant
end OAI.NumberTheory.Langlands.BlochKato.TP.Compiler.Stock
