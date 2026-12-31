module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Slots.Raise.Stage
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Slots.Raise.Grid
import Mathlib.Tactic.Linarith

/-! Diagonal dominance by the ramp profile. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Slots.Raise

open scoped Ac

open Filter Topology
variable [Serre.Available.{0}] [Brew]
variable {I : Type} {U : UFrame I} {B : Cloud}
local notation "E" => U.brew (fun _ => B)
local notation "Δ" => Wires.Delay (Cloud.W E)
variable {D : DiskChart} {G : Pod.Gens B D} {S : Seed U G}

namespace Kit
variable [B.Central] (k : Kit S)
variable {c a b : ℝ} {w : Wave D I}
namespace Stage
variable {k} {t d : ℝ} {N i j : ℕ}
variable (p : Stage k w c t d a b N)

private lemma late_pair (hi : i < N) (hj : j < N) (hne : i ≠ j) :
    ∃ u, t < u ∧ Δ (p.enter i ≫ₐ p.read j) u := by
  let fee := max (p.v i - p.v j) 0 * b
  let z := p.col i + p.row j + p.v j * p.s i - fee
  have e : t < z := p.off i hi j hj hne
  have r := (k.rBridge (p.pos_v i) (p.pos_v j) p.posb (le_refl fee)).seq
    ((k.rRad (p.target j) (p.s0 i) p.posb).seq
      (raised_price _ (p.post.le.trans e.le)))
  rw [Mor.seq_aid, Mor.aid_seq,
    show fee + (-(p.v j * p.s i) + z) = p.col i + p.row j by dsimp only [z]; linarith] at r
  refine ⟨min z d, lt_min e p.td, ?_⟩
  rw [Wires.Delay, (E).W.coeff_eq_mono (min_le_right z d) (p.square hi hj r)]
  exact dL (dL (((E).W.period_scalar z _).delay.mono (min_le_left ..)) _) _

theorem grid : Grid p.enter p.read (Finset.range N) t d where
  nonneg := p.post.le
  off _ hi _ hj := p.late_pair (Finset.mem_range.mp hi) (Finset.mem_range.mp hj)
  diag i hi := by
    replace hi := Finset.mem_range.mp hi
    refine ⟨_, p.square hi hi ?_, k.rad_full (p.pos_v i) rfl (p.s0 i) p.posb d⟩
    have r := (k.rRad (p.target i) (p.s0 i) p.posb).seq (raised_price _ p.post.le)
    rw [Mor.seq_aid,
      show -(p.v i * p.s i) + t = p.col i + p.row i by
        dsimp only [v]; linarith only [p.diag i]] at r
    exact r

end Stage

end Kit
end OAI.NumberTheory.Langlands.ArithmeticShtukas.Slots.Raise
