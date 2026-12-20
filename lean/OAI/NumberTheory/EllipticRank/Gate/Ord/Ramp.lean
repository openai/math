module
public import OAI.NumberTheory.EllipticRank.Gate.Ord.Pile

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Gate

open OAI.NumberTheory.RankCircuits DeskTheory DeskTheory.Proof
open Flow (Deck)
open Gems

variable {t : Theater} {r s : Shard}
variable {a : Shape (t.g r)}

open Flow (Test)

def Stage.rise (t : Stage) (i : t.Row) : ℝ := 5 * (2*t.N - i.val)

lemma Stage.rise_nn (t : Stage) (i : t.Row) : 0 ≤ t.rise i := by
  unfold rise
  have h : (i.val : ℝ) < 2*t.N := by exact_mod_cast i.isLt
  linarith

lemma Stage.rise_le (t : Stage) (i : t.Row) : t.rise i ≤ 10*t.N := by
  unfold rise
  linarith [(i.val.cast_nonneg (α := ℝ))]

/-- Tap each row at its own depth, decreasing by row. -/
def Stage.ramp (t : Stage) {r : Shard} (a : Shape (t.g r)) : Exact a.Label :=
  ∑ i : t.RowLabel r, Test.exact (t.rise i.2 * t.n) (fun x => x i)

lemma ramp_transfer (u : Shard.Lift r s) :
    (t.ramp (t.adjust s a)).pull (u.glue a) = Test.pi (fun _ : u.I => t.ramp a) := by
  simp only [Stage.ramp,Test.pi,Test.sum_pull,Test.exact_pull]
  rw [← Fintype.sum_prod_type']
  exact Fintype.sum_equiv (u.rep t.toStage) _ _ (fun _ => rfl)

namespace Pile
variable (x : Pile t r a)

def ramp := x.pile.rank none (t.ramp a) / t.Z r

lemma ramp_nn : 0 ≤ x.ramp :=
  div_nonneg (Deck.rank_nonneg ..) (t.Z_pos r).le

lemma ramp_le : x.ramp ≤ 10*t.N * x.e := by
  rw [e_eq,ramp]
  have b : (t.ramp a).Bounded (10*t.N*t.n) :=
    Test.bounded_sum.mpr (fun i _ => Test.bounded_exact.mpr
      (mul_le_mul_of_nonneg_right (t.rise_le i.2) t.n_pos.le))
  apply (div_le_div_of_nonneg_right
    (x.packet.deck_fullAt.startsGE.rank_le none (by positivity) b)
    (t.Z_pos r).le).trans
  rw [sub_zero,Stage.Z]
  apply le_of_eq
  field_simp [t.n_pos.ne']

lemma copy_ramp (u : Shard.Lift r s) : (x.copy u).ramp = x.ramp := by
  rw [ramp,ramp,copy_rank,Shard.Lift.copy, Deck.rank_map]
  have e : (t.ramp (t.adjust s a)).pull (u.glue a).toAddMonoidHom = _ :=
    ramp_transfer (t := t) (a := a) u
  rw [e,Deck.block,Deck.rank_pi,Finset.sum_const,Finset.card_univ,
    nsmul_eq_mul,u.Z,mul_div_mul_left _ _ u.size_pos.ne']
