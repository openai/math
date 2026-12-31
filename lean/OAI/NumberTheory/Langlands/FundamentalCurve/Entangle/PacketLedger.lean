module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Entangle.Ledger
public import OAI.NumberTheory.Langlands.FundamentalCurve.Entangle.Packet

/-! Lorentz quadratic estimates on a grade. -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.Entangle

namespace Lor

variable {α : Type*} [Fintype α]

lemma bound {p q : Lor α} (hp : Timelike p) (hq : Causal q) (hne : q ≠ 0)
    (x : Lor α) :
    let t := 2 * Q p / pair p q
    4 * Q p * Q x ≤ 2*t*(pair q x * pair p x) - t^2*(pair q x * pair q x) := by
  have he : pair q (x - (pair q x / pair p q) • p) = 0 := by
    rw [pair_sub, pair_smul, sym q p,
      div_mul_cancel₀ _ (hp.pair_pos hq hne).ne', sub_self]
  have h := hq.Q_nonpos hne he
  rw [Q_sub,Q_smul,pair_smul,sym x p] at h
  have := hp.2
  dsimp
  linear_combination 4 * Q p * h

end Lor

namespace Packet

open Lor Ledger

variable {α L : Type*} [Fintype α] [CompleteLattice L] [Ranked L]
variable (P : Packet L α) {n} (G : FlagChain L n)

/-- The quadratic readout. -/
def quadratic := ∑ i, G.mass i * Q (avg G P.m i)

/-- Euler value after centering in cells. -/
def balance := P.e - P.quadratic G

lemma avg_dot (p) (i) : avg G (P.dot p) i = pair p (avg G P.m i) := by
  simp [avg,dot]

lemma quadratic_le : P.quadratic G ≤ gram G P.a P.b :=
  Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (by
    rw [Q_eq]
    exact sub_le_self _ (by positivity)) (G.mass_nonneg i)

lemma avg_one (x) (p) (i) :
    avg G (P.one x p).m i =
      avg G P.m i + avg G (ticket x) i • p := by
  simp only [avg, one, ticket, smul_eq_mul]; module

lemma balance_null (x) {p} (hp : Q p = 0) :
    (P.one x p).balance G = P.balance G +
      (P.dot p x - gram G (P.dot p) (ticket x)) := by
  have h : (P.one x p).quadratic G = P.quadratic G + gram G (P.dot p) (ticket x) := by
    unfold quadratic gram
    rw [←Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [avg_one, avg_dot, Q_add, Q_smul,hp,pair_smul,Lor.sym]
    ring
  rw [balance,balance,h]
  simp only [one,hp]; ring

variable [CutOK L] {m : Fin n → ℕ} (F : ∀ i, FlagChain (G.Cell i) (m i))

lemma deviation_dot (p) (i j) :
    deviation G F (P.dot p) i j = pair p (deviation G F P.m i j) := by
  simp [deviation, avg, part, dot]

lemma quadratic_difference :
    P.quadratic (G.flatten F) - P.quadratic G =
      ∑ i, ∑ j, (F i).mass j * Q (deviation G F P.m i j) := by
  unfold quadratic
  rw [FlagChain.sum_finSigma, ←Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  let a := avg G P.m i
  let v := deviation G F P.m i
  have h (j) : (F i).mass j * Q (avg (F i) (part G P.m i) j) =
      (F i).mass j * Q (v j) + (F i).mass j * Q a + pair ((F i).mass j • v j) a := by
    rw [show avg (F i) (part G P.m i) j = v j + a by exact (sub_add_cancel _ _).symm,
      Q_add,smul_pair]
    ring
  simp_rw [G.flatten_mass, avg_flatten,h]
  rw [Finset.sum_add_distrib,Finset.sum_add_distrib, ←Finset.sum_mul,
    ←sum_pair, (F i).sum_mass, G.rk_top_cell]
  dsimp [v,a]
  rw [sum_deviation, zero_pair, add_zero, add_sub_cancel_right]

lemma balance_difference {p q} (hp : Timelike p) (hq : Causal q) (hne : q ≠ 0) :
    let t := 2 * Q p / pair p q
    let d := P.dot q
    let f := P.dot p
    let H := G.flatten F
    4 * Q p * (P.balance G - P.balance H) ≤
      2*t*(gram H d f - gram G d f) - t^2*(gram H d d - gram G d d) := by
  dsimp
  rw [balance,balance,sub_sub_sub_cancel_left, quadratic_difference,
    gram_difference, gram_difference]
  simp only [Finset.mul_sum, ←Finset.sum_sub_distrib, deviation_dot]
  refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
  have := (F i).mass_nonneg j
  linear_combination (F i).mass j * Lor.bound hp hq hne (deviation G F P.m i j)
