module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Entangle.AX

/-! Bilinear corrections for charges. -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.Entangle

variable {L : Type*} [CompleteLattice L] [Ranked L] {ι : Type} [Fintype ι]

variable {K : Type} [Fintype K] (u : K → L)

def Chart.bill (u : K → L) (s : K → ℝ) (x : L) :=
  ∑ i, rk (x ⊓ u i) * s i

open Chart

/-- The axial terms. -/
def sideCost (d : L → ℝ) (s : K → ℝ) (f : L → ℝ) (t : K → ℝ) :=
  (∑ i, s i * f (u i)) + (∑ i, t i * d (u i)) +
    ∑ i, s i * bill u t (u i)

/-- Per entry of the array. -/
def tailCost (z : L → ℝ) (h : K → ℝ) :=
  2 * (∑ i, h i * z (u i)) + ∑ i, h i * bill u h (u i)

lemma tailCost_zero (z) : tailCost u z 0 = 0 := by simp [tailCost]

lemma bill_sym (s t) : ∑ i, s i * bill u t (u i) = ∑ i, t i * bill u s (u i) := by
  simp only [bill, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [inf_comm]; ring

lemma sideCost_sym (d s f t) :
    sideCost u d s f t = sideCost u f t d s := by
  unfold sideCost; rw [bill_sym]; ring

lemma sideCost_many {I} [Fintype I] (d : I → L → ℝ) (s : I → K → ℝ) (f t) :
    ∑ i, sideCost u (d i) (s i) f t =
      sideCost u (∑ i, d i) (∑ i, s i) f t := by
  simp only [sideCost, Finset.sum_add_distrib, Finset.sum_apply, Finset.sum_mul,
    Finset.mul_sum]
  exact congrArg₂ (· + ·) (congrArg₂ (· + ·) Finset.sum_comm Finset.sum_comm)
    Finset.sum_comm

lemma tailCost_congr {z z'} (h) (he : ∀ i, z (u i) = z' (u i)) :
    tailCost u z h = tailCost u z' h := by simp [tailCost,he]

lemma sideCost_congr {d d' f f'} (s t)
    (hd : ∀ i, d (u i) = d' (u i)) (hf : ∀ i, f (u i) = f' (u i)) :
    sideCost u d s f t = sideCost u d' s f' t := by simp [sideCost,hd,hf]

namespace Packet

variable {α : Type*} [Fintype α] (P : Packet L α) (r : K → Lor α)

omit [CompleteLattice L] [Ranked L] in
private lemma linear :
    ∑ i, Lor.pair (r i) (P.m (u i)) =
      (∑ i, (r i).1 * P.b (u i)) + (∑ i, (r i).2.1 * P.a (u i)) -
        2 * ∑ k, ∑ i, (r i).2.2 k * (P.m (u i)).2.2 k := by
  simp only [Lor.pair,a,b,Finset.sum_add_distrib,Finset.sum_sub_distrib, ←Finset.mul_sum]
  rw [Finset.sum_comm]

private lemma row (i) :
    ∑ j, rk (u i ⊓ u j) * Lor.pair (r i) (r j) =
      (r i).1 * bill u (fun j => (r j).2.1) (u i) +
      (r i).2.1 * bill u (fun j => (r j).1) (u i) -
      ∑ k, 2 * (r i).2.2 k * bill u (fun j => (r j).2.2 k) (u i) := by
  simp only [bill, Finset.mul_sum]
  rw [Finset.sum_comm, ←Finset.sum_add_distrib, ←Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Lor.pair,mul_sub,mul_add, ←mul_assoc (rk _) 2, Finset.mul_sum]
  exact congrArg₂ (· - ·) (by ring)
    (Finset.sum_congr rfl fun k _ => by ring)

lemma charge_cost :
    (P.charge u r).e =
      P.e + sideCost u P.a (fun i => (r i).1) P.b (fun i => (r i).2.1) -
        ∑ k, tailCost u (fun x => (P.m x).2.2 k) (fun i => (r i).2.2 k) := by
  simp only [charge,row,linear,sideCost,tailCost,Finset.sum_sub_distrib,
    Finset.sum_add_distrib,mul_assoc, ←Finset.mul_sum]
  have h := bill_sym u (fun i => (r i).1) (fun i => (r i).2.1)
  have hc : ∑ i, ∑ k, (r i).2.2 k * bill u (fun j => (r j).2.2 k) (u i) =
      ∑ k, ∑ i, (r i).2.2 k * bill u (fun j => (r j).2.2 k) (u i) := Finset.sum_comm
  linarith
