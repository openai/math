module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.PF.Wide.Array
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.PF.Wide.Quote
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.PF.Wide.SimpleDisk
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Psi.ExponentialBid
import Mathlib.NumberTheory.NumberField.InfinitePlace.Embeddings

/-!
# Funding a perturbative quote by statistical charges
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.PF.Wide.Cluster

open Meters

variable {N L : Type} {r : Cluster N L} {d : r.Param} {v : r.Move} {E : Finset Nat.Primes}

private lemma funding (o : r.Claim) (ho : o.Valid r.m r.y E v.γ)
    (T : r.Logs) (hb : ∀ i σ, Psi.Bid d.1 (o.Y i σ) (T i σ))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ p : Quote r.I r.X r.F, p.Valid r.m r.y E v.γ ∧
      p.fee r.m + r.pair d (p.levy, p.d) ≤
      (∑ i, (o.G i + d.2 i * favg (o.D i) + r.m.A i * favg (T i))) + ε := by
  have hA i : 0 ≤ r.m.A i := MeasureTheory.measureReal_nonneg
  obtain ⟨δ,hδ,hδ'⟩ : ∃ δ : ℝ, 0 < δ ∧ ∑ i, r.m.A i * δ ≤ ε := by
    have hp : 0 < (∑ i, r.m.A i) + 1 :=
      add_pos_of_nonneg_of_pos (Finset.sum_nonneg fun i _ => hA i) zero_lt_one
    exact ⟨_, div_pos hε hp, by
      rw [← Finset.sum_mul, ← mul_div_assoc,div_le_iff₀ hp]; linarith⟩
  choose b hb' hb'' using fun i σ => hb i σ δ hδ
  let p : Quote r.I r.X r.F :=
    { toDisk := o, A := r.m.A, d := fun i => favg (o.D i), b := b }
  refine ⟨p,⟨ho,fun _ => le_rfl,hb'⟩,?_⟩
  have hd i : favg (fun σ => Psi.charge (o.Y i σ) (b i σ)) +
      (∑ x, d.1 x * favg (fun σ => b i σ x)) ≤ favg (T i) + δ := by
    have hs : (∑ x, d.1 x * favg (fun σ => b i σ x)) =
        favg (fun σ => ∑ᶠ x, d.1 x * b i σ x) := by
      simp only [favg_eq, ← mul_div_assoc, Finset.mul_sum, ← Finset.sum_div,
        finsum_eq_sum_of_fintype]
      rw [Finset.sum_comm]
    rw [hs, ← favg_add]
    have h := favg_mono (hb'' i)
    rwa [favg_add (T i), favg_const] at h
  have hs : ∑ x, d.1 x * p.levy x =
      ∑ i, r.m.A i * (∑ x, d.1 x * favg (fun σ => b i σ x)) := by
    simp only [p,Quote.levy,Finset.mul_sum]
    rw [Finset.sum_comm]
    simp [mul_left_comm]
  refine le_trans ?_ (add_le_add_right hδ' _)
  dsimp only [Quote.fee,pair]
  rw [hs, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ => ?_
  simp only [Quote.feeAt,p,sub_self,posPart_zero,mul_zero]
  linarith [mul_le_mul_of_nonneg_left (hd i) (hA i)]

lemma Pays.fund (hr : r.Valid) (hd : r.Weights d) {c : ℝ} (h : r.Pays E v d c)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ p : Quote r.I r.X r.F, p.Valid r.m r.y E v.γ ∧
      p.fee r.m + r.pair d (p.levy, p.d) ≤ c + ε := by
  cases h with
  | via o T ho hb => exact funding o ho T hb hε
  | disk o ho =>
    have := Psi.quantileLaw
    simpa [clusterCost,favg_add,favg_mul,add_assoc] using funding (v := v) o ho
      (fun i σ => Psi.quantile d.1 (o.Y i σ))
      (fun i σ => Psi.bid_quantile hd.nonneg
        (by rw [finsum_eq_sum_of_fintype, hd.sum]) (ho.nonneg hr.model i σ)) hε
  | @plain active ha D =>
    let u i := Real.log (5 + 2 * (active i).card)
    have hu i : 0 ≤ u i := Real.log_nonneg (by
      linarith [Nat.cast_nonneg (α := ℝ) (active i).card])
    obtain ⟨p,hp,hc⟩ := funding (v := v) (E := E) (d := d) (Disk.simple r.y active D)
      (Disk.simple_valid hr.model ha D) (fun i σ => 2 * (u i + r.tailRMS d.1 D i σ))
      (fun i σ => Psi.simple_bid (hu i) hd.nonneg (fun _ => le_rfl)) hε
    refine ⟨p,hp,hc.trans ?_⟩
    simp only [Disk.simple,plainCost,zero_add,favg_mul,favg_add,favg_const,u]
    simp [mul_assoc,mul_left_comm]

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.PF.Wide.Cluster
