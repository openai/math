module
public import OAI.NumberTheory.HeckeWeil.T.Volume.Market

/-!
# Branch shares and hub docket expansion
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.HeckeWeil.T

open OAI.NumberTheory.Transcendence Tensor
open OAI.NumberTheory.ExtendedRiemannHypothesis (soft)
open Filter Topology
open scoped Classical

variable {K R : Type} [Field K] [Finite R]

open Gen

variable {C : Tariff K} {r : ℝ} {d : ℝ}
variable {J : ℝ}

namespace Shares

variable {I : Type} [Fintype I] (D : I → Type) [∀ i, Finite (D i)]

/-- Branch probability from per-row share. -/
def share (q : I → ℝ) (i : I) := q i * Nat.card (D i)

/-- Probability on all rows, positive and uniform within branches. -/
structure Valid (q : I → ℝ) : Prop where
  pos : ∀ i, Nonempty (D i) → 0 < q i
  sum : ∑ i, share D q i = 1

variable {D} {q : I → ℝ}

omit [Fintype I] [∀ i, Finite (D i)] in
lemma nil (q : I → ℝ) (i) [IsEmpty (D i)] : share D q i = 0 := by simp [share]

lemma Valid.share_pos (hq : Valid D q) (i) [Nonempty (D i)] :
    0 < share D q i := mul_pos (hq.pos i ‹_›) (Nat.cast_pos.mpr Nat.card_pos)

lemma Valid.prob (hq : Valid D q) : Gibbs.Prob (share D q) := by
  refine ⟨fun i => ?_, hq.sum⟩
  cases isEmpty_or_nonempty (D i)
  · rw [nil]
  exact (hq.share_pos i).le

/-- Uniform per-row share. -/
def per (R : Type) : I → ℝ := fun _ => (Nat.card R : ℝ)⁻¹

lemma flat [Nonempty R] (hc : Nat.card R = Nat.card (Σ i, D i)) :
    Valid D (per R) := by
  have p : (0 : ℝ) < Nat.card R := Nat.cast_pos.mpr Nat.card_pos
  refine ⟨fun _ _ => inv_pos.mpr p, ?_⟩
  unfold share per
  rw [← Finset.mul_sum, ← Nat.cast_sum, ← Nat.card_sigma, ← hc, inv_mul_cancel₀ p.ne']

lemma entropy_flat [Nonempty R] (hc : Nat.card R = Nat.card (Σ i, D i)) :
    Nat.card R * Gibbs.entropy (share D (per R)) =
      Nat.card R * Real.log (Nat.card R) - ∑ i, Nat.card (D i) * Real.log (Nat.card (D i)) := by
  conv => rhs; lhs; lhs; rw [hc, Nat.card_sigma, Nat.cast_sum]
  rw [Finset.sum_mul, ← Finset.sum_sub_distrib, Gibbs.entropy, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  cases isEmpty_or_nonempty (D i)
  · simp [nil]
  have p : (0 : ℝ) < Nat.card R := Nat.cast_pos.mpr Nat.card_pos
  rw [share, per, ← mul_assoc, mul_inv_cancel_left₀ p.ne',
    Real.log_mul (inv_ne_zero p.ne') (Nat.cast_ne_zero.mpr Nat.card_pos.ne'), Real.log_inv]
  ring

variable (P : Price Site C) (r)
variable (g : ∀ i, Gen K (D i))

/-- Realization of soft of hubs with per-row fee at base J+c; excess d. -/
def docket (q : I → ℝ) (J d : ℝ) :=
  Gibbs.mix (J + C.c + d) (share D q)
    (fun i => P.net r (g i) J + d * (-Real.log (share D q i)))

variable {g}

lemma docket_eq (hg : ∀ i, (g i).Full) (hq : Valid D q)
    (hw : 0 < J + C.c + d) :
    soft (J + C.c + d)
      (fun i => P.hubPrice r (g i) J + ↑((J + C.c) * Real.log (q i))) =
    ↑(docket r P g q J d) := by
  rw [docket, ← hq.prob.soft_bias hw]
  refine soft_congr fun i => ?_
  cases isEmpty_or_nonempty (D i)
  · simp [P.hub_band, Price.band_empty, nil, Gibbs.bias]
  rw [← P.hub_coe r (hg i).tensor_ne_zero, Gibbs.bias, ite_eq_right (hq.share_pos i).ne',
    ← WithBot.coe_add, ← WithBot.coe_add, Price.net, rent, share,
    Real.log_mul (hq.pos i ‹_›).ne' (Nat.cast_ne_zero.mpr Nat.card_pos.ne')]
  congr 1; ring

lemma docket_lim (hg : ∀ i, (g i).Full) (hq : Valid D q)
    {e : ℝ → ℝ} (he : Tendsto e atTop (𝓝 d)) :
    Tendsto (fun J => docket r P g q J (e J)) atTop
      (𝓝 ((∑ i, q i * P.total r (g i)) + d * Gibbs.entropy (share D q))) := by
  have hw : Tendsto (fun J => J + C.c + e J) atTop atTop :=
    (tendsto_atTop_add_const_right _ _ tendsto_id).atTop_add he
  rw [Gibbs.entropy, Finset.mul_sum, ← Finset.sum_add_distrib]
  have eq (i) : q i * P.total r (g i) + d * (share D q i * -Real.log (share D q i)) =
      share D q i * (P.vol r (g i) + d * -Real.log (share D q i)) := by
    unfold Price.total share; ring
  simp_rw [eq]
  exact hq.prob.expansion hw fun i => (P.net_lim r (hg i)).add (he.mul_const _)

lemma docket_ge (hg : ∀ i, (g i).Full) (hq : Valid D q) (hJ : 0 < J) :
    ∑ i, q i * P.total r (g i) ≤ docket r P g q J 0 := by
  simp only [docket, zero_mul, add_zero]
  refine le_trans ?_ (hq.prob.lower (add_pos_of_pos_of_nonneg hJ C.c_nonneg) _)
  refine Finset.sum_le_sum fun i _ => ?_
  rw [Price.total, ← mul_assoc]
  exact mul_le_mul_of_nonneg_left (P.net_ge r (hg i) _) (hq.prob.nn i)

lemma docket_zero_lim (hg : ∀ i, (g i).Full) (hq : Valid D q) :
    Tendsto (fun J => docket r P g q J 0) atTop
      (𝓝 (∑ i, q i * P.total r (g i))) := by
  simpa using docket_lim r P hg hq (d := 0) tendsto_const_nhds

lemma docket_total_lim (hg : ∀ i, (g i).Full)
    [Nonempty R] (hc : Nat.card R = Nat.card (Σ i, D i))
    {e : ℝ → ℝ} (he : Tendsto e atTop (𝓝 d)) :
    Tendsto (fun J => Nat.card R * docket r P g (per R) J (e J)) atTop
      (𝓝 ((∑ i, P.total r (g i)) + d * (Nat.card R * Gibbs.entropy (share D (per R))))) := by
  have h := (docket_lim r P hg (flat hc) he).const_mul (Nat.card R : ℝ)
  rw [mul_add, mul_left_comm _ d, Finset.mul_sum] at h
  have p : (Nat.card R : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Nat.card_pos.ne'
  simpa only [per, mul_inv_cancel_left₀ p] using h

end Shares

end OAI.NumberTheory.HeckeWeil.T
