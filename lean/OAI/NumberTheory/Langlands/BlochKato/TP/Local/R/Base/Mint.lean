module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Local.R.Base.Coins

/-!
# Coin partition estimates
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Local.R

open Studio DC Function

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K]
  [MeasurableSpace K] [BorelSpace K]
  {p : ℕ} [Fact p.Prime]

namespace Base

variable (B : Base K p)

variable (a : Angle) {e f : Seam K} {n m : ℕ} {s t : ℝ} {d d' : Paint K}


open scoped ENNReal

variable {I J : Gap p}

lemma coin_idem (I J : Gap p) (F) (r) :
    coin I J F r * coin I J F r = coin I J F r := by
  rw [coin,mul_mul_mul_comm,Duet.gap_mul_self,Duet.tag_mul_self]

lemma coin_coin {F} {r s} (h : r ≠ s) : coin I J F r * coin I J F s = 0 := by
  rw [coin,coin,mul_mul_mul_comm,Duet.tag_tag p h,mul_zero]

lemma sum_coin (I J : Gap p) (F) : ∑ r, coin I J F r = Duet.gap I J := by
  simp [Fintype.sum_prod_type,coin,← Finset.mul_sum,Duet.sum_tag]

namespace mr

variable {E : Point} {X : Type} [AddCommGroup X] [Module E.R X]
  (φ : Duet p →+* Module.End E.R X)

lemma coin_bound (I J : Gap p) (F) :
    ∑ r, mr (φ (coin I J F r)) ≤ E.length X := by
  refine mr.cover (fun r => φ (coin I J F r)) _ (fun x => ?_)
  refine ⟨∑ r, φ (coin I J F r) (x r), fun r => ?_⟩
  rw [map_sum,Finset.sum_eq_single r]
  · rw [← Module.End.mul_apply, ← map_mul, coin_idem]
  · intro s _ ne
    rw [← Module.End.mul_apply, ← map_mul, coin_coin ne.symm,map_zero]
    rfl
  · simp

lemma coin_test (I J : Gap p) (F) (x : Duet p) (err : ℝ≥0∞)
    (small : ∀ r, mr (φ (coin I J F r * x)) ≤ err * mr (φ (coin I J F r))) :
    mr (φ (Duet.gap I J * x)) ≤ err * E.length X := by
  have detect (z : X) (hz : ∀ r, φ (coin I J F r * x) z = 0) :
      φ (Duet.gap I J * x) z = 0 := by
    rw [← sum_coin I J F, Finset.sum_mul, map_sum, LinearMap.sum_apply]
    exact Finset.sum_eq_zero (fun r _ => hz r)
  refine (mr.split _ _ (fun _ => LinearMap.id) detect).trans
    ((Finset.sum_le_sum (fun r _ => small r)).trans ?_)
  rw [← Finset.mul_sum]
  exact mul_le_mul' le_rfl (coin_bound φ I J F)

lemma empty (x : Duet p) (h : φ x = 0) : mr (φ x) = 0 := by
  rw [mr,h,LinearMap.range_zero,Point.length_bot]

end mr
end Base
end OAI.NumberTheory.Langlands.BlochKato.TP.Local.R
