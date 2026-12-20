module

public import OAI.NumberTheory.BSD.Chebotarev
import OAI.NumberTheory.BSD.C04.X.Center
import OAI.NumberTheory.BSD.C04.X.Theta
import OAI.NumberTheory.BSD.C16.Window
import OAI.NumberTheory.RankCircuits.Place.API

/-!
# Chebotarev

Combine:
* `Center`: in a Galois field, pushing finite embeddings to ERH places
  preserves weight and preserves Frobenius at unramified primes.
* `Theta`: the ERH prime-ideal analytic results imply the theta-sum limit.
* `theta_to_mass`: pass to the `log p / p` weights.
-/

noncomputable section

namespace OAI.NumberTheory.BSD.C04.ChebotarevFill
open Filter Finset Module RankCircuits Real ShaFiniteness
open scoped Classical Topology

variable {K : Amb} [NumberField K]

def mass (g : Gal(K/ℚ)) (p : Nat.Primes) : ℝ :=
  ∑ e : FinEmb K p with frobeniusAt e = g, (finrank ℚ K : ℝ)⁻¹

lemma mass_spot (g : Gal(K/ℚ)) (p : Nat.Primes) :
    mass g p = ∑ v : Spot K (some p) with v.frob = g, v.weight := by
  simp only [mass, sum_filter, ← Spot.frob_finite]
  rw [← sum_fiberwise_of_maps_to' (g := Spot.finite) (fun e _ => mem_univ _)
    (fun v => if v.frob = g then (finrank ℚ K : ℝ)⁻¹ else 0)]
  refine sum_congr rfl fun v _ => ?_
  rw [sum_const, nsmul_eq_mul]
  split
  · change _ = (Nat.card {e : FinEmb K p // Spot.finite e = v} : ℝ) /
        Nat.card (FinEmb K p)
    rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card,
      Fintype.card_subtype, NumberField.Embeddings.card, div_eq_mul_inv]
  · exact mul_zero _

lemma mass_nn (g : Gal(K/ℚ)) (p : Nat.Primes) : 0 ≤ mass g p :=
  sum_nonneg fun _ _ => by positivity

variable [IsGalois ℚ K]

lemma theta (g : Gal(K/ℚ)) (a b : ℝ) :
    Tendsto (fun x => ∑ p ∈ primesOC (x+a) (x+b), mass g p * (logp p / exp x))
      atTop (𝓝 (max (exp b - exp a) 0 / finrank ℚ K)) := by
  obtain ⟨M, hM⟩ := ((eventually_cofinite.mp (cofinite_unram K)).image logp).bddAbove
  apply (Theta.theta g a b).congr'
  filter_upwards [eventually_ge_atTop (M - a)] with x hx
  refine sum_congr rfl fun p hp => ?_
  have hu : Unram K p := by
    by_contra hr
    have h := (sub_le_iff_le_add.mp hx).trans_lt (mem_primesOC.mp hp).1
    exact not_le_of_gt h (hM (Set.mem_image_of_mem _ hr))
  rw [Center.mass_eq_emb hu, mass]

lemma window (g : Gal(K/ℚ)) (a b : ℝ) :
    Tendsto (fun x => ∑ p ∈ primesOC (x+a) (x+b), mass g p * primeMass p)
      atTop (𝓝 (max (b - a) 0 / finrank ℚ K)) := by
  rw [div_eq_mul_inv]
  apply theta_to_mass (mass g) (mass_nn g)
  intro a' b'
  rw [← div_eq_mul_inv]
  exact theta g a' b'

public theorem chebotarev : Chebotarev where
  window _ _ _ g a b := by simpa only [mass_spot, sum_mul] using window g a b
  theta _ _ _ g a b := by simpa only [mass_spot, sum_mul] using theta g a b
  window_emb _ _ _ g a b := by simpa only [mass, sum_mul] using window g a b
  theta_emb _ _ _ g a b := by simpa only [mass, sum_mul] using theta g a b

end OAI.NumberTheory.BSD.C04.ChebotarevFill
