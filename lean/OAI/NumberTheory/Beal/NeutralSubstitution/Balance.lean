module

public import OAI.NumberTheory.Beal.NeutralSubstitution.Cooling
public import OAI.NumberTheory.Beal.NeutralSubstitution.Star

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Beal.NeutralSubstitution

open Real NumberField OAI.NumberTheory.Transcendence.Arith Filter
open scoped Classical

variable {K : Type} [Field K] [NumberField K]

open Cone Spectral WindowPrice
open scoped Topology

variable {X : Type} [Finite X] [Nonempty X] {A : Env X}
  {J : Type} [Fintype J] (Y : Signals K A J)
  (s : Input K) (φ : FinPlace K → Gal(K/ℚ)) (S : Finset (FinPlace K))

/-- The choice of a family of bands can accommodate a number of
requirements simultaneously. -/
lemma selection (hpnt : PrimeEstimate.Result) (hS : ∀ v ∉ S, (s.flag v).w = 0)
    {κ δ : ℝ} (hκ : 0 < κ) (hδ : 0 < δ)
    {G : FinPlace K → Prop} (hG : ∀ᶠ v in cofinite, G v) :
    ∀ᶠ d in 𝓝[<] s.band.width,
      ∃ hd : 0 ≤ d, ∃ C > (0 : ℝ), ∀ ε : ℝ, 0 < ε → ∀ R : ℝ,
        ∃ p : Nat.Primes, R ≤ log p.val ∧
          ∃ (m : ℕ) (a : Aux s φ S d p m),
            κ * (Y.star a hd hκ).fee ≤ ε ∧
              Nonempty (Plan s.band δ G a.D (C * log p.val)) := by
  obtain ⟨c, hc, B, hB⟩ := cooling_plan hpnt s.band hδ hG
  filter_upwards [auxiliary s φ S hpnt hS,
    mem_nhdsWithin_of_mem_nhds (lt_mem_nhds s.band.width_pos)] with d h hd'
  have hd := (show 0 < d from hd').le
  obtain ⟨z, C, hC, h⟩ := h
  refine ⟨hd, c * C, mul_pos hc hC, fun ε hε R => ?_⟩
  obtain ⟨p, hp, m, hm, ha⟩ := h R
  obtain ⟨B', hB'⟩ := Y.star_fee s φ S p m hd hκ z hε
  obtain ⟨a, hlo, hz⟩ := ha (max B B')
  obtain ⟨P⟩ := hB m a.D (fun i => (le_max_left ..).trans (hlo i))
  refine ⟨p, hp, m, a, hB' a (fun i => (le_max_right ..).trans (hlo i)) hz,
    ⟨{ P with cost := fun V => (P.cost V).trans ?_ }⟩⟩
  rw [mul_comm _ c, mul_assoc]
  exact mul_le_mul_of_nonneg_left hm hc.le

section

variable {ι : Type} (n : ι → ℝ)

/-- Error factor including the cooling expense coefficient `C`. -/
def charge (S H : Finset ι) (C : ℝ) : ℝ :=
  2 + (∑ v ∈ S, n v) + (∑ v ∈ H, n v) + C

lemma charge_pos (hn : ∀ v, 0 ≤ n v) (S H : Finset ι) {C : ℝ} (hC : 0 ≤ C) :
    0 < charge n S H C := by
  unfold charge
  linarith [S.sum_nonneg (fun v _ => hn v), H.sum_nonneg (fun v _ => hn v)]

/-- The summation step in neutral substitution. `c` is cold cost, `w`
thermal cost; unadorned letters refer to the auxiliary test; `0` suffix
to the neutral taps; `cdisc` to discounted taps; `wf` to flagged taps.
Cooling scales `r` may be zero off the denominators. -/
lemma balance (hn : ∀ v, 0 ≤ n v) {S H V : Finset ι}
    (hSH : Disjoint S H) (hSV : S ⊆ V) (hHV : H ⊆ V)
    {c c0 cdisc fee C L ε : ℝ} {w wf w0 r : ι → ℝ}
    (hε : 0 < ε) (hL : 1 ≤ L)
    (hgap : (c0 - c) * L ≤ ε)
    (hpf : ∑ v ∈ V, n v * (c - w v) ≤ cdisc - c + fee + ε)
    (hS : ∀ v ∈ S, w v ≤ wf v)
    (hH : ∀ v ∈ H, w v ≤ w0 v)
    (hr : ∀ v, 0 ≤ r v) (hC : ∀ W : Finset ι, ∑ v ∈ W, n v * r v ≤ C * L)
    (hout : ∀ v ∉ S, v ∉ H → w v ≤ r v * c0 + (1 - r v) * c) :
    (∑ v ∈ S, n v * (c0 - wf v)) + (∑ v ∈ H, n v * (c0 - w0 v)) ≤
      cdisc - c0 + fee + ε * charge n S H C := by
  have hpos := zero_lt_one.trans_le hL
  have hδ := (le_div_iff₀ hpos).mpr hgap
  have hδ' := hδ.trans (div_le_self hε.le hL)
  let g v := n v * (c - w v)
  have inside (A : Finset ι) (f : ι → ℝ) (hf : ∀ v ∈ A, w v ≤ f v) :
      ∑ v ∈ A, n v * (c0 - f v) ≤ (∑ v ∈ A, g v) + (∑ v ∈ A, n v) * ε := by
    rw [Finset.sum_mul, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun v hv => ?_
    unfold g
    rw [← mul_add]
    exact mul_le_mul_of_nonneg_left (by linarith [hf v hv]) (hn _)
  let W := V \ (S ∪ H)
  have outside : -(∑ v ∈ W, g v) ≤ C * ε := calc
    _ ≤ (∑ v ∈ W, n v * r v) * (ε / L) := by
      rw [← Finset.sum_neg_distrib, Finset.sum_mul]
      refine Finset.sum_le_sum fun v hv => ?_
      have hout' := hout v (fun h => (Finset.mem_sdiff.mp hv).2 (Finset.mem_union_left _ h))
        (fun h => (Finset.mem_sdiff.mp hv).2 (Finset.mem_union_right _ h))
      unfold g
      rw [← mul_neg, mul_assoc]
      exact mul_le_mul_of_nonneg_left (by
        linarith [mul_le_mul_of_nonneg_left hδ (hr v)]) (hn _)
    _ ≤ C * L * (ε / L) := mul_le_mul_of_nonneg_right (hC W) (by positivity)
    _ = C * ε := by field_simp
  change ∑ v ∈ V, g v ≤ _ at hpf
  rw [← Finset.sum_sdiff (Finset.union_subset hSV hHV), Finset.sum_union hSH] at hpf
  unfold charge
  linarith [inside S wf hS, inside H w0 hH]

end
end OAI.NumberTheory.Beal.NeutralSubstitution
