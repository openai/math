module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.P7.P7

import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P7.ComparatorInput
import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.Sums.Norm
import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.Log.Mild
import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.Log.Shift
import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.Early


set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P7

open BSDSpec.Abelian BSDSpec.P7 BSDSpec.Trace
open Filter Common Transfer Sums
open scoped Topology ComplexConjugate ComplexOrder

variable {K : Type} [Field K] [NumberField K] [Places K]
  (A : AV K)
  {G : Type} [Group G]

private lemma mild [Finite G]
    (π : Galois K →* G)
    (ho : IsOpen (π.ker : Set (Galois K)))
    (b : G → ℂ) (hb : ClassFn b)
    (c : FinitePrime K → ℂ) (hi : TraceInput A π b c) :
    Mild (aggregate q c) (1/2) := by
  let ℓ : Nat.Primes := ⟨2, Nat.prime_two⟩
  let := padicComplex ℓ
  rw [aggregate_eq]
  exact ((A.pure_tateRep ℓ).mild_class π ho hb).congr_eventually
    (aggregate_eventually ((hi ℓ).mono fun _ hv => hv.symm))

/-! ## Cancellation -/

omit [Places K] in
private lemma test_sum (c : FinitePrime K → ℂ)
    {X : ℝ} (hX : 0 < X) {ψ : ℝ → ℂ} (hp : HasCompactSupport ψ) :
    HasSum (fun v ↦ (weight (q v) : ℂ) * c v * ψ (logAt X (q v))) (test (aggregate q c) X ψ) := by
  have g := goodQ_q K
  have h : Function.HasFiniteSupport (fun v ↦ (weight (q v) : ℂ) * c v * ψ (logAt X (q v))) :=
    (g.fin_test hX hp).subset (fun v hv ↦ right_ne_zero_of_mul hv)
  rw [g.test hX hp, ← tsum_eq_finsum (L := .unconditional _) h]
  exact (summable_of_hasFiniteSupport h).hasSum

open MeasureTheory Real
open scoped ContDiff

private lemma deriv_bound {ψ : ℝ → ℂ} (h : ContDiff ℝ ∞ ψ)
    {J : Set ℝ} (hJ : IsCompact J) (hs : Function.support ψ ⊆ J)
    (j : ℕ) (t : ℝ) :
    ‖iteratedDeriv j ψ t‖ ≤ √(volume.real J) * l2 (iteratedDeriv (j+1) ψ) := by
  have hu (n : ℕ) : tsupport (iteratedDeriv n ψ) ⊆ J := by
    induction n with
    | zero => rw [iteratedDeriv_zero]; exact hJ.isClosed.closure_subset_iff.mpr hs
    | succ n ih => rw [iteratedDeriv_succ]; exact tsupport_deriv_subset.trans ih
  obtain ⟨a, ha⟩ := hJ.bddAbove
  have hz : iteratedDeriv j ψ (a+1) = 0 := by
    by_contra hx
    linarith [ha (hu j (subset_tsupport _ hx))]
  have hd x : HasDerivAt (iteratedDeriv j ψ) (iteratedDeriv (j+1) ψ x) x := by
    rw [iteratedDeriv_succ]
    exact (h.differentiable_iteratedDeriv _ (WithTop.coe_lt_coe.mpr (WithTop.coe_lt_top _)) _).hasDerivAt
  have hf := (subset_tsupport _).trans (hu (j+1))
  have hc := h.continuous_iteratedDeriv (j+1) (WithTop.coe_le_coe.mpr le_top)
  have hsh := Short.of_cont hc (.of_support_subset_isCompact hJ hf)
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hd x)
    (hc.intervalIntegrable (a+1) t)
  rw [hz, sub_zero] at he
  rw [← he]
  exact intervalIntegral.norm_integral_le_integral_norm_uIoc.trans
    ((setIntegral_le_integral hsh.integrable.norm (.of_forall fun _ => norm_nonneg _)).trans
      (l2_l1_supp hsh hJ.measurableSet hf hJ.measure_ne_top))

public theorem cancellation_pf : Cancellation := by
  intro K _ _ X hX
  refine ⟨hX.eulerOk, ?_⟩
  let := choices K
  let A := hX.av
  intro D hD G _ _ π₀ ho b hb φ hf U hU J hJ ε hε
  let c := U.indicator (fun v ↦ BSDSpec.P7.trace D v * b (π₀ (φ v)))
  have hg : Mild (aggregate q c) (1/2) := by
    exact mild A π₀ ho b hb c (input_trace A π₀ ho b hb D hD φ hf c (by
      filter_upwards [mem_cofinite.mpr hU] with v hv using Set.indicator_of_mem hv _))
  obtain ⟨k,C,hC,h⟩ := hg _ hJ _ hε
  refine ⟨C * √(volume.real J), k+1, by positivity, fun ψ hψ hs R hR h2 Y hY ↦
    ⟨test (aggregate q c) Y ψ, ?_, ?_⟩⟩
  · refine (test_sum c (by linarith) (.of_support_subset_isCompact hJ hs)).congr_fun fun v ↦ ?_
    by_cases hv : v ∈ U
    · simp [c, hv, logAt, weight, mul_assoc]
    · simp [c, hv]
  · rw [mul_right_comm C, mul_assoc (C * _)]
    rw [show ε = 1/2-1/2+ε by ring]
    refine h Y hY ψ hψ hs _ (by positivity) (fun j hj t ↦ (deriv_bound hψ hJ hs j t).trans ?_)
    exact mul_le_mul_of_nonneg_left
      (sqrt_le_iff.mpr ⟨hR,h2 _ (Nat.succ_le_succ hj)⟩) (sqrt_nonneg _)

/-! ## Nonvanishing -/

namespace TwistLocal

variable {A} {τ : Rho (Galois K)} {s : FinitePrime K → Multiset ℂ}

private lemma Packet.log (p : Packet A τ s) (h : τ.Artin) :
    ∃ f, Log.IsLog (D s).factor (1/2) f := by
  have := h.finite_quotient
  let M := Rho.of (show Representation ℂ _ τ from QuotientGroup.lift _ τ.ρ le_rfl)
  rw [factor]
  refine Log.single_mild (goodQ_q K) (by norm_num) p.valid
    (mild A (QuotientGroup.mk' τ.ρ.ker) (by rwa [QuotientGroup.ker_mk'])
      M.dual.char M.dual.char_conj _ (p.input h _ _ ?_))
  intro g
  rw [Rho.char_dual, ← map_inv]
  rfl

end TwistLocal

open TwistLocal

public theorem nonvanishing_pf : Nonvanishing := by
  intro K _ _ X hX
  refine ⟨hX.eulerOk, ?_⟩
  let := choices K
  let A := hX.av
  intro V _ _ _ ρ h
  change (Rho.of ρ).Artin at h
  obtain ⟨s,p⟩ := exists_packet A h
  refine ⟨⟨_, (p.twist _).mpr rfl, fun _ ↦ (p.twist _).mp⟩, ?_⟩
  intro D' hD
  rw [(p.twist _).mp hD]
  obtain ⟨f,hf⟩ := p.log h
  refine ⟨?_, f, ?_, ?_, hf.tends, ?_, ?_⟩
  · intro z hz
    have hz' : 1/2 + 1 < z.re := by linarith
    exact ⟨hf.factor_ne hz', hf.absolute z hz', (hf.hasProd z hz').multipliable.hasProd⟩
  · rw [show (1 : ℝ) = 1/2 + 1/2 by norm_num]
    exact hf.analytic
  · exact fun z hz ↦ (hf.hasProd z (by linarith)).tprod_eq.symm
  · exact fun a ha ↦ hf.growth_norm a (by linarith)
  · rw [TwistLocal.factor] at hf
    exact fun hr ↦ hf.pos (goodQ_q K) p.valid (p.real hr)

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P7
