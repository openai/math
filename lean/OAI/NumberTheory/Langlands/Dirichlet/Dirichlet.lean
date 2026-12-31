module

public import OAI.NumberTheory.Langlands.EulerData.LFuncDefs
public import Mathlib.NumberTheory.LSeries.DirichletContinuation
import OAI.NumberTheory.Langlands.LFunctionContinuation
import OAI.NumberTheory.Langlands.PlacesRational
import Mathlib.NumberTheory.MulChar.Lemmas

/-!
# Euler data of a primitive Dirichlet character
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.Dirichlet

open Filter Complex
open scoped Topology ComplexConjugate

set_option autoImplicit false

variable {N : ℕ} (χ : DirichletCharacter ℂ N)

open scoped Classical in
def parity : ℂ := if χ.Even then 0 else 1

variable {s : ℂ}

def data [NeZero N] : EulerData ℚ where
  roots v := {χ v.p.val}
  arch _ := {parity χ}
  conductor := N
  conductor_pos := by exact_mod_cast NeZero.pos N

variable [NeZero N]

lemma shifts : (data χ).shifts = {parity χ} := by simp [EulerData.shifts, data]

lemma tempered : (data χ).Tempered where
  growth :=
    { card_bdd := ⟨1, by simp [data]⟩
      norm_le := by
        simp [data]
        exact fun v ↦ χ.norm_le_one _ }
  shifts_nonneg := by
    rw [shifts]
    simp only [Multiset.mem_singleton, forall_eq]
    unfold parity; split <;> simp

lemma arch : (data χ).archFactor s = χ.gammaFactor s := by
  classical
  rw [EulerData.archFactor_apply, shifts]
  simp [parity, DirichletCharacter.gammaFactor]
  split <;> simp

lemma prod (hs : 1 < s.re) :
    (data χ).eulerProduct s = χ.completedLFunction s / (data χ).archFactor s := by
  rw [arch, ← χ.LFunction_eq_completed_div_gammaFactor s (.inl (by rintro rfl; norm_num at hs)),
    χ.LFunction_eq_LSeries hs, ← χ.LSeries_eulerProduct_tprod hs,
    ← FinPlace.ratEquiv.tprod_eq]
  simp [EulerData.eulerProduct, EulerData.localFinite_apply, data]

lemma analytic (hs : s ≠ 0) (hs' : s ≠ 1) : AnalyticAt ℂ χ.completedLFunction s := by
  rw [analyticAt_iff_eventually_differentiableAt]
  filter_upwards [eventually_ne_nhds hs,eventually_ne_nhds hs'] with z h h'
  exact χ.differentiableAt_completedLFunction z (.inl h) (.inl h')

variable {χ}

private lemma mero (h : χ ≠ 1 ∨ N = 1) : Meromorphic χ.completedLFunction := by
  rcases h with h|rfl
  · exact fun _ ↦ ((DirichletCharacter.differentiable_completedLFunction h).analyticAt _).meromorphicAt
  rw [DirichletCharacter.completedLFunction_modOne_eq, funext completedRiemannZeta_eq]
  intro s
  exact (((differentiable_completedZeta₀.analyticAt _).meromorphicAt).sub
    (analyticAt_const.meromorphicAt.div analyticAt_id.meromorphicAt)).sub
      (analyticAt_const.meromorphicAt.div (analyticAt_const.meromorphicAt.sub analyticAt_id.meromorphicAt))

private lemma main (h : χ ≠ 1 ∨ N = 1) :
    (data χ).HasContinuation ∧
    ∀ z : ℂ, z ≠ 0 → z ≠ 1 →
      (data χ).completed z = (N : ℂ) ^ (z/2) * χ.completedLFunction z := by
  have nz (z : ℂ) (hz : 1 < z.re) : χ.completedLFunction z ≠ 0 := by
    have := (tempered χ).growth.eulerProduct_ne_zero (show 0+1 < z.re by simpa)
    rw [prod χ hz] at this
    intro he; simp [he] at this
  have hn : ∃ z, meromorphicOrderAt χ.completedLFunction z ≠ ⊤ := by
    refine ⟨2, fun he ↦ ?_⟩
    have : ∀ᶠ z : ℂ in 𝓝[≠] 2, 1 < z.re :=
      (continuous_re.continuousAt.eventually (lt_mem_nhds (by norm_num))).filter_mono
        nhdsWithin_le_nhds
    obtain ⟨z,hz,h0⟩ := (this.and (meromorphicOrderAt_eq_top_iff.mp he)).exists
    exact nz z hz h0
  let f := MerUnits.of _ (mero h) hn
  have eq (z : ℂ) (hz : z ≠ 0) (hz' : z ≠ 1) : f z = χ.completedLFunction z :=
    Mer.apply_eq (f := f.val) (MerUnits.eventuallyEq_of ..)
      (analytic χ hz hz').meromorphicNFAt
  have hc : (data χ).Continues (f / (data χ).archFactor) := by
    refine ⟨⟨0,(tempered χ).growth⟩, ?_⟩
    filter_upwards [tendsto_comap.eventually (eventually_gt_atTop 1)] with z hz
    rw [prod χ hz, MerUnits.div_apply _ ((tempered χ).archFactor_ne_zero (by linarith)),
      eq z] <;> rintro rfl <;> norm_num at hz
  refine ⟨hc.hasContinuation, fun z hz hz' ↦ ?_⟩
  rw [EulerData.completed, hc.L_eq, mul_assoc, mul_div_cancel,
    MerUnits.mul_apply_left ((data χ).conductorFactor_ne_zero z),
    EulerData.conductorFactor_apply, eq z hz hz']
  simp [data]

lemma bar (χ : DirichletCharacter ℂ N) : (data χ).bar = data χ⁻¹ := by
  classical
  have e (a : ZMod N) : conj (χ a) = χ⁻¹ a := MulChar.star_apply' ..
  have h : (χ⁻¹).Even ↔ χ.Even := by
    rw [DirichletCharacter.Even, ← e, ← map_one (starRingEnd ℂ), (starRingEnd ℂ).injective.eq_iff]
    rfl
  have h' : conj (parity χ) = parity χ⁻¹ := by simp [parity,h]
  apply EulerData.ext <;> simp [EulerData.bar, data, e,h']

variable (hp : χ.IsPrimitive)
include hp

private lemma ordinary : χ ≠ 1 ∨ N = 1 := by
  refine or_iff_not_imp_left.mpr ?_
  simp only [not_not]
  rintro rfl
  simpa [DirichletCharacter.conductor_one] using hp.symm

lemma continuation : (data χ).HasContinuation := (main (ordinary hp)).1

lemma completed (hz : s ≠ 0) (hz' : s ≠ 1) :
    (data χ).completed s = (N : ℂ) ^ (s/2) * χ.completedLFunction s :=
  (main (ordinary hp)).2 s hz hz'

lemma fe : ∃ ε : ℂˣ, (ε : ℂ) = χ.rootNumber ∧ (data χ).HasFE ε := by
  have e : ∀ᶠ z : ℂ in 𝓝[≠] 0, (data χ).completed z =
      χ.rootNumber * conj ((data χ).completed (1 - conj z)) := by
    have h : χ⁻¹ ≠ 1 ∨ N = 1 := by simpa using ordinary hp
    filter_upwards [self_mem_nhdsWithin,
      (eventually_ne_nhds zero_ne_one).filter_mono nhdsWithin_le_nhds] with z hz hz'
    change z ≠ 0 at hz
    have e := (main h).2 (1-z) (sub_ne_zero.mpr (Ne.symm hz')) (by simpa)

    rw [← bar, (continuation hp).completed_bar, MerUnits.conjugate_apply, map_sub, map_one] at e
    have h' := hp.completedLFunction_one_sub (1-z)
    rw [sub_sub_cancel] at h'
    rw [completed hp hz hz', h', e, show (1-z)/2 = z/2 + (1-z-1/2) by ring,
      cpow_add _ _ (by exact_mod_cast NeZero.ne N)]
    ring
  have hn : χ.rootNumber ≠ 0 := by
    obtain ⟨z,hz,hn⟩ := (e.and ((data χ).completed.eventually_ne_zero 0)).exists
    intro he
    exact hn (by rw [hz,he,zero_mul])
  refine ⟨Units.mk0 _ hn, rfl, EulerData.hasFE_iff.mpr (MerUnits.eq_of_eventuallyEq (z := 0) ?_)⟩
  simpa [EventuallyEq] using e

end OAI.NumberTheory.Langlands.Dirichlet
