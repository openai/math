module
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.Pick.Contraction
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.EvolutionDefs
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.EvolutionCoeff
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.LinearEq.EvolutionClosed
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.CauchyPairLinear
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.HScale.WaveEvolutionTimeAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.CauchyBridge
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.Weight

/-!
# Linear pair energy estimates in exponential weights

Uniform in the equation and time interval given coefficient
bounds and length bound.
-/

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.Pick

set_option autoImplicit false

open Set MeasureTheory
open scoped Accelerate FastAdditive

private lemma plain_energy (ι) [Fintype ι] {n : ℕ} (hn : 4 ≤ n) (B : ℝ) :
    ∃ C > 0, ∀ {I : Win}, I.len ≤ B →
      ∀ {A : LinearEq ι}, A.Bounds .raw I.set n B B →
      ∀ {y f : ℝ → Y ι}, YPath n I.set y → YPath n I.set f →
      A.pairEq f y I.set → ∀ t ∈ I.set,
      ynorm n (y t) ≤ C * (ynorm n (y I.t₀) + ∫ s in uIcc I.t₀ t, ynorm n (f s)) := by
  obtain ⟨C, hC, op⟩ := LinearEq.uniform_fixed ι .raw n B B B
  obtain ⟨D, hD, comp⟩ := ynorm_real_comparison ι
  have hn' : 1 ≤ n := by omega
  specialize @comp n hn'
  refine ⟨D * C * D, by positivity, ?_⟩
  intro I hI A hA y f hy hf he t ht

  -- Apply Duhamel to the corresponding Fourier evolution.
  have sol : A.Solves .raw I.set (fun s => (y s).realState) (fun s => (f s).realState) := by
    refine (LinearEq.pairEq_iff I.lt hA.low.cont (fun s hs => (hA.low.bd s hs).has.per)
      ((hy.lower hn).mapVal Complex.ofRealCLM)
      ((hf.lower (by omega)).mapVal Complex.ofRealCLM)).mp ?_
    exact he.mapVal (hy.lower hn) Complex.ofRealCLM
  have int := (hf.realState hn').intble (μ := volume) isCompact_Icc
  have du := hA.valid.duhamel (hy.realState hn') sol int I.mem ht

  -- Bound data and source in the Fourier norms.
  have seg := ordConnected_Icc.uIcc_subset I.mem ht
  let F := ∫ s in uIcc I.t₀ t, ynorm n (f s)
  have bx := (hy.has _ I.mem).realState hn' |>.bd.mono (comp (hy.has _ I.mem)).1
  have mass : (Wave.Y ι).Mass n (fun s => (f s).realState)
      (volume.restrict (uIcc I.t₀ t)) (D*F) := by
    have h := int.subset seg
    refine ⟨h, ?_⟩
    unfold F
    rw [← integral_const_mul]
    exact setIntegral_mono_on h.int
      (((hf.ynorm.mono seg).integrableOn_compact isCompact_Icc).integrable.const_mul D)
      measurableSet_Icc (fun s hs => (comp (hf.has s (seg hs))).1)
  have est := hA.valid.bd_run I.mem ht (fun p hp => op hA ht (seg hp)
    ((abs_sub_right_of_mem_uIcc hp).trans ((Win.time ht).trans hI))) bx mass
  rw [← du] at est
  refine (comp (hy.has t ht)).2.trans
    ((mul_le_mul_of_nonneg_left est.norm_le hD.le).trans ?_)
  rw [← mul_add, ← mul_assoc, ← mul_assoc]

/-- Weighted estimate adapted to contractions and invariant balls. Designed
to handle an additive error F paying the length of the interval, together
with the unknown itself on the RHS. -/
def WeightEst {ι} [Fintype ι] (n : ℕ) (I : Win) (L K C : ℝ) (y f : ℝ → Y ι) :=
  ∀ {D F e}, ynorm n (y I.t₀) ≤ D → 0 ≤ F → 0 ≤ e →
  (∀ t ∈ I.set, ynorm n (f t) ≤ F + L * (ynorm n (y t) + e * I.w K t)) →
  Env n I K (C * (D + I.len*F) + e/2) y

lemma energy (ι) [Fintype ι] {n : ℕ} (hn : 4 ≤ n)
    (B : ℝ) {L : ℝ} (hL : 0 < L) :
    ∃ K > 0, ∃ C > 0, ∀ {I : Win}, I.len ≤ B →
      ∀ {A : LinearEq ι}, A.Bounds .raw I.set n B B →
      ∀ {y f}, YPath n I.set y → YPath n I.set f → A.pairEq f y I.set →
      WeightEst n I L K C y f := by
  obtain ⟨C, hC, h⟩ := plain_energy ι hn B
  let K := 4*C*L
  have hK : 0 < K := by unfold K; positivity
  refine ⟨K, hK, 2*C, by positivity, ?_⟩
  intro I hi A ha y f hy hf he D F e hd hF e0 hf' t ht
  have d := ynorm_nonneg n (y I.t₀)
  refine (Weight.weighted hC.le hL.le hF d e0 (zero_add K).le ordConnected_Icc I.mem
    hy.ynorm (fun _ _ => ynorm_nonneg ..)
    (hf.ynorm.integrableOn_compact isCompact_Icc) ?_ ?_ t ht).trans ?_
  · intro s hs
    simpa only [zero_mul, Real.exp_zero, mul_one, integral_const_mul, ← mul_add] using
      h hi ha hy hf he s hs
  · intro s hs
    refine (hf' s hs).trans ?_
    calc
      _ ≤ F * I.w K s + L * (ynorm n (y s) + e * I.w K s) :=
        add_le_add (le_mul_of_one_le_right hF (I.w_ge hK.le s)) le_rfl
      _ = _ := by unfold Win.w; ring
  · refine mul_le_mul_of_nonneg_right ?_ I.w_pos.le
    rw [mul_comm F]
    gcongr
    exact Win.time ht

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.Pick
