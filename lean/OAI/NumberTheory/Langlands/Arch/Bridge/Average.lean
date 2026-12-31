module

public import OAI.NumberTheory.Langlands.Arch.Bridge.Slow
public import OAI.LieTheory.Langlands.FiniteDM
import OAI.LieTheory.Langlands.IBP
import OAI.NumberTheory.Langlands.HilbRep.SmoothPlot
import OAI.NumberTheory.Langlands.AdSmooth
import OAI.NumberTheory.Langlands.Arch.Bridge.Double
import OAI.LieTheory.Langlands.Bump
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-!
# Unipotent averaging preserves slow growth through differential operators

We finish the bridge. On the functional side each derivative breaks into
lower triangular directions, for which we have control (allowing losses in
the simple ratios), and upper unipotent directions, which can be transferred
to the averaging kernel. The induction permits any smooth compactly supported
kernel on the upper unipotent group throughout.
-/

noncomputable section

namespace OAI.NumberTheory.Langlands.Arch.Bridge

open LieTheory.Langlands

open MGL _root_.MeasureTheory LieAlg

variable {n : ℕ} {K : Type} [NontriviallyNormedField K] [LocalFld K] [IsArch K]
  [MeasurableSpace K] [BorelSpace K] {π : HilbRep (MGL n K)} {c : ℝ}

local notation "N" => unip n K
local notation "𝔤" => LieAlg (MGL n K)
local notation "dn" => Measure.inv (Measure.haar : Measure N)

private def avg (T : π.Smooth →L[ℂ] ℂ) (β : N → ℂ) (v : π.Smooth) :=
  ∫ u : N, β u * T (π.sρ u.val v) ∂dn

private def Stable (c : ℝ) (T : π.Smooth →L[ℂ] ℂ) : Prop :=
  ∀ β, Smooth β → HasCompactSupport β → Slow c (avg T β)

private lemma stable_good {f : π →L[ℂ] ℂ} (hf : Good c f) : Stable c (f.comp π.sVal) := by
  intro β hβ sβ
  have hβi : Integrable β dn := hβ.continuous.integrable_of_hasCompactSupport sβ
  obtain ⟨d,l,C,hC,h⟩ := hf _ (IsCompact.image sβ continuous_subtype_val)
  refine ⟨d,l,(∫ u, ‖β u‖ ∂dn)*C, mul_nonneg (integral_nonneg (fun _ => norm_nonneg _)) hC,
    fun _ a v => ?_⟩
  dsimp only [avg]
  rw [mul_assoc _ C, mul_assoc (∫ u, ‖β u‖ ∂dn), mul_assoc (∫ u, ‖β u‖ ∂dn),
    ← integral_mul_const]
  refine norm_integral_le_of_norm_le (hβi.norm.mul_const _) (Filter.Eventually.of_forall fun u => ?_)
  rw [norm_mul]
  by_cases hz : β u = 0
  · simp [hz]
  refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
  have hu := h ⟨u.val,u,subset_tsupport _ hz,rfl⟩ a v
  simp only [map_mul] at hu
  exact hu

variable {T : π.Smooth →L[ℂ] ℂ}

private def sub : N →ₜ* MGL n K := ⟨(unip n K).subtype,continuous_subtype_val⟩

omit [MeasurableSpace K] [BorelSpace K] in
private lemma smooth_N (T : π.Smooth →L[ℂ] ℂ) (v : π.Smooth) :
    Smooth (fun u : N => T (π.sρ u.val v)) :=
  (π.orbit_clm_smooth T v).comp_hom sub

private lemma by_parts (Y : LieAlg N) {β : N → ℂ} (hβ : Smooth β) (sβ : HasCompactSupport β) :
    ∃ γ, Smooth γ ∧ HasCompactSupport γ ∧ ∀ f : N → ℂ, Smooth f →
      (∫ u, β u * leftDeriv Y f u ∂dn) = ∫ u, γ u * f u ∂dn := by
  refine ⟨_, (hβ.smooth_leftDeriv Y).neg, (sβ.leftDeriv Y).neg, fun f hf => ?_⟩
  simp only [neg_mul, integral_neg]
  exact integral_smul_leftDeriv (hβ.of_le (by simp)) sβ (hf.of_le (by simp)) Y

private lemma slow_X (hT : Stable c T) {X : 𝔤} (hX : Lower X ∨ Upper X)
    {β : N → ℂ} (hβ : Smooth β) (sβ : HasCompactSupport β) :
    Slow c (fun v => avg T β (π.dρ X v)) := by
  rcases hX with hX | ⟨Y,hY⟩
  · exact (hT β hβ sβ).lower hX
  · obtain ⟨γ,hγ,sγ,e⟩ := by_parts Y hβ sβ
    suffices (fun v => avg T β (π.dρ X v)) = avg T γ by rw [this]; exact hT γ hγ sγ
    funext v
    have d (u : N) :
        leftDeriv Y (fun g : N => T (π.sρ g.val v)) u = T (π.sρ u.val (π.dρ X v)) := by
      apply (((smooth_N T v).isCAt u).hasDerivAt (by simp) Y).unique
      simp only [Subgroup.coe_mul, hY]
      exact coeff_deriv T v X u.val
    simpa only [avg,d] using e _ (smooth_N T v)

private lemma avg_integrable (T : π.Smooth →L[ℂ] ℂ) (v : π.Smooth)
    {β : N → ℂ} (hβ : Smooth β) (sβ : HasCompactSupport β) :
    Integrable (fun u : N => β u * T (π.sρ u.val v)) dn :=
  (hβ.mul (smooth_N T v)).continuous.integrable_of_hasCompactSupport sβ.mul_right

variable [NormedAlgebra ℝ K]

private lemma Stable.deriv (hT : Stable c T) (Y : 𝔤) : Stable c (T.comp (π.dρ Y)) := by
  intro β hβ sβ
  obtain ⟨ι,b,hb⟩ := basis (n := n) (K := K)
  let := Fintype.ofEquiv _ ((Module.finBasis ..).indexEquiv b)
  let γ (i : ι) (u : N) := β u * (b.coord i (Ad u.val⁻¹ Y) : ℂ)
  have hγ i : Smooth (γ i) :=
    hβ.mul ((((isC_Ad Y).comp_inv.comp_hom sub).postcomp
      (b.coord i).toContinuousLinearMap.contDiff).postcomp Complex.ofRealCLM.contDiff)
  have sγ i : HasCompactSupport (γ i) := sβ.mul_right
  have e : avg (T.comp (π.dρ Y)) β = fun v => ∑ i, avg T (γ i) (π.dρ (b i) v) := by
    funext v
    unfold avg
    rw [← integral_finsetSum _ (fun i _ => avg_integrable T _ (hγ i) (sγ i))]
    congr 1
    funext u
    rw [ContinuousLinearMap.comp_apply, π.dρ_sρ, π.dρ_basis b, map_sum, map_sum,
      Finset.mul_sum]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [ContinuousLinearMap.map_smul_of_tower, ContinuousLinearMap.map_smul_of_tower, Complex.real_smul, ← mul_assoc]
  rw [e]
  exact Slow.sum _ (fun i => slow_X hT (hb i) (hγ i) (sγ i))

private lemma Stable.derivs (hT : Stable c T) (xs : List 𝔤) : Stable c (T.comp (π.dρs xs)) := by
  induction xs generalizing T with
  | nil => exact hT
  | cons X xs ih => exact ih (hT.deriv X)

variable [FiniteDM.{0}]

private lemma stable (hav : AvgCoeff c π) (T : π.Smooth →L[ℂ] ℂ) : Stable c T := by
  obtain ⟨ι,s,xs,f,hf,e⟩ := decompose hav T
  let S i := ((f i).comp π.sVal).comp (π.dρs (xs i))
  intro β hβ sβ
  have eq : avg T β = fun v => ∑ i ∈ s, avg (S i) β v := by
    funext v
    unfold avg
    rw [← integral_finsetSum _ (fun i _ => avg_integrable (S i) v hβ sβ)]
    congr 1
    funext u
    rw [e, Finset.mul_sum]
    rfl
  rw [eq]
  exact Slow.sum s (fun i => ((stable_good (hf i)).derivs (xs i)) β hβ sβ)

private lemma slow (hav : AvgCoeff c π) (ψ : AddCharacter K) (hT : T ∈ wh ψ π) :
    Slow c T := by
  by_cases hz : ∀ v, T v = 0
  · exact ⟨0, 0, 0, le_rfl, fun _ _ _ => by simp [hz]⟩
  obtain ⟨w,hw⟩ : ∃ w, T w = 1 := by
    obtain ⟨w,hw⟩ := not_forall.mp hz
    exact ⟨(T w)⁻¹ • w, by rw [map_smul, smul_eq_mul, inv_mul_cancel₀ hw]⟩
  obtain ⟨b,hb,sb,-,-,eb⟩ := exists_smooth_nonneg_integral_one dn (x := 1) Filter.univ_mem
  let β (u : N) := (b u : ℂ) * T (π.sρ (u⁻¹).val w)
  have e : avg T β = T := by
    funext v
    calc
      avg T β v = ∫ u, (b u : ℂ) * T v ∂dn := by
        unfold avg
        congr 1
        funext u
        unfold β
        rw [hT, hw, mul_one, hT, mul_assoc, ← mul_assoc (ψ.whit _), ← map_mul,
          inv_mul_cancel, map_one, one_mul]
      _ = _ := by rw [integral_mul_const, integral_complex_ofReal, eb, Complex.ofReal_one, one_mul]
  rw [← e]
  exact stable hav T β ((hb.postcomp Complex.ofRealCLM.contDiff).mul (smooth_N T w).comp_inv)
    ((sb.comp_left Complex.ofReal_zero).mul_right)

public lemma whDecay {b : ℝ} (h : ∀ c > b, AvgCoeff c π) : WhDecay b π :=
  whDecay_of_slow (fun c hc ψ _ hT => slow (h c hc) ψ hT)

end OAI.NumberTheory.Langlands.Arch.Bridge
