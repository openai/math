module

public import OAI.NumberTheory.Langlands.FiniteRS.EqualOps
public import OAI.NumberTheory.Langlands.Uniformizer
import OAI.NumberTheory.Langlands.FiniteRS.CompareCross
import OAI.NumberTheory.Langlands.SmRep.DualLength
import OAI.NumberTheory.Langlands.FiniteRS.Tiny
import OAI.NumberTheory.Langlands.FiniteRS.EqualScale
import OAI.NumberTheory.Langlands.MGL.LastRow
import OAI.NumberTheory.Langlands.FiniteRS.JacquetGrowth

/-! # Shell test at scalar resonance -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.FiniteRS

open Filter _root_.MeasureTheory Matrix.GeneralLinearGroup BZ MGL

variable {K : Type} [NontriviallyNormedField K] [LocalFld K] [IsUltrametricDist K]
  {m : ℕ} {ψ : AddCharacter K} {π τ : SmRep (MGL m K)}
  {W W' : MGL m K → ℂ} {Φ : (Fin m → K) → ℂ}
  [MeasurableSpace K] [BorelSpace K] {μ : Measure (MGL m K)}

local notation "ϖ" => uniformizer K
local notation "p" => scalar (Fin m) ϖ

def band (Φ : (Fin m → K) → ℂ) := Φ - vecT Φ p⁻¹

/-- Scalar at shift s, for center characters ω and χ. -/
def res (ω χ : LocalChar K) (m : ℕ) (s : ℂ) :=
  (ω ϖ : ℂ) * χ ϖ * nu s (scalar (Fin m) ϖ)

def traceI (μ : Measure (MGL m K))
    (W W' : MGL m K → ℂ) (Φ : (Fin m → K) → ℂ) (s : ℂ) :=
  ∫ x, primal (d:=0) W W' Φ s x ∂μ

variable {ω χ : LocalChar K}

lemma trace_diag (hμ : IsMeasure μ) (t : Tests (d:=0) ψ π τ W W' Φ)
    (s : ℂ) (g : MGL m K) :
    traceI μ (R W g) (R W' g) (vecT Φ g) s * nu s g = traceI μ W W' Φ s := by
  have e := (hμ.right (t.primal_lc s).continuous.measurable (t.primal_inv s) g).integral_eq
  simp only [primal_mul,ul,embedUL_refl,Nat.cast_zero,zero_div,sub_zero] at e
  rw [traceI, ← integral_mul_const]
  exact e

omit [MeasurableSpace K] [BorelSpace K] in
lemma Tests.move (t : Tests (d:=0) ψ π τ W W' Φ) :
    Tests (d:=0) ψ π τ W W' (vecT Φ p⁻¹) :=
  ⟨t.hw,t.hw',sb_vecT t.sb _⟩

lemma trace_center (hμ : IsMeasure μ) (hπ : HasCentral π ω) (hτ : HasCentral τ χ)
    (t : Tests (d:=0) ψ π τ W W' Φ) (s : ℂ) :
    traceI μ W W' (vecT Φ p⁻¹) s = res ω χ m s * traceI μ W W' Φ s := by
  rw [← trace_diag hμ t.move s p,traceI,traceI,← integral_mul_const,← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with x
  simp only [primal_equal, RS.ieqFn,vecT,Matrix.vecMul_vecMul,Units.mul_inv,Matrix.vecMul_one,R,
    ← scalar_commute ϖ x, wh_center hπ t.hw, wh_center hτ t.hw', res]
  ring

omit [IsUltrametricDist K] [BorelSpace K] in
lemma trace_sub {F : (Fin m → K) → ℂ} {s : ℂ}
    (i : Integrable (primal (d:=0) W W' Φ s) μ) (j : Integrable (primal (d:=0) W W' F s) μ) :
    traceI μ W W' (Φ-F) s = traceI μ W W' Φ s - traceI μ W W' F s := by
  rw [traceI,traceI,traceI,← integral_sub i j]
  simp [primal,mul_sub,sub_mul]

lemma trace_shell (hμ : IsMeasure μ) (hπ : HasCentral π ω) (hτ : HasCentral τ χ)
    (t : Tests (d:=0) ψ π τ W W' Φ) {s : ℂ}
    (i : Integrable (primal (d:=0) W W' Φ s) μ)
    (j : Integrable (primal (d:=0) W W' (vecT Φ p⁻¹) s) μ) :
    traceI μ W W' (band Φ) s = (1-res ω χ m s) * traceI μ W W' Φ s := by
  rw [band,trace_sub i j,trace_center hμ hπ hτ t,sub_mul,one_mul]

omit [MeasurableSpace K] [BorelSpace K] in
lemma Tests.toShell (t : Tests (d:=0) ψ π τ W W' Φ) :
    Tests (d:=0) ψ π τ W W' (band Φ) :=
  ⟨t.hw,t.hw',t.sb.sub_ultra t.move.sb⟩

omit [MeasurableSpace K] [BorelSpace K] in
lemma shell_zero : band Φ 0 = 0 := by simp [band,vecT]

variable [Analysis] (good : Good (d:=0) ψ π τ μ) (hc : Cuspidal π)

include good hc

lemma shell_value (t : Tests (d:=0) ψ π τ W W' Φ) (s : ℂ) :
    Value μ (primal (d:=0) W W' (band Φ)) (primalZ (d:=0) μ W W' (band Φ)) s :=
  good.primal_cusp t.toShell hc (.inr shell_zero) _

variable (hπ : HasCentral π ω) (hτ : HasCentral τ χ)
  {s : ℂ} (hr : res ω χ m s = 1)

include hπ hτ hr

private lemma trace_shell_zero (t : Tests (d:=0) ψ π τ W W' Φ) (hz : Φ 0 = 0) :
    traceI μ W W' (band Φ) s = 0 := by
  rw [trace_shell good.measure hπ hτ t
    (good.primal_cusp t hc (.inr hz) _).integrable
    (good.primal_cusp t.move hc (.inr (by simp [vecT,hz])) _).integrable,
    hr,sub_self,zero_mul]

lemma trace_shell_congr (t : Tests (d:=0) ψ π τ W W' Φ)
    {F} (hF : IsLocalSB F) (he : Φ 0 = F 0) :
    traceI μ W W' (band Φ) s = traceI μ W W' (band F) s := by
  have u : Tests (d:=0) ψ π τ W W' F := ⟨t.hw,t.hw',hF⟩
  rw [← sub_eq_zero, ← trace_sub (shell_value good hc t s).integrable
    (shell_value good hc u s).integrable, show band Φ-band F = band (Φ-F) from
    sub_sub_sub_comm ..]
  exact trace_shell_zero good hc hπ hτ hr ⟨t.hw,t.hw',t.sb.sub_ultra hF⟩ (sub_eq_zero.mpr he)

lemma trace_shell_inv (t : Tests (d:=0) ψ π τ W W' Φ) (g : MGL m K) :
    traceI μ (R W g) (R W' g) (band Φ) s * nu s g = traceI μ W W' (band Φ) s := by
  have u : Tests (d:=0) ψ π τ (R (G:=MGL m K) W g) (R W' g) Φ :=
    ⟨Whittaker_right t.hw _,Whittaker_right t.hw' _,t.sb⟩
  rw [trace_shell_congr good hc hπ hτ hr u (sb_vecT t.sb g) (by simp [vecT])]
  have e : band (vecT Φ g) = vecT (band Φ) g := by
    ext y
    simp only [band,vecT,Pi.sub_apply,Matrix.vecMul_vecMul,← Units.val_mul]
    rw [← map_inv,scalar_commute]
  rw [e]
  exact trace_diag good.measure t.toShell ..

lemma shell_ne_iso (t : Tests (d:=0) ψ π τ W W' Φ)
    (hne : traceI μ W W' (band Φ) s ≠ 0) :
    (π.detTwist (.normPow K s)).IsIso τ.dual := by
  obtain ⟨L,hL⟩ := good.left.exists_wh
  obtain ⟨M,hM⟩ := good.right.exists_wh
  have tests (x : π) (y : τ) : Tests (d:=0) ψ π τ (whFn L x) (whFn M y) Φ :=
    ⟨whFn_mem _ _,whFn_mem _ _,t.sb⟩
  have i (x y) := (shell_value good hc (tests x y) s).integrable
  obtain ⟨b,e⟩ : ∃ b : π →ₗ[ℂ] τ →ₗ[ℂ] ℂ,
      ∀ x y, b x y = traceI μ (whFn L x) (whFn M y) (band Φ) s := by
    refine ⟨LinearMap.mk₂ ℂ (fun x y => traceI μ (whFn L x) (whFn M y) (band Φ) s)
      ?_ ?_ ?_ ?_,fun _ _ => rfl⟩
    all_goals
      intros
      unfold traceI
      first
      | rw [← integral_smul]
      | rw [← integral_add (i ..) (i ..)]
      apply integral_congr_ae
      filter_upwards
      simp only [primal,map_add,map_smul,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
      intros; ring
  have hi (g : MGL m K) (x : π) (y : τ) :
      b ((π.detTwist (.normPow K s)).ρ g x) (τ.ρ g y) = b x y := by
    rw [SmRep.detTwist_ρ,normPow_det,map_smul,LinearMap.smul_apply,e,e,whFn_ρ,whFn_ρ,
      smul_eq_mul,mul_comm]
    exact trace_shell_inv good hc hπ hτ hr (tests x y) g
  apply (good.left.twist _).irred.isIso good.right.dual.irred
    (f := SmRep.Hom.ofPairing _ _ b hi)
  intro h
  obtain ⟨x,rfl⟩ := good.left.model hL t.hw
  obtain ⟨y,rfl⟩ := good.right.model hM t.hw'
  rw [← e, ← SmRep.Hom.eval_ofPairing (π.detTwist (.normPow K s)) _ _ hi,h] at hne
  exact hne (by simp)

omit hπ hτ hr

open scoped ComplexConjugate

lemma shell_positive (he : (π.conjugate.detTwist (.normPow K (-s))).IsIso τ) :
    ∃ W W' Φ, Tests (d:=0) ψ π τ W W' Φ ∧ traceI μ W W' (band Φ) s ≠ 0 := by
  obtain ⟨_,hL⟩ := good.left.exists_wh
  obtain ⟨W,hw,h⟩ := wh_one hL
  let W' := twistW (conj ∘ W) (LocalChar.normPow K (-s))
  have hw' : W' ∈ Whittaker ψ⁻¹ τ := by
    rw [← he.whittaker_eq]
    exact whittaker_detTwist (whittaker_conjugate hw) _
  let r := ‖lastRow (1 : MGL m K)‖
  have hr : 0 < r := norm_pos_iff.mpr (by rw [lastRow_one]; exact eLast_ne_zero good.pos.ne')
  let Φ := (Metric.closedBall (0 : Fin m → K) r).indicator (fun _ => (1 : ℂ))
  have t : Tests (d:=0) ψ π τ W W' Φ :=
    ⟨hw,hw',.indicator (IsUltrametricDist.isOpen_closedBall _ hr.ne')
      (isCompact_closedBall ..) _⟩
  refine ⟨_,_,_,t,?_⟩
  suffices 0 < (traceI μ W W' (band Φ) s).re by intro e; simp [e] at this
  have b : 1 < ‖(ϖ:K)⁻¹‖ := by
    rw [norm_inv]
    exact (one_lt_inv₀ (norm_pos_iff.mpr (Units.ne_zero _))).mpr (norm_uniformizer_lt_one _)
  have comp (x : MGL m K) :
      (primal (d:=0) W W' (band Φ) s x).re =
        if ‖lastRow x‖ ≤ r ∧ r < ‖((ϖ : K)⁻¹)‖ * ‖lastRow x‖ then
          Complex.normSq (W x) else 0 := by
    have e : W x * W' x * nu s x = ↑(Complex.normSq (W x)) := by
      dsimp only [W',twistW,Function.comp_apply]
      rw [normPow_det,← mul_assoc,Complex.mul_conj,mul_assoc,← nu_add]
      simp
    rw [primal_equal,RS.ieqFn,mul_right_comm,e,band,Pi.sub_apply,vecT,← lastRow_mul,
      ← map_inv,row_scalar,Units.val_inv_eq_inv_val]
    simp only [Φ, Set.indicator, mem_closedBall_zero_iff, norm_smul]
    have := le_mul_of_one_le_left (norm_nonneg (lastRow x)) b.le
    generalize ‖(ϖ:K)⁻¹‖ * ‖lastRow x‖ = b at this ⊢
    by_cases h : b ≤ r
    · simp [this.trans h,h,not_lt.mpr h]
    · by_cases a : ‖lastRow x‖ ≤ r <;> simp [a,h,lt_of_not_ge h]
  apply good.measure.integral_re_pos (t.toShell.primal_lc _).continuous
    (t.toShell.primal_inv _) (shell_value good hc t _).integrable (x:=1)
  · intro x
    rw [comp]
    split <;> simp [Complex.normSq_nonneg]
  · rw [comp, ite_eq_left ⟨le_rfl, lt_mul_of_one_lt_left hr b⟩,h]
    simp
end OAI.NumberTheory.Langlands.FiniteRS
