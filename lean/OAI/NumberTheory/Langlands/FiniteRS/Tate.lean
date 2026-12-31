module

public import OAI.NumberTheory.Langlands.FiniteRS.Balance
public import OAI.NumberTheory.Langlands.LocalTateAPI
public import OAI.NumberTheory.Langlands.BZ.GenericTheory
import OAI.NumberTheory.Langlands.FiniteRS.EqualOps
import OAI.NumberTheory.Langlands.FiniteRS.JacquetGrowth
import OAI.NumberTheory.Langlands.FiniteRS.CompareCross
import OAI.NumberTheory.Langlands.BZ.RankOne
import OAI.NumberTheory.Langlands.Decompose

/-! # Rank-one pair and Tate -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.FiniteRS

open Matrix.GeneralLinearGroup Filter _root_.MeasureTheory BZ MGL

variable {K : Type} [NontriviallyNormedField K] [LocalFld K] [IsUltrametricDist K]
  [MeasurableSpace K] [BorelSpace K]

private abbrev embed : Kˣ ≃ₜ* MGL 1 K :=
  ⟨rankOne.symm,continuous_rankOne_symm,continuous_rankOne⟩

variable (μ : Measure Kˣ) [μ.IsHaarMeasure]

omit [IsUltrametricDist K] in
private lemma rankOne_measure : IsMeasure (μ.map embed) := by
  have zero (u : unip 1 K) : u = 1 :=
    Subtype.ext (rankOne.injective (by rw [rankOne_apply,det_of_mem_unip u.property]; simp))
  have : Subsingleton (unip 1 K) := ⟨fun u v => (zero u).trans (zero v).symm⟩
  let dn := Measure.haarMeasure (G:=unip 1 K) ⊤
  have hdn : dn Set.univ = 1 := Measure.haarMeasure_self
  have := embed.isHaarMeasure_map μ
  refine ⟨inferInstance,dn,μ.map embed, inferInstance, ⟨inferInstance, this⟩,⟨fun _ => ?_⟩⟩
  simp [show ∀ u : unip 1 K, u.val = 1 by intro u; rw [zero u]; rfl,hdn]

private abbrev e₁ : K ≃ₜ (Fin 1 → K) := (Homeomorph.funUnique _ _).symm

variable {ψ : AddCharacter K} {π τ : SmRep (MGL 1 K)} {ω χ : LocalChar K}
  {W W' : MGL 1 K → ℂ} {Φ : (Fin 1 → K) → ℂ}

omit [IsUltrametricDist K] in
private lemma fft : (ψ.fourierVec Φ) ∘ e₁ = ψ.fourier (Φ ∘ e₁) := by
  have h : MeasurePreserving e₁ ψ.haar (Measure.pi fun _ => ψ.haar) :=
    (measurePreserving_funUnique ..).symm _
  ext y
  rw [Function.comp_apply,AddCharacter.fourierVec,AddCharacter.fourierVecWith,
    ← h.integral_comp e₁.measurableEmbedding]
  simp [dotProduct]
  rfl

variable [Analysis] [LocalTateAt K]

private lemma convert_primal (g : Good (d:=0) ψ π τ (μ.map embed))
    (t : Tests (d:=0) ψ π τ W W' Φ) (hπ : HasCentral π ω) (hτ : HasCentral τ χ) :
    primalZ (d:=0) (μ.map embed) W W' Φ =
      Mer.const (W 1 * W' 1) * (ω * χ).zetaMer μ (Φ ∘ e₁) := by
  apply mer_ext right_neBot
  filter_upwards [g.primal_right,eventually_right (-(ω*χ).exponent)] with s p hs
  have em : MeasurableEmbedding (embed (K:=K)) := embed.measurableEmbedding
  rw [(p t).eq, em.integral_map,
    Mer.const_mul_apply, LocalTateAt.zetaMer_apply _ _ (t.sb.comp_homeo _) (by linarith),
    LocalChar.zeta, ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with x
  have h : embed x = scalar _ x := rfl
  have r : lastRow (embed x) = e₁ (x:K) := by
    ext i
    rw [Subsingleton.elim i (Fin.last 0), lastRow_apply,h,← diag_const,val_diag,
      Matrix.diagonal_apply_eq]
    rfl
  have detx : MGL.det (embed x) = x := rankOne.apply_symm_apply _
  have a := wh_center hπ t.hw x 1
  have b := wh_center hτ t.hw' x 1
  rw [mul_one,← h] at a b
  rw [primal_equal,RS.ieqFn,a,b,← normPow_det,detx,r,LocalChar.integrand,
    show (ω*χ) x = ω x * χ x from rfl,Units.val_mul,Function.comp_apply]
  ring

lemma ratio_tate (gp : Generic ψ π) (gt : Generic ψ⁻¹ τ)
    (hπ : HasCentral π ω) (hτ : HasCentral τ χ) :
    ratio (d:=0) ψ π τ = ((ω * χ).gamma ψ).val := by
  let ν : Measure Kˣ := Measure.haar
  have g : Good (d:=0) ψ π τ (ν.map embed) := ⟨zero_lt_one,gp,gt,rankOne_measure _⟩
  obtain ⟨W,W',Φ,t,e⟩ := g.test
  have h := g.eq_fe t
  rw [e,mul_one] at h
  have u := convert_primal ν g.dual_pair (g.tilde_tests t) hπ.dual hτ.dual
  have ht (V : MGL 1 K → ℂ) : RS.tilde V 1 = V 1 := by rw [RS.tilde,long_single,map_one,mul_one]
  rw [ht,ht,fft,← mul_inv] at u
  rw [u,map_mul, Mer.reflect_const, LocalTateAt.zetaMer_FE _ gp.char ν (t.sb.comp_homeo _),
    mul_left_comm, ← convert_primal _ g t hπ hτ,e,mul_one] at h
  exact h.symm

lemma tate_of_ratio [GenericTheory K] (r : RatioGamma K) (hψ : ψ ≠ 1) (ω χ : LocalChar K) :
    pairGamma ψ (.ofChar ω) (.ofChar χ) = (ω*χ).gamma ψ := by
  have h (ω : LocalChar K) : (Irr.ofChar ω).Generic :=
    Irr.generic_of_cuspidal (cuspidal_of_le_one _ le_rfl)
  have e := r hψ (h ω) (h χ) (m:=1) (d:=0) zero_lt_one rfl rfl
  rw [ratio_tate (generic_rep (h ω) hψ _) (generic_rep (h χ) (inv_ne_one.mpr hψ) _)
    (Irr.hasCentral_repAt _ rfl) (Irr.hasCentral_repAt _ rfl)] at e
  simp [signedGamma] at e
  exact Units.ext e.symm
end OAI.NumberTheory.Langlands.FiniteRS
