module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.RM.Lag.HomTransNear
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.RM.Lag.HomTransFar
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.RM.CapsHomTrans
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.RM.CapsSymbolAPI

/-!
# Stationary realization

Recombination of short and delayed terms, complexification, spectral
assertions on periodic data, gain of one full derivative on smooth
periodic inputs.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.RM.Lag

set_option autoImplicit false

@[expose] public section
noncomputable section

open scoped Extensions.Matrix

open Set Filter MeasureTheory Action Micro Ultra
open scoped Matrix Matrix.Norms.Elementwise ContDiff Topology
open scoped FastInstances FastInstances.Elementwise
sb_fix_matrix

variable {E F I J : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [Fintype I] [Fintype J]
  (d : E ≃ₗ[ℝ] (I → ℝ)) (e : F ≃ₗ[ℝ] (J → ℝ))

/-! ## Complexification -/

def complexify : (E →L[ℝ] F) →L[ℝ] Hom I J :=
  (2:ℝ) • project.comp
    (((ContinuousLinearMap.compL ℝ (Arr I) F (Arr J)) ⟨Pack.enc e, Pack.continuous_enc e⟩).comp
      ((ContinuousLinearMap.compL ℝ (Arr I) E F).flip (Pack.asCLM (Pack.re d))))

theorem complexify_enc (T : E →L[ℝ] F) (x) :
    complexify d e T (Pack.enc d x) = Pack.enc e (T x) := by
  let z := Pack.enc d x
  change (2:ℝ) • (2:ℝ)⁻¹ •
    (Pack.enc e (T (Pack.re d z)) - Complex.I • Pack.enc e (T (Pack.re d (Complex.I • z)))) = _
  rw [smul_inv_smul₀ (by norm_num : (2:ℝ) ≠ 0)]
  simp [z, Pack.re_I, Pack.re_enc, Pack.im_enc]

theorem complexify_csmul (T : E →L[ℝ] F) (a : ℂ) (x) :
    complexify d e T (a • x) = a • complexify d e T x := by
  simp only [complexify, smul_apply, ContinuousLinearMap.comp_apply, project_csmul]
  rw [smul_comm]

def complexifyLag (L : Lag E F) : Lag (Arr I) (Arr J) :=
  ofAmp (fun q l v => complexify d e (L.amp q l v))

def spectral (L : Lag E F) : PerOp I J := (L.complexifyLag d e).spec 0

theorem amp_complexifyLag (L : Lag E F) :
    (L.complexifyLag d e).amp = fun q l v => complexify d e (L.amp q l v) :=
  ofAmp_amp _

theorem cx_complexifyLag (L : Lag E F) : (L.complexifyLag d e).CX := by
  unfold CX
  rw [amp_complexifyLag]
  exact fun _ _ _ => complexify_csmul d e _

theorem Valid.complexify_ok {L : Lag E F} (h : L.Valid) : (L.complexifyLag d e).Valid := by
  obtain ⟨_, hd, hw⟩ := h.windowed
  exact valid_ofAmp (fun hq hl hv =>
    (complexify d e).contDiff.contDiffAt.comp _ (h.fine hq hl hv)) hd
    (fun q l v hn => hw q l v fun he => hn (by rw [he, map_zero]))

theorem leading_eq_clead (L : Lag E F) :
    L.leading d e = (L.complexifyLag d e).clead := by
  classical
  funext p ζ
  ext j i
  have he : unit i = Pack.enc d (Pack.vector d i) := by
    funext k
    simp [unit, Pack.enc_vector, Pi.single_apply, indicator]
  rw [leading, clead, Matrix.of_apply, Matrix.of_apply, he]
  congr 1
  funext v
  rw [Pack.matrix_apply_enc]
  exact (congrFun (complexify_enc d e (L.near _ _ v) _) j).symm

namespace Valid

variable [BaseAPI]

theorem spectral_cf [FiniteDimensional ℝ F] [Period] {L : Lag E F} (h : L.Valid)
    {f} (hf : Tame f) (hp : Per f) :
    L.spectral d e (Pack.cf d f) = Pack.cf e (L.act f) := by
  let T : F →L[ℝ] Arr J := Pack.asCLM (Pack.enc e)
  let g p := Pack.enc d (f p)
  have hg : Tame g := hf.post (Pack.continuous_enc d)
  have hq : Per g := fun p => congrArg (Pack.enc d) (hp p)
  have hv := h.complexify_ok d e
  have hc := cx_complexifyLag d e L
  rw [spectral, Pack.cf_def, Pack.cf_def, hv.spec_coeff hc 0 hg hq, play_zero]
  refine congrArg coeff (funext fun p => ?_)
  rw [hv.act_integral hg, h.act_integral hf]
  refine Eq.trans ?_ (T.integral_comp_comm (h.integrable hf p))
  refine integral_congr_ae (.of_forall fun z => ?_)
  unfold integrand
  rw [amp_complexifyLag]
  exact complexify_enc ..

variable [LagChartAPI] [Osc.API] [LocalGeoAPI] [BealsAPI] [SymbolAPI]

private theorem principal_spec [HPeriod] {L : Lag (Arr I) (Arr J)} (h : L.Valid) (hc : L.CX) :
    Principal .base 1 (-1) (L.spec 0) L.clead := by
  obtain ⟨χ, hχ, h0, hshort⟩ := h.principal_short hc
  obtain ⟨_, hv, hx, ho, he⟩ := h.spec_split hc hχ h0
  exact (Principal.add hshort
    (Smooth.principal_zero (hv.smooth_distant hx ho _))).congr
    (.of_forall he.symm) (.of_forall (fun _ _ _ => by rw [add_zero]))

variable {L : Lag E F}

theorem principal [HPeriod] (h : L.Valid) :
    Principal .base 1 (-1) (L.spectral d e) (L.leading d e) := by
  rw [leading_eq_clead]
  exact (h.complexify_ok d e).principal_spec (cx_complexifyLag d e L)

theorem station (h : L.Valid) : Station (-1) (L.spectral d e) :=
  ⟨(h.complexify_ok d e).coherent_spec (cx_complexifyLag d e L),
    fun [_] => (h.principal d e).smooth⟩

theorem far_station (h : L.Valid) (ho : L.near = 0) (m : ℝ) :
    Station m (L.spectral d e) := by
  have hz : (L.complexifyLag d e).near = 0 := by
    funext q l v
    change complexify d e (L.near q l v) = 0
    rw [ho]
    exact map_zero _
  refine ⟨(h.station d e).coherent, fun [_] => ?_⟩
  exact (h.complexify_ok d e).smooth_distant (cx_complexifyLag d e L) hz m

/-! ## First-derivative estimate -/

omit [LagChartAPI] [Osc.API] [LocalGeoAPI] [BealsAPI] [SymbolAPI] in
private theorem derivative_cf [Period] {f : ESU → E} (hp : Per f) (hf : Cm ESU ∞ f) (w) :
    Pack.cf d (Ederivs w f) = framesOp w (Pack.cf d f) := by
  have hw : (w.length : ℕ∞ω) ≤ ∞ := by
    rw [← WithTop.coe_natCast, WithTop.coe_le_coe]; exact le_top
  let U : E →L[ℝ] Arr I := ⟨Pack.enc d, Pack.continuous_enc d⟩
  have he : (fun p => U (Ederivs w f p)) = Ederivs w (fun p => U (f p)) :=
    funext fun p => (ESU.isDFrame.frDs_clm w ((hf p).of_le hw) U).symm
  have hq : Per (fun p => U (f p)) := fun p => congrArg U (hp p)
  rw [Pack.cf_def, Pack.cf_def]
  exact (congrArg coeff he).trans (coeff_Ederivs hq w
    ((hf.postcomp U.contDiff).of_le hw))

variable [StationAPI]

theorem gain_cylinder [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] (h : L.Valid) :
    ∃ C : ℝ, 0 < C ∧ ∀ [Period] (w : List (Fin 4)), w.length ≤ 1 →
      ∀ {f}, Per f → Cm ESU ∞ f →
        lpNorm (Ederivs w (L.act f)) 2 cylVol ≤ C * lpNorm f 2 cylVol := by
  let d := (Module.finBasis ℝ E).equivFun
  let e := (Module.finBasis ℝ F).equivFun
  obtain ⟨A, ha⟩ := (h.station d e).mbd 1
  simp only [add_neg_cancel, SobWt.zero] at ha
  refine ⟨max 1 (Pack.packCost e * (A * Pack.packCost d)),
    zero_lt_one.trans_le (le_max_left ..), ?_⟩
  intro _ w hw f hp hf
  have ht := Tame.of_continuous hf.continuous
  have hm : MemLp f 2 cylVol := memLp_cylVol hf.continuous
  have hx := Pack.fits_cf d hm
  have hb := Bd.ap ha (hx.self.mono (Pack.wnorm_cf_le d hm))
  have hle : (w.length : ℝ) ≤ 1 := by exact_mod_cast hw
  have hz := (mbd_framesOp w 0).ap (hb.wmono (full.mono (by rwa [zero_add])))
  rw [h.spectral_cf d e ht hp, ← derivative_cf e (h.per_act ht hp) (h.cm_act hf),
    SobWt.zero, one_mul] at hz
  refine (Pack.lpNorm_le_wnorm_cf e
    (memLp_cylVol ((h.cm_act hf).Ederivs w).continuous)).trans
    ((mul_le_mul_of_nonneg_left hz.wnorm_le (Pack.packCost_nonneg e)).trans ?_)
  rw [← mul_assoc A, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right (le_max_right ..) lpNorm_nonneg

end Valid

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.RM.Lag
