module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Soft.CapsChargeDuet
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Soft.CapsJacChorus
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Soft.CapsJacModeAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Action.APIRawBasic
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Action.APIResonance
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Action.APISymbolSeed
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Action.APIAlgebraSymmetry
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Soft.CapsAuxDesc
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Soft.CapsLightSpot
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Soft.CapsJacAngel
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Action.APIClip
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ReflectCommonEmptyIBP
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.VRing
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.RM.CapsErgoWeight
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Years.PastRootPrice
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm

/-!
# Normalization of the symplectic pairing

Here we compute the conserved current pairing from the identity for the
frequency derivative of the free raw Hessian. The computation is for
free solutions after gauge fixing, but by cutoff and conservation we
can use different (plain) representatives. In turn these can be chosen
arbitrarily for given rescaled Weyl tensor on the slice.

This calibrates the compact charges and the auxiliary packet in precisely
the same linear-mode conventions as in the forward wave map.

* `duet`: the free computation from `Resonance` and `Chorus`.
* `relay`: the auxiliary computation from `LightSpot`.

Compare ADS `xlocal` (flux normalization) and `ysoft`
(late readings).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Soft

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

noncomputable section

section
namespace Music
open scoped Extensions.Matrix VRing
open Ultra RM Micro Years Wave.WStable CEFE Action
open Set MeasureTheory
open scoped ContDiff InnerProductSpace ComplexConjugate Matrix
open scoped FastInstances FastInstances.Normed FastInstances.Euclidean
open scoped Matrix.Norms.Elementwise FastInstances.Elementwise

sb_fix_matrix

/-! ## Doubles -/

open Reflection

local notation "H" => Set.ofPred (fun q => 0 ≤ S3.z q)
local notation "G" => Set.ofPred (fun q => S3.z q ≤ 0)

section
variable [Period]

lemma memLp_half {E : Type} [NormedAddCommGroup E] {f : ESU → E}
    (hf : ContinuousOn f (iSlab (Icc 0 Period.len))) {p : ENNReal} :
    MemLp f p (timeVol.prod (area3.restrict H)) := by
  rw [timeVol, Measure.prod_restrict]
  have hk := isCompact_Icc (a := 0) (b := Period.len) |>.prod S3.compact_hemi
  have hf' : MemLp f p ((volume.prod area3).restrict (Icc 0 Period.len ×ˢ H)) := by
    have : IsFiniteMeasure ((volume.prod area3).restrict (Icc 0 Period.len ×ˢ H)) :=
      ⟨by rw [Measure.restrict_apply_univ]; exact hk.measure_lt_top⟩
    obtain ⟨C, hC⟩ := hk.exists_bound_of_continuousOn hf
    exact MemLp.of_bound (hf.aestronglyMeasurable hk.measurableSet) C
      ((ae_restrict_mem hk.measurableSet).mono hC)
  exact hf'.mono_measure (Measure.restrict_mono (prod_mono Ioc_subset_Icc_self Subset.rfl) le_rfl)

variable [ReflectionAPI]

lemma double_integral (B : Phase → Phase → ℝ) (u v : ESU → Phase)
    (via : ∀ q x y, B (viaPhase .wall q x) (viaPhase .wall q y) = B x y)
    (hb : ContinuousOn (fun p => B (u p) (v p)) (iSlab (Icc 0 Period.len))) :
    ∫ p, B (doublePhase u p) (doublePhase v p) ∂cylVol =
      ∫ t, 2 * (∫ q in H, B (u (t, q)) (v (t, q)) ∂area3) ∂timeVol := by
  let f p := B (u p) (v p)
  let g p := B (doublePhase u p) (doublePhase v p)
  have mp : MeasurePreserving wall.map
      (timeVol.prod (area3.restrict H)) (timeVol.prod (area3.restrict G)) :=
    (MeasurePreserving.id _).prod S3.half_mp_mirror
  have me := mp.measurable.measurableEmbedding
    (Function.LeftInverse.injective (ReflectionAPI.map_inv _))
  have ae : ∀ᵐ p ∂(timeVol.prod (area3.restrict H)), 0 < ESU.z p :=
    (Measure.quasiMeasurePreserving_snd).ae S3.ae_half_pos
  have eq : g =ᵐ[timeVol.prod (area3.restrict H)] f := ae.mono fun p hp => by
    simp only [g, doublePhase, doubled, ite_eq_left hp.le, f]
  have eq' : (g ∘ wall.map) =ᵐ[timeVol.prod (area3.restrict H)] f := ae.mono fun p hp => by
    have hz : ESU.z (wall.map p) < 0 := by
      rw [ReflectionAPI.map_z]; simpa [connSign] using hp
    simp only [g, Function.comp_apply, doublePhase, doubled, ite_eq_right hz.not_ge,
      Reflection.pull, ReflectionAPI.map_inv, via, f]
  have hi : Integrable f (timeVol.prod (area3.restrict H)) :=
    memLp_one_iff_integrable.mp (memLp_half hb)
  change ∫ p, g p ∂_ = _
  conv_lhs => rw [cylVol, S3.area_split, Measure.prod_add]
  rw [integral_add_measure (hi.congr eq.symm)
      ((mp.integrable_comp_emb me).mp (hi.congr eq'.symm)),
      ← mp.integral_comp me, integral_congr_ae eq, integral_congr_ae (f := fun p => g (wall.map p)) eq',
      integral_prod f hi, ← two_mul, integral_const_mul]

end

lemma tri_via [ReflectionAPI] (q : S3) (z : Tri ℝ) :
    pull₃ (rot4 q) z 0 = -z 0 := by
  have h : push (rot4 q) (pull₃ (rot4 q) z) = -z := by
    rw [pull₃, ← push_mul, Matrix.mul_adjugate, push_smul, push_one,
      ReflectionAPI.rot4_det, neg_one_smul]
  have g := congrFun h 0
  simpa only [rot4, push, sum4_eq, Fin.sum_univ_succ (n := 3), zero_smul, one_smul,
    Finset.sum_const_zero, add_zero, Pi.neg_apply, ESU.spatialBlock_zero_succ,
    ESU.spatialBlock_zero_zero] using g

lemma chord_via [ReflectionAPI] [PairingAPI] [SymmetryAPI] (q x y) :
    chord (viaPhase .wall q x) (viaPhase .wall q y) = chord x y := by
  have h (a b) :
      moment (viaPhase .wall q a).a (viaPhase .wall q b).b 0 =
        moment a.a b.b 0 := by
    change moment ((-1 : ℝ) • turnOne _ _ _) (-(-1 : ℝ) • turnTwo _ _ _) _ = _
    rw [neg_neg, one_smul, PairingAPI.moment_bil.smul_left, SymmetryAPI.moment_turn,
      neg_one_smul, Pi.neg_apply, tri_via, neg_neg]
  rw [chord, h, h, chord]

section

variable [Symphony]

lemma time {u v} (hu : Legato univ u) (hv : Legato univ v) (s t : ℝ) :
    sympl s u v = sympl t u v := by
  rcases le_total s t with h|h
  · exact Symphony.time h (hu.mono (subset_univ _)) (hv.mono (subset_univ _))
  · exact (Symphony.time h (hu.mono (subset_univ _)) (hv.mono (subset_univ _))).symm

omit [Symphony] in
lemma continuous₂ {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {f : E → E → ℝ} (hf : IsBilinearMap ℝ f) :
    Continuous (Function.uncurry f) :=
  (Pack.asCLM (LinearMap.toContinuousLinearMap.toLinearMap ∘ₗ hf.toLinearMap)).continuous₂

lemma double_chord [ReflectionAPI] [PairingAPI] [SymmetryAPI] [Period]
    {u v} (hu : Legato univ u) (hv : Legato univ v) (s : ℝ) :
    ∫ p, bias * chord (doublePhase u p) (doublePhase v p) ∂cylVol =
      Period.len * sympl s u v := by
  have h : ContinuousOn (fun p => chord (u p) (v p)) (iSlab (Icc 0 Period.len)) :=
    fun p hp =>
      ((continuous₂ Symphony.chord_bil).continuousAt.comp
        (((hu.smooth p ⟨trivial, hp.2⟩).continuousAt).prodMk
          (hv.smooth p ⟨trivial, hp.2⟩).continuousAt)).continuousWithinAt
  rw [integral_const_mul, double_integral chord u v chord_via h, ← integral_const_mul]
  trans ∫ _ : ℝ, sympl s u v ∂timeVol
  · refine integral_congr_ae (Filter.Eventually.of_forall fun t => ?_)
    dsimp only
    rw [← mul_assoc, mul_comm bias, time hu hv s t, sympl]
  · rw [timeVol, ← intervalIntegral.integral_of_le Period.len_pos.le,
      intervalIntegral.integral_const, sub_zero, smul_eq_mul]

end

/-! ## Flux algebra

`cell` is the matrix coefficient for the unsymmetrized
flux. We also compute the pairing for the special `instant`
error column (the time derivative part of the Cartan system),
when the second solution is plain. Both are normalized using
the same `bias`.
-/

open RM.Icon

lemma pair_dt (a : Frm TAlg) (b : Two TAlg) :
    pair22 b (w₁ (ESU.leg 0) a) = moment a b 0 := by
  vring

lemma defect_instant (p) (x y : Phase) (hc : y.c = 0)
    (hb : y.b = Generator.bCoord (ESU.I₀ p) (y.plane 1)) :
    defect p (Strip.instant y) x = chord x y := by
  rw [Phase.plane, hc] at hb
  rw [chord, hb, defect]
  generalize ESU.I₀ p = i
  vring

lemma phase_b_dot (x : Phase) (b : Two TAlg) :
    Pack.phase (0, b, 0, 0) ⬝ᵥ Pack.phase x = Pack.packB b ⬝ᵥ Pack.packB x.b := by
  let tail := Pack.prod (Pack.one Pack.lor) (Pack.two Pack.lor)
  change (∑ i : Ix.a ⊕ Ix.b ⊕ Ix.c ⊕ Ix.F, Pack.phase (0, b, 0, 0) i * Pack.phase x i) = _
  rw [Fintype.sum_sum_type, Fintype.sum_sum_type]
  change Pack.packA 0 ⬝ᵥ Pack.packA x.a +
    (Pack.packB b ⬝ᵥ Pack.packB x.b + tail 0 ⬝ᵥ tail x.2.2) = _
  rw [map_zero, map_zero, zero_dotProduct, zero_dotProduct, add_zero, zero_add]

section
variable [ErrorAPI] [PairingAPI]

lemma pushB_dot (a b) :
    Pack.packB a ⬝ᵥ Pack.packB (pushB b) = bias * pair22 a b := by
  have h := ErrorAPI.pushError_pair (0, 1) (0, b, 0, 0) (0, a, 0, 0)
  rw [phase_b_dot] at h
  refine h.trans ?_
  change bias * (pair22 a b + w13 algPair 0 _) = _
  have k (x) : w13 algPair 0 x = 0 :=
    congrArg (· x) (map_zero PairingAPI.pair13_bil.toLinearMap)
  rw [k, add_zero]
end

def cell : Matrix Ix.Phase Ix.Phase ℂ :=
  Pencil.rowBᴴ * (Pencil.drive * (wedge₁ (I := Ix.Alg) (cx (ESU.leg 0)) * Pencil.rowA))

local notation "enc" => Pack.enc Pack.phase

section
variable [ErrorAPI] [PairingAPI] [IconAPI]

lemma cell_enc (x y) :
    enc x ⬝ᵥ (cell *ᵥ enc y) = ((bias * moment y.a x.b 0 : ℝ) : ℂ) := by
  have ha : IsLinearMap ℝ Phase.a := ⟨fun _ _ => rfl, fun _ _ => rfl⟩
  have hb : IsLinearMap ℝ Phase.b := ⟨fun _ _ => rfl, fun _ _ => rfl⟩
  have hw : IsLinearMap ℝ (w₁ (E := TAlg) (ESU.leg 0)) :=
    ((Icon.real TAlg).w₁_bil.toLinearMap _).isLinear
  have he : wedge₁ (cx (ESU.leg 0)) = Pack.matrix Pack.packA Pack.packB (w₁ (ESU.leg 0)) :=
    ((Icon.pack Pack.alg).w₁_mat _).symm
  rw [cell, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
      Pencil.rowA, Pack.matrix_mulVec_enc _ _ ha, he, Pack.matrix_mulVec_enc _ _ hw,
      Pencil.drive, Pack.matrix_mulVec_enc _ _ ErrorAPI.pushB_lin,
      dotProduct_comm, Pencil.rowB, Pack.matrix_adjoint,
      Pack.matrix_transpose_mulVec_dot_enc _ _ hb, dotProduct_comm, Pack.dot_enc, pushB_dot, pair_dt]

lemma lagrange (x y) :
    enc x ⬝ᵥ ((cell - cellᴴ) *ᵥ enc y) = ((bias * chord x y : ℝ) : ℂ) := by
  have h : star (enc y ⬝ᵥ (cell *ᵥ enc x)) = star (cell *ᵥ enc x) ⬝ᵥ star (enc y) := by
    simp only [dotProduct, star_sum, star_mul, Pi.star_apply]
  rw [Pack.star_enc] at h
  rw [Matrix.sub_mulVec, dotProduct_sub, cell_enc, Matrix.dotProduct_mulVec,
    Matrix.vecMul_conjTranspose, Pack.star_enc, ← h,
    cell_enc, Complex.star_def, Complex.conj_ofReal, chord, mul_sub, Complex.ofReal_sub]

end

lemma phaseY_formula :
    phaseY = MatOp.mmul (fun _ => -Complex.I • (cell - cellᴴ)) := by
  have h : phaseFluxCell = MatOp.mmul (fun _ => cell) := by
    simp only [phaseFluxCell, phaseB, phaseA, driveB, MatOp.dag_mmul,
      MatOp.mmul_mul_mmul, cell]
  rw [phaseY, h, MatOp.dag_mmul, ← map_sub, ← map_smul]
  rfl

/-! ## The normalized flux -/

section
variable [BaseAPI] [Period]

lemma rep_y {x f} (hx : CRep x f) :
    CRep (phaseY x) (fun p => (-Complex.I • (cell - cellᴴ)) *ᵥ f p) := by
  rw [phaseY_formula, ← matrixOp_const]
  exact hx.mat (Per.const _) (memLp_const _)

variable [IconAPI] [PairingAPI] [ErrorAPI] [SymmetryAPI] [ReflectionAPI] [Symphony]

lemma pair_y {x y u v} (hu : Legato univ u) (hv : Legato univ v)
    (hx : CRep x (enc ∘ doublePhase u)) (hy : CRep y (enc ∘ doublePhase v)) (t : ℝ) :
    Complex.I * pair x (phaseY y) = Period.len * (sympl t u v : ℂ) := by
  rw [hx.pair_eq (rep_y hy)]
  simp only [Function.comp_apply, Pack.star_enc, Matrix.smul_mulVec, dotProduct_smul,
    lagrange, smul_eq_mul]
  rw [integral_const_mul, integral_complex_ofReal,
    ← mul_assoc, mul_neg, Complex.I_mul_I, neg_neg, one_mul, double_chord hu hv t,
    Complex.ofReal_mul]

end

section
variable [Request] [Design] [Moment] [Mode]

lemma sense_mix (x : Tune) : Complex.I • senseOp (mix x) = mix (Tune.J x) := by
  rw [senseOp, Mode.csp_mix, ← map_smul]
  congr 1
  ext i : 1
  exact (mul_assoc ..).symm

lemma pole_mix (x : Tune) : poleCut (mix x) = mix x := by
  rw [poleCut, coneBump, Mode.csp_mix]
  congr 1
  ext i : 1
  simp only [Tune.diag_apply]
  have e : (i.tone.freq : ℝ) = i.sign.val * i.vol := i.freq_real
  have p : 0 < (i.vol : ℝ) := by
    change 0 < ((i.tone.2.1 + 3 : ℕ) : ℝ)
    positivity
  rw [Mode.tau_ringKey, coneSwitch, ite_eq_left p, e, ← mul_assoc,
      show i.sign.val * i.sign.val = 1 from by cases i.sign <;> norm_num [Sense.val],
      one_mul, sub_self, abs_zero, sub_zero,
      Real.smoothTransition.one_of_one_le, Complex.ofReal_one, one_mul]
  apply (le_div_iff₀ (mul_pos (by norm_num) p)).mpr
  linarith only [p]

variable [Vac] [VacStation] [StationAPI]

lemma fits_free (x : Tune) : Fits 1 (freeU (mix x)) := by
  have h := VacStation.u.maps 0
  rw [full.zero] at h
  exact h.maps.ap ((Mode.finite_mix x).fits _)

variable [RawKit] [RawStation] [Resonance]

lemma flux (x y : Tune) (hf : Fits 1 (phaseY (projectPhase (freeU (mix y))))) :
    Complex.I * pair (projectPhase (freeU (mix x))) (phaseY (projectPhase (freeU (mix y)))) =
      Yperiod * ⟪x, Tune.J y⟫_ℂ := by
  have h := RawStation.phase.maps 0
  rw [add_zero, full.zero, full.zero] at h
  rw [h.law (fits_free x) (by simpa only [inv_one] using hf), MatOp.pair_finSupp (Mode.finite_mix x)]
  have f := congrArg (fun Q : COp WaveIx WaveIx => Q (mix y)) Resonance.flux
  simp only [MatOp.mul_ap_finSupp (Mode.finite_mix y), Mode.tt_mix, pole_mix] at f
  rw [f, ← pair_smul_right, sense_mix, pair_mix, Mode.net_mix, inner_smul_right]

variable [BaseAPI] [IconAPI] [PairingAPI] [ErrorAPI] [SymmetryAPI] [ReflectionAPI] [Symphony]

lemma normalized {u v} (hu : Legato univ u) (hv : Legato univ v)
    {x y} (hx : CRep (projectPhase (freeU (mix x))) (enc ∘ doublePhase u))
    (hy : CRep (projectPhase (freeU (mix y))) (enc ∘ doublePhase v)) (t : ℝ) :
    sympl t u v = (⟪x, Tune.J y⟫_ℂ).re := by
  have h : (sympl t u v : ℂ) = ⟪x, Tune.J y⟫_ℂ :=
    mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr Period.len_pos.ne')
      ((pair_y hu hv hx hy t).symm.trans (flux x y (rep_y hy).fits))
  rw [← h, Complex.ofReal_re]

end

/-! ## Changing representative -/

section
variable [Request] [Design] [Moment] [RawKit] [Vac]

/-- The two representatives of a free solution. -/
structure Players (x : Tune) (u v : ESU → Phase) : Prop where
  leg : Legato univ u
  rep : CRep (projectPhase (freeU (mix x))) (enc ∘ doublePhase u)
  plain : Plain univ v
  eye : ∀ p ∈ ESU.half, (v p).F = eyeMix x p
  cutoff : ∀ t t' : ℝ, t ≠ t' → ∃ w, Legato univ w ∧
    (∀ q, 0 ≤ S3.z q → w (t, q) = u (t, q) - v (t, q)) ∧
    (∀ q, 0 ≤ S3.z q → w (t', q) = 0)
end

lemma players [Request] [Design] [Scene] [RawKit] [Vac] [Chorus] :
    Ev (∀ x : Tune, Tune.real x → ∃ u v, Players x u v) := by
  filter_upwards [Chorus.play] with i h x hx
  obtain ⟨v, u, a, b, c, d, e⟩ := h x hx
  exact ⟨u, v, c, d, a, b, e⟩

section
variable [Request] [Design] [Moment] [RawKit] [Vac] [Symphony]

/-- Gauge change, using conservation with an interpolating cutoff. -/
lemma Players.change {x u v} (hp : Players x u v) {s t} (hst : s < t)
    {z} (hz : Legato (Icc s t) z) :
    sympl s u z = sympl s v z := by
  obtain ⟨w, leg, a, b⟩ := hp.cutoff s t hst.ne
  rw [← sub_eq_zero, ← Symphony.sub_left
    (hp.leg.mono (subset_univ _))
    (hp.plain.toLegato.mono (subset_univ _))
    (hz.mono (singleton_subset_iff.mpr (left_mem_Icc.mpr hst.le)))]
  have ha : EqOn w (u-v) (iSlab {s}) := by
    rintro ⟨_, q⟩ ⟨(rfl : _ = s), h⟩
    exact a q h
  have hb : EqOn w 0 (iSlab {t}) := by
    rintro ⟨_, q⟩ ⟨(rfl : _ = t), h⟩
    exact b q h
  rw [← Symphony.congr ha (fun p _ => (rfl : z p = z p)),
    Symphony.time hst.le (leg.mono (subset_univ _)) hz,
    Symphony.congr hb (fun p _ => (rfl : z p = z p)), Symphony.zero_left]

lemma Players.change' {x u v} (hp : Players x u v) (s : ℝ)
    {z} (hz : Legato univ z) :
    sympl s u z = sympl s v z :=
  hp.change (lt_add_one s) (hz.mono (subset_univ _))

end

lemma north_congr {E : Type*} [Norm E] {f g : ESU → E} {t}
    (h : EqOn f g (iSlab {t})) : northL2 t f = northL2 t g := by
  unfold northL2
  congr 1
  apply setIntegral_congr_fun S3.measurableSet_hemi
  exact fun q hq => congrArg (fun a => ‖a‖ ^ 2) (h ⟨rfl, hq⟩)

/-- The current sees only the two free curvatures (plain case). -/
lemma same [Symphony] {t v v' w} (hv : Plain {t} v) (hv' : Plain {t} v')
    (hw : Plain {t} w) (h : ∀ p ∈ iSlab {t}, (v p).F = (v' p).F) :
    sympl t v w = sympl t v' w := by
  obtain ⟨C, -, hc⟩ := Symphony.sympl_bound
  have e : northL2 t (fun p => ((v-v') p).F) = 0 := by
    trans northL2 t (fun _ => (0 : Two LorAlg))
    · exact north_congr fun _ hp => sub_eq_zero.mpr (h _ hp)
    simp [northL2]
  have g := hc (Symphony.plain_sub hv hv') hw
  rw [e, mul_zero, zero_mul, abs_nonpos_iff, Symphony.sub_left hv.toLegato hv'.toLegato
    hw.toLegato, sub_eq_zero] at g
  exact g

public theorem duet
    [BaseAPI] [IconAPI] [PairingAPI] [ErrorAPI] [SymmetryAPI] [ReflectionAPI] [StationAPI]
    [ModeAPI] [Symphony] [Request] [Design] [Scene]
    [RawKit] [RawStation] [Vac] [VacStation] [Resonance] [Chorus] :
    Duet := by
  constructor
  filter_upwards [players] with i h x y hx hy t v w hv hw f g
  obtain ⟨a, b, p⟩ := h x hx
  obtain ⟨c, d, q⟩ := h y hy
  have s := subset_univ ({t} : Set ℝ)
  rw [same hv (p.plain.mono s) hw
        (fun z hz => (f z hz).trans (p.eye z hz.2).symm),
      Symphony.skew,
      same hw (q.plain.mono s) (p.plain.mono s)
        (fun z hz => (g z hz).trans (q.eye z hz.2).symm),
      ← q.change' t p.plain.toLegato, Symphony.skew, neg_neg,
      ← p.change' t q.leg, normalized p.leg q.leg p.rep q.rep t]

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Soft.Music.duet

/-! ## Pairing against a strip forcing

The same calculation as with two free solutions, now with a temporally
localized derivative coefficient, gives a single-slice formula.
-/

open Action.Strip Filter
open scoped Topology

section
variable [Request] [Design] [Moment]

def gap : Prop := 0 < Strip.time (-8)

lemma room : r0 < Yperiod / 2 := by
  rw [Yperiod]
  have hr : r0 < 1 := r0_lt_h.trans (h_lt_d.trans d_lt_one)
  linarith only [hr, Real.two_le_pi, le_mul_of_one_le_right Real.pi_pos.le one_le_Yradius]

lemma smooth_veil : ContDiff ℝ ∞ veil :=
  Real.smoothTransition.contDiff.comp ((contDiff_id.sub contDiff_const).div_const _)

lemma early {t : ℝ} (ht : t < Strip.time (-8)) : deriv veil t = 0 := by
  have h : veil =ᶠ[𝓝 t] fun _ => 0 :=
    (gt_mem_nhds ht).mono fun _ h => veil_zero h.le
  rw [h.deriv_eq, deriv_const']

lemma late {t : ℝ} (ht : r0 ≤ t) : deriv veil t = 0 := by
  have b : Strip.time (-7) < t := by unfold Strip.time; linarith only [ht, r2_pos]
  have h : veil =ᶠ[𝓝 t] fun _ => 1 :=
    (lt_mem_nhds b).mono fun _ h => veil_one h.le
  rw [h.deriv_eq, deriv_const']

lemma deriv_veil_integral (hg : gap) : ∫ t, deriv veil t ∂timeVol = 1 := by
  rw [timeVol, ← intervalIntegral.integral_of_le Period.len_pos.le]
  have h : Strip.time (-7) ≤ Period.len := by
    change r0 + _ ≤ Yperiod
    linarith only [room, r2_pos, Yperiod_pos]
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun _ _ => (smooth_veil.differentiable (by simp) _).hasDerivAt)
      ((smooth_veil.continuous_deriv (by simp)).intervalIntegrable _ _),
      veil_one h, veil_zero (show 0 ≤ _ from le_of_lt hg), sub_zero]

def pulse (v : ESU → Phase) (p : ESU) :=
  flare v (foldTime p.1, p.2)

lemma pulse_eq (hg : gap) (v : ESU → Phase) (p : ESU) (hp : p.1 ∈ Icc 0 Period.len) :
    pulse v p = deriv veil p.1 • instant (v p) := by
  rw [pulse]
  rcases lt_or_ge p.1 (Yperiod / 2) with h|h
  · rw [foldTime_eq (by rwa [abs_of_nonneg hp.1])]
    rfl
  · have g : foldTime p.1 = p.1 - Yperiod := by
      rw [← foldTime_periodic.sub_eq, foldTime]
      exact (toIcoMod_eq_self _).mpr ⟨by linarith only [h],
        by linarith only [show p.1 ≤ Yperiod from hp.2, Yperiod_pos]⟩
    rw [flare, g, late (room.le.trans h), zero_smul,
      early ((sub_nonpos.mpr (show p.1 ≤ Yperiod from hp.2)).trans_lt hg), zero_smul]

end

lemma instant_continuous [IconAPI] : Continuous instant := by
  have h : IsLinearMap ℝ instant := by
    let f := (Icon.real TAlg).w₁_bil.toLinearMap (ESU.leg 0)
    let g := (Icon.real LorAlg).w₂_bil.toLinearMap (ESU.leg 0)
    constructor
    · exact fun x y => Prod.ext (add_zero _).symm (Prod.ext (map_add f x.a y.a)
        (Prod.ext (map_add g x.F y.F) (add_zero _).symm))
    · exact fun a x => Prod.ext (smul_zero _).symm (Prod.ext (map_smul f a x.a)
        (Prod.ext (map_smul g a x.F) (smul_zero _).symm))
  exact (IsLinearMap.mk' _ h).continuous_of_finiteDimensional

section
variable [Request] [Design] [Moment]

lemma mul_deriv_continuous {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {v : ESU → E}
    (hv : ∀ p ∈ iSlab (Icc 0 r0), ContinuousAt v p) :
    ContinuousOn (fun p => deriv veil p.1 • v p) (iSlab (Icc 0 Period.len)) := by
  intro p hp
  apply ContinuousAt.continuousWithinAt
  rcases le_or_gt p.1 r0 with h|h
  · exact ((smooth_veil.continuous_deriv (by simp)).comp continuous_fst).continuousAt.smul
      (hv p ⟨⟨hp.1.1, h⟩, hp.2⟩)
  · refine (continuousAt_const (y := 0)).congr ?_
    filter_upwards [continuous_fst.continuousAt.eventually (lt_mem_nhds h)] with x hx
    simp only [late hx.le, zero_smul]

lemma pulse_memLp [IconAPI] (hg : gap) {v} (hv : Legato (Icc 0 r0) v) :
    MemLp (pulse v) 2 (cylVol.restrict ESU.half) := by
  have hc := mul_deriv_continuous (v := fun p => instant (v p))
    (fun p hp => instant_continuous.continuousAt.comp (hv.smooth p hp).continuousAt)
  have he : ESU.half = univ ×ˢ H := by ext; simp only [mem_prod, mem_univ, true_and]; rfl
  rw [cylVol, he, ← Measure.prod_restrict, Measure.restrict_univ]
  exact memLp_half (hc.congr fun p hp => pulse_eq hg v p hp.1)

def push (v : ESU → Phase) (p : ESU) := pushError p (pulse v p)

variable [ErrorAPI]

lemma push_dot (hg : gap) {v} (hv : Plain (Icc 0 r0) v)
    {p} (hp : p ∈ iSlab (Icc 0 Period.len)) (x : Phase) :
    Pack.phase (push v p) ⬝ᵥ Pack.phase x = deriv veil p.1 • (bias * chord x (v p)) := by
  rw [push, pulse_eq hg v p hp.1, (ErrorAPI.pushError_lin p).map_smul,
    map_smul, smul_dotProduct, dotProduct_comm, ErrorAPI.pushError_pair]
  rcases le_or_gt p.1 r0 with h|h
  · have hm : p ∈ iSlab (Icc 0 r0) := ⟨⟨hp.1.1, h⟩, hp.2⟩
    rw [defect_instant _ _ _ (hv.c_zero p hm) (hv.dual p hm)]
  · rw [late h.le, zero_smul, zero_smul]

variable [Symphony] [ReflectionAPI]

lemma pulse_integral (hg : gap) {v u} (hv : Plain (Icc 0 r0) v)
    (hu : Legato (Icc 0 r0) u) :
    ∫ p, Pack.phase (doubledError (pulse v) p) ⬝ᵥ Pack.phase (doublePhase u p) ∂cylVol =
      sympl r0 u v := by
  have hc := mul_deriv_continuous (v := fun p => bias * chord (u p) (v p)) (fun p hp =>
    (continuousAt_const (y := bias)).mul
      ((continuous₂ Symphony.chord_bil).continuousAt.comp (f := fun q => (u q, v q))
      ((hu.smooth p hp).continuousAt.prodMk (hv.smooth p hp).continuousAt)))
  refine (double_integral (fun x y => Pack.phase x ⬝ᵥ Pack.phase y) (push v) u
    ((ReflectionAPI.viaPhase_unit _).dot)
    (hc.congr fun p hp => push_dot hg hv hp (u p))).trans ?_
  trans ∫ t, deriv veil t * sympl r0 u v ∂timeVol
  · apply setIntegral_congr_fun measurableSet_Ioc
    intro t ht
    dsimp only
    rw [setIntegral_congr_fun S3.measurableSet_hemi
      (g := fun q => deriv veil t * (bias * chord (u (t, q)) (v (t, q))))
      (fun q hq => push_dot hg hv ⟨Ioc_subset_Icc_self ht, hq⟩ _),
      integral_const_mul, integral_const_mul,
      mul_left_comm, ← mul_assoc 2, ← sympl]
    rcases le_or_gt t r0 with h|h
    · have s : Icc t r0 ⊆ Icc 0 r0 := Icc_subset_Icc ht.1.le le_rfl
      rw [Symphony.time h (hu.mono s) (hv.toLegato.mono s)]
    · rw [late h.le, zero_mul, zero_mul]
  rw [integral_mul_const, deriv_veil_integral hg, one_mul]

variable [IconAPI] [Mode] [StationAPI] [RawKit] [ClipAPI] [Vac] [VacStation]

lemma pair_pulse (hg : gap) {v} (hv : Plain (Icc 0 r0) v) {x u w} (hp : Players x u w) :
    ⟪x, net (freeU† (clipError (pulse v)))⟫_ℂ = sympl r0 w v := by
  have hu := hp.leg.mono (subset_univ (Icc 0 r0))
  have hw := hp.plain.toLegato.mono (subset_univ (Icc 0 r0))
  rw [← Symphony.time r0_pos.le hw hv.toLegato,
      ← hp.change r0_pos hv.toLegato,
      Symphony.time r0_pos.le hu hv.toLegato,
      ← pair_mix, ← MatOp.pair_finSupp (Mode.finite_mix _), ← conj_pair,
      ClipAPI.pair_clip (pulse_memLp hg hv.toLegato) (fits_free x) hp.rep]
  simp only [Function.comp_apply, Pack.dot_enc, integral_complex_ofReal,
    pulse_integral hg hv hu, Complex.conj_ofReal]

end

/-! ## Auxiliary calibration

Measure the low net of the auxiliary packet using the single-slice
formula. We only need low test modes. Compare against a mode sum x,
chosen with high slicing accuracy rather than just using the
target mode. The compensation estimate then yields the conclusion:
little accuracy is needed to show x is close to target. Both steps
use free-mode slice energy (equivalence with an order 3/2 norm).
-/

open scoped Real

section
variable {E : Type} [NormedAddCommGroup E] {f g : ESU → E} {t : ℝ}

lemma memLp_slice (hf : ContinuousOn f (iSlab {t})) :
    MemLp (fun q => f (t, q)) 2 (area3.restrict H) := by
  have h : ContinuousOn (fun q => f (t, q)) H :=
    hf.comp (continuous_const.prodMk continuous_id).continuousOn (fun _ h => ⟨rfl, h⟩)
  obtain ⟨C, hC⟩ := S3.compact_hemi.exists_bound_of_continuousOn h
  exact MemLp.of_bound (h.aestronglyMeasurable S3.measurableSet_hemi) C
    ((ae_restrict_mem S3.measurableSet_hemi).mono hC)

lemma north_lp (hf : ContinuousOn f (iSlab {t})) :
    northL2 t f = lpNorm (fun q => f (t, q)) 2 (area3.restrict H) := by
  rw [lpNorm_eq_integral_norm_rpow_toReal (by norm_num) (by norm_num) (memLp_slice hf).aestronglyMeasurable]
  simp [northL2, Real.sqrt_eq_rpow]

lemma north_sub (hf : ContinuousOn f (iSlab {t})) (hg : ContinuousOn g (iSlab {t})) :
    northL2 t (f - g) ≤ northL2 t f + northL2 t g := by
  rw [north_lp (hf.sub hg), north_lp hf, north_lp hg]
  exact lpNorm_sub_le (memLp_slice hf) (by norm_num)

end

section
variable [Request] [Design] [Moment]

lemma pow_bounds (x : Tune) :
    ‖x‖ ≤ ‖tunePow (3/2) x‖ ∧
    (valve x = x → ‖tunePow (3/2) x‖ ≤ mid ^ (0.15 : ℝ) * ‖x‖) := by
  have e (i : Cal) : ‖tunePow (3/2) x i‖ = (i.vol : ℝ) ^ (3/2 : ℝ) * ‖x i‖ := by
    rw [tunePow_apply, norm_mul, Complex.norm_of_nonneg (by positivity)]
  have m := mid_pos
  constructor
  · refine le_of_sq_le_sq ?_ (norm_nonneg _)
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
    refine Finset.sum_le_sum (fun i _ => ?_)
    rw [e]
    have i1 : 1 ≤ (i.vol : ℝ) := by
      change 1 ≤ ((i.tone.2.1 + 3 : ℕ) : ℝ)
      norm_cast
      omega
    exact pow_le_pow_left₀ (norm_nonneg _) (le_mul_of_one_le_left (norm_nonneg _)
      (Real.one_le_rpow i1 (by norm_num))) _
  intro h
  refine le_of_sq_le_sq ?_ (by positivity)
  rw [mul_pow, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Finset.mul_sum]
  refine Finset.sum_le_sum (fun i _ => ?_)
  rw [e, ← mul_pow]
  by_cases hi : (i.vol : ℝ) ≤ mid ^ (0.1 : ℝ)
  · have v := Real.rpow_le_rpow (Nat.cast_nonneg _) hi (by norm_num : (0:ℝ) ≤ 3/2)
    rw [← Real.rpow_mul m.le, show (0.1:ℝ) * (3/2) = 0.15 by norm_num] at v
    exact pow_le_pow_left₀ (by positivity)
      (mul_le_mul_of_nonneg_right v (norm_nonneg _)) _
  · rw [show x i = 0 by rw [← h, valve, Tune.cut_apply, ite_eq_right hi]]
    simp

structure Compares (C : ℝ) : Prop where
  lower (t x) : Tune.real x → ‖x‖ ≤ C * northL2 t (eyeMix x)
  upper (t x) : Tune.real x → valve x = x →
    northL2 t (eyeMix x) ≤ C * (mid ^ (0.15 : ℝ) * ‖x‖)

end

lemma compares [ModeAPI] : ∃ C, 0 < C ∧ ∀ [Request] [Design] [Moment], Compares C := by
  obtain ⟨C, hC, h⟩ := ModeAPI.energy_eyeMix
  refine ⟨√C, by positivity, fun {_ _ _} => ⟨?_, ?_⟩⟩
  · intro t x hx
    have e := Real.sqrt_le_sqrt (h t x hx).1
    rw [Real.sqrt_sq (norm_nonneg _), Real.sqrt_mul hC.le] at e
    exact (pow_bounds x).1.trans e
  · intro t x hx hcut
    have e := Real.sqrt_le_sqrt (h t x hx).2
    rw [Real.sqrt_mul hC.le, Real.sqrt_sq (norm_nonneg _)] at e
    exact e.trans (mul_le_mul_of_nonneg_left ((pow_bounds x).2 hcut) (Real.sqrt_nonneg _))

def field (v : ESU → Phase) (p : ESU) := (v p).F

lemma field_continuous {I v} (hv : Legato I v) :
    ContinuousOn (field v) (iSlab I) := by
  have h : IsLinearMap ℝ Phase.F := ⟨fun _ _ => rfl, fun _ _ => rfl⟩
  exact (IsLinearMap.mk' _ h).continuous_of_finiteDimensional.comp_continuousOn
    (fun p hp => (hv.smooth p hp).continuousAt.continuousWithinAt)

structure Bounded (D : ℝ) : Prop where
  bound {t u v} : Plain {t} u → Plain {t} v →
    |sympl t u v| ≤ D * northL2 t (field u) * northL2 t (field v)

section
variable [Request] [Design] [Moment] [Mode]

lemma distance {t C} (c : 0 < C) (hC : Compares C)
    {v} (hv : Plain {t} v) {x y} (hx : Tune.real x) (hy : Tune.real y) :
    ‖x - y‖ ≤ C * (northL2 t (field v - eyeMix y) + northL2 t (field v - eyeMix x)) := by
  have f := field_continuous hv.toLegato
  refine (hC.lower t _ (by rw [Tune.real, map_sub, hx, hy])).trans
    (mul_le_mul_of_nonneg_left ?_ c.le)
  have h : eyeMix (x-y) = eyeMix x - eyeMix y :=
    map_sub (IsLinearMap.mk' _ Mode.eyeMix_linear) x y
  rw [h, show eyeMix x - eyeMix y = (field v - eyeMix y) - (field v - eyeMix x) by abel]
  exact north_sub (f.sub (Mode.cm_eyeMix y).continuous.continuousOn)
    (f.sub (Mode.cm_eyeMix x).continuous.continuousOn)

variable [IconAPI] [ReflectionAPI] [ErrorAPI] [StationAPI] [Symphony]
variable [RawKit] [Vac] [VacStation] [ClipAPI]

lemma error {C D} (c : 0 < C) (d : 0 < D) (hC : Compares C) (hD : Bounded D)
    (hg : gap)
    (play : ∀ x, Tune.real x → ∃ u w, Players x u w)
    (norm : ∀ x y, Tune.real x → Tune.real y → ∀ t v w,
      Plain {t} v → Plain {t} w →
      (∀ p ∈ iSlab {t}, (v p).F = eyeMix x p) →
      (∀ p ∈ iSlab {t}, (w p).F = eyeMix y p) →
      sympl t v w = (⟪x, Tune.J y⟫_ℂ).re)
    {v} (hv : Plain (Icc 0 r0) v)
    {z} (hz : Tune.real z) (e : net (freeU† (clipError (pulse v))) = z)
    {x} (hx : Tune.real x) :
    ‖valve (z - Tune.J x)‖ ≤ D * C * mid ^ (0.15 : ℝ) * northL2 r0 (field v - eyeMix x) := by
  let y := valve (z - Tune.J x)
  have hy : Tune.real y := by
    apply Tune.real.cut
    rw [Tune.real, map_sub, hz, hx.J]
  have hcut : valve y = y := by simp only [y, valve, Tune.cut_cut, min_self]
  obtain ⟨_, w, wp⟩ := play y hy
  obtain ⟨_, u, up⟩ := play x hx
  have hw := wp.plain.mono (subset_univ ({r0} : Set ℝ))
  have hu := up.plain.mono (subset_univ ({r0} : Set ℝ))
  have h := pair_pulse hg hv wp
  rw [e] at h
  have k := norm y x hy hx r0 w u hw hu
    (fun p hp => wp.eye p hp.2) (fun p hp => up.eye p hp.2)
  have hv' := hv.mono (singleton_subset_iff.mpr (right_mem_Icc.mpr r0_pos.le))
  have b := hD.bound hw (Symphony.plain_sub hv' hu)
  have nw : northL2 r0 (field w) = northL2 r0 (eyeMix y) :=
    north_congr fun p hp => wp.eye p hp.2
  have nv : northL2 r0 (field (v-u)) = northL2 r0 (field v - eyeMix x) :=
    north_congr fun p hp => congrArg ((v p).F - ·) (up.eye p hp.2)
  have nn : 0 ≤ northL2 r0 (field v - eyeMix x) := Real.sqrt_nonneg _
  change ‖y‖ ≤ _
  rcases (norm_nonneg y).eq_or_lt with hh | hh
  · rw [← hh]
    exact mul_nonneg (mul_nonneg (mul_nonneg d.le c.le) (Real.rpow_nonneg mid_pos.le _)) nn
  apply le_of_mul_le_mul_left _ hh
  have ip : ⟪y, y⟫_ℂ = ⟪y, z - Tune.J x⟫_ℂ :=
    (Tune.cut_inner _ _ _).symm.trans
      (congrArg (fun a => ⟪a, z - Tune.J x⟫_ℂ) hcut)
  rw [← sq, ← inner_self_eq_norm_sq (𝕜 := ℂ), ip, inner_sub_right]
  change (⟪y, z⟫_ℂ - ⟪y, Tune.J x⟫_ℂ).re ≤ _
  rw [Complex.sub_re, ← k,
      h, Complex.ofReal_re, ← Symphony.sub_right hw.toLegato hv'.toLegato hu.toLegato]
  rw [nw, nv] at b
  exact ((le_abs_self _).trans b).trans
    ((mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hC.upper _ y hy hcut) d.le)
      nn).trans_eq (by ring))

end

end Music
end

open RM Ultra Years Action Wave.WStable
open scoped FastInstances FastInstances.Normed FastInstances.Euclidean

/-- Low net of the auxiliary packet, conditional only on reality of this net. -/
public class Relay [Request] [Design] [Scene] [Dial] [Beacons] [Aux] : Prop where
  calibration : Ev (∀ a, Tune.real (net (aux a)) →
    ‖valve (net (aux a) - Tune.J (aimMode a))‖ ≤ cost ^ (-1000000 : ℝ) * ‖a‖)

namespace Music
open Set MeasureTheory
open scoped Real

lemma root_scale {b f p : ℝ} (hf : 0 ≤ f) (h : b ≤ p * f ^ 2) (hp : 0 ≤ p) :
    √b ≤ √p * f :=
  (Real.sqrt_le_sqrt h).trans_eq (by rw [Real.sqrt_mul hp, Real.sqrt_sq hf])

variable [Request] [Design] [Scene]

lemma small (C D : ℝ) :
    Ev (D * C * mid ^ (0.15 : ℝ) * √(mid⁻¹) +
      C * (√(r0 ^ (0.4 : ℝ)) + √(mid⁻¹)) ≤ cost ^ (-1000000 : ℝ)) := by
  unfold mid cost r0 chi
  price []

lemma gap_ev : Ev gap := by
  unfold gap Strip.time
  have h : Ev (8 * r2 < r0) := by unfold r2 r0; price []
  exact h.mono fun h => by linarith only [h]

open Launch Geo

public theorem relay
    [IconAPI] [ReflectionAPI] [ErrorAPI] [StationAPI] [Symphony]
    [RawKit] [Vac] [VacStation] [ClipAPI] [ModeAPI] [Chorus] [Duet]
    [Dial] [Motives] [LightLift] [Beacons] [BeaconsOK] [LightSpot]
    [Aux] [AuxDesc] : Relay := by
  obtain ⟨C, c, hC⟩ := compares
  obtain ⟨D, d, hD⟩ := Symphony.sympl_bound
  constructor
  filter_upwards [players, Duet.symplectic, gap_ev, LightLift.variation,
    LightSpot.tail, LightSpot.close, BeaconsOK.real, small C D] with i play norm gap
      var tail close real fee a haz
  obtain ⟨path, hp⟩ := var a
  have hv : Plain (Icc 0 r0) (linLight a) := by
    refine Symphony.plain_of_variation (fun p h => ⟨_, hp p ⟨h.2, ?_⟩⟩)
    rw [abs_of_nonneg h.1.1]
    linarith only [h.1.2, r0_pos]
  obtain ⟨x, hx, ht⟩ := tail a
  have d₁ : northL2 r0 (field (linLight a) - eyeMix x) ≤ √(mid⁻¹) * ‖a‖ :=
    root_scale (norm_nonneg _) ht (inv_nonneg.mpr mid_pos.le)
  have d₂ : northL2 r0 (field (linLight a) - eyeMix (aimMode a)) ≤
      √(r0 ^ (0.4 : ℝ)) * ‖a‖ :=
    root_scale (norm_nonneg _) (close a) (Real.rpow_nonneg r0_pos.le _)
  have b := error c d hC ⟨hD⟩ gap play norm hv haz
    (congrArg net (AuxDesc.eq a).symm) hx
  have g : ‖x - aimMode a‖ ≤ C * ((√(r0 ^ (0.4 : ℝ)) + √(mid⁻¹)) * ‖a‖) := by
    rw [add_mul]
    exact (distance c hC (hv.mono (singleton_subset_iff.mpr
      (right_mem_Icc.mpr r0_pos.le))) hx (real a)).trans
        (mul_le_mul_of_nonneg_left (add_le_add d₂ d₁) c.le)
  refine le_trans ?_ (mul_le_mul_of_nonneg_right fee (norm_nonneg _))
  rw [← sub_add_sub_cancel (net (aux a)) (Tune.J x), map_add, add_mul,
      mul_assoc C (_ + _), mul_assoc _ (√(mid⁻¹))]
  refine (norm_add_le ..).trans (add_le_add (b.trans ?_) ?_)
  · exact mul_le_mul_of_nonneg_left d₁
      (mul_nonneg (mul_nonneg d.le c.le) (Real.rpow_nonneg mid_pos.le _))
  · refine (Tune.norm_cut_le ..).trans ?_
    rwa [← map_sub, Tune.norm_J]

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Soft.Music.relay

end Music

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Soft
