module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.Rf.F.Project
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Render.Gas.Radialize
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.UltraJetIntegral
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.Grow
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.LorConeFrame
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.MicroFourierUltraSmooth
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Micro.PDOStdAPI

/-!
# Printing the spectrum

Finish making a model from a canvas (Rf2).

* Comparing brightness on each slice. Backtracking at unit
  momentum makes the estimate sharp.
* Frozen mean stress. Apply the lift pair test, sum the two branches
  by reality, and convert the integral to brightness normalization.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.Rf.F.Studio

set_option autoImplicit false

@[expose] public section
noncomputable section

section
open scoped VacuumCollapse.Extensions.Matrix

open scoped ContDiff Topology Matrix Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise FastInstances.Normed
sb_fix_matrix

open CEFE Micro
open scoped FastFD

open DeckStat Filter Set MeasureTheory Matrix Ultra

open SmoothBranching.Extensions
open scoped Ultra.Grow

open Bichar Render Render.Gas

local notation "P" => PS 3
local notation "ν" => Freq.N

/-! ## Sharp propagation of the brightness comparison -/

def gap (d : Ink) (s : Slab) (t : ℝ) (z : P) :=
  Ink.bright d z - s.f (tx t z.1) z.2

section
variable {s : Slab} {δ t : ℝ} (hs : s.Good 2 δ) (ht : t ∈ Icc (0:ℝ) 1)
include hs ht

lemma radiant (x) : Radiant 2 s.g s.f (tx t x) :=
  (hs.solves (Slab.slab_subset_margin hs.pos.le ht)).radiant

lemma bring (μ : Ink) (z : P) (hz : z.2 ≠ 0) :
    gap (dye s δ μ t) s t z = gap μ s 0 (back s δ (t,z)) := by
  rw [gap,gap]
  congr 1
  · refine setIntegral_congr_fun measurableSet_Ioi fun r hr => ?_
    rw [dye,ite_eq_right (smul_ne_zero (ne_of_gt hr) hz)]
    rw [show (z.1,r • z.2) = rescale r z from rfl, scale_back _ _ _ _ hr]
    rfl
  have c : clock δ t = t := (clock_near hs.pos ht).self_of_nhds
  have h := (torus hs).lives (c ▸ window_clock hs.pos t) (window_zero hs.pos) hz
  let x u := (tx u (Bichar.ray s.g t z u).1, (Bichar.ray s.g t z u).2)
  have d (u) (hu : u ∈ uIcc t 0) :
      HasDerivAt (Function.uncurry s.f ∘ x) 0 u := by
    have g := h.sub hu
    have f := radiant hs (ordConnected_Icc.uIcc_subset ht (left_mem_Icc.mpr zero_le_one) hu)
      (Bichar.ray s.g t z u).1
    have a := (f.cd g.finish.2).differentiableAt (by decide)
    rw [← f.liouville g.finish.2]
    exact a.hasFDerivAt.comp_hasDerivAt u (g.base_deriv.prodMk (deriv_snd g.deriv))
  have e := intervalIntegral.integral_eq_sub_of_hasDerivAt d intervalIntegrable_const
  rw [intervalIntegral.integral_zero,eq_comm,sub_eq_zero] at e
  rw [back,c,returnRay]
  simpa only [Function.comp_apply,Function.uncurry,x,ray_self] using e.symm

lemma gap_dir (d : Ink) (z : P) (hz : z.2 ≠ 0) :
    gap d s t z = rad z.2 ^ (-4:ℤ) * gap d s t (z.1,dir z.2) := by
  change radialize (d z.1) z.2 - _ = _
  rw [(radialize_homo _).dir hz, (radiant hs ht _).homo.dir hz, ← mul_sub]
  rfl

end

section
variable {s : Hy Slab} {δ t : Hy ℝ}
    (h : Shop s δ) (ht : Ev (t ∈ Icc (0:ℝ) 1))
include h ht

lemma up {d : Hy Ink} {A : Hy ℝ}
    (jet : ∀ z : Hy P, Ev (rad z.2 = 1) → AllJetAt sharp A (gap d s t) z)
    (z : Hy P) (hz : Halo 2 {p | p ≠ 0} z.2) : AllJetAt sharp A (gap d s t) z := by
  have n : Ev (z.2 ≠ 0) := hz.mem isOpen_ne
  have di := ShiftJet.id (x := z) (b := sharp)
  have dk := di.snd.post (hz.allJetAt (f := fun p => rad p ^ (-4:ℤ))
    fun p hp => by
      simp only [_root_.zpow_neg,zpow_ofNat]
      exact ((contDiffAt_rad hp).pow 4).inv (pow_ne_zero _ (rad_pos_iff.mpr hp).ne'))
  have g := di.fst.prodMk (ShiftJet.of_jet
    (di.snd.post (hz.allJetAt (fun _ hp => contDiffAt_dir hp))))
  refine ((dk.mul (g.post (jet _ (n.mono fun hp => rad_dir hp)))).mono (by ugrow [])).congr ?_
  filter_upwards [n,ht,h.good 2] with _ a b c
  exact (continuous_snd.continuousAt.eventually_ne a).mono fun _ hn => gap_dir c b d _ hn

lemma gap_jet [Freq] {μ : Hy Ink}
    (paint : Ink.Paint μ (fun x => s.f (tx 0 x))) (z : Hy P)
    (hz : Halo 2 {p | p ≠ 0} z.2) :
    AllJetAt sharp ν⁻¹ (gap (dye s δ μ t) s t) z := by
  refine up h ht (fun w hw => ?_) z hz
  obtain ⟨dj,m⟩ := h.back_jet (z := (t,w)) hw
  refine ((dj.comp (f := fun y => (t,y)) (.prodMk .const .id)).post
    (up h (.of_forall (left_mem_Icc.mpr zero_le_one)) paint _ m)).congr ?_
  filter_upwards [hw,ht,h.good 2] with _ a b c
  exact (continuous_snd.continuousAt.eventually_ne (ne_unit a)).mono fun _ hn => bring c b μ _ hn

end

/-! ## Physical stress and masked emission -/

def dyad (m : Mat 4 4) (p : V 3) := vecMulVec (root m true p) (root m true p)

lemma current_dyad (m p) : current m (dyad m p) = plane m true p := by
  funext i
  change m.det • (m * (metric m)⁻¹ * dyad m p * (metric m)⁻¹).col i =
    m.det • ((raised m true p i) • (m *ᵥ raised m true p))
  rw [dyad,mul_vecMulVec,vecMulVec_mul,← mulVec_mulVec,← mulVec_transpose,
    (Auxiliary.symm_metric m).inv.eq]
  congr 1
  funext j
  exact mul_comm _ _

lemma plane_smul (m p) {r : ℝ} (hr : 0 < r) :
    plane m true (r • p) = r ^ 2 • plane m true p := by
  rw [← current_dyad,dyad,root_scale _ _ _ hr.le,vecMulVec_smul,smul_vecMulVec,
    smul_smul,current_smul,← dyad,current_dyad,sq]

def rate (m : Mat 4 4) (p : V 3) :=
  (m.det * (-raised m true p 0))⁻¹

def beam (m : Mat 4 4) (p : V 3) : Mat 4 4 := rate m p • dyad m p

def mask (p : V 3) := chi (rad p) ^ 2 / mass

lemma sqrt_det {m : Mat 4 4} (h : 0 < m.det) :
    √(-(metric m).det) = m.det := by
  rw [metric, det_pull]
  rw [det_eta,mul_neg_one,neg_neg, Real.sqrt_sq h.le]

lemma tensor_mask {m : Mat 4 4} (h : 0 < m.det) (p) :
    tensorKernel (metric m) p = mask p • beam m p := by
  rw [tensorKernel,sqrt_det h,beam,rate,mask,smul_smul]
  rw [mul_assoc mass,← div_div,div_eq_mul_inv (_ / mass)]
  rfl

lemma cd_beam {x : Backdrop × V 3} (r : x.1.Regular) (n : x.2 ≠ 0) :
    ContDiffAt ℝ ∞ (fun y => beam y.1.cof y.2) x := by
  have dm := Backdrop.lin_cof.cd (k := ∞) (x := x) contDiffAt_fst
  have dr := cd_root true dm contDiffAt_snd r.frame n
  have da := contDiffAt_pi.mp (cd_raised true dm contDiffAt_snd r.frame n) 0
  have bi : Bi (vecMulVec : V 4 → V 4 → Mat 4 4) := by
    constructor <;> intro <;> constructor <;> intros <;> ext <;> simp [vecMulVec] <;> ring
  exact ((dm.matrix_det.mul da.neg).inv
    (mul_ne_zero r.frame.det (neg_ne_zero.mpr (raised_ne r.frame n)))).smul (bi.cd dr dr)

variable [MaxwellAPI]

local notation "Out" => Arr layout.V₀

def screen (b : Backdrop) : Mat 4 4 →L[ℝ] Out :=
  encL.comp ((lin_emit b).cl.comp (Lin.cl (f := current b.cof)
    ⟨fun _ _ => current_add ..,fun _ _ => current_smul ..⟩))

lemma screen_eq (b A) :
    screen b A = enc (emit b (current b.cof A)) := rfl

def rayWeight (b : Backdrop) (p : V 3) : Out := screen b (beam b.cof p)

lemma cd_weight {x : Backdrop × V 3} (r : x.1.Regular) (n : x.2 ≠ 0) :
    ContDiffAt ℝ ∞ (fun y => rayWeight y.1 y.2) x := by
  exact (cd_emit contDiffAt_fst
    (cd_current (Backdrop.lin_cof.cd contDiffAt_fst) r.frame.det (cd_beam r n))
    r.frame).continuousLinearMap_comp encL

lemma cont_weight {b : Backdrop} (r : b.Regular) {p : V 3} (hp : p ≠ 0) :
    ContinuousAt (rayWeight b) p :=
  (cd_weight (x := (b,p)) r hp).continuousAt.comp (continuousAt_const.prodMk continuousAt_id)

lemma weight_scale (b p) {r : ℝ} (hr : 0 < r) :
    rayWeight b (r • p) = r • rayWeight b p := by
  rw [rayWeight,rayWeight,← map_smul]
  apply congrArg
  simp only [beam,rate,raised_scale _ _ _ hr.le,dyad,root_scale _ _ _ hr.le,
    Pi.smul_apply,smul_eq_mul,vecMulVec_smul,smul_vecMulVec,smul_smul]
  congr 1
  rw [← mul_neg,mul_left_comm _ r,mul_inv]
  field_simp

lemma weight_eq (b p) :
    rayWeight b p = rate b.cof p • enc (emit b (plane b.cof true p)) := by
  rw [rayWeight,beam,map_smul,screen_eq,current_dyad]

def lit (b : Backdrop) (p : V 3) : Out := mask p • rayWeight b p

section
omit [MaxwellAPI]

def shellSet : Set (V 3) := rad ⁻¹' Icc (3/4) (5/4)

lemma compact : IsCompact shellSet :=
  (isCompact_rad_le _).of_isClosed_subset (isClosed_Icc.preimage continuous_rad)
    (fun _ h => h.2)

lemma ne {p : V 3} (hp : p ∈ shellSet) : p ≠ 0 :=
  rad_pos_iff.mp ((by norm_num : (0:ℝ) < 3/4).trans_le hp.1)

lemma mask_zero {p} (hp : p ∉ shellSet) : mask p = 0 := by
  have : chi (rad p) = 0 := not_ne_iff.mp fun h => hp (Ioo_subset_Icc_self (chi_support h))
  simp [mask,this]

lemma cd_mask : ContDiff ℝ ∞ mask := (contDiff_chi_rad.pow _).div_const _

end

lemma cd_lit {x : Backdrop × V 3} (r : x.1.Regular) (n : x.2 ≠ 0) :
    ContDiffAt ℝ ∞ (fun y => lit y.1 y.2) x :=
  (cd_mask.contDiffAt.comp x contDiffAt_snd).smul (cd_weight r n)

def showLight (b : Backdrop) (f : V 3 → ℝ) :=
  ∫ p in shellSet, f p • lit b p

section
variable {b : Backdrop} (r : b.Regular)
include r

lemma light_tensor {f : V 3 → ℝ} (hf : ContinuousOn f shellSet) :
    screen b (tensor (metric b.cof) f) = showLight b f := by
  let g p := f p • mask p • beam b.cof p
  have e : (∫ p in shellSet, g p) = ∫ p, g p :=
    setIntegral_eq_integral_of_forall_compl_eq_zero fun p hp => by simp [g,mask_zero hp]
  have gi : IntegrableOn g shellSet := by
    apply (hf.smul (cd_mask.continuous.continuousOn.smul _)).integrableOn_compact compact
    exact fun p hp => ((cd_beam (x := (b,p)) r (ne hp)).continuousAt.comp
      (continuousAt_const.prodMk continuousAt_id)).continuousWithinAt
  simp only [tensor,tensor_mask r.positive]
  rw [← e, ← (screen b).integral_comp_comm gi]
  exact integral_congr_ae (.of_forall fun p => by simp [g,lit,rayWeight])

lemma light_sub {f g : V 3 → ℝ} (hf : ContinuousOn f shellSet) (hg : ContinuousOn g shellSet) :
    showLight b f - showLight b g = showLight b (fun p => f p - g p) := by
  have hl : ContinuousOn (lit b) shellSet :=
    fun p hp => (cd_mask.continuous.continuousAt.smul (cont_weight r (ne hp))).continuousWithinAt
  simp only [showLight,sub_smul]
  exact (integral_sub ((hf.smul hl).integrableOn_compact compact)
    ((hg.smul hl).integrableOn_compact compact)).symm

omit r

structure Dry (f : V 3 → ℝ) : Prop where
  cont : Continuous f
  support : ∃ a b, 0 < a ∧ ∀ p, f p ≠ 0 → ‖p‖ ∈ Icc a b

variable {f : V 3 → ℝ} (d : Dry f)
include d

omit [MaxwellAPI] in
lemma cont_radial : ContinuousOn (radialize f) shellSet := by
  obtain ⟨a,b,_,e⟩ := d.support
  exact fun _ hp => (continuousAt_radialize (ne hp) d.cont
    (fun q h => not_ne_iff.mp fun hn => not_le.mpr h (e q hn).2)).continuousWithinAt

def smear (b : Backdrop) (f : V 3 → ℝ) (p : V 3) := f p • rayWeight b p

include r

lemma integral_smear :
    (∫ p, smear b f p) = showLight b (radialize f) := by
  obtain ⟨_,_,a,e⟩ := d.support
  unfold smear
  rw [← integral_radialize a d.cont e (fun _ n => cont_weight r n)
    (fun _ h p _ => weight_scale b p h)]
  exact (setIntegral_eq_integral_of_forall_compl_eq_zero
    (f := fun p => radialize f p • lit b p) (s := shellSet)
    fun p hp => by simp [lit,mask_zero hp]).symm

lemma integrable_smear : Integrable (smear b f) := by
  obtain ⟨_,_,a,e⟩ := d.support
  exact integrable_momentum a (fun _ n => d.cont.continuousAt.smul (cont_weight r n))
    (fun p hp => e p (left_ne_zero_of_smul hp))

omit r d
end

section
variable [Freq] {s : Hy Slab} {δ : Hy ℝ} {μ : Hy Ink}
    (h : Shop s δ)
include h

omit [MaxwellAPI] in
lemma dye_dry [Later] (d : Ink.Good μ) : Ev (∀ t x, Dry (dye s δ μ t x)) := by
  filter_upwards [dye_hard h d,dye_diff h d,Freq.huge.pos] with _ k dj p t x
  have a : 0 < 4 / ν := div_pos (by norm_num) p
  constructor
  · rw [continuous_iff_continuousAt]
    intro ξ
    by_cases z : ξ = 0
    · apply continuousAt_const (y := (0:ℝ)) |>.congr
      filter_upwards [continuous_rad.continuousAt.eventually
        (ge_mem_nhds (show rad ξ < 4/ν by simpa [z] using a))] with η e
      exact (not_ne_iff.mp fun n => not_le.mpr (k _ _ _ n).1 e).symm
    exact (dj (t,x,ξ) z).continuousAt.comp (f := fun p => (t,x,p))
      (continuousAt_const.prodMk (continuousAt_const.prodMk continuousAt_id))
  · refine ⟨(4 / ν) / √(↑(3:ℕ)),ν,by positivity,fun ξ n => ?_⟩
    obtain ⟨q,r⟩ := k _ _ _ n
    exact ⟨(div_le_iff₀' (by positivity)).mpr (q.le.trans (rad_le ξ)),
      (norm_le_rad _).trans r.le⟩

def blur (b : Canvas) (t : ℝ) (d : Ink) (s : Slab) (x : V 3) : Out :=
  showLight (b.slice t x) fun p => gap d s t (x,p)

variable {b : Hy Canvas} {t : Hy ℝ}

lemma blur_jet {r} (v : Canvas.Valid r b) (ht : Ev (t ∈ Icc (0:ℝ) 1))
    (paint : Ink.Paint μ (fun x => s.f (tx 0 x))) (x : Hy (V 3)) :
    AllJetAt sharp ν⁻¹ (blur b t (dye s δ μ t) s) x := by
  refine (AllJetAt.setIntegral_compact (.of_forall fun [_] => compact) (A := ν⁻¹)
    (f := fun y p => gap (dye s δ μ t) s t (y,p) • lit (b.slice t y) p) ?_).mono (by
      exact Budget.Bound.mul_right .rfl (.const _))
  intro p hp
  have n := (Halo.of_isCompact (k := 2) compact hp).mono (s' := {p | p ≠ 0}) fun _ => ne
  have g := gap_jet h ht paint (x,p) n
  have di := ShiftJet.id (x := (x,p)) (b := sharp)
  have w := (ShiftJet.of_jet (di.fst.post (v.base_macro.slice t _))).prodMk di.snd
  have l := (v.base_halo (tx t x)).prod n
  have j := w.post (g := Function.uncurry lit)
    (l.allJetAt (fun _ hz => cd_lit hz.1 hz.2))
  exact (g.smul j).mono (by ugrow [])

lemma blur_per {r} (v : Canvas.Valid r b) (d : Ink.Good μ) :
    Ev (TPer (blur b t (dye s δ μ t) s)) := by
  filter_upwards [v.per,dye_per h d,h.good 2] with _ e p k x m
  simp only [blur,gap,Ink.bright,e t x m,p t _ x m,k.perF t x m]

end

def plate (b : Backdrop) := enc (emit b b.gas)

lemma blur_eq {s : Slab} {δ} (hs : s.Good 2 δ) {t} (ht : t ∈ Icc (0:ℝ) 1)
    {b : Canvas} {a} (fit : b.Fits s δ a) (x) (r : (b.slice t x).Regular)
    {d : Ink} (hd : Dry (d x)) :
    (∫ p, smear (b.slice t x) (d x) p) - plate (b.slice t x) = blur b t d s x := by
  let z := tx t x
  have m : (b.slice t x).cof = s.e z :=
    congrArg Raw.cof (fit.bg (z := z) ht).self_of_nhds
  have y : (b.slice t x).gas =
      current (b.slice t x).cof (tensor (metric (b.slice t x).cof) (s.f z)) := by
    rw [m]
    exact (fit.gas (z := z) ht).self_of_nhds
  have c : ContinuousOn (s.f z) shellSet := fun _ hp =>
    (((radiant hs ht x).cd (ne hp)).continuousAt.comp (f := fun p => (z,p))
      (continuousAt_const.prodMk continuousAt_id)).continuousWithinAt
  rw [plate,y,← screen_eq,light_tensor r c,integral_smear r hd]
  exact light_sub r (cont_radial hd) c

/-! ## Evaluating the frozen vertex -/

section
omit [MaxwellAPI]

variable {ι κ ρ : Type} [Fintype ι] [Fintype κ]
    (B : Arr ι →ₗ[ℂ] Arr ι →ₗ[ℂ] Arr ρ)

lemma gram_trace (a : ℝ) (L : Matrix ι κ ℂ) :
    (∑ i, ∑ j, Project.Gram a L i j • B (unit i) (unit j)) =
      a • ∑ k, B (L.col k) (star (L.col k)) := by
  have id (x : Arr ι) : x = ∑ i, x i • unit i := by
    rw [sum_unit,projOp_eq _ (by simp)]
  have e (x y : Arr ι) :
      B x y = ∑ i, ∑ j, x i • y j • B (unit i) (unit j) := by
    conv_lhs => rw [id x,map_sum,LinearMap.sum_apply,id y]
    simp only [map_sum,map_smul,LinearMap.smul_apply]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => smul_comm ..
  conv_rhs => arg 2; arg 2; ext; rw [e]
  simp only [Project.Gram, Matrix.smul_apply,mul_apply,conjTranspose_apply,
    Pi.star_apply,col_apply,smul_assoc,Finset.sum_smul,mul_smul,Finset.smul_sum]
  conv_rhs => rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm

variable {X : Indices} (s : Sys ι X)

def frozenBi (t : ℝ) (x ξ η : V 3) : Arr ι →ₗ[ℂ] Arr ι →ₗ[ℂ] Arr X.V₀ :=
  (outer.compl₁₂ (s.L.top t (x,ξ)).mulVecLin (s.U₁.top t (x,η)).mulVecLin).compr₂
    (s.q₁ t x).mulVecLin +
  (outer.compl₁₂ (s.U₀.top t (x,ξ)).mulVecLin (s.U₀.top t (x,η)).mulVecLin).compr₂
    (s.q₂ t x).mulVecLin

lemma gram_frozen {t x ξ} {q : MSym 3 ι ι} {a : ℝ} {L : Matrix ι κ ℂ}
    (e : q (x,ξ) = Project.Gram a L) :
    s.frozenPair t q (x,ξ) = a • (2:ℂ)⁻¹ •
      ((∑ k, s.frozen₀ t x ξ (-ξ) (L.col k) (star (L.col k))) +
       (∑ k, s.frozen₀ t x (-ξ) ξ (star (L.col k)) (L.col k))) := by
  rw [← Finset.sum_add_distrib, Finset.smul_sum, Sys.frozenPair,e]
  exact gram_trace ((2:ℂ)⁻¹ •
    (frozenBi s t x ξ (-ξ) + (frozenBi s t x (-ξ) ξ).flip)) a L

lemma add_frozen (t q q' z) :
    s.frozenPair t (q+q') z = s.frozenPair t q z + s.frozenPair t q' z := by
  simp only [Sys.frozenPair,Pi.add_apply,Matrix.add_apply,add_smul,Finset.sum_add_distrib]

end

section

def coupling (b : Canvas) (s : Sys I layout) (t : ℝ) (x : V 3) : Prop :=
  ∀ i ξ, ξ ≠ 0 →
    (∑ k, s.frozen₀ t x ξ (-ξ) ((b.lift i t (x,ξ)).col k)
      (star ((b.lift i t (x,ξ)).col k))) =
        (2:ℝ)⁻¹ • enc (emit (b.slice t x) (plane (b.slice t x).cof i ξ))

variable {b : Canvas} {s : Sys I layout} {t : ℝ} {x : V 3}
    (e : coupling b s t x)

include e

omit [MaxwellAPI] in
lemma paired {N d} (i) (ξ) :
    s.frozenPair t (printFilm b N d i t) (x,ξ) =
      ticket b N d i t (x,ξ) •
        (2:ℝ)⁻¹ • enc (emit (b.slice t x) (plane (b.slice t x).cof i ξ)) := by
  rw [gram_frozen s (a := ticket b N d i t (x,ξ)) (L := b.lift i t (x,ξ)) rfl]
  by_cases n : ξ = 0
  · have z : ticket b N d i t (x,ξ) = 0 := by
      have zr : raised (b.slice t x).cof i ξ = 0 := by
        simpa [n] using raised_scale (b.slice t x).cof i ξ (r := 0) le_rfl
      simp [ticket,Canvas.flux,zr]
    rw [z,zero_smul,zero_smul]
  have c := e (!i) (-ξ) (neg_ne_zero.mpr n)
  have h (k) : (b.lift (!i) t (x,-ξ)).col k = star ((b.lift i t (x,ξ)).col k) := by
    rw [Canvas.lift_reverse]
    rfl
  simp only [neg_neg, h,star_star,plane_reverse] at c
  rw [e i ξ n,c, ← two_smul ℂ, inv_smul_smul₀ (by norm_num : (2:ℂ) ≠ 0)]

local notation "c" => ((2 * Real.pi)^3 / 2)

lemma pair_day {N d} (p : 0 < N) (ξ) :
    s.frozenPair t (printFilm b N d true t) (x,ξ) =
      c • smear (b.slice t x) (d t x) (N⁻¹ • ξ) := by
  rw [paired e, smear, weight_scale _ _ (inv_pos.mpr p),weight_eq]
  simp only [smul_smul,ticket,step,↓reduceIte,Canvas.flux,rate,Pi.smul_apply,smul_eq_mul]
  congr 1
  ring

lemma pair_sum {N d} (p : 0 < N) (ξ) :
    s.frozenPair t (qsum (printFilm b N d) t) (x,ξ) =
      c • (smear (b.slice t x) (d t x) (N⁻¹ • ξ) +
        smear (b.slice t x) (d t x) (N⁻¹ • -ξ)) := by
  have i :
      s.frozenPair t (printFilm b N d (!false) t) (x,-ξ) =
      s.frozenPair t (printFilm b N d false t) (x,ξ) := by
    rw [paired e,paired e,ticket_reverse,plane_reverse]
  rw [qsum,Fintype.sum_bool,add_frozen, ← i,Bool.not_false,pair_day e p,pair_day e p,smul_add]

lemma mean_smear {N : ℝ} (p : 0 < N) (r : (b.slice t x).Regular)
    {d : ℝ → Ink} (hd : Dry (d t x)) :
    fiberMean N (s.frozenPair t (qsum (printFilm b N d) t)) x =
      ∫ ξ, smear (b.slice t x) (d t x) ξ := by
  simp only [fiberMean,pair_sum e p]
  let f := smear (b.slice t x) (d t x)
  let g := fun ξ => f (N⁻¹ • ξ)
  change _ • (∫ ξ, c • (g ξ + g (-ξ))) = ∫ ξ, f ξ
  have h : Integrable g := (integrable_smear r hd).comp_smul (inv_pos.mpr p).ne'
  rw [integral_smul,integral_add h h.comp_neg,integral_neg_eq_self, ← two_smul ℝ]
  unfold g
  rw [Measure.integral_comp_smul, inv_pow,inv_inv, abs_of_pos (pow_pos p _),
    show Module.finrank ℝ (V 3) = 3 by simp [V], smul_smul,smul_smul,smul_smul]
  have := Real.pi_pos
  rw [show ((2 * Real.pi * N) ^ 3)⁻¹ * c * 2 * N ^ 3 = 1 by field_simp,one_smul]

end

/-! ## Assembly -/

variable [QTAPI]

lemma modeled [Freq] [Later] {s : Hy Slab} {δ : Hy ℝ} {μ : Hy Ink}
    {b : Hy Canvas} {S : Hy (Sys I layout)} {r} {a : Hy Long}
    (h : Shop s δ) (d : Ink.Good μ)
    (paint : Ink.Paint μ (fun x => s.f (tx 0 x)))
    (v : Canvas.Valid r b) (fit : Ev (b.Fits s δ a))
    (hs : Good S) (w : WaveTest b S) :
    Model S (printFilm b ν (dye s δ μ)) where
  rapid i := rapid h d v i (w.lift_good i)
  low := low h d
  wave := Project.wave w _
  transport := transport h d fit hs w v
  mean t ht := by
    have o : StdOp sharp 0 (S.V₀.op t) := by
      have o := hs.V₀.smooth 0
      rw [OpSmooth,DChain] at o
      exact o t
    have e := (RPer.of_jet (blur_per h (t := t) v d) (fun k y => blur_jet h v ht paint y k)).vanalyze
    refine ((e.map (T := S.V₀.op t) (c := 1) (fun k => ⟨k + 0,o.ord.bd k⟩)).trans (by ugrow []) 1).congr ?_
    filter_upwards [ht,fit,w.source,w.mean,dye_dry h d,v.base_regular,h.good 2,Freq.huge.pos]
      with _ t' f g m hd j k p
    rw [g t,vhat_eq,Sys.principalStress,add_comm,← sub_eq_add_neg,← map_sub,← map_sub]
    refine congrArg _ (congrArg vanalyze (funext fun x => ?_))
    have c : coupling b S t x := fun i ξ n => m i t (x,ξ) n
    rw [Pi.sub_apply,mean_smear c p (j _) (hd t x)]
    exact (blur_eq k t' f x (j _) (hd t x)).symm

theorem auxAPI [Wave.LiftAPI] : AuxAPI where
  make := by
    intro _ _ f δ ℓ a μ hf hm good hℓ ha ink paint
    have h : Shop (f ℓ) δ :=
      ⟨hm, f, ℓ, hf,good,hℓ.mono (fun g => mem_param.mpr g),.of_forall rfl⟩
    have v := h.valid ha
    have fit := (h.good 0).mono fun hs => fits hs a
    exact ⟨_, _, Auxiliary.law, v, fit, fun _ hs w =>
      ⟨_, modeled h ink paint v fit hs w, initial h ink fit (w.lift_good true)⟩⟩

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.Stat.Rf.F.Studio.auxAPI

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.Rf.F.Studio
