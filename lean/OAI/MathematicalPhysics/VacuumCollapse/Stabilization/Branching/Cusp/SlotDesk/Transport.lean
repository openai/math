module

public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Cusp.SlotDesk.Optic
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.EAlg.Reduced.TransportAPI
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Cusp.SlotDesk.Lathe
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Cusp.SlotDesk.Cast
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Cusp.SlotDesk

open scoped Names

open_stabilization_methods

open scoped Extensions.Matrix

/-!
# Indicial transport and slow splitting

Visible F3.1, F3.3. Ray equations on slot backgrounds; hence the TT
gauge law lifts exactly through the indicial transport, and uniform
ancient damping, even for nearby, nonperiodic perturbations of any
dampable periodic background. Supplies the Cusp transport contract.
Also ancient uniqueness for the whole tower and hence the requisite
rigidity in cast and twist solving.
-/

set_option autoImplicit false
sb_fix_matrix

@[expose] public section
noncomputable section
open scoped SmoothBranching.Ultra.UPar

section
open SmoothBranching.Extensions
open SmoothBranching SmoothBranching.Cusp

open Branching.Frame SmoothBranching.Frame _root_.Set _root_.Filter SmoothBranching.Weyl Branching.WJ SmoothBranching.WJ Branching.EAlg SmoothBranching.EAlg
open SmoothBranching.Ground (Span)
open scoped Topology _root_.ContDiff _root_.Matrix Matrix.Norms.Elementwise
open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Elementwise SmoothBranching.FastInstances.Normed Cusp.Fast

namespace Trace

open EAlg.Reduced _root_.Matrix SmoothBranching.Bichar

variable {θ : Turf} {i : Input θ} {T : Set ℝ} {t : ℝ}

def data (i : Input θ) (t : ℝ) :=
  (i.env (i.tip t), j1 i.u.uncurry (i.tip t))

/-- A point on a slot path. -/
structure Mark (i : Input θ) (t : ℝ) : Prop extends At i t where
  valid : θ.Valid
  frame : HasDerivAt i.frame (Frame.field i.bodyMet i.r t (i.frame t)) t
  walk : Walk i t
  gen : rayGen (data i t) (phaseCurve i t) =
    i.R t + (deriv i.kFactor t / i.kFactor t) • 1
  aux : rayGenCW (data i t) (phaseCurve i t) =
    (i.cwR t - i.r.drift • 1) + (deriv i.kFactor t / i.kFactor t) • 1

private theorem one (h : At i t) (hθ : θ.Valid) :
    ContDiffAt ℝ 1 i.g (i.tip t) := by
  have hb := buffer_room hθ
  simpa only [Nat.cast_one] using h.c (n := 1) (by omega)

private theorem pd_psym (h : At i t) (hθ : θ.Valid) (j) :
    pd j (fun y => psym (i.u.uncurry y)) (i.tip t) = rayDA (data i t) j := by
  have hu : DifferentiableAt ℝ i.u.uncurry (i.tip t) :=
    (one h hθ).snd.differentiableAt one_ne_zero
  have hp : DifferentiableAt ℝ psym _ :=
    (psym_cd contDiffAt_id h.good).differentiableAt one_ne_zero
  exact pd_comp (f := i.u.uncurry) hp hu

private theorem div_eq {I : Type} {l : V 4 → LC I ℝ} (h : At i t) (hθ : θ.Valid)
    (he : ∀ y, (l y).a = psym (i.u.uncurry y)) :
    LC.divA l (i.tip t) = rayDiv (data i t) := by
  funext j
  simp only [LC.divA, he, pd_psym h hθ, rayDiv]

theorem mark [InstantAPI] (hθ : θ.Valid) (hT : Span T) (h : i.Lamp T) (ht : t ∈ T) :
    Mark i t := by
  have ha := at_of h.toBase ht
  have he (y) : (i.cw y).a = psym (i.u.uncurry y) := rfl
  refine ⟨ha, hθ, (h.framed t ht).congr_deriv (ha.met_eq hθ), walk hθ h ht, ?_, ?_⟩
  · have hp := Piola.rateId hθ hT h ht (l := i.lc) (.of_forall fun _ => rfl)
    simp only [Input.RateId, lc_psym, div_eq ha hθ (lc_psym i)] at hp
    exact hp
  · have hp := Piola.rateId hθ hT h ht (l := i.cw)
      (.of_forall fun y => (he y).trans (lc_psym i y).symm)
    simp only [Input.RateId, he, div_eq ha hθ he] at hp
    exact hp

/-- Spacetime covector along an instantaneous ray with frequency renormalization.
Same computation as Lives.deriv_cov with the extra homogeneous term. -/
theorem cov_deriv {x : ℝ → V 4} {p : ℝ → V 3} {g : Met} {a : ℝ}
    (hg : Regular g (x t)) (hp : p t ≠ 0)
    (dx : HasDerivAt x (tang (g (x t)) (p t)) t)
    (dp : HasDerivAt p (force g (x t) (p t) + a • p t) t) :
    HasDerivAt (fun r => wav (g (x r)) (p r))
      (pushCov g (x t) (p t) + a • wav (g (x t)) (p t)) t := by
  rw [← sp_pushCov] at dp
  have h := deriv_ham
    ((hg.cd.differentiableAt (by decide)).hasFDerivAt.comp_hasDerivAt t dx)
    dp (dx.continuousAt.eventually hg.sliced_near) hp
  simp only [Function.comp_apply] at h
  have e := neg_eq_iff_eq_neg.mpr (pushCov_dot hg hp (tang (g (x t)) (p t)))
  rw [← e, add_dotProduct, smul_dotProduct, dot_vel hg.sliced hp, tang,
    dot_tx, mul_one] at h
  refine (h.neg.tx dp).congr_deriv ?_
  rw [wav, ← tx_smul]
  conv_rhs => lhs; rw [← tx_sp (pushCov g (x t) (p t))]
  rw [← tx_add, smul_eq_mul, mul_neg]
  congr 1
  abel

def tilted (i : Input θ) : Met := fun y => den (i.u.uncurry y) • i.bodyMet y

theorem inv_tilted (y) : (tilted i y)⁻¹ = psym (i.u.uncurry y) := mat_inv_real_smul ..

def normal (i : Input θ) (t : ℝ) := (i.frame t).ray.2

namespace Mark

variable (h : Mark i t)
include h

private theorem g : Frame.Good i.bodyMet t (i.frame t) := h.toAt.body h.valid

private theorem tiltedG : Frame.Good (tilted i) t (i.frame t) := by
  have hb := buffer_room h.valid
  have hd := den_cd (h.toAt.c (n := θ.a + 2) hb).snd h.toAt.good
  have hc := hd.smul h.g.cd
  refine ⟨h.g.ok, ⟨hc.of_le (by simp), ?_⟩, hc⟩
  exact h.toAt.good_near.mono fun y hy => hy.sliced.smul hy.den_pos

theorem normal_ne : normal i t ≠ 0 := ray_ne h.fine

theorem null : RayNull (data i t).2.1 (phaseCurve i t) :=
  rayNull_wav h.fine.good h.normal_ne

theorem reg : ContDiffAt ℝ 1 i.u.uncurry (i.tip t) := (one h.toAt h.valid).snd

variable [InstantAPI]

theorem kin : Kinematic i.bodyMet i.r i.frame t :=
  kinematic (room h.valid).1 h.g h.frame rfl

theorem tip : HasDerivAt i.tip (rayVel (body (i.view t).u) (phaseCurve i t)) t :=
  h.kin.pt.congr_deriv (rayVel_wav h.fine.good h.normal_ne).symm

theorem phase :
    HasDerivAt (phaseCurve i)
      (rayDK (data i t) (phaseCurve i t) + i.r.κ • phaseCurve i t) t := by
  have ha := (room h.valid).1
  have he := field_conformal ha h.g h.tiltedG
    (h.toAt.good_near.mono fun _ hy => ⟨_, hy.den_pos, rfl⟩) i.r
  have hk := kinematic ha h.tiltedG (h.frame.congr_deriv he.symm) (r := i.r) rfl
  have hr : Regular (tilted i) (i.tip t) := h.tiltedG.reg
  have hd := cov_deriv (x := i.tip) hr (p := normal i) h.normal_ne hk.pt hk.ray.snd
  have heq : (fun r => wav (tilted i (i.tip r)) (normal i r)) =ᶠ[𝓝 t] phaseCurve i :=
    (h.tip.continuousAt.eventually h.toAt.good_near).mono fun _ hy => wav_scale hy.den_pos
  have hw : wav (tilted i (i.tip t)) (normal i t) = phaseCurve i t := heq.self_of_nhds
  have hp : pushCov (tilted i) (i.tip t) (normal i t) = rayDK (data i t) (phaseCurve i t) := by
    funext j
    rw [pushCov_apply hr h.normal_ne, Bichar.aff, hw]
    simp only [inv_tilted, pd_psym h.toAt h.valid]
    rfl
  rw [hw, hp] at hd
  exact hd.congr_of_eventuallyEq heq.symm

theorem arc {e : V 4 → Energies} (he : ContDiffAt ℝ 1 e (i.tip t)) :
    Arc 1 i.r.κ (data i) (fun r => j1 e (i.tip r)) (phaseCurve i) t := by
  have hc := j1_cd (one h.toAt h.valid).fst (m := 0) (by simp)
  have hp : ContinuousAt i.env (i.tip t) := hc.continuousAt.prodMk continuousAt_const
  apply arc_of_jet (x := i.tip) (ζ := phaseCurve i) h.reg hp he h.null _ h.tip h.phase
  change Pi.single 0 (-2) = _
  funext j
  refine Fin.cases ?_ (fun k => ?_) j <;> simp

theorem arc₀ :
    Arc 1 i.r.κ (data i) (fun r => j1 (fun _ => 0) (i.tip r)) (phaseCurve i) t :=
  h.arc contDiffAt_const

variable [RateAPI]

local notation "ζ" => phaseCurve i
local notation "U" => fun r => Prod.fst (Prod.snd (data i r))
local notation "g" => rayGen (data i t) (ζ t)

theorem lor :
    (deriv i.lor t + i.lor t * i.R t) * i.J t = 0 := by
  let c (r : ℝ) := 1 - (r-t) * i.r.κ
  have c0 : c t = 1 := by simp [c]
  have dc : HasDerivAt c (-i.r.κ) t := by
    simpa using (((hasDerivAt_id' t).sub_const t).mul_const i.r.κ).const_sub 1
  have dk : HasDerivAt (fun r => c r • ζ r) (rayDK (data i t) (ζ t)) t := by
    refine (dc.smul h.phase).congr_deriv ?_
    rw [c0, one_smul, neg_smul, add_neg_cancel_right]
  let f := fun y : Ten ℝ × V 4 => sC y.1 y.2
  have hp : ContDiffAt ℝ 1 f ((U) t, ζ t) :=
    sC_cd contDiffAt_fst contDiffAt_snd h.null.good
  have hpt : ContDiffAt ℝ 1 f ((U) t, c t • ζ t) := by rwa [c0, one_smul]
  have hd := (hpt.differentiableAt one_ne_zero).hasFDerivAt.comp_hasDerivAt t
    (h.arc₀.du.prodMk dk)
  simp only [Function.comp_def, f, sC_smul, c0, one_smul] at hd
  have he := hd.unique (dc.smul h.walk.lor.hasDerivAt)
  have hr := congrArg (· * i.J t) (rate_sC h.null)
  have hJ : sC (data i t).2.1 (ζ t) * i.J t = 0 := by
    have e := lor_J h.fine
    exact e
  rw [rayD, he, c0, one_smul, h.gen, Matrix.mul_add, Matrix.mul_smul,
    Matrix.mul_one, Matrix.add_mul, Matrix.add_mul, Matrix.add_mul,
    Matrix.smul_mul, Matrix.smul_mul, hJ, smul_zero, smul_zero, add_zero,
    add_zero] at hr
  conv_rhs at hr => rw [Matrix.mul_assoc, hJ, Matrix.mul_zero]
  rw [Matrix.add_mul]
  exact hr

variable [CurvatureAPI]

local notation "q" => fun r => View.screen (i.view r)
local notation "b" => fun r => screen ((q) r) * lift ((U) r)
local notation "d" => drift (data i t) (ζ t)

omit [RateAPI] in
theorem turns : Spin.Turns i.bodyMet i.tip (normal i) q t i.r.ω :=
  turns_of_field (room h.valid).1 h.g h.frame

omit [RateAPI] in
theorem db : DifferentiableAt ℝ b t := by
  have hs := differentiableAt_pi.mpr h.turns.diff
  have he := ((screen_cd contDiffAt_id).differentiableAt one_ne_zero).comp t hs
  have hu := ((lift_cd contDiffAt_id).differentiableAt one_ne_zero).comp t
    h.arc₀.du.differentiableAt
  have hd := he.matrix_mul hu
  exact hd

theorem screen_J :
    (deriv (b) t + (b) t * g + d • (b) t - i.r.spin * (b) t) * i.J t = 0 := by
  apply mulVec_injective
  funext v
  rw [← mulVec_mulVec, zero_mulVec]
  have hj : sC ((U) t) (ζ t) * i.J t = 0 := by
    have e := lor_J h.fine
    exact e
  have hv : sC (i.u.uncurry (i.tip t)) (ζ t) *ᵥ (i.J t *ᵥ v) = 0 := by
    rw [mulVec_mulVec]
    exact (congrArg (· *ᵥ v) hj).trans (zero_mulVec _)
  have hr := rate_screen (x := i.tip) («ζ» := ζ t) (p := normal i) (i.env (i.tip t))
    (h.reg.differentiableAt one_ne_zero) h.toAt.good rfl h.tip h.turns hv
  exact hr

local notation "ρ" => rhoCurve i
local notation "W" => weight 1 (data i) 0
local notation "δ" => deriv i.kFactor t / i.kFactor t

omit h [RateAPI] [InstantAPI] [CurvatureAPI] in
theorem rho_eq (r : ℝ) : ρ r = i.kFactor r * W r := by
  change _ = i.kFactor r * (flux (i.view r).u * Real.exp (-1 * (r-0)))
  rw [Input.kFactor, rhoCurve, View.ρ, View.g, flux, sub_zero, neg_one_mul, Real.exp_neg]
  rw [mul_comm (dvol _)]
  field_simp

omit [RateAPI] [CurvatureAPI] in
theorem rho_hdr : HasDerivAt ρ (ρ t * (δ + d)) t := by
  rw [rho_eq]
  rw [show ρ = _ from funext rho_eq]
  refine (h.walk.factor.hasDerivAt.mul (h.arc₀.weight_deriv 0)).congr_deriv ?_
  have hp := factor_pos h.toAt
  field_simp

theorem readout :
    (deriv i.π t + i.π t * i.R t - i.r.spin * i.π t) * i.J t = 0 := by
  have heq : i.π = fun r => ρ r • (b) r := rfl
  have hd := (h.rho_hdr.smul h.db.hasDerivAt).deriv
  have e :
      deriv i.π t + i.π t * i.R t - i.r.spin * i.π t =
      ρ t • (deriv (b) t + (b) t * g + d • (b) t - i.r.spin * (b) t) := by
    change deriv i.π t = _ at hd
    rw [hd, heq, h.gen, Matrix.mul_add, Matrix.smul_mul,
      Matrix.mul_smul, Matrix.mul_smul, Matrix.mul_one, mul_smul, add_smul]
    simp only [smul_add, smul_sub]
    abel
  rw [e, Matrix.smul_mul, h.screen_J, smul_zero]

end Mark

/-! ## Characterization of the lifting connection -/

private theorem detect {w : View θ} (hw : w.Fine) (M : Mat 10 2)
    (ha : w.lor * M = 0) (hb : w.π * M = 0) (hc : w.back * M = 0) : M = 0 := by
  apply mulVec_injective
  funext v
  have he := gauge_of hw (M *ᵥ v) (by rw [mulVec_mulVec, ha, zero_mulVec])
    (by rw [mulVec_mulVec, hb, zero_mulVec])
  rw [mulVec_mulVec v, hc, zero_mulVec, mulVec_zero] at he
  rw [← he, zero_mulVec]

variable [InstantAPI]

local notation "zrhs" =>
  ((deriv i.back t + i.back t * i.R t) * i.J t - i.Z t * i.r.spin)

local notation "jrhs" => (i.R t * i.J t - i.J t * i.r.spin)

theorem lift_point [RateAPI] [CurvatureAPI] (h : Mark i t)
    (hf : ∀ᶠ s in 𝓝 t, (i.view s).Fine) :
    HasDerivAt i.Z zrhs t ↔ HasDerivAt i.J jrhs t := by
  have bz : (fun s => i.back s * i.J s) =ᶠ[𝓝 t] i.Z :=
    hf.mono fun _ hs => back_J hs
  have he : zrhs = deriv i.back t * i.J t + i.back t * jrhs := by
    have hz : i.back t * i.J t = i.Z t := bz.self_of_nhds
    rw [Matrix.add_mul, Matrix.mul_assoc, Matrix.mul_sub, ← hz, Matrix.mul_assoc]
    abel
  rw [he]
  have db := h.walk.back.hasDerivAt
  refine ⟨?_, fun hj => (db.matrix_mul hj).congr_of_eventuallyEq bz.symm⟩
  intro dz
  have hd : DifferentiableAt ℝ i.J t := by
    rw [show i.J = _ from funext (J_eq i)]
    exact h.walk.bare.add (h.walk.gauge.matrix_mul dz.differentiableAt)
  refine hd.hasDerivAt.congr_deriv (sub_eq_zero.mp (detect h.fine _ ?_ ?_ ?_))
  · have b : (fun s => i.lor s * i.J s) =ᶠ[𝓝 t] fun _ => 0 :=
      hf.mono fun _ hs => lor_J hs
    have be : i.lor t * i.J t = 0 := b.self_of_nhds
    have u := (h.walk.lor.hasDerivAt.matrix_mul hd.hasDerivAt).unique
      ((hasDerivAt_const _ _).congr_of_eventuallyEq b)
    have r := h.lor
    rw [Matrix.add_mul] at r
    change i.lor t * (deriv i.J t - jrhs) = 0
    rw [Matrix.mul_sub, Matrix.mul_sub, ← Matrix.mul_assoc, ← Matrix.mul_assoc, be,
      Matrix.zero_mul, sub_zero, (add_left_cancel (u.trans r.symm)), sub_self]
  · have b : (fun s => i.π s * i.J s) =ᶠ[𝓝 t] fun _ => 1 :=
      hf.mono fun _ hs => π_J hs
    have be : i.π t * i.J t = 1 := b.self_of_nhds
    have u := (h.walk.π.hasDerivAt.matrix_mul hd.hasDerivAt).unique
      ((hasDerivAt_const _ _).congr_of_eventuallyEq b)
    have r := h.readout
    rw [Matrix.sub_mul, Matrix.mul_assoc, be, Matrix.mul_one, Matrix.add_mul, add_sub_assoc] at r
    change i.π t * (deriv i.J t - jrhs) = 0
    rw [Matrix.mul_sub, Matrix.mul_sub, ← Matrix.mul_assoc, ← Matrix.mul_assoc, be,
      Matrix.one_mul, add_left_cancel (u.trans r.symm), sub_self]
  · rw [Matrix.mul_sub]
    exact sub_eq_zero.mpr (add_left_cancel ((db.matrix_mul hd.hasDerivAt).unique
      (dz.congr_of_eventuallyEq bz)))

theorem lift [RateAPI] [CurvatureAPI] (hθ : θ.Valid) (hT : Span T) (h : i.Lamp T) :
    i.GaugeLaw T ↔ i.LiftLaw T := by
  refine forall₂_congr fun t ht => lift_point (mark hθ hT h ht) ?_
  exact ((diff_base hθ h ht).continuousAt.eventually (base_fine h ht).eventually).mono
    fun _ hf => ⟨hf.bright, hf.ok, hf.good⟩

end Trace

/-! ## Two-sided time: converting the Eulerian transport bounds -/

open Trace EAlg.Reduced _root_.Matrix

variable {θ : Turf} {i : Input θ}

private theorem amp_scalar {m : ℕ} {a b : ℝ → Mat m m} {w d : ℝ → ℝ}
    (ha : Continuous a) (hb : Continuous b)
    (he : ∀ t, b t = a t + d t • 1)
    (dw : ∀ t, HasDerivAt w (w t * d t) t) (s t : ℝ) :
    w t • Micro.ampAlong a s t = w s • Micro.ampAlong b s t := by
  let f := fun t => w t • Micro.ampAlong a s t
  have df (t : ℝ) : HasDerivAt f (b t * f t) t := by
    have da := hasDerivWithinAt_univ.mp (Micro.ampAlong_hasDerivWithinAt
      isPreconnected_univ ha.continuousOn (mem_univ s) (mem_univ t))
    refine ((dw t).smul da).congr_deriv ?_
    unfold f
    rw [he, Matrix.mul_smul, Matrix.add_mul, Matrix.smul_mul, Matrix.one_mul, smul_add,
      mul_smul]
  have h := by_amp isPreconnected_univ hb.continuousOn (fun t _ => df t)
    (mem_univ s) (mem_univ t)
  unfold f at h
  rw [Micro.ampAlong_self, Matrix.mul_smul, Matrix.mul_one] at h
  exact h.symm

def ratio (i : Input θ) (s t : ℝ) : ℝ :=
  (i.view s).thick * (i.view t).thick⁻¹

def δ (i : Input θ) (t : ℝ) := deriv i.kFactor t / i.kFactor t

structure Lit (i : Input θ) : Prop extends i.Lamp univ where
  turf : θ.Valid

namespace Lit

variable (h : Lit i)
include h

theorem small : |i.r.κ| ≤ 1 := by
  have hp := h.bright.valid.κ_pos
  have hθ := h.turf
  have hs : 2 ≤ (θ.S : ℝ) := by upar at hθ.tower
  have he := (abs_lt.mp h.bright.near).1
  rw [Rates.s, Turf.Splan] at he
  rw [abs_of_pos hp]
  have hh : 1 < i.r.κ⁻¹ := by linarith
  exact ((one_lt_inv₀ hp).mp hh).le

theorem drift_le : i.r.drift ≤ 1 := by
  unfold Rates.drift
  linarith [h.bright.valid.b_pos 0, h.bright.valid.b_pos 1]

variable [InstantAPI]

theorem atMark (t) : Mark i t :=
  mark h.turf Ground.Span.univ h.toLamp (mem_univ t)

theorem cont : Continuous i.R ∧ Continuous i.cwR := by
  have hn : 2 + (θ.a + 1) ≤ buffer θ := by
    have := room h.turf; unfold buffer; omega
  have ha := blank_lamp h.toLamp
  have hr := fun t => cd_R h.turf (ha.toFine.lens (mem_univ t))
  have he := fun t => sliceRead h.turf Ground.Span.univ ha (mem_univ t)
  have e₁ : Lens.R ∘ (blank i).lens _ = i.R := funext fun t => (he t).R
  have e₂ : Lens.cwR ∘ (blank i).lens _ = i.cwR := funext fun t => (he t).cwR
  rw [← e₁, ← e₂]
  have hc := fun t => (cd_lens_blank h.toLamp (mem_univ t) hn).continuousAt
  exact ⟨continuous_iff_continuousAt.mpr fun t => (hr t).1.continuousAt.comp (hc t),
    continuous_iff_continuousAt.mpr fun t => (hr t).2.continuousAt.comp (hc t)⟩

private theorem amp {m : ℕ} {a b : ℝ → Mat m m} (d : ℝ)
    (ha : Continuous a) (hb : Continuous b)
    (he : ∀ t, b t = a t + (δ i t - d) • 1)
    (s t : ℝ) :
    Micro.ampAlong a s t =
      Real.exp (d*(t-s)) • ratio i s t • Real.exp (-1 * (t-s)) • Micro.ampAlong b s t := by
  have dw (t) : HasDerivAt (fun r => i.kFactor r * Real.exp (-d * r))
      (i.kFactor t * Real.exp (-d * t) * (δ i t - d)) t := by
    have hp := factor_pos (h.atMark t).toAt
    refine ((h.atMark t).walk.factor.hasDerivAt.mul
      (((hasDerivAt_id' t).const_mul (-d)).exp)).congr_deriv ?_
    unfold δ
    field_simp
    ring
  apply smul_right_injective _ (mul_ne_zero (factor_pos (h.atMark t).toAt).ne'
    (Real.exp_pos (-d*t)).ne')
  have eq := amp_scalar ha hb he dw s t
  dsimp only
  rw [eq, ← mul_smul, ← mul_smul, ← mul_smul]
  congr 1
  have hp := thick_pos (h.atMark t).fine
  unfold ratio Input.kFactor
  simp only [mul_sub, neg_mul, one_mul, Real.exp_sub, Real.exp_neg]
  field_simp

local notation "L" => rayAmp rayGen (data i) (phaseCurve i)
local notation "C" => rayAmp rayGenCW (data i) (phaseCurve i)

theorem K_eq (s t) :
    i.K s t = ratio i s t • Real.exp (-1 * (t-s)) • L s t := by
  have eq := h.amp 0 h.cont.1 (continuous_iff_continuousAt.mpr
    fun t => (h.atMark t).arc₀.gen_cont)
    (fun t => by rw [sub_zero]; exact (h.atMark t).gen) s t
  rw [zero_mul, Real.exp_zero, one_smul] at eq
  exact eq

theorem cw_eq (s t) :
    Micro.ampAlong i.cwR s t = Real.exp (i.r.drift*(t-s)) • ratio i s t •
      Real.exp (-1 * (t-s)) • C s t := by
  refine h.amp _ h.cont.2 (continuous_iff_continuousAt.mpr
    fun t => (h.atMark t).arc₀.genCW_cont) ?_ s t
  intro t
  rw [(h.atMark t).aux, sub_smul, δ]
  abel

theorem red_eq (s t) :
    Micro.ampAlong i.redR s t = Real.exp (i.r.drift*(t-s)) • i.K s t := by
  have he (t) : i.redR t = i.R t + i.r.drift • 1 := (sub_add_cancel _ _).symm
  have hc : Continuous i.redR := by
    rw [show i.redR = _ from funext he]
    exact h.cont.1.add continuous_const
  have dw (t) : HasDerivAt (fun r => Real.exp (i.r.drift*(r-s)))
      (Real.exp (i.r.drift*(t-s)) * i.r.drift) t := by
    simpa using (((hasDerivAt_id' t).sub_const s).const_mul i.r.drift).exp
  have e := amp_scalar h.cont.1 hc he dw s t
  rw [sub_self, mul_zero, Real.exp_zero, one_smul] at e
  exact e.symm

end Lit

/-- Scalar guards on the background only. -/
def guard (w : View θ) :=
  let ν := rad (sp w.ζ)
  (w.thick, w.thick⁻¹, w.lor, w.gauge, ν, ν⁻¹)

theorem cont_guard {w : View θ} (hw : w.Fine) : ContinuousAt guard w := by
  have d := smooth hw
  have dc := continuous_rad.continuousAt.comp d.cd_ζ.continuousAt.sp
  have hn : RayNull w.u w.ζ := rayNull_wav hw.good (ray_ne hw)
  have dt := d.cd_thick.continuousAt
  have hd := dt.prodMk ((dt.inv₀ (thick_pos hw).ne').prodMk
    (d.cd_lor.continuousAt.prodMk (d.cd_gauge.continuousAt.prodMk
      (dc.prodMk (dc.inv₀ (rad_pos_iff.mpr hn.sp_ne).ne')))))
  exact hd

structure Safe (i : Input θ) (B : ℝ) : Prop extends Lit i where
  one : 1 ≤ B
  bound (t) : ‖guard (i.view t)‖ ≤ B

namespace Safe

variable {B D s t : ℝ} (h : Safe i B)
include h

theorem ratioX (s t) : ‖ratio i s t‖ ≤ B*B := by
  rw [ratio, norm_mul]
  exact mul_le_mul ((norm_fst_le _).trans (h.bound s))
    ((norm_fst_le _).trans ((norm_snd_le _).trans (h.bound t))) (norm_nonneg _)
    (zero_le_one.trans h.one)

def ν (i : Input θ) (t : ℝ) := rad (sp (phaseCurve i t))

theorem caps (t) :
    ‖i.lor t‖ ≤ B ∧ ‖i.gauge t‖ ≤ B ∧ ‖ν i t‖ ≤ B ∧ ‖(ν i t)⁻¹‖ ≤ B := by
  have hb := h.bound t
  simp only [guard, Prod.norm_def, max_le_iff] at hb
  exact hb.2.2

variable [InstantAPI]

local notation "ζ" => fun t => Real.exp (-i.r.κ * t) • phaseCurve i t

theorem mild (s t) : MildFreq (B*B) s t (sp ∘ ζ) := by
  have hp (t) : 0 < ν i t := rad_pos_iff.mpr (h.atMark t).null.sp_ne
  have hb := zero_le_one.trans h.one
  intro r _ q _
  have hle : ν i q ≤ B * B * ν i r := by
    rw [← div_le_iff₀ (hp r), div_eq_mul_inv]
    exact mul_le_mul ((le_abs_self _).trans (h.caps q).2.2.1)
      ((le_abs_self _).trans (h.caps r).2.2.2) (inv_nonneg.mpr (hp r).le) hb
  have he : Real.exp (-i.r.κ*q) ≤ Real.exp |q-r| * Real.exp (-i.r.κ*r) := by
    rw [← Real.exp_add, Real.exp_le_exp, ← sub_le_iff_le_add, ← mul_sub]
    apply (le_abs_self _).trans
    rw [abs_mul, abs_neg]
    exact mul_le_of_le_one_left (abs_nonneg _) h.small
  simp only [Function.comp_apply, sp_smul, rad_smul, abs_of_pos (Real.exp_pos _)]
  exact (mul_le_mul he hle (hp q).le (by positivity)).trans_eq (by unfold ν; ring)

def cost (B D : ℝ) := B * B * (10 * B) * D

local notation "ab" => ArcBounds D 1 (data i) (phaseCurve i)

omit [InstantAPI] in
private theorem afford (hd : 0 ≤ D) : B*B*D ≤ cost B D :=
  mul_le_mul_of_nonneg_right
    (le_mul_of_one_le_right (mul_self_nonneg B) (by linarith [h.one])) hd

theorem K_bound (hd : 0 ≤ D) (ha : ab s t) (hle : s ≤ t) :
    ‖i.K s t‖ ≤ cost B D := by
  rw [h.K_eq, norm_smul]
  exact (mul_le_mul (h.ratioX s t) (ha.sharp.bound (sub_nonneg.mpr hle))
    (norm_nonneg _) (mul_self_nonneg B)).trans (h.afford hd)

theorem lor (hd : 0 ≤ D) (ha : ab s t) (hle : s ≤ t) :
    ‖i.lor t * i.K s t‖ ≤ cost B D * Real.exp (-20*(t-s)) := by
  have he : i.lor t * proj2 (data i t).2.1 (phaseCurve i t) = i.lor t := by
    have e := sC_proj2 ha.sharp.right.good ha.sharp.right.ne
    exact e
  rw [h.K_eq, ← he, Matrix.mul_smul, norm_smul, Matrix.mul_assoc]
  have hh := mul_le_mul (h.ratioX s t)
    (mat_bound (h.caps t).1 (ha.sharp.damp2 (sub_nonneg.mpr hle)))
    (norm_nonneg _) (mul_self_nonneg B)
  refine hh.trans ?_
  simp only [cost, Nat.cast_ofNat, mul_assoc]
  have hb := zero_le_one.trans h.one
  gcongr; linarith

theorem gauge (hd : 0 ≤ D) (ha : ab s t) (hle : s ≤ t) :
    ‖i.K s t * i.gauge s‖ ≤ cost B D * Real.exp (-20*(t-s)) := by
  have he : proj0 (data i s).2.1 (phaseCurve i s) * i.gauge s = i.gauge s := by
    have e := proj0_sJ ha.sharp.left.good ha.sharp.left.ne
    exact e
  rw [h.K_eq, ← he, Matrix.smul_mul, norm_smul, ← Matrix.mul_assoc]
  have hh := mul_le_mul (h.ratioX s t)
    (mat_bound (ha.sharp.damp0 (sub_nonneg.mpr hle)) (h.caps s).2.1)
    (norm_nonneg _) (mul_self_nonneg B)
  refine hh.trans ?_
  simp only [cost, Nat.cast_ofNat, mul_assoc]
  rw [mul_comm (Real.exp _) B, mul_left_comm D B]
  have hb := zero_le_one.trans h.one
  gcongr
  linarith

theorem sharp (hd : 0 ≤ D) (ha : ∀ s t, ab s t) : Sharp i (cost B D) := by
  have hb := zero_le_one.trans h.one
  have hn : 0 ≤ cost B D := by unfold cost; positivity
  have hk := fun s t => h.K_bound hd (ha s t)
  have hl := fun s t => h.lor hd (ha s t)
  have hg := fun s t => h.gauge hd (ha s t)
  have he (s t : ℝ) (hst : s ≤ t) :
      cost B D * Real.exp (-20*(t-s)) ≤ cost B D * Real.exp (-10*(t-s)) := by
    gcongr
    linarith
  refine ⟨⟨h.cont.1, h.cont.2, hk, fun s t hst => ?_, fun s t hst => ?_,
    fun s t hst => (hl s t hst).trans (he s t hst),
    fun s t hst => (hg s t hst).trans (he s t hst)⟩, hn, hl, hg⟩
  · rw [h.red_eq, norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le, mul_comm]
    exact mul_le_mul_of_nonneg_right (hk s t hst) (Real.exp_pos _).le
  · rw [h.cw_eq, norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le, norm_smul]
    apply (mul_le_mul_of_nonneg_left
      (mul_le_mul (h.ratioX s t) ((ha s t).cw hst) (norm_nonneg _) (mul_self_nonneg B))
      (Real.exp_pos _).le).trans
    rw [← mul_assoc (B*B), mul_left_comm, ← Real.exp_add, ← add_mul]
    apply mul_le_mul (h.afford hd) _ (Real.exp_pos _).le hn
    gcongr
    linarith [h.drift_le]

end Safe

abbrev Energ := V 4 → Energies
abbrev Packet := (Param × Jet1 (Ten ℝ)) × Jet1 Energies

structure Covers (K : Set Packet) (e : Energ) (i : Input θ) : Prop where
  cd (t) : ContDiffAt ℝ 1 e (i.tip t)
  range (t) : (data i t, j1 e (i.tip t)) ∈ K

theorem sharp [InstantAPI] [Reduced.TransportAPI]
    {K : Set Packet} (hk : RayCompact K) (B : ℝ) :
    ∃ C, ∀ (i : Input θ), Safe i B → ∀ e, Covers K e i → Sharp i C := by
  obtain ⟨D, hd, bd⟩ := arc_bounds hk (B*B)
  refine ⟨_, fun i h e he => h.sharp (zero_le_one.trans hd) (fun s t => ?_)⟩
  obtain ⟨hs, hc, hx⟩ := bd (fun t _ =>
    ⟨((h.atMark t).arc (he.cd t)).exact, he.range t⟩) (h.mild s t)
  -- Restore the frequency scale (as for arc_bounds_periodic).
  have hn (t) := Real.exp_ne_zero (-i.r.κ*t)
  replace hs := hs.rescale (inv_ne_zero (hn s)) (inv_ne_zero (hn t))
  simp only [inv_smul_smul₀ (hn _), rayAmp, rayGen_smul _ (hn _)] at hs
  simp only [rayAmp, rayGenCW_smul _ (hn _)] at hc
  simp only [rayAmp, rayGenXW_smul _ (hn _)] at hx
  exact ⟨hs, hc, hx⟩

/-! ## Damping remains valid for nearby backgrounds -/

namespace Tube
open Stabilization

abbrev Field (θ : Turf) := Lens θ (focus θ)

def read (a : Field θ) := data (a.model 0) 0

theorem cont_read (a : Field θ) : ContinuousAt read a := by
  have hd := cd_setting (x := a.frame.pt 0) (k := ∞)
    (f := fun x => x.model 0) (p := a) cd_model
  have hc : ContDiffAt ℝ ∞ (fun x : Field θ => (x, x.frame.pt 0)) a :=
    contDiffAt_id.prodMk (Slot.cd_pt contDiffAt_snd.fst.fst contDiffAt_const)
  have he := ((hd.fst.prodMk hd.snd.fst).comp a hc).continuousAt
  exact he

theorem room_focus : focus θ ≤ buffer θ := by
  unfold focus buffer; omega

theorem exact_read (hθ : θ.Valid) (h : i.Base univ) (t) :
    read (i.lens (focus θ) t) = data i t := by
  have hn : 0 + 2 ≤ focus θ := by
    have := room hθ; unfold focus; omega
  have hj := (at_of h (mem_univ t)).jet room_focus
  have e : tx t 0 + (i.frame t).pt 0 = i.tip t := by
    simp [Input.tip, Slot.pt, ← tx_add]
  simp only [read, data, Input.env, ← e, j1_shift _ (tx t 0)]
  have e₁ := (jet_j2 (hj.of_le hn).fst).fst.value
  have e₂ := (jet_j2 (hj.of_le hn).snd).fst.value
  exact Prod.ext (Prod.ext e₁ rfl) e₂

def caps (a : Field θ) :=
  (guard a.view, recover a.view, remnant a.view, a.view.π, a.view.J)

theorem cont_caps {a : Field θ} (ha : a.Fine) : ContinuousAt caps a := by
  have hv := (Lens.cd_view (k := ∞) (θ := θ) (n := focus θ)).continuous.continuousAt (x := a)
  have hs := smooth ha
  have hc := ((cont_guard ha).prodMk ((cd_recover ha).continuousAt.prodMk
    ((cd_remnant ha).continuousAt.prodMk
      (hs.cd_π.continuousAt.prodMk hs.cd_J.continuousAt)))).comp hv
  exact hc

def loc (z : ℝ × Field θ) := z.2.frame.pt z.1

def packet (e : Energ) (z : ℝ × Field θ) : Packet := (read z.2, j1 e (loc z))

def Warm (p : Packet) := rayDamped p.1 p.2

theorem warm_near {p : Packet} (hp : Warm p) : ∀ᶠ q in 𝓝 p, Warm q := by
  have hg : Reduced.Good p.1.2.1 := Damped.sliced hp
  have hc : ContDiffAt ℝ 1 Prod.fst p := contDiffAt_fst
  have hd := hc.fst.fst.fst.prodMk ((body_cd hc.snd.fst).prodMk
    ((C_cd hc hg).prodMk contDiffAt_snd))
  have he := hd.continuousAt.eventually (isOpen_damped.mem_nhds hp)
  exact he

structure Fair (e : Energ) (z : ℝ × Field θ) : Prop where
  fine : z.2.Fine
  cd : ContDiffAt ℝ 1 e (loc z)
  warm : Warm (packet e z)

variable {e : Energ} {z : ℝ × Field θ}

theorem cont_loc : ContinuousAt loc z := by
  have hd := Slot.cd_pt (k := ∞) (z := z)
    contDiffAt_snd.snd.fst.fst contDiffAt_fst
  exact hd.continuousAt

theorem Fair.cont (h : Fair e z) : ContinuousAt (packet e) z :=
  ((cont_read _).comp continuousAt_snd).prodMk
    ((j1_cd h.cd (m := 0) (by simp)).continuousAt.comp cont_loc)

theorem Fair.near (h : Fair e z) : ∀ᶠ z' in 𝓝 z, Fair e z' := by
  have hv := ((Lens.cd_view (k := ∞)).continuous.comp continuous_snd).continuousAt (x := z)
  filter_upwards [hv.eventually h.fine.eventually,
    cont_loc.eventually (h.cd.eventually (by decide)),
    h.cont.eventually (warm_near h.warm)] with _ hf hc hw using ⟨hf, hc, hw⟩

variable {P : ℝ}

def Inside (e : Energ) (K : Set Packet) (B : ℝ) (t : ℝ) (a : Field θ) : Prop :=
  ContDiffAt ℝ 1 e (loc (t, a)) ∧ packet e (t, a) ∈ K ∧ ‖caps a‖ ≤ B

private theorem cd_shift (hp : Function.Periodic e (tx P 0)) (x) :
    ContDiffAt ℝ 1 e (tx P 0 + x) ↔ ContDiffAt ℝ 1 e x := by
  constructor
  · intro h
    have hd := h.slotComp (p := x) (contDiffAt_const.add contDiffAt_id) rfl
    have he (y) : e (tx P 0 + y) = e y := add_comm _ y ▸ hp y
    simpa only [he, id_eq] using hd
  · intro h
    have hd := h.slotComp (p := tx P 0 + x) (contDiffAt_id.sub contDiffAt_const)
      (add_sub_cancel_left (tx P 0) x)
    have he (y) : e (y - tx P 0) = e y := by rw [← hp (y - _), sub_add_cancel]
    simpa only [he, id_eq] using hd

theorem per_inside (hp : Function.Periodic e (tx P 0)) (K B t) (a : Field θ) :
    Inside e K B (t+P) a ↔ Inside e K B t a := by
  have he : loc (t+P, a) = tx P 0 + loc (t, a) := by
    simp [loc, Slot.pt, ← tx_add, add_comm t P]
  have he' (y) : e (tx P 0 + y) = e y := add_comm _ y ▸ hp y
  simp only [Inside, packet, he, cd_shift hp, j1_shift _ (tx P 0), he']

theorem around (hP : 0 < P) (hp : Function.Periodic e (tx P 0))
    {f : ℝ → Field θ} (hf : Continuous f) (hf' : Function.Periodic f P)
    (hw : ∀ t, Fair e (t, f t)) :
    ∃ K, RayCompact K ∧ ∃ B, 1 ≤ B ∧ ∃ δ > 0, ∀ t a,
      dist a (f t) < δ → a.Fine ∧ Inside e K B t a := by
  let H := (fun t => (t, f t)) '' Icc 0 (0 + P)
  have hk : IsCompact H := isCompact_Icc.image (continuous_id.prodMk hf)
  obtain ⟨δ, hd, hw'⟩ := hk.exists_cthickening_subset_open (t := { z | Fair e z })
    (isOpen_iff_mem_nhds.mpr fun _ hz => Fair.near hz)
    (by rintro _ ⟨t, _, rfl⟩; exact hw t)
  let I := Metric.cthickening δ H
  have hi : IsCompact I := hk.cthickening
  have hw'' (z) (hz : z ∈ I) : Fair e z := hw' hz
  let K := packet e '' I
  have hK : RayCompact K := by
    refine ⟨hi.image_of_continuousOn (fun z hz => (hw'' z hz).cont.continuousWithinAt), ?_⟩
    rintro x y ⟨z, hz, eq⟩
    have hm : Warm (x, y) := eq ▸ (hw'' z hz).warm
    exact hm
  obtain ⟨B, hB⟩ := hi.exists_bound_of_continuousOn (f := fun z => caps z.2)
    (fun z hz => ((cont_caps (hw'' z hz).fine).comp continuousAt_snd).continuousWithinAt)
  refine ⟨K, hK, max B 1, le_max_right .., δ, hd, fun t a => ?_⟩
  let R (s) := dist a (f s) < δ → a.Fine ∧ Inside e K (max B 1) s a
  have hr : Function.Periodic R P := fun s => by
    simp only [R, hf' s, per_inside hp]
  obtain ⟨s, hs, he⟩ := show R t ∈ R '' Icc 0 (0 + P) by
    rw [hr.image_Icc hP]; exact mem_range_self _
  change R t
  rw [← he]
  intro ha
  have hz : (s, a) ∈ I := Metric.mem_cthickening_of_dist_le _ (s, f s) δ H
    ⟨s, hs, rfl⟩ (by simpa only [Prod.dist_eq, dist_self, max_le_iff] using And.intro hd.le ha.le)
  exact ⟨(hw'' _ hz).fine, (hw'' _ hz).cd, ⟨_, hz, rfl⟩, (hB _ hz).trans (le_max_left ..)⟩

theorem continuous_field (h : Lit i) (hc : Continuous i.q) :
    Continuous (i.lens (focus θ)) := by
  refine continuous_iff_continuousAt.mpr fun t => ?_
  have d := cd_lens_blank h.toLamp (mem_univ t) (n := focus θ) (by
    have := room h.turf; unfold focus buffer; omega)
  have dc := d.continuousAt
  have hp := dc.fst.prodMk (hc.continuousAt.prodMk dc.snd.snd)
  exact hp

theorem camp (h : Lit i) (hP : 0 < P) (hp : i.Periodic P)
    (hd : i.Damped P) (hc : Continuous i.q) :
    ∃ K, RayCompact K ∧ ∃ B, 1 ≤ B ∧ ∃ δ > 0, ∀ j : Input θ,
      j.Class (buffer θ) univ →
      (∀ t, dist (j.lens (focus θ) t) (i.lens (focus θ) t) < δ) →
      j.Fine univ ∧ j.Damped P ∧ (∃ e, Covers K e j) ∧
        ∀ t, ‖caps (j.lens (focus θ) t)‖ ≤ B := by
  obtain ⟨e, he, hw⟩ := hd
  have hf : Function.Periodic (i.lens (focus θ)) P := fun t => by
    rw [← Input.lens_shift, hp.shift_eq]
  have hw' (t) : Fair e (t, i.lens (focus θ) t) := by
    refine ⟨h.toFine.lens (mem_univ t), (hw t).1, ?_⟩
    simp only [packet, exact_read h.turf h.toBase]
    exact (hw t).2
  obtain ⟨K, hk, B, hb, δ, hd, box⟩ := around hP he (continuous_field h hc) hf hw'
  refine ⟨K,hk,B,hb,δ,hd,fun j hj hj' => ?_⟩
  have hf (t) : (j.view t).Fine := by
    rw [← Input.view_lens (n := focus θ)]
    exact (box t _ (hj' t)).1
  have jb : j.Base univ :=
    ⟨⟨(hf 0).bright, fun t _ => (hf t).ok, fun t _ => (hf t).good⟩, hj⟩
  have hr := fun t => (box t _ (hj' t)).2
  have cover : Covers K e j := by
    refine ⟨fun t => (hr t).1, fun t => ?_⟩
    have h₁ := (hr t).2.1
    simp only [packet, exact_read h.turf jb] at h₁
    exact h₁
  refine ⟨jb.toFine, ⟨e, he, fun t => ⟨cover.1 t, hk.2 (cover.2 t)⟩⟩, ⟨e,cover⟩, ?_⟩
  exact fun t => (hr t).2.2

variable [InstantAPI] [Reduced.TransportAPI]

theorem uniform (h : Lit i) (hP : 0 < P) (hp : i.Periodic P)
    (hd : i.Damped P) (hc : Continuous i.q) :
    ∃ C B, ∃ δ > 0, ∀ (j : Input θ), Lit j →
      (∀ t, dist (j.lens (focus θ) t) (i.lens (focus θ) t) < δ) →
      Sharp j C ∧ (j.LiftLaw univ → Channel j C B) := by
  obtain ⟨K,hk,B,hb,δ,hd,box⟩ := camp h hP hp hd hc
  obtain ⟨C, H⟩ := sharp (θ := θ) hk B
  refine ⟨C, B, δ, hd, fun j hj hj' => ?_⟩
  obtain ⟨_,_,⟨e,cover⟩,bd⟩ := box j hj.reg hj'
  simp only [caps, Input.view_lens] at bd
  have safe : Safe j B := ⟨hj, hb, fun t => (norm_fst_le _).trans (bd t)⟩
  have hsharp := H j safe e cover
  simp only [Prod.norm_def, max_le_iff] at bd
  exact ⟨hsharp, fun hl => ⟨hsharp, fun t => hj.toFine.view (mem_univ t), hl,
    zero_le_one.trans hb, fun t => (bd t).2.1, fun t => (bd t).2.2.1,
    fun t => (bd t).2.2.2.1, fun t => (bd t).2.2.2.2⟩⟩

theorem self (h : Lit i) (hP : 0 < P) (hp : i.Periodic P)
    (hd : i.Damped P) (hc : Continuous i.q) :
    ∃ C B, Sharp i C ∧ (i.LiftLaw univ → Channel i C B) := by
  obtain ⟨C, B, _, hδ, H⟩ := uniform h hP hp hd hc
  exact ⟨C, B, H i h (by simpa only [dist_self] using fun _ : ℝ => hδ)⟩

end Tube

lemma periodic_replace {P} (hp : i.Periodic P) {f} (hf : Function.Periodic f P) :
    (i.setWave f).Periodic P :=
  ⟨hp.s, hp.u, fun t => by
    have e := congrArg Prod.fst (hp.q t)
    exact Prod.ext e (hf t)⟩

theorem cool_replace {f C} (h : (i.setWave f).Cool C) : i.Cool C :=
  ⟨h.cont_R, h.cont_cwR, h.K_bound, h.redR_bound, h.cw_bound, h.lor_decay, h.gauge_decay⟩

theorem cont_frame (h : Lit i) : Continuous i.frame :=
  continuous_iff_continuousAt.mpr fun t => (h.framed t (mem_univ t)).continuousAt

variable [InstantAPI] [Reduced.TransportAPI] {P : ℝ}

theorem cool_even (h : Lit i) (hP : 0 < P) (hp : i.Periodic P)
    (hd : i.Damped P) : ∃ C, i.Cool C := by
  have hl : Lit (blank i) := ⟨blank_lamp h.toLamp, h.turf⟩
  obtain ⟨C, _, hs, _⟩ := Tube.self hl hP (periodic_replace hp (fun _ => rfl)) hd
    ((cont_frame h).prodMk continuous_const)
  exact ⟨C, cool_replace hs.toCool⟩

variable [RateAPI] [CurvatureAPI]

theorem on_channel (h : Lit i) (hP : 0 < P) (hp : i.Periodic P)
    (hd : i.Damped P) (hl : i.LiftLaw univ) : ∃ C B, Channel i C B := by
  have hg := (Trace.lift h.turf Ground.Span.univ h.toLamp).mpr hl
  let f : ℝ → WaveSlots θ := fun t => ((i.wave t).1, 0)
  have hf : Function.Periodic f P :=
    fun t => by simp only [f, Input.wave, hp.q t]
  have hz : Continuous i.Z :=
    continuous_iff_continuousAt.mpr fun t => (hg t (mem_univ t)).continuousAt
  have cf : Continuous f := by
    have hf₁ : Continuous (fun t => (i.wave t).1) := hz
    exact hf₁.prodMk continuous_const
  have he : Lit (i.setWave f) := ⟨lamp_setWave h.toLamp _, h.turf⟩
  obtain ⟨C, B, _, H⟩ := Tube.self he hP (periodic_replace hp hf) hd
    ((cont_frame h).prodMk cf)
  have hu := H hl
  exact ⟨C, B, ⟨⟨cool_replace hu.toCool, hu.nonneg, hu.fast_lor, hu.fast_gauge⟩,
    fun t => h.toFine.view (mem_univ t), hl, hu.nn, hu.recov, hu.rem, hu.bπ, hu.bJ⟩⟩

theorem transport : Cusp.TransportAPI where
  smooth _ _ hw := smooth hw
  facts _ _ hw := facts hw
  dial hθ _ _ hw _ _ hu hd hs := dial hθ hw hu hd hs
  rateId hθ _ hT _ h _ ht _ _ _ ha := Piola.rateId hθ hT h ht ha
  lift hθ _ hT _ h := Trace.lift hθ hT h
  cool := by
    intro θ hθ i h P hP hp hd
    by_cases hl : i.LiftLaw univ
    · obtain ⟨_, _, u⟩ := on_channel ⟨h, hθ⟩ hP hp hd hl
      exact ⟨_, u.split.toCool, fun _ => u.split⟩
    obtain ⟨C, hc⟩ := cool_even ⟨h, hθ⟩ hP hp hd
    exact ⟨C, hc, fun hl' => (hl hl').elim⟩
  periodic := by
    intro θ hθ i h P hP hp hd hl
    obtain ⟨_, _, u⟩ := on_channel ⟨h, hθ⟩ hP hp hd hl
    exact u.periodic hθ h hp
  split_near := by
    intro θ hθ i h P hP hp hd _ hc
    obtain ⟨C, B, δ', hδ, H⟩ := Tube.uniform ⟨h, hθ⟩ hP hp hd hc
    exact ⟨_, δ', hδ, fun j hj hl hdist => ((H j ⟨hj, hθ⟩ hdist).2 hl).split⟩

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] Stabilization.Branching.Cusp.SlotDesk.transport

end

open SmoothBranching SmoothBranching.Cusp

open Branching.Frame SmoothBranching.Frame Set Filter SmoothBranching.Weyl
open scoped Topology ContDiff Matrix Matrix.Norms.Elementwise
open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Elementwise SmoothBranching.FastInstances.Normed Cusp.Fast

/-! ### Ancient uniqueness -/

namespace Lathe

open Band

variable {θ : Turf} {i : Input θ} {C P : ℝ}

/-- Growth of one entire solution compared with the decay estimate for
its forward transport. -/
theorem vanish (h : i.Cool C) {f : ℝ → Mat 10 2}
    (df : ∀ t, HasDerivAt f (i.R t * f t - f t * i.r.spin) t)
    (t : ℝ) {b k : ℝ} (hk : 0 < k)
    (hf : ∀ᶠ s in atBot, ‖i.K s t * f s‖ ≤ b * Real.exp (k*s)) :
    f t = 0 := by
  have ht : Tendsto (fun s => 2 * (b * Real.exp (k*s))) atBot (𝓝 0) := by
    simpa using ((Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atBot hk)).const_mul b).const_mul 2
  refine norm_le_zero_iff.mp (ge_of_tendsto ht ?_)
  filter_upwards [hf] with s hs
  have hh : i.K s t * f s = f t * i.r.rot (t-s) :=
    spin_amp isPreconnected_univ h.cont_R.continuousOn (fun r _ => df r) (mem_univ s) (mem_univ t)
  have he := mat_bound hs (i.r.norm_rot_le (s-t))
  rw [hh,Matrix.mul_assoc,rot_step] at he
  simpa using he

theorem margin_gap (h : Lit i) : i.margin < 10 := by
  have hθ := h.turf
  have p : 0 < θ.α := by upar at hθ.tower
  have q : θ.α ≤ 1 := by upar at hθ.tower
  unfold Input.margin
  nlinarith [(abs_le.mp h.small).2]

theorem gain_gap (h : Lit i) (p : CorrKey θ) :
    i.margin < p.2.val.gain i.r.speed := by
  have hθ := h.turf
  have e : i.r.speed = i.r.κ • i.r.weight := funext fun j => (h.bright.valid.κ_mul_weight j).symm
  change _ < p.2.val.gainL _
  rw [e,map_smul,smul_eq_mul,mul_comm]
  refine mul_lt_mul_of_pos_right ?_ h.bright.valid.κ_pos
  have q : 0 < θ.α := by upar at hθ.tower
  refine lt_of_lt_of_le ?_ (((mem_allowed ..).mp p.2.property).2 _ h.bright.valid).1
  push_cast
  nlinarith [Nat.cast_nonneg (α := ℝ) p.1.val]

theorem zero_key (h : Lit i) (hc : i.Cool C) (p : CorrKey θ)
    {f : ℝ → Mat 10 2} {a} (hb : Past f i.margin a)
    (hf : ∀ t, HasDerivAt f (diag (i.R t) i.r p.2 (f t)) t)
    (t : ℝ) : f t = 0 := by
  let g := p.2.val.gain i.r.speed
  let x t := Real.exp (g*t) • f t
  have dx t : HasDerivAt x (i.R t * x t - x t * i.r.spin) t := by
    have u := ((hasDerivAt_id' t).const_mul g).exp.smul (hf t)
    simp only [diag,mul_one,smul_sub,smul_add,smul_smul] at u
    unfold x
    rw [Matrix.mul_smul,Matrix.smul_mul]
    rw [sub_add_eq_sub_sub,sub_right_comm,sub_add_cancel] at u
    exact u
  obtain ⟨D,hb⟩ := hb
  refine (smul_eq_zero_iff_right (Real.exp_ne_zero _)).mp
    (vanish hc dx t (k := g - i.margin) (b := 10*C*D)
      (sub_pos.mpr (gain_gap h p)) ?_)
  filter_upwards [eventually_le_atBot t, eventually_le_atBot a] with s ht ha
  unfold x
  rw [Matrix.mul_smul, norm_smul,
    Real.norm_of_nonneg (Real.exp_pos _).le]
  refine (mul_le_mul_of_nonneg_left (mat_bound (hc.K_bound _ _ ht) (hb s ha))
    (Real.exp_pos _).le).trans_eq ?_
  rw [show (g-i.margin)*s = g*s + -i.margin*s by ring, Real.exp_add]
  push_cast; ring

def ZL : WaveSlots θ →L[ℝ] Mat 4 2 :=
  LinearMap.toContinuousLinearMap
    { toFun := zkey
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }

variable {f g : ℝ → WaveSlots θ}

theorem same_z (h : Lit i) (hc : i.Cool C)
    (hf : (i.setWave f).LiftLaw univ) (hg : (i.setWave g).LiftLaw univ)
    {a} (hb : Past (f-g) i.margin a)
    (t : ℝ) : zkey (f t) = zkey (g t) := by
  let d := fun t => (i.setWave f).J t - (i.setWave g).J t
  have dd t : HasDerivAt d (i.R t * d t - d t * i.r.spin) t := by
    unfold d
    rw [Matrix.mul_sub, Matrix.sub_mul, sub_sub_sub_comm]
    exact (hf _ (mem_univ _)).sub (hg _ (mem_univ _))
  have e s : d s = i.gauge s * ZL ((f-g) s) := by
    change (_ + i.gauge s * zkey (f s)) - (_ + i.gauge s * zkey (g s)) =
      i.gauge s * (zkey (f s) - zkey (g s))
    rw [Matrix.mul_sub]
    exact add_sub_add_left_eq_sub ..
  obtain ⟨B,hb⟩ := hb.map ZL
  have ht : d t = 0 := by
    refine vanish hc dd t (b := 4*C*B*Real.exp (-10*t)) (sub_pos.mpr (margin_gap h)) ?_
    filter_upwards [eventually_le_atBot t,eventually_le_atBot a] with s hs ha
    rw [e,← Matrix.mul_assoc]
    refine (mat_bound (hc.gauge_decay s t hs) (hb s ha)).trans_eq ?_
    rw [show -10*(t-s) = -10*t+10*s by ring, show (10-i.margin)*s = 10*s + -i.margin*s by ring,
      Real.exp_add,Real.exp_add]
    push_cast; ring
  have u := congrArg (i.back t * ·) ht
  have hb' : i.back t * i.gauge t = 1 :=
    (facts (h.toFine.view (mem_univ _))).back_gauge
  rw [e, ← Matrix.mul_assoc,hb',Matrix.one_mul,Matrix.mul_zero] at u
  exact sub_eq_zero.mp u

variable [AlignAPI] [TransportAPI] [Engine] [Built] [LocatorAPI]

omit [TransportAPI] in
theorem hdKey (h : Lit i) (hf : (i.setWave f).Law univ)
    (p : CorrKey θ) (s : ℝ) :
    HasDerivAt (fun t => key p (f t)) (diag (i.R s) i.r p.2 (key p (f s)) -
      (bill _ (read (i.setWave f) (p.1.val+1) s)).coeff p.2) s := by
  have u := ((keyL p).comp Casting.wave).hasFDerivAt.comp_hasDerivAt _
    (hf s (mem_univ _))
  change HasDerivAt _ (key p ((i.setWave f).field s).wave) s at u
  rw [field_key h.turf, rate_read h.turf Ground.Span.univ
    (lamp_setWave h.toLamp f) (mem_univ _)] at u
  exact u

theorem same_key (h : Lit i) (hc : i.Cool C)
    (hf : (i.setWave f).Law univ) (hg : (i.setWave g).Law univ)
    {a} (hb : Past (f-g) i.margin a) (p : CorrKey θ)
    (hp : ∀ s, Prefix 0 p.1.val ((i.setWave f).q s) ((i.setWave f).q s) ((i.setWave g).q s))
    (t) : key p (f t) = key p (g t) := by
  have d s := (hdKey h hf p s).sub (hdKey h hg p s)
  apply sub_eq_zero.mp
  refine zero_key h hc p (hb.map (keyL p)) (fun s => ?_) t
  have h₁ : Fiber 0 p.1.val (read (i.setWave f) (p.1.val+1) s)
      (read (i.setWave f) _ s) (read (i.setWave g) _ s) := ⟨rfl,rfl,hp s⟩
  have h₂ := (mixBill h.turf (triangular h.turf _) h₁
    ((lamp_setWave h.toLamp f).toFine.lens (mem_univ _))).eq
  specialize d s
  rw [h₂,sub_sub_sub_cancel_right] at d
  change HasDerivAt _ (diag _ _ _ (key p (f s) - key p (g s))) s
  rw [diag,Matrix.mul_sub,smul_sub,Matrix.sub_mul,sub_add_sub_comm,sub_sub_sub_comm]
  exact d

theorem rigid (hθ : θ.Valid) (hi : i.Prepared P)
    (hf : (i.setWave f).Law univ) (hg : (i.setWave g).Law univ)
    {t} (hb : Past (f-g) i.margin t) : f t = g t := by
  obtain ⟨_,hc,_⟩ := TransportAPI.cool hθ hi.toLamp hi.pos hi.periodic hi.damped
  have h : Lit i := ⟨hi.toLamp,hθ⟩
  have hz := same_z h hc (lift hθ Ground.Span.univ (lamp_setWave hi.toLamp f) hf)
    (lift hθ Ground.Span.univ (lamp_setWave hi.toLamp g) hg) hb
  have m (k : ℕ) (s : ℝ) :
      Prefix 0 k ((i.setWave f).q s) ((i.setWave f).q s) ((i.setWave g).q s) := by
    induction k using Nat.strong_induction_on generalizing s with
    | h k ih =>
      refine ⟨rfl,rfl,?_,fun p lt => ?_⟩
      · rw [Blend, zero_smul,add_zero]; exact (hz s).symm
      rw [Blend,zero_smul,add_zero]
      exact (same_key h hc hf hg hb p (ih _ lt) s).symm
  exact congrArg Slots.wave (m _ t).blend.eq

theorem lattice : Lattice where
  affine hθ _ ha _ _ _ := by
    simp only [Built.cook]
    exact mixFull hθ ⟨rfl,rfl,rfl,rfl,rfl,fun _ _ => rfl⟩ (Casting.fine_write ha _)
  rigid hθ _ _ hi := rigid hθ hi

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] Stabilization.Branching.Cusp.SlotDesk.Lathe.lattice

end Lathe

theorem twistAPI [Engine] [LocatorAPI] [Lattice] : TwistAPI where
  damped hθ i P hi := by
    have h : (i.setWave 0).Prepared P := hi.setWave (fun _ => rfl)
    obtain ⟨_,_,_,_,δ,hd,hδ⟩ := Tube.camp ⟨h.toLamp,hθ⟩ h.pos h.periodic h.damped
      (Casting.cont_blank_q hi.fclass)
    refine ⟨δ,hd,fun j hj hn => ?_⟩
    obtain ⟨p,d,_⟩ := hδ (j.setWave 0) ⟨hj.s,hj.u⟩ hn
    exact ⟨⟨p.bright,p.ok,p.good⟩,d⟩
  transfer hθ _ _ hi _ _ hz := Transfer.theorem_transfer hθ hi hz

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] Stabilization.Branching.Cusp.SlotDesk.twistAPI

end
end

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Cusp.SlotDesk
