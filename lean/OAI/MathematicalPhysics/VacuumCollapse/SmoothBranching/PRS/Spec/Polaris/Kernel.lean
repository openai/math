module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Spec.Polaris.Frames
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManCurvatureAssembly
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Holo
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv

/-!
# Poisson kernels, Cartesian vacuum check (PRS I.C)

Homogeneous solutions of the linear wave equation on the open timelike cone.
The particular kernel used here will give simple estimates via endpoint
asymptotics. When the amplitude satisfies a constraint (`flux`), we obtain
a divergence-free tensor by integration by parts.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Spec.Polaris

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section

noncomputable section

open SmoothBranching.Extensions
open scoped VacuumCollapse.Extensions.Matrix

open _root_.Filter _root_.Matrix MeasureTheory _root_.Set Sphere
open scoped Topology _root_.ContDiff Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise FastInstances.Normed Tempo Aligned SOBo
sb_fix_matrix

def phase (s D E : ℂ) : ℂ := Complex.exp (s * (Complex.log D - Complex.log E))

def kappa (s D E : ℂ) : ℂ := s * phase s D E / E

theorem slit {x : ℝ} (h : 0 < x) : (x : ℂ) ∈ Complex.slitPlane := Or.inl h
theorem cne {x : ℝ} (h : 0 < x) : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr h.ne'

variable (s : ℂ)

section
variable {D E : ℝ → ℝ} {D' E' x : ℝ}

theorem deriv_phase (d : HasDerivAt D D' x) (e : HasDerivAt E E' x)
    (hd : 0 < D x) (he : 0 < E x) :
    HasDerivAt (fun t => phase s (D t) (E t))
      (phase s (D x) (E x) * (s * ((D' : ℂ) / D x - (E' : ℂ) / E x))) x :=
  (((d.ofReal_comp.clog_real (slit hd)).sub (e.ofReal_comp.clog_real (slit he))).const_mul _).cexp

theorem deriv_kappa (d : HasDerivAt D D' x) (e : HasDerivAt E E' x)
    (hd : 0 < D x) (he : 0 < E x) :
    HasDerivAt (fun t => kappa s (D t) (E t))
      (kappa s (D x) (E x) * (s * ((D' : ℂ) / D x) - (s+1) * ((E' : ℂ) / E x))) x := by
  unfold kappa
  convert! ((deriv_phase s d e hd he).const_mul s).div e.ofReal_comp (cne he) using 1
  field_simp [cne hd, cne he]
  ring

end

theorem phase_eq {D E : ℝ} (hd : 0 < D) (he : 0 < E) :
    phase s D E = Complex.exp (s * ((Real.log D : ℂ) - Real.log E)) := by
  rw [Complex.ofReal_log hd.le, Complex.ofReal_log he.le]
  rfl

theorem kappa_scale {D E : ℝ} (hd : 0 < D) (he : 0 < E) (t : ℝ) :
    kappa s ((Real.exp t ^ 2 * D : ℝ) : ℂ) ((Real.exp t * E : ℝ) : ℂ) =
      Complex.exp ((s-1) * t) * kappa s D E := by
  have d := sq_pos_of_pos (Real.exp_pos t)
  have e := Real.exp_pos t
  rw [kappa, phase_eq s (mul_pos d hd) (mul_pos e he), Real.log_mul d.ne' hd.ne',
    Real.log_mul e.ne' he.ne', Real.log_pow, Real.log_exp]
  simp only [kappa, phase_eq s hd he]
  push_cast
  have h (a b : ℂ) :
      s * (2 * t + a - (t + b)) = t + (s - 1)*t + s * (a - b) := by ring
  rw [h, Complex.exp_add, Complex.exp_add]
  field_simp

section
variable {X : Type} [TopologicalSpace X] {s D E : X → ℂ} {x : X}

theorem phase_ct (hs : ContinuousAt s x) (hd : ContinuousAt D x) (he : ContinuousAt E x)
    (d : D x ∈ Complex.slitPlane) (e : E x ∈ Complex.slitPlane) :
    ContinuousAt (fun a => phase (s a) (D a) (E a)) x :=
  (hs.mul ((hd.clog d).sub (he.clog e))).cexp

theorem kappa_ct (hs : ContinuousAt s x) (hd : ContinuousAt D x) (he : ContinuousAt E x)
    (d : D x ∈ Complex.slitPlane) (e : E x ∈ Complex.slitPlane) :
    ContinuousAt (fun a => kappa (s a) (D a) (E a)) x :=
  (hs.mul (phase_ct hs hd he d e)).div he (Complex.slitPlane_ne_zero e)

end

/-! ## Banach-valued kernels -/

abbrev Cloud := C(SO, ℂ)

namespace Cloud

abbrev Args := ℂ × ℂ × Cloud

def good : Set Args :=
  {p | ∀ g, p.2.1 ∈ Complex.slitPlane ∧ p.2.2 g ∈ Complex.slitPlane}

def run (p : Args) : Cloud :=
  ContinuousMap.mkD (fun g => kappa p.1 p.2.1 (p.2.2 g)) 0

theorem run_apply {p} (h : p ∈ good) (g) :
    run p g = kappa p.1 p.2.1 (p.2.2 g) :=
  ContinuousMap.mkD_apply_of_continuous (continuous_iff_continuousAt.mpr fun _ =>
    kappa_ct continuousAt_const continuousAt_const p.2.2.continuous.continuousAt
      (h g).1 (h _).2)

theorem good_open : IsOpen good := by
  let s := {p : Args × SO |
    p.1.2.1 ∈ Complex.slitPlane ∧ p.1.2.2 p.2 ∈ Complex.slitPlane}
  have hs : IsOpen s := (Complex.isOpen_slitPlane.preimage continuous_fst.snd.fst).inter
    (Complex.isOpen_slitPlane.preimage (continuous_fst.snd.snd.eval continuous_snd))
  apply isOpen_iff_mem_nhds.mpr
  intro p hp
  obtain ⟨u, v, hu, _, ip, iv, sub⟩ := generalized_tube_lemma
    (isCompact_singleton (x := p)) isCompact_univ hs
      (by rintro ⟨q,g⟩ ⟨hq : q = p, _⟩; subst q; exact hp g)
  exact mem_of_superset (hu.mem_nhds (ip rfl)) (fun q hq g => sub (a := (q,g)) ⟨hq, iv trivial⟩)

theorem run_diff : DifferentiableOn ℂ run good := by
  apply Holo.mkD good_open
  · intro p hp
    exact (kappa_ct continuous_fst.fst.continuousAt continuous_fst.snd.fst.continuousAt
      (continuous_fst.snd.snd.eval continuous_snd).continuousAt (hp.1 p.2).1
      (hp.1 p.2).2).continuousWithinAt
  · intro g p hp
    have de : DifferentiableAt ℂ (fun p => p.2.2 g) p :=
      (ContinuousMap.evalCLM ℂ g : Cloud →L[ℂ] ℂ).differentiableAt.comp p differentiableAt_snd.snd
    have ds : DifferentiableAt ℂ Prod.fst p := differentiableAt_fst
    have dd : DifferentiableAt ℂ (fun x => x.2.1) p := differentiableAt_snd.fst
    simp only [kappa, div_eq_mul_inv]
    exact ((ds.mul (ds.mul ((dd.clog (hp g).1).sub (de.clog (hp g).2))).cexp).mul
      (de.inv (Complex.slitPlane_ne_zero (hp g).2))).differentiableWithinAt

end Cloud

variable (p : V 4)

theorem depth_smooth : ContDiff ℝ ∞ depth := by
  simp only [show depth = _ from funext depth_sign]
  fun_prop

theorem beam_add (v : V 4) (g : SO) : beam (p+v) g = beam p g + beam v g := by
  simp only [beam, coord, mulVec_add, Pi.add_apply, neg_add]

theorem beam_smul (t : ℝ) (g : SO) : beam (t • p) g = t * beam p g := by
  simp only [beam, coord, mulVec_smul, Pi.smul_apply, smul_eq_mul, mul_neg]

def beamL : V 4 →L[ℝ] Cloud :=
  LinearMap.toContinuousLinearMap
    { toFun := fun p => ⟨_, Complex.continuous_ofReal.comp (continuous_beam p)⟩
      map_add' := fun p v => ContinuousMap.ext fun g => by
        change (beam (p+v) g : ℂ) = _
        rw [beam_add, Complex.ofReal_add]; rfl
      map_smul' := fun t p => ContinuousMap.ext fun g => by
        change (beam (t • p) g : ℂ) = t • _
        rw [beam_smul, Complex.ofReal_mul, Complex.real_smul]; rfl }

/-- Poisson kernel of homogeneity s-1. -/
@[no_expose] def kernel : Cloud := Cloud.run (s, (depth p : ℂ), beamL p)

variable {p}

theorem good (hp : p ∈ island) : (s, (depth p : ℂ), beamL p) ∈ Cloud.good :=
  fun g => ⟨slit (depth_pos hp), slit (beam_pos g hp)⟩

theorem kernel_apply (hp : p ∈ island) (g) :
    kernel s p g = kappa s (depth p) (beam p g) :=
  Cloud.run_apply (good s hp) _

theorem kernel_diff (hp : p ∈ island) : Differentiable ℂ (fun s => kernel s p) :=
  fun s => (Cloud.run_diff.differentiableAt (Cloud.good_open.mem_nhds (good s hp))).comp s
    (differentiableAt_id.prodMk (differentiableAt_const _))

theorem kernel_smooth (hp : p ∈ island) : ContDiffAt ℝ ∞ (kernel s) p :=
  (((Holo.smooth Cloud.good_open Cloud.run_diff).contDiffAt
    (Cloud.good_open.mem_nhds (good s hp))).restrict_scalars ℝ).comp p
      (contDiffAt_const.prodMk (((Complex.ofRealCLM.contDiff.comp depth_smooth).prodMk
        beamL.contDiff).contDiffAt))

theorem depth_smul (p : V 4) (t : ℝ) : depth (t • p) = t ^ 2 * depth p := by
  rw [depth, mulVec_smul, smul_dotProduct, dotProduct_smul, depth, smul_eq_mul, smul_eq_mul]
  ring

theorem kernel_scale (hp : p ∈ island) (t : ℝ) :
    kernel s (Real.exp t • p) = Complex.exp ((s-1) * t) • kernel s p := by
  refine ContinuousMap.ext fun g => ?_
  rw [kernel_apply _ (island_smul hp (Real.exp_pos t)), ContinuousMap.smul_apply,
    kernel_apply _ hp, depth_smul, beam_smul]
  exact kappa_scale s (depth_pos hp) (beam_pos g hp) _

/-! ## Wave calculation -/

def nleg (g : SO) := (P g).col 0

theorem nleg_eq (g : SO) (a) : nleg g a = sign a * Q g 1 a :=
  (sign_Q g 1 a).symm

theorem coord_nleg (g : SO) (a) :
    coord g (nleg g) a = if a = 0 then 1 else 0 :=
  show (Q g * P g) a 0 = _ from by rw [qp, Matrix.one_apply]

def along (p v : V 4) (t : ℝ) := p + t • v

section
variable (p v : V 4) (g : SO)

@[simp] theorem along_zero : along p v 0 = p := by simp [along]

theorem deriv_along : HasDerivAt (along p v) v 0 := by
  simpa only [one_smul] using! (((hasDerivAt_id' (0 : ℝ)).smul_const v).const_add p)

variable {p} in
theorem deriv_along_comp {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] {f : V 4 → X}
    (hf : DifferentiableAt ℝ f p) :
    HasDerivAt (fun t => f (along p v t)) (fderiv ℝ f p v) 0 :=
  HasFDerivAt.comp_hasDerivAt _ (by rw [along_zero]; exact hf.hasFDerivAt) (deriv_along ..)

def dep (p v : V 4) : ℝ := -2 * ∑ a, v a * (sign a * p a)

theorem deriv_depth :
    HasDerivAt (fun t => depth (along p v t)) (dep p v) 0 := by
  have d := hasDerivAt_pi.mp (deriv_along p v)
  simp_rw [depth_sign]
  convert! (HasDerivAt.fun_sum (u := Finset.univ)
    (fun a _ => (d a).mul ((d a).const_mul (sign a)))).neg using 1
  simp only [dep, along_zero, neg_mul, Finset.mul_sum, Finset.sum_neg_distrib, neg_inj]
  exact Finset.sum_congr rfl fun _ _ => by ring

theorem dep_self : dep p p = 2 * depth p := by rw [dep, depth_sign, neg_mul, mul_neg]

theorem dep_nleg : dep p (nleg g) = 2 * beam p g := by
  have e a : nleg g a * (sign a * p a) = Q g 1 a * p a := by
    rw [nleg_eq]
    linear_combination Q g 1 a * p a * sign_sq a
  simp only [dep, e, beam, mul_neg, neg_mul]; rfl

theorem deriv_beam :
    HasDerivAt (fun t => beam (along p v t) g) (beam v g) 0 := by
  simp only [along, beam_add, beam_smul]
  simpa using (((hasDerivAt_id' (0 : ℝ)).mul_const (beam v g)).const_add (beam p g))

end

theorem deriv_kernel (hp : p ∈ island) (v) (g) :
    HasDerivAt (fun t => kernel s (along p v t) g)
      (kernel s p g * (s * ((dep p v : ℂ) / depth p)
        - (s+1) * ((beam v g : ℂ) / beam p g))) 0 := by
  have hp0 : along p v 0 ∈ island := by rwa [along_zero]
  have d := deriv_kappa s (deriv_depth p v) (deriv_beam p v g)
    (depth_pos hp0) (beam_pos g hp0)
  simp only [along_zero] at d
  rw [kernel_apply s hp]
  exact d.congr_of_eventuallyEq (((deriv_along p v).continuousAt.eventually
    (eventually_mem_set.mpr (island_open.mem_nhds hp0))).mono fun _ h => kernel_apply _ h g)

def ev (g : SO) : Cloud →L[ℝ] ℂ := ContinuousMap.evalCLM ℝ g

namespace Wave

def A (s : ℂ) (g : SO) (p : V 4) : ℂ :=
  -2 * s * kernel s p g / depth p

def B (s : ℂ) (g : SO) (p : V 4) : ℂ :=
  (s+1) * kernel s p g / beam p g

variable (g : SO)

theorem first (hp : p ∈ island) (a) :
    sign a • pd a (kernel s) p g = p a • A s g p + nleg g a • B s g p := by
  let v : V 4 := Pi.single a 1
  have d : HasDerivAt (fun t => kernel s (along p v t) g) (pd a (kernel s) p g) 0 :=
    (ev g).hasFDerivAt.comp_hasDerivAt _
      (deriv_along_comp v ((kernel_smooth s hp).differentiableAt (by simp)))
  have bv : beam v g = -Q g 1 a := by simp [beam, coord, v]
  have dv : dep p v = -2 * (sign a * p a) := by simp [dep, v, Pi.single_apply, ite_mul]
  rw [d.unique (deriv_kernel s hp v g), bv, dv, A, B, nleg_eq]
  simp only [Complex.real_smul]
  push_cast
  have h : (sign a : ℂ) * sign a = 1 := by exact_mod_cast sign_sq a
  linear_combination -2 * s * kernel s p g * p a / depth p * h

theorem K_diff (hp : p ∈ island) : DifferentiableAt ℝ (fun p => kernel s p g) p :=
  (ev g).differentiableAt.comp p ((kernel_smooth s hp).differentiableAt (by simp))

theorem A_diff (hp : p ∈ island) : DifferentiableAt ℝ (A s g) p := by
  unfold A
  simp only [div_eq_mul_inv]
  exact ((K_diff s g hp).const_mul _).mul
    (((Complex.ofRealCLM.contDiff.comp depth_smooth).differentiable (by simp) p).inv
      (cne (depth_pos hp)))

theorem B_diff (hp : p ∈ island) : DifferentiableAt ℝ (B s g) p := by
  unfold B
  simp only [div_eq_mul_inv]
  exact ((K_diff s g hp).const_mul _).mul
    ((((ev g).comp beamL).differentiableAt (x := p)).inv (cne (beam_pos g hp)))

theorem DA (hp : p ∈ island) : fderiv ℝ (A s g) p p = (s-3) * A s g p := by
  refine (deriv_along_comp p (A_diff s g hp)).unique ?_
  have e := cne (depth_pos hp)
  convert! ((deriv_kernel s hp p g).const_mul (-2*s)).div
    (deriv_depth p p).ofReal_comp (by simpa only [along_zero]) using 1
  simp only [A, dep_self, along_zero]
  push_cast
  field_simp [cne (beam_pos g hp)]
  ring

theorem DB (hp : p ∈ island) :
    fderiv ℝ (B s g) p (nleg g) = -(s+1) * A s g p := by
  refine (deriv_along_comp _ (B_diff s g hp)).unique ?_
  have e := cne (beam_pos g hp)
  have b : beam (nleg g) g = 0 := by simp [beam, coord_nleg]
  convert! ((deriv_kernel s hp _ g).const_mul (s+1)).div
    (deriv_beam p (nleg g) g).ofReal_comp (by simpa only [along_zero]) using 1
  simp only [A, dep_nleg, along_zero, b]
  push_cast
  field_simp [cne (depth_pos hp)]
  ring

theorem second (hp : p ∈ island) (a) :
    ev g (sign a • pd a (pd a (kernel s)) p) =
      (A s g p + p a • pd a (A s g) p) + nleg g a • pd a (B s g) p := by
  have h : (fun x => sign a • ev g (pd a (kernel s) x)) =ᶠ[𝓝 p]
      (fun x => x a • A s g x + nleg g a • B s g x) :=
    (eventually_mem_set.mpr (island_open.mem_nhds hp)).mono fun _ hx => first s g hx a
  have d := ((kernel_smooth s hp).pd (m := ∞) a (by simp)).differentiableAt (by simp)
  have e : DifferentiableAt ℝ (fun x => x a) p := by fun_prop
  rw [map_smul, ← pd_clm_comp _ d, ← pd_fun_const_smul, h.pd_eq,
    pd_fun_add (g := fun x => nleg g a • B s g x) (e.fun_smul (A_diff s g hp)) ((B_diff s g hp).const_smul _),
    pd_fun_smul e (A_diff s g hp), pd_fun_const_smul, pd_proj, ite_eq_left rfl, one_smul]

end Wave

theorem kernel_wave (hp : p ∈ island) :
    ∑ a, sign a • pd a (pd a (kernel s)) p = 0 := by
  refine ContinuousMap.ext fun g => ?_
  change ev g (∑ a, sign a • pd a (pd a (kernel s)) p) = 0
  simp only [map_sum, Wave.second s g hp, Finset.sum_add_distrib, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat]
  rw [← fderiv_apply_eq_sum_pd, ← fderiv_apply_eq_sum_pd, Wave.DA s g hp, Wave.DB s g hp]
  ring

/-! ## Lorenz calculation, before integration

We need the first-index contraction of the Cartesian amplitude
`raw g B` against the (raised) gradient of the kernel. We write this
as a sum of total angular derivatives (times a fixed spacetime factor).
The `second` functional takes care of the second tensor slot throughout.
-/

variable {m : ℕ}

namespace Current

/-- Express raised kernel gradient in frame components. -/
theorem sharpen (hp : p ∈ island) (g : SO) (a) :
    ∑ j, (Q g a j : ℂ) * (sign j • pd j (kernel s) p g) =
      coord g p a * Wave.A s g p + (if a = 0 then Wave.B s g p else 0) := by
  have c (v : V 4) : (coord g v a : ℂ) = ∑ j, (Q g a j : ℂ) * v j := by
    change ((∑ j, Q g a j * v j : ℝ) : ℂ) = _
    push_cast
    rfl
  simp only [Wave.first _ _ hp, Complex.real_smul, mul_add, ← mul_assoc, Finset.sum_add_distrib,
    ← Finset.sum_mul, ← c, coord_nleg]
  split <;> simp

variable (p)

def f (g : SO) : ℂ := phase s (depth p) (beam p g)

def df (i : Tang) (g : SO) : ℂ := kernel s p g * coord g p (eye i)

def ddf (i : Tang) (g : SO) : ℂ :=
  let T : ℂ := coord g p 0
  let E : ℂ := beam p g
  Wave.B s g p * (coord g p (eye i) : ℂ) ^ 2 - kernel s p g * (T - E / 2)

def J (B : Cloth m) (b : Ix) (i : Tang) (g : SO) : ℂ :=
  f s p g * second g b (horiz i (B 0)) - df s p i g * second g b (B 0) -
    2*s * (f s p g * second g b (B (eye i)))

def dJ (B : Cloth m) (b : Ix) (i : Tang) (g : SO) : ℂ :=
  f s p g * second g b (horiz i (horiz i (B 0))) - ddf s p i g * second g b (B 0) -
    2*s * (df s p i g * second g b (B (eye i)) + f s p g * second g b (horiz i (B (eye i))))

theorem deriv_E (g : SO) (i : Tang) :
    HasDerivAt (fun t => beam p (g * swing i t)) (-coord g p (eye i)) 0 :=
  (deriv_coord g p i 1).neg

variable {p}

theorem deriv_f (hp : p ∈ island) (g : SO) (i) :
    HasDerivAt (fun t => f s p (g * swing i t)) (df s p i g) 0 := by
  convert! deriv_phase s (hasDerivAt_const _ _) (deriv_E p g i) (depth_pos hp)
    (beam_pos _ hp) using 1
  rw [df, kernel_apply s hp, kappa, swing_zero, mul_one]
  push_cast
  ring

theorem deriv_df (hp : p ∈ island) (g : SO) (i) :
    HasDerivAt (fun t => df s p i (g * swing i t)) (ddf s p i g) 0 := by
  have d : HasDerivAt (fun t => kernel s p (g * swing i t))
      (Wave.B s g p * coord g p (eye i)) 0 := by
    simp only [Wave.B, kernel_apply s hp]
    convert! deriv_kappa s (hasDerivAt_const _ _) (deriv_E p g i) (depth_pos hp)
      (beam_pos _ hp) using 1
    rw [swing_zero, mul_one]
    push_cast
    ring
  convert! d.mul (deriv_coord g p i (eye i)).ofReal_comp using 1
  simp only [ddf, swing_zero, mul_one, tumble, row4_eye, ite_true, beam]
  push_cast
  ring

theorem deriv_J (hp : p ∈ island) (B : Cloth m) (b : Ix) (i) (g) :
    HasDerivAt (fun t => J s p B b i (g * swing i t)) (dJ s p B b i g) 0 := by
  have v := deriv_f s hp g i
  have d (u : Row m) := deriv_second g i u b
  convert! ((v.mul (d (horiz i (B 0)))).sub ((deriv_df s hp g i).mul (d (B 0)))).sub
    ((v.mul (d (B (eye i)))).const_mul (2*s)) using 1
  rw [dJ, swing_zero, mul_one]
  ring

theorem coord_ct (p : V 4) (a) : Continuous (fun g => (coord g p a : ℂ)) :=
  Complex.continuous_ofReal.comp ((continuous_apply _).comp (continuous_coord p))

theorem beam_ct (p : V 4) : Continuous (fun g => (beam p g : ℂ)) :=
  Complex.continuous_ofReal.comp (continuous_beam p)

theorem f_ct (hp : p ∈ island) : Continuous (f s p) :=
  continuous_iff_continuousAt.mpr fun g =>
    phase_ct continuousAt_const continuousAt_const (beam_ct p).continuousAt
      (slit (depth_pos hp)) (slit (beam_pos g hp))

theorem df_ct (p : V 4) (i) : Continuous (df s p i) :=
  (kernel s p).continuous.mul (coord_ct ..)

theorem ddf_ct (hp : p ∈ island) (i) : Continuous (ddf s p i) :=
  let k := (kernel s p).continuous
  let e := beam_ct p
  ((((continuous_const.mul k).div e (fun _ => cne (beam_pos _ hp))).mul
    ((coord_ct ..).pow 2))).sub (k.mul ((coord_ct ..).sub (e.div_const _)))

theorem J_ct (hp : p ∈ island) (B : Cloth m) (b : Ix) (i) : Continuous (J s p B b i) :=
  (((f_ct s hp).mul (continuous_second ..)).sub ((df_ct ..).mul (continuous_second ..))).sub
    (continuous_const.mul ((f_ct s hp).mul (continuous_second ..)))

theorem dJ_ct (hp : p ∈ island) (B : Cloth m) (b : Ix) (i) : Continuous (dJ s p B b i) :=
  (((f_ct s hp).mul (continuous_second ..)).sub
    ((ddf_ct s hp i).mul (continuous_second ..))).sub
      (continuous_const.mul (((df_ct ..).mul (continuous_second ..)).add
        ((f_ct s hp).mul (continuous_second ..))))

theorem kf (hp : p ∈ island) (g) :
    kernel s p g * beam p g = s * f s p g := by
  rw [kernel_apply s hp, kappa, div_mul_cancel₀ _ (cne (beam_pos _ hp))]
  rfl

theorem aD (hp : p ∈ island) (g) :
    Wave.A s g p * depth p = -2*s * kernel s p g :=
  div_mul_cancel₀ _ (cne (depth_pos hp))

theorem bE (hp : p ∈ island) (g) :
    Wave.B s g p * beam p g = (s+1) * kernel s p g :=
  div_mul_cancel₀ _ (cne (beam_pos _ hp))

theorem coeff_zero (hp : p ∈ island) (g) :
    depth p * (coord g p 0 * Wave.A s g p + Wave.B s g p) =
      s * f s p g - ∑ i, ddf s p i g := by
  have c : ∑ i, (coord g p (eye i) : ℂ) ^ 2 = 2 * (coord g p 0 : ℂ) * beam p g - depth p := by
    exact_mod_cast coord_depth g p
  simp only [ddf, Finset.sum_sub_distrib, ← Finset.mul_sum, c, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat]
  linear_combination coord g p 0 * aD s hp g + 2 * coord g p 0 * bE s hp g + kf s hp g

theorem coeff_one (hp : p ∈ island) (g) :
    depth p * (coord g p 1 * Wave.A s g p) = 2*s * (s * f s p g) := by
  rw [show coord g p 1 = -beam p g from (neg_neg _).symm, Complex.ofReal_neg]
  linear_combination - beam p g * aD s hp g + 2*s * kf s hp g

theorem coeff_eye (hp : p ∈ island) (g) (i) :
    depth p * (coord g p (eye i) * Wave.A s g p) = -(2*s) * df s p i g := by
  rw [df]
  linear_combination coord g p (eye i) * aD s hp g

theorem total (hp : p ∈ island) {B : Cloth m} (h : flux s B = 0) (b : Ix) (g : SO) :
    (depth p : ℂ) * ∑ j, (sign j • pd j (kernel s) p g) * raw g B j b =
      ∑ i, dJ s p B b i g := by
  have reorder (x y : Ix → ℂ) :
      (depth p : ℂ) * (∑ j, x j * ∑ a, (Q g a j : ℂ) * y a) =
        ∑ a, ((depth p : ℂ) * ∑ j, (Q g a j : ℂ) * x j) * y a := by
    simp only [Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  simp_rw [raw_apply]
  rw [reorder]
  simp only [sharpen s hp]
  rw [frame_sum]
  simp only [ite_true, one_ne_zero, eye_ne_zero, ite_false, add_zero, coeff_zero s hp,
    coeff_one s hp, coeff_eye s hp]
  have v := congrArg (second g b) h
  simp only [flux_apply, divang_apply, lap_apply, map_sub, map_smul, map_add, map_sum,
    smul_eq_mul, map_zero] at v
  simp only [dJ, Finset.sum_sub_distrib, mul_assoc, ← Finset.mul_sum, ← Finset.sum_mul,
    Finset.sum_add_distrib]
  linear_combination f s p g * v

end Current

/-! ## Integration -/

variable (B : Cloth m)

theorem raw_ct : Continuous (fun g => raw g B) :=
  (poly_raw B).continuous rotCoord_continuous

theorem raw_int (k : Cloud) : Integrable (fun g => k g • raw g B) σ :=
  integrable_cont (k.continuous.smul (raw_ct B))

private def rainAux (B : Cloth m) : Cloud →L[ℂ] M4 :=
  let L : Cloud →ₗ[ℂ] M4 :=
    { toFun := fun k => ∫ g, k g • raw g B ∂σ
      map_add' := fun k l => by
        simp only [ContinuousMap.add_apply, add_smul, integral_add (raw_int B k) (raw_int B l)]
      map_smul' := fun c k => by
        simp only [ContinuousMap.smul_apply, smul_assoc, integral_smul]; rfl }
  let M : C(SO, M4) := ⟨_, raw_ct B⟩
  L.mkContinuous ‖M‖ fun k => by
    rw [mul_comm]
    have h g : ‖k g • raw g B‖ ≤ ‖k‖ * ‖M‖ := (norm_smul_le ..).trans
      (mul_le_mul (k.norm_coe_le_norm g) (M.norm_coe_le_norm g) (norm_nonneg _) (norm_nonneg _))
    simpa using! norm_integral_le_of_norm_le_const (μ := σ) (.of_forall h)

@[no_expose] def rain : Cloth m →L[ℂ] Cloud →L[ℂ] M4 :=
  LinearMap.toContinuousLinearMap
    { toFun := rainAux
      map_add' := fun B C => ContinuousLinearMap.ext fun k => by
        change ∫ g, k g • raw g (B+C) ∂σ = _
        simp only [map_add, smul_add, integral_add (raw_int B k) (raw_int C k)]
        rfl
      map_smul' := fun c B => ContinuousLinearMap.ext fun k => by
        change ∫ g, k g • raw g (c • B) ∂σ = _
        simp_rw [map_smul, smul_comm _ c]
        rw [integral_smul]
        rfl }

def shower : Cloth m →L[ℂ] Cloud →L[ℂ] M4 :=
  (ContinuousLinearMap.compL ℂ Cloud M4 M4 (mirror (eta 4))).comp rain

theorem shower_eq (k : Cloud) : shower B k = mirror (eta 4) (rain B k) := rfl

theorem shower_int (k : Cloud) :
    shower B k = ∫ g, k g • dress g B ∂σ := by
  rw [shower_eq]
  refine ((mirror (eta 4)).integral_comp_comm (raw_int B k)).symm.trans ?_
  simp only [map_smul]; rfl

def elt (a b : Ix) : M4 →L[ℂ] ℂ := (Matrix.entryLinearMap ℂ ℂ a b).toContinuousLinearMap

theorem rain_elt (k : Cloud) (a b) :
    rain B k a b = ∫ g, k g * raw g B a b ∂σ :=
  ((elt a b).integral_comp_comm (raw_int B k)).symm

variable {B} in
theorem rain_symm (h : Symmetric B) (k) : (rain B k).IsSymm :=
  Matrix.IsSymm.ext fun a b => by
    rw [rain_elt, rain_elt]
    simp_rw [fun g => (raw_symm g h).apply a b]

variable {B} in
theorem shower_symm (h : Symmetric B) (k) : (shower B k).IsSymm :=
  emirror_symm (rain_symm h k)

/-- Cartesian field, before trace reversal. -/
def reversed (s : ℂ) (B : Cloth m) (p : V 4) : M4 := rain B (kernel s p)

/-- Cartesian Poisson field. -/
def poisson (s : ℂ) (B : Cloth m) (p : V 4) : M4 := shower B (kernel s p)

theorem poisson_scale (hp : p ∈ island) (t : ℝ) :
    poisson s B (Real.exp t • p) = Complex.exp ((s-1) * t) • poisson s B p := by
  rw [poisson, kernel_scale s hp, map_smul]; rfl

theorem rev_smooth (hp : p ∈ island) : ContDiffAt ℝ ∞ (reversed s B) p :=
  ((rain B).restrictScalars ℝ).contDiff.contDiffAt.comp p (kernel_smooth s hp)

theorem rev_pd (hp : p ∈ island) (a) :
    pd a (reversed s B) p = rain B (pd a (kernel s) p) :=
  pd_clm_comp ((rain B).restrictScalars ℝ) ((kernel_smooth s hp).differentiableAt (by simp))

section

variable {X Y : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]

def wave (f : V 4 → X) (p : V 4) : X :=
  ∑ a, sign a • pd a (pd a f) p

theorem twice_comp (L : X →L[ℝ] Y) {f : V 4 → X} (hf : ContDiffAt ℝ ∞ f p) (a b) :
    pd a (pd b (fun x => L (f x))) p = L (pd a (pd b f) p) := by
  have e : pd b (fun x => L (f x)) =ᶠ[𝓝 p] (fun x => L (pd b f x)) := by
    filter_upwards [(hf.of_le (m := 1) (by simp)).eventually (by simp)] with x hx
    exact pd_clm_comp L (hx.differentiableAt (by simp))
  exact e.pd_eq.trans (pd_clm_comp L ((hf.pd (m := ∞) b (by simp)).differentiableAt (by simp)))

theorem wave_comp (L : X →L[ℝ] Y) {f : V 4 → X} (hf : ContDiffAt ℝ ∞ f p) :
    wave (fun x => L (f x)) p = L (wave f p) := by
  simp only [wave, twice_comp L hf, map_sum, map_smul]

end

theorem rev_wave (hp : p ∈ island) : wave (reversed s B) p = 0 := by
  refine (wave_comp ((rain B).restrictScalars ℝ) (kernel_smooth s hp)).trans ?_
  rw [wave, kernel_wave s hp, map_zero]

open Current in
theorem lorenz (hp : p ∈ island) (h : flux s B = 0) (b) :
    ∑ j, sign j • pd j (reversed s B) p j b = 0 := by
  let k j : Cloud := sign j • pd j (kernel s) p
  let f j g := k j g * raw g B j b
  have hf j : Integrable (f j) σ :=
    integrable_cont ((k j).continuous.mul ((elt j b).continuous.comp (raw_ct B)))
  have r j : sign j • pd j (reversed s B) p j b = ∫ g, f j g ∂σ := by
    rw [rev_pd s B hp]
    have e : rain B (k j) = sign j • rain B (pd j (kernel s) p) :=
      map_smul ((rain B).restrictScalars ℝ) _ _
    exact (congrArg (fun A => A j b) e.symm).trans (rain_elt ..)
  simp only [r]
  rw [← integral_finsetSum _ (fun j _ => hf j)]
  apply mul_right_injective₀ (cne (depth_pos hp))
  beta_reduce
  rw [mul_zero, ← integral_const_mul]
  simp_rw [show ∀ g, (depth p : ℂ) * ∑ j, f j g = _ from total s hp h b]
  rw [integral_finsetSum _ (fun i _ => integrable_cont (dJ_ct s hp B b i))]
  exact Finset.sum_eq_zero fun i _ =>
    integral_total i (J_ct s hp B b i) (dJ_ct s hp B b i) (deriv_J s hp B b i)

/-! ## Cartesian Ricci at Minkowski -/

section
variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]

def dd (f : V 4 → X) (p : V 4) (a b : Ix) : X :=
  pd a (pd b f) p

variable {f g : V 4 → X}

theorem dd_add (hf : ContDiffAt ℝ ∞ f p) (hg : ContDiffAt ℝ ∞ g p) (a b) :
    dd (fun x => f x + g x) p a b = dd f p a b + dd g p a b := by
  let pair x := (f x, g x)
  have h : ContDiffAt ℝ ∞ pair p := hf.prodMk hg
  let P := ContinuousLinearMap.fst ℝ X X
  let Q := ContinuousLinearMap.snd ℝ X X
  exact (twice_comp (P+Q) h a b).trans
    (congrArg₂ (· + ·) (twice_comp P h a b).symm (twice_comp Q h a b).symm)

end

def rv (f : V 4 → M4) (p : V 4) (j l : Ix) : ℂ :=
  let d := dd f p
  ∑ i, sign i • (d i j l i - d l j i i - d i i l j + d l i i j)

structure Solves (z : ℂ) (f : V 4 → M4) : Prop where
  smooth : ∀ p ∈ island, ContDiffAt ℝ ∞ f p
  symm : ∀ p ∈ island, (f p).IsSymm
  scale : ∀ p ∈ island, ∀ t : ℝ, f (Real.exp t • p) = Complex.exp (z*t) • f p
  vac : ∀ p ∈ island, ∀ j l, rv f p j l = 0

variable {f g : V 4 → M4} {z : ℂ}

theorem Solves.add (hf : Solves z f) (hg : Solves z g) : Solves z (fun p => f p + g p) where
  smooth p hp := (hf.smooth p hp).add (hg.smooth p hp)
  symm p hp := (hf.symm p hp).add (hg.symm p hp)
  scale p hp t := by rw [hf.scale p hp, hg.scale p hp, smul_add]
  vac p hp j l := by
    suffices rv (fun p => f p + g p) p j l = rv f p j l + rv g p j l by
      rwa [hf.vac p hp, hg.vac p hp, add_zero] at this
    simp only [rv, dd_add (hf.smooth p hp) (hg.smooth p hp), Matrix.add_apply,
      ← Finset.sum_add_distrib, ← smul_add]
    exact Finset.sum_congr rfl fun _ _ => congrArg (_ • ·) (by abel)

theorem eta_diag : eta 4 = Matrix.diagonal sign := rfl

theorem eta_mul : eta 4 * eta 4 = 1 := by simp [eta_diag, diagonal_mul_diagonal]

open Coord in
private theorem linRic_eta {F : V 4 → Mat 4 4} (hf : ContDiffAt ℝ 2 F p)
    (hs : ∀ᶠ q in 𝓝 p, (F q).IsSymm) :
    linRic (fun _ => eta 4) F p = ric2 (eta 4) (dd F p) := by
  have met : Coord.IsMetricAt 2 (fun _ => eta 4) p := by
    refine ⟨contDiffAt_const, .of_forall fun _ => ?_, ?_⟩
    · rw [eta_diag, Matrix.IsSymm, diagonal_transpose]
    · intro h
      exact one_ne_zero (α := ℝ) (by rw [← Matrix.det_one (n := Ix), ← eta_mul, det_mul, h,
        zero_mul])
  have pc (i : Ix) : pd i (fun _ => eta 4) = 0 := funext fun _ => pd_const _
  have jet : jet2 (fun _ => eta 4) p = ((eta 4, 0), 0) := by
    simp only [jet2, pc, pd_zero]
    rfl
  rw [met.linRic_eq hf hs, jet, ric2_eq]
  simp only [dRicExpr, riemExpr, map_zero, add_zero, inv_eq_right_inv eta_mul, dRiemExpr,
    christExpr, _root_.zero_apply, zero_add]
  rfl

open Coord in
theorem Solves.real (hf : Solves z f) (a : Fin 2) (hp : p ∈ island) :
    let F := realMat a ∘ f
    ContDiffAt ℝ ∞ F p ∧ (F p).IsSymm ∧
      deriv (fun t : ℝ => ricci ((fun _ => eta 4) + t • F) p) 0 = 0 := by
  intro F
  have smooth : ContDiffAt ℝ ∞ F p :=
    (realMat a).contDiff.contDiffAt.comp p (hf.smooth p hp)
  have sym q h : (F q).IsSymm :=
    Matrix.IsSymm.ext fun i j => congrArg (part a) ((hf.symm q h).apply i j)
  refine ⟨smooth, sym p hp, (linRic_eta (smooth.of_le (by decide)) ?_).trans ?_⟩
  · exact (eventually_mem_set.mpr (island_open.mem_nhds hp)).mono sym
  ext j l
  have d i k b c : dd F p i k b c = part a (dd f p i k b c) :=
    congrArg (fun M => M b c) (twice_comp (realMat a) (hf.smooth p hp) i k)
  calc
    _ = 2⁻¹ * part a (rv f p j l) := by
      rw [ric2_apply]
      simp only [eta_diag, diagonal_apply, ite_mul, zero_mul, Finset.sum_ite_eq,
        Finset.mem_univ, ite_true, d, rv, map_sum, map_smul, map_add, map_sub, Finset.mul_sum,
        smul_eq_mul]
      exact Finset.sum_congr rfl fun _ _ => mul_left_comm ..
    _ = _ := by rw [hf.vac p hp, map_zero, mul_zero]; rfl

/-! ### Pure gauges -/

def strain (X : V 4 → CV 4) (p : V 4) : M4 :=
  Matrix.of fun a b => pd a X p b + pd b X p a

section

variable {X : V 4 → CV 4}

theorem strain_smooth (h : ContDiffAt ℝ ∞ X p) :
    ContDiffAt ℝ ∞ (strain X) p := by
  have d a b : ContDiffAt ℝ ∞ (fun p => pd a X p b) p :=
    (contDiff_apply ℝ ℂ b).contDiffAt.comp p (h.pd a (by simp))
  exact contDiffAt_pi.mpr fun a => contDiffAt_pi.mpr fun b => (d a b).add (d b a)

theorem strain_dd (h : ContDiffAt ℝ ∞ X p) (i j a b) :
    dd (strain X) p i j a b = dd (pd a X) p i j b + dd (pd b X) p i j a := by
  let π (a) : CV 4 →L[ℝ] ℂ := .proj a
  have d a : ContDiffAt ℝ ∞ (pd a X) p := h.pd a (by simp)
  have e a b := (π b).contDiff.contDiffAt.comp p (d a)
  exact (twice_comp ((elt a b).restrictScalars ℝ) (strain_smooth h) i j).symm.trans
    ((dd_add (e a b) (e b a) i j).trans (congrArg₂ (·+·)
      (twice_comp (π b) (d a) i j) (twice_comp (π a) (d b) i j)))

theorem strain_rv (h : ContDiffAt ℝ ∞ X p) (j l) : rv (strain X) p j l = 0 := by
  have rot i j k : dd (pd k X) p i j = dd (pd j X) p k i :=
    pds_pd_comm (l := [i, j]) (h.of_le (by simp)) k
  have flip i j k : dd (pd k X) p i j = dd (pd j X) p i k := by
    rw [rot]
    exact pd_comm (h.pd j (by decide)) _ _
  apply Finset.sum_eq_zero
  intro i _
  simp only [strain_dd h]
  rw [rot i j l, flip l j i, flip i j i, rot i i l]
  abel_nf
  rw [smul_zero]

theorem solves_strain (h : ∀ p ∈ island, ContDiffAt ℝ ∞ X p)
    (scl : ∀ p ∈ island, ∀ t : ℝ, X (Real.exp t • p) =
      Real.exp t • (Complex.exp (z*t) • X p)) :
    Solves z (strain X) where
  smooth p hp := strain_smooth (h p hp)
  symm _ _ := Matrix.IsSymm.ext fun _ _ => add_comm ..
  vac p hp := strain_rv (h p hp)
  scale p hp t := by
    let L : CV 4 →L[ℝ] CV 4 := ContinuousLinearMap.lsmul ℝ ℂ (Complex.exp (z*t))
    let T : V 4 →L[ℝ] V 4 := Real.exp t • ContinuousLinearMap.id ℝ _
    have e : X ∘ T =ᶠ[𝓝 p] (fun x => Real.exp t • L (X x)) :=
      (eventually_mem_set.mpr (island_open.mem_nhds hp)).mono fun _ hq => scl _ hq _
    have hT : T p ∈ island := island_smul hp (Real.exp_pos _)
    have d a : pd a X (Real.exp t • p) = Complex.exp (z*t) • pd a X p := by
      have r := e.pd_eq (i := a)
      rw [pd_comp ((h _ hT).differentiableAt (by simp)) T.differentiableAt, pd_clm,
        pd_fun_const_smul, pd_clm_comp _ ((h _ hp).differentiableAt (by simp))] at r
      simp only [T, _root_.smul_apply, ContinuousLinearMap.id_apply, map_smul] at r
      exact smul_right_injective _ (Real.exp_ne_zero t) r
    ext a b
    rw [strain, Matrix.of_apply, d, d, Pi.smul_apply, Pi.smul_apply, ← smul_add]
    rfl

end

/-! ### Poisson fields: wave and Lorenz imply Ricci -/

def tr (H : M4) : ℂ := ∑ a, sign a • H a a

theorem mir_elt (H : M4) (a b) :
    sign a • mirror (eta 4) H a b = sign a • H a b - (if a = b then tr H / 2 else 0) := by
  have diag : complexMat (eta 4) = Matrix.diagonal (fun i => (sign i : ℂ)) := by
    ext i j
    change ((eta 4 i j : ℝ) : ℂ) = _
    simp only [eta_diag, diagonal_apply]
    split <;> simp
  have t : ((complexMat (eta 4)) * H).trace = tr H := by
    rw [diag]
    simp only [Matrix.trace, diag_apply, diagonal_mul, tr, Complex.real_smul]
  rw [mirror_apply, t, Matrix.sub_apply, smul_sub, Matrix.smul_apply, diag, diagonal_apply]
  have s : (sign a : ℂ) * sign a = 1 := by exact_mod_cast sign_sq a
  rw [Complex.real_smul, Complex.real_smul, smul_eq_mul]
  split
  · rw [mul_left_comm _ (tr _ / 2), s, mul_one]
  · rw [mul_zero, mul_zero]

theorem mir_tr (H : M4) : tr (mirror (eta 4) H) = -tr H := by
  rw [tr]
  simp only [mir_elt, ite_true, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat]
  change tr H - _ = _
  ring

theorem dd_comm (hf : ContDiffAt ℝ ∞ f p) (i j) : dd f p i j = dd f p j i :=
  pd_comm (hf.of_le (by decide)) _ _

theorem dd_symm (hf : ContDiffAt ℝ ∞ f p) (hs : ∀ x, (f x).IsSymm) (i j) :
    (dd f p i j).IsSymm := by
  let π (a b) := (elt a b).restrictScalars ℝ
  exact Matrix.IsSymm.ext fun a b => (twice_comp (π b a) hf i j).symm.trans <|
    (congrArg (fun g => dd g p i j)
      (show (fun x => π b a (f x)) = (fun x => π a b (f x)) from
        funext fun x => (hs x).apply a b)).trans (twice_comp (π a b) hf i j)

theorem dd_lorenz (hp : p ∈ island) (h : flux s B = 0) (j b) :
    ∑ i, sign i • dd (reversed s B) p j i i b = 0 := by
  let L (i) : M4 →L[ℝ] ℂ := sign i • (elt i b).restrictScalars ℝ
  have e : (fun x => ∑ i, L i (pd i (reversed s B) x)) =ᶠ[𝓝 p] 0 :=
    (eventually_mem_set.mpr (island_open.mem_nhds hp)).mono fun x hx => lorenz s B hx h b
  have d i := ((rev_smooth s B hp).pd (m := ∞) i (by simp)).differentiableAt (by simp)
  have t := e.pd_eq (i := j)
  have D i : DifferentiableAt ℝ (fun x => L i (pd i (reversed s B) x)) p :=
    (L i).differentiableAt.comp p (d i)
  rw [pd_fun_sum (fun i _ => D i), pd_zero] at t
  simp_rw [pd_clm_comp _ (d _)] at t
  exact t

theorem solves_poisson (h : flux s B = 0) (hs : Symmetric B) :
    Solves (s-1) (poisson s B) := by
  let M := (mirror (eta 4)).restrictScalars ℝ
  let f := reversed s B
  let g := poisson s B
  have gd p (hp : p ∈ island) : ContDiffAt ℝ ∞ g p :=
    M.contDiff.contDiffAt.comp p (rev_smooth s B hp)
  have gs p : (g p).IsSymm := shower_symm hs _
  refine ⟨gd, fun p _ => gs p, fun p hp => poisson_scale s B hp, ?_⟩
  intro p hp j l
  change rv g p j l = 0
  have fd : ContDiffAt ℝ ∞ f p := rev_smooth s B hp
  have w : wave g p = 0 := (wave_comp M fd).trans (by
    rw [show wave f p = 0 from rev_wave s B hp, map_zero])
  have d i k : dd g p i k = mirror (eta 4) (dd f p i k) := twice_comp M fd i k
  have div a b : ∑ i, sign i • dd g p a i i b = 0 - tr (dd f p a b) / 2 := by
    have e : ∑ i, sign i • dd f p a i i b = 0 := dd_lorenz s B hp h a b
    simp only [d, mir_elt, Finset.sum_sub_distrib, e, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  have e1 : ∑ i, sign i • dd g p i j l i = 0 - tr (dd f p j l) / 2 :=
    (Finset.sum_congr rfl fun i _ => by
      rw [dd_comm (gd p hp), (dd_symm (gd p hp) gs j i).apply]).trans (div j l)
  have e2 : ∑ i, sign i • dd g p l j i i = - tr (dd f p l j) := by
    change tr (dd g p l j) = _
    rw [d, mir_tr]
  have e3 : ∑ i, sign i • dd g p i i l j = 0 := by
    have e := congrArg ((elt l j).restrictScalars ℝ) w
    simp only [wave, map_sum, map_smul, map_zero] at e
    exact e
  simp only [rv, smul_add, smul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib]
  rw [e1, e2, e3, div, dd_comm fd j l]
  ring

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Spec.Polaris
