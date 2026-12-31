module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Diamond.ProbeAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Tree.APIPacket
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.TT.API
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManJNormBounds

/-!
# Localization proof

We express polarized coherent states as the state projection of an explicit beam,
and the contracting family via scaling one of its parameters. Its field formula
is immediate from the graviton formula for projected beams; the temporal law
is the chain rule. Localization follows from exponential decay away from incidence
with the ray, uniformly in the parameters. For high beams the ray is close enough
to the limiting ray that one can still use the same rapid localization there.

This supplies the localization part of the high-low calibration in ADS
(`qquartic`); see `Diamond.ProbeAPI`.

* `path_sep`: excluding zeros of both cross invariants separates even
  the paths folded into the disk.
* `full`: target field profile with both polarizations, in terms of
  frequency scale n and **rescaled** twistor Z. It satisfies the temporal
  law.
* `profile_bound`: derivative estimates in terms of n and the exponent nF,
  uniformly varying Z in a compact arc.
* `full_bound`: rapid localization to the arc's limiting path, provided Z
  is close (`Fits`). Indeed -n Re F dominates the localization weight up
  to constants: the exact path is close enough and folding is Lipschitz.
* `launch_pair`: the contracted state does give `full` with explicit
  coefficient!
* `contracts_arc`: result for coherent states of controlled projection
  mass. Then both low and high probes fit (low: Z constant; high: large
  enough power separating the frequency scales).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Diamond

set_option autoImplicit false

@[expose] public section
noncomputable section

section
namespace Probe
open SmoothBranching.Extensions
open scoped Extensions.Matrix RealArith

open Delay Spin
open Matrix _root_.Set _root_.Filter Function
open _root_.Complex (I)
open scoped Real Topology _root_.ContDiff ComplexConjugate Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise

sb_fix_matrix

/-! ## The folded path -/

def fold (q : S3) : V 3 := (1 + |S3.z q|)⁻¹ • S3.xyz q

lemma path_eq (Z : Tw) (t : ℝ) : path Z t = fold (ray Z t).1 := rfl

lemma fold_neg (q : S3) : fold (-q) = -fold q := by
  unfold fold
  change (1 + |-S3.z q|)⁻¹ • (-S3.xyz q) = _
  rw [abs_neg, smul_neg]

lemma z_mirror (q : S3) : S3.z (S3.mirror q) = -S3.z q := rfl

lemma fold_mirror (q : S3) : fold (S3.mirror q) = fold q := by
  rw [fold, fold, z_mirror, abs_neg]
  change _ • (-imQ (conjQ q.1)) = _
  rw [conjQ, imQ_packQ, neg_neg]; rfl

def Q (x : V 3) : S3 := (sph.stereo true).symm x

lemma z_Q (x : V 3) : S3.z (Q x) = sph.factor x - 1 := by
  change sph.param true x (Fin.last _) = _
  rw [sph.param, Fin.snoc_last, show sph.sign true = 1 from rfl, one_mul]

lemma mem_disk (x : V 3) : x ∈ disk ↔ 0 ≤ S3.z (Q x) := by
  rw [z_Q, sph.factor, sub_nonneg, le_div_iff₀ (sph.one_add_dot_pos x)]
  change x ⬝ᵥ x ≤ 1 ↔ _
  constructor <;> intro h <;> rarith [h]

lemma den (q : S3) : sph.denom true q.1 = 1 + S3.z q := by
  unfold sph.denom
  rw [show sph.sign true = 1 from rfl, one_mul]; rfl

lemma fold_eq {q : S3} (hq : 0 ≤ S3.z q) : fold q = sph.stereo true q := by
  rw [fold, abs_of_nonneg hq, sph.stereo_apply, sph.proj, den]
  rfl

lemma Q_fold {q : S3} (hq : 0 ≤ S3.z q) : Q (fold q) = q := by
  rw [fold_eq hq]
  exact (sph.stereo true).left_inv (by rw [sph.mem_stereo_source, den]; positivity)

lemma fold_Q {x : V 3} (hx : x ∈ disk) : fold (Q x) = x := by
  rw [fold_eq ((mem_disk _).mp hx)]
  exact (sph.stereo true).right_inv trivial

lemma folded (q : S3) :
    fold q ∈ disk ∧ (Q (fold q) = q ∨ Q (fold q) = S3.mirror q) := by
  rw [mem_disk]
  rcases le_total 0 (S3.z q) with h|h
  · rw [Q_fold h]; exact ⟨h, .inl rfl⟩
  · have k : 0 ≤ S3.z (S3.mirror q) := neg_nonneg.mpr h
    rw [← fold_mirror q, Q_fold k]; exact ⟨k, .inr rfl⟩

lemma fold_inj {p q : S3} (h : fold p = fold q) :
    p = q ∨ p = S3.mirror q := by
  have hp := (folded p).2
  rw [h] at hp
  rcases hp with hp|hp
  · rw [← hp]; exact (folded q).2
  rw [← S3.mirror_mirror p, ← hp]
  rcases (folded q).2 with hq|hq
  · exact .inr (congrArg _ hq)
  · rw [hq, S3.mirror_mirror]; exact .inl rfl

lemma disk_bound {x : V 3} (hx : x ∈ disk) : ‖x‖ ≤ 1 := by
  apply (norm_le_rad x).trans
  exact (Real.sqrt_le_one).mpr hx

lemma fold_bound (p q : S3) : ‖fold p - fold q‖ ≤ 2 * ‖p.1 - q.1‖ := by
  have he (r : S3) : (1 + |S3.z r|) • fold r = S3.xyz r := by
    rw [fold, smul_inv_smul₀ (by positivity)]
  calc
    _ ≤ (1 + |S3.z p|) * ‖fold p - fold q‖ :=
      le_mul_of_one_le_left (norm_nonneg _) (le_add_of_nonneg_right (abs_nonneg _))
    _ = ‖(S3.xyz p - S3.xyz q) - (|S3.z p| - |S3.z q|) • fold q‖ := by
      rw [← he p, ← he q, sub_sub, ← add_smul, add_assoc,
        add_sub_cancel, ← smul_sub, norm_smul, Real.norm_of_nonneg (by positivity)]
    _ ≤ _ := by
      rw [two_mul]
      apply (norm_sub_le ..).trans
      rw [norm_smul]
      refine add_le_add ?_ ((mul_le_of_le_one_right (norm_nonneg _)
        (disk_bound (folded q).1)).trans ?_)
      · exact (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun i =>
          norm_le_pi_norm (p.1 - q.1) i.castSucc
      · exact (abs_abs_sub_abs_le_abs_sub ..).trans (norm_le_pi_norm (p.1 - q.1) 3)

theorem path_disk (Z : Tw) (t : ℝ) : path Z t ∈ disk := (folded (ray Z t).1).1

section

variable [RaysAPI] {Z : Tw}

lemma path_cont (h : Valid Z) : Continuous (path Z) := by
  have hr : Continuous (fun t => (ray Z t).1) :=
    continuous_induced_rng.mpr (continuous_iff_continuousAt.mpr fun t =>
      ((cd_ray h t).continuousAt.comp (continuousAt_const.prodMk continuousAt_id)).fst)
  have hf : LipschitzWith 2 fold := LipschitzWith.of_dist_le_mul fun p q => by
    rw [Subtype.dist_eq, dist_eq_norm, dist_eq_norm, NNReal.coe_ofNat]
    exact fold_bound p q
  exact hf.continuous.comp hr

theorem path_add_pi (h : Valid Z) (t : ℝ) : path Z (t + π) = -path Z t := by
  have he (u : S2) : S3.polar π u = -1 := by
    apply S3.ext_xyz_z
    · change _ = -(S3.xyz 1)
      rw [S3.xyz_polar, Real.sin_pi, zero_smul, S3.xyz_one, neg_zero]
    · rw [S3.z_polar, Real.cos_pi]; rfl
  have hm (q : S3) : (-1 : S3) * q = -q := by
    calc
      _ = -(1 * q) := Subtype.ext (neg_mulQ ..)
      _ = _ := by rw [one_mul]
  rw [path_eq, path_eq, ((h.onRay t).shift π).eq, rRound]
  dsimp only
  rw [he, hm, fold_neg]

lemma path_periodic (h : Valid Z) : Periodic (path Z) (2 * π) := by
  intro t
  rw [two_mul, ← add_assoc, path_add_pi h, path_add_pi h, neg_neg]

lemma path_flip (h : Valid Z) : path (rtFlip Z) = path Z := by
  funext t
  rw [path_eq, path_eq, (h.onRay t).mirror.eq]
  exact fold_mirror _

lemma separated {W : Tw} (h : Valid Z) (k : Valid W)
    (hx : 0 < ‖crossX Z W‖) (hy : 0 < ‖crossY Z W‖) :
    ∃ c : ℝ, 0 < c ∧ ∀ t, c ≤ ‖path Z t - path W t‖ := by
  let f t := ‖path Z t - path W t‖
  have hp : Periodic f (2 * π) := ((path_periodic h).sub (path_periodic k)).comp norm
  obtain ⟨t, -, hmin⟩ := isCompact_Icc.exists_isMinOn
    (nonempty_Icc.mpr (show 0 ≤ 0 + 2 * π by positivity))
    (show Continuous f from ((path_cont h).sub (path_cont k)).norm).continuousOn
  refine ⟨f t, norm_pos_iff.mpr (sub_ne_zero.mpr fun he => ?_), fun s => ?_⟩
  · rcases fold_inj (p := (ray Z t).1) (q := (ray W t).1) he with he|he
    · have hb := (h.onRay t).boundX (k.onRay t)
      rw [he, sub_self, rad_zero, zero_pow (by decide), mul_zero] at hb
      exact not_lt_of_ge hb (pow_pos hx _)
    · have hb := (h.onRay t).boundY (k.onRay t)
      rw [he, sub_self, rad_zero, zero_pow (by decide), mul_zero] at hb
      exact not_lt_of_ge hb (pow_pos hy _)
  · obtain ⟨r, hr, he⟩ := hp.exists_mem_Ico (by positivity) s 0
    exact (hmin (Ico_subset_Icc_self hr)).trans_eq he.symm

theorem path_sep {C : Tree.Pr} {ξ : V 4} (h : Tree.ProbeOK C ξ) :
    ∃ c : ℝ, 0 < c ∧ ∀ t, c ≤ ‖path (0, ξ) t - path (C.2, 0) t‖ := by
  have hz : asSpin 0 = 0 := by funext i; fin_cases i <;> rfl
  apply separated (valid_right (Tree.ne_zero_of_rad h.rad_ne))
    (valid_left (Tree.ne_zero_of_rad h.reg.snd))
  · simp only [crossX, hz, dotProduct_zero, zero_sub, norm_div, norm_neg, Complex.norm_ofNat]
    exact h.xpos
  · simp only [crossY, hz, dotProduct_zero, zero_sub, norm_div, norm_neg, Complex.norm_ofNat]
    exact h.ypos

end

/-- Smooth family of twistors; high probes vary in such a family even after
pulling out the large scale. -/
structure Arc where
  point : ℝ → Tw
  cd : ContDiff ℝ ∞ point
  valid (r : ℝ) : Valid (point r)

lemma near_path [RaysAPI] (A : Arc) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ r ∈ Icc (0 : ℝ) 1, ∀ t,
      ‖path (A.point r) t - path (A.point 0) t‖ ≤ C * r := by
  let f (u : ℝ × ℝ) := (ray (A.point u.1) u.2).1.1
  have h : ContDiff ℝ ∞ f := contDiff_iff_contDiffAt.mpr fun u =>
    ((cd_ray (A.valid u.1) u.2).comp (f := fun u => (A.point u.1, u.2)) u
      (((A.cd.comp contDiff_fst).prodMk contDiff_snd).contDiffAt)).fst
  obtain ⟨C, hC⟩ := h.contDiffOn.exists_lipschitzOnWith
    (s := Icc (0:ℝ) 1 ×ˢ Icc (0:ℝ) (0 + 2 * π)) (by decide)
    ((convex_Icc ..).prod (convex_Icc ..)) (isCompact_Icc.prod isCompact_Icc)
  refine ⟨2 * C, by positivity, fun r hr t => ?_⟩
  obtain ⟨s, hs, he⟩ := ((path_periodic (A.valid r)).sub (path_periodic (A.valid 0))).exists_mem_Ico
    (by positivity) t 0
  have hs := Ico_subset_Icc_self hs
  simp only [Pi.sub_apply] at he
  rw [he, path_eq, path_eq, mul_assoc]
  apply (fold_bound ..).trans
  have k := hC.dist_le_mul (x := (r, s)) (y := (0, s))
    ⟨hr, hs⟩ ⟨left_mem_Icc.mpr zero_le_one, hs⟩
  rw [dist_eq_norm, Prod.dist_eq, dist_self,
    max_eq_left dist_nonneg, dist_zero_right, Real.norm_of_nonneg hr.1] at k
  exact mul_le_mul_of_nonneg_left k (by norm_num)

/-! ## Contracted field profile

Here `Z` is a bounded twistor parameter and `n` the large frequency
(actual label `sqrt n • Z`). Compute the profile for either the original
or the reflected field, according to a Boolean (`false` resp. `true`).
Suppress a constant prefactor until `full`.
-/

def sphere : Bool → V 3 → S3
  | false => Q
  | true => S3.mirror ∘ Q

def tensor (Z : Tw) (y : V 3) : Bool → CM 3
  | false => pol (Delay.left Z)
  | true => TT.mirrorPoint (Q y) (pol (Delay.left Z))

def dot (b : Bool) (Z : Tw) (y : V 3) : ℂ :=
  star (Delay.right Z) ⬝ᵥ ((qmat (sphere b y).1)ᴴ *ᵥ Delay.left Z)

def F (b : Bool) (Z : Tw) (s : ℝ) (x : V 4) : ℂ :=
  -rtEnergy Z + s * (Complex.exp (-I * x 0) * dot b Z (sp x))

def amplitude (b : Bool) (Z : Tw) (x : V 4) : CM 3 :=
  Complex.exp (-3 * I * x 0) • tensor Z (sp x) b

def profile (b : Bool) (Z : Tw) (n s : ℝ) (x : V 4) : CM 3 :=
  Complex.exp (n • F b Z s x) • amplitude b Z x

lemma cd_Q : Cd (flat 3) S3 ∞ Q :=
  sph.cd_iff_cm_incl.mpr (cm_flat_iff.mpr (sph.contDiff_param true ∞))

lemma cd_sphere (b : Bool) : ContDiff ℝ ∞ fun y => (sphere b y).1 := by
  have h : Cd (flat 3) S3 ∞ (sphere b) := by
    cases b
    · exact cd_Q
    · exact S3.cd_mirror.comp cd_Q
  exact cm_flat_iff.mp (sph.cd_iff_cm_incl.mp h)

lemma cd_left : ContDiff ℝ ∞ Delay.left :=
  (Tree.bil_mulVec.right Grav.wallQuarter).contDiff.comp
    ((contDiff_const (c := (2:ℂ)⁻¹)).smul ((contDiff_asSpin.comp contDiff_fst).add
      ((contDiff_const (c := I)).smul (contDiff_asSpin.comp contDiff_snd))))

lemma cd_right : ContDiff ℝ ∞ Delay.right :=
  (Tree.bil_mulVec.right Grav.wallQuarterᴴ).contDiff.comp
    ((contDiff_const (c := (2:ℂ)⁻¹)).smul ((contDiff_asSpin.comp contDiff_fst).sub
      ((contDiff_const (c := I)).smul (contDiff_asSpin.comp contDiff_snd))))

lemma cd_energy : ContDiff ℝ ∞ rtEnergy :=
  ((contDiff_fst.dotProduct contDiff_fst).div_const _).add
    ((contDiff_snd.dotProduct contDiff_snd).div_const _)

lemma cd_dot (b : Bool) : ContDiff ℝ ∞ (uncurry (dot b)) := by
  have ht : Tree.Lin fun M : CM 2 => Mᴴ :=
    ⟨conjTranspose_add, fun r M => by rw [conjTranspose_smul, star_trivial]⟩
  have hv : Tree.Lin fun v : CV 2 => star v :=
    ⟨star_add, fun r v => by rw [star_smul, star_trivial]⟩
  exact Tree.bil_dot.contDiff.comp
    ((hv.contDiff.comp (cd_right.comp contDiff_fst)).prodMk
      (Tree.bil_mulVec.contDiff.comp
        ((ht.contDiff.comp ((contDiff_qmat.comp (cd_sphere b)).comp contDiff_snd)).prodMk
          (cd_left.comp contDiff_fst))))

lemma cd_rot : ContDiff ℝ ∞ fun y => (Reflection.rot (Q y)).map Complex.ofReal := by
  have h : Tree.Lin fun M : Mat 3 3 => M.map Complex.ofReal := by
    constructor
    · intro A B; ext i j : 1; exact Complex.ofReal_add ..
    · intro r A; ext i j : 1; exact Complex.ofReal_mul ..
  exact h.contDiff.comp
    (cm_flat_iff.mp (((S3.cm_rotate.comp S3.cd_inv).comp cd_Q).neg))

lemma cd_tensor (b : Bool) :
    ContDiff ℝ ∞ fun p : Tw × V 3 => tensor p.1 p.2 b := by
  have h := contDiff_pol.comp (cd_left.comp (contDiff_fst (F := V 3)))
  have hr := cd_rot.comp (contDiff_snd (E := Tw))
  cases b
  · exact h
  · exact Tree.bil_matmul.contDiff.comp
      ((Tree.bil_matmul.contDiff.comp ((Tree.lin_transpose.contDiff.comp hr).prodMk h)).prodMk hr)

abbrev P := Tw × ℝ

lemma cd_time : ContDiff ℝ ∞ fun x : V 4 => ((x 0 : ℝ) : ℂ) :=
  Complex.ofRealCLM.contDiff.comp (contDiff_apply ℝ ℝ 0)

lemma cd_amplitude (b : Bool) :
    ContDiff ℝ ∞ fun p : P × V 4 => amplitude b p.1.1 p.2 := by
  unfold amplitude
  apply ContDiff.fun_smul
  · exact (contDiff_const.mul (cd_time.fun_comp contDiff_snd)).cexp
  · exact (cd_tensor b).comp₂ (contDiff_fst (E := P) (F := V 4)).fst
      (contDiff_sp.fun_comp contDiff_snd)

lemma cd_F (b : Bool) : ContDiff ℝ ∞ fun p : P × V 4 => F b p.1.1 p.1.2 p.2 := by
  unfold F
  refine ContDiff.add ?_ (ContDiff.mul ?_ (ContDiff.mul ?_ ?_))
  · exact (Complex.ofRealCLM.contDiff.fun_comp (cd_energy.fun_comp contDiff_fst.fst)).neg
  · exact Complex.ofRealCLM.contDiff.fun_comp contDiff_fst.snd
  · exact (contDiff_const.mul (cd_time.fun_comp contDiff_snd)).cexp
  · exact (cd_dot b).comp₂ (contDiff_fst (E := P) (F := V 4)).fst
      (contDiff_sp.fun_comp contDiff_snd)

lemma specializeZ {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (g : Tw → ℝ → V 4 → E)
    (h : ContDiff ℝ ∞ fun p : P × V 4 => g p.1.1 p.1.2 p.2) (Z : Tw) :
    ContDiff ℝ ∞ fun p : ℝ × V 4 => g Z p.1 p.2 :=
  h.comp₂ ((contDiff_const (c := Z)).prodMk contDiff_fst) contDiff_snd

lemma cd_profile (b : Bool) (Z : Tw) (n : ℝ) :
    ContDiff ℝ ∞ fun p : ℝ × V 4 => profile b Z n p.1 p.2 := by
  unfold profile
  refine (contDiff_const.fun_smul ?_).cexp.fun_smul ?_
  · exact specializeZ (F b) (cd_F b) Z
  · exact specializeZ (fun Z _ => amplitude b Z) (cd_amplitude b) Z

/-! ## Temporal law -/

section

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedSpace ℂ E]
  [IsScalarTower ℝ ℂ E]

def Evol (f : ℝ → ℝ → E) :=
  ∀ s t, ∃ u v, HasDerivAt (fun r => f r t) u s ∧ HasDerivAt (f s) v t ∧
    (s : ℂ) • u = I • v - (3 : ℂ) • f s t

lemma coe_deriv (t : ℝ) : HasDerivAt Complex.ofReal 1 t := by
  have h := Complex.ofRealCLM.hasFDerivAt (x := t) |>.hasDerivAt
  exact h

lemma evol_exp (a b : ℂ) (M : E) : Evol fun s t =>
    Complex.exp (-3 * I * t + (a + s * (Complex.exp (-I * t) * b))) • M := by
  intro s t
  refine ⟨_, _,
    ((((coe_deriv s).mul_const _).const_add _).const_add _).cexp.smul_const M,
    (((coe_deriv t).const_mul _).fun_add
      (((((coe_deriv t).const_mul _).cexp.mul_const _).const_mul _).const_add _)).cexp.smul_const M, ?_⟩
  simp only [smul_smul, ← sub_smul]
  congr 1
  generalize Complex.exp (_ + _) = x
  generalize Complex.exp _ = y
  linear_combination x * (3 + (s:ℂ)*y*b) * Complex.I_sq

omit [IsScalarTower ℝ ℂ E] in
lemma Evol.prod {f g : ℝ → ℝ → E} (h : Evol f) (k : Evol g) :
    Evol fun s t => (f s t, g s t) := by
  intro s t
  obtain ⟨_, _, h₁, h₂, h₃⟩ := h s t
  obtain ⟨_, _, k₁, k₂, k₃⟩ := k s t
  exact ⟨_, _, h₁.prodMk k₁, h₂.prodMk k₂, Prod.ext h₃ k₃⟩

lemma pd_eq {f : ℝ → V 4 → E} (h : ContDiff ℝ ∞ (uncurry f))
    (k : ∀ y, Evol fun s t => f s (tx t y)) (s : ℝ) (x : V 4) :
    s • deriv (fun r => f r x) s = I • pd 0 (f s) x - (3 : ℂ) • f s x := by
  rw [← tx_sp x]
  obtain ⟨u, v, h₁, h₂, h₃⟩ := k (sp x) s (x 0)
  have d : ContDiff ℝ ∞ (f s) := h.comp₂ contDiff_const contDiff_id
  have hv := h₂.unique (hasDerivAt_tx_left (d.differentiable (by decide) _))
  rw [← hv, h₁.deriv]
  exact (IsScalarTower.algebraMap_smul ℂ s u).symm.trans h₃

end

def full (Z : Tw) (n c s : ℝ) (x : V 4) : CM 3 × CM 3 :=
  (c • profile false Z n s x, c • profile true Z n s x)

lemma cd_full (Z : Tw) (n c : ℝ) : ContDiff ℝ ∞ (uncurry (full Z n c)) :=
  ((contDiff_const (c := c)).fun_smul (cd_profile false Z n)).prodMk
    ((contDiff_const (c := c)).fun_smul (cd_profile true Z n))

lemma evol_profile (b : Bool) (Z : Tw) (n c : ℝ) (y : V 3) :
    Evol (fun s t => c • profile b Z n s (tx t y)) := by
  refine Eq.mpr (congrArg Evol ?_) (evol_exp (n * (-rtEnergy Z : ℂ))
    (n * dot b Z y) (c • tensor Z y b))
  funext s t
  rw [profile, F, amplitude, tx_zero, sp_tx, smul_smul (_ : ℂ) (_ : ℂ),
    smul_comm c, ← Complex.exp_add, Complex.real_smul]
  congr 2
  ring

lemma full_deriv (Z : Tw) (n c s : ℝ) (x : V 4) :
    s • deriv (fun r => full Z n c r x) s =
      I • pd 0 (full Z n c s) x - (3 : ℂ) • full Z n c s x :=
  pd_eq (cd_full Z n c)
    (fun y => (evol_profile false Z n c y).prod (evol_profile true Z n c y)) s x

/-! ## Differentiating the profile

Some general bounds for a smooth periodic amplitude times a large
exponential of a smooth periodic phase, uniformly in compact parameters.
-/

section

variable {E B : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup B] [NormedSpace ℝ B]

lemma j_slice {k : ℕ} {g : E → V 4 → B} (h : ContDiff ℝ k (uncurry g)) (p : E) (x : V 4) :
    jnorm k (g p) x ≤ jnorm k (uncurry g) (p, x) := by
  let L := ContinuousLinearMap.inr ℝ E (V 4)
  have hb : ‖L‖ ≤ 1 := L.opNorm_le_bound zero_le_one fun y => by
    change ‖((0:E), y)‖ ≤ _
    rw [Prod.norm_def, norm_zero, one_mul, max_eq_right (norm_nonneg y)]
  have he (y : V 4) : (p, (0:V 4)) + L y = (p, y) :=
    Prod.ext (add_zero p) (zero_add y)
  have h' := h.fun_comp (contDiff_const (c := (p, 0)) |>.add contDiff_id)
  have hi := jnorm_comp_clm (y := x) L h'.contDiffAt
  simp only [id_eq, jnorm_comp_add_left, max_eq_left hb, he, one_pow, one_mul] at hi
  exact hi

def jump : V 4 := tx (2 * π) 0

lemma j_unif (k : ℕ) {g : E → V 4 → B} (h : ContDiff ℝ ∞ (uncurry g))
    (hp : ∀ p, Periodic (g p) jump) {K : Set E} (hK : IsCompact K) :
    ∃ C, 1 ≤ C ∧ ∀ p ∈ K, ∀ x ∈ tube, jnorm k (g p) x ≤ C := by
  have hd := contDiff_infty.mp h k
  have hc := hK.prod ((isCompact_Icc (a := 0) (b := 0 + 2 * π) |>.prod
    (isCompact_closedBall (0:V 3) 1)).image (continuous_fst.tx continuous_snd))
  obtain ⟨C, hC⟩ := hc.bddAbove_image hd.continuous_jnorm.continuousOn
  refine ⟨max 1 C, le_max_left .., fun p hpk x hx => ?_⟩
  have e : Periodic (fun t => jnorm k (g p) (tx t (sp x))) (2 * π) := by
    intro t; dsimp only
    have ht : tx (t + 2 * π) (sp x) = tx t (sp x) + jump := by
      rw [jump, ← tx_add, add_zero]
    rw [ht, ← jnorm_comp_add_right, funext (hp p)]
  obtain ⟨t, ht, he⟩ := e.exists_mem_Ico (by positivity) (x 0) 0
  rw [tx_sp] at he
  rw [he]
  apply (j_slice hd p _).trans
  apply le_max_of_le_right
  refine hC ⟨_, ⟨hpk, ⟨(t, sp x), ⟨Ico_subset_Icc_self ht, ?_⟩, rfl⟩⟩, rfl⟩
  exact mem_closedBall_zero_iff.mpr (disk_bound hx)

lemma j_exp (k : ℕ) (z : ℂ) :
    jnorm k Complex.exp z ≤ jnorm k Complex.exp 0 * Real.exp z.re := by
  let L := ContinuousLinearMap.lsmul ℝ ℂ (Complex.exp z) (E := ℂ)
  have hb : ‖L‖ ≤ Real.exp z.re :=
    L.opNorm_le_bound (by positivity) fun y => by
      change ‖Complex.exp z * y‖ ≤ _
      rw [norm_mul, Complex.norm_exp]
  calc
    _ = jnorm k (fun w => Complex.exp (z + w)) 0 := by rw [jnorm_comp_add_left, add_zero]
    _ = jnorm k (fun w => L (Complex.exp w)) 0 :=
      congrArg (fun g => jnorm k g 0) (funext fun w => Complex.exp_add z w)
    _ ≤ _ := by
      rw [mul_comm]
      exact jnorm_clm_comp_of_le L contDiff_id.cexp.contDiffAt hb

variable [NormedSpace ℂ B] [IsScalarTower ℝ ℂ B]

lemma j_profile (k : ℕ) {g : E → V 4 → ℂ} (hg : ContDiff ℝ ∞ (uncurry g))
    (pg : ∀ p, Periodic (g p) jump) {a : E → V 4 → B} (ha : ContDiff ℝ ∞ (uncurry a))
    (pa : ∀ p, Periodic (a p) jump) {K : Set E} (hK : IsCompact K) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℝ, 1 ≤ n → ∀ p ∈ K, ∀ x ∈ tube,
      jnorm k (fun y => Complex.exp (n • g p y) • a p y) x ≤
        C * n ^ k * Real.exp (n * (g p x).re) := by
  obtain ⟨G, hG, bg⟩ := j_unif k hg pg hK
  obtain ⟨A, hA, ba⟩ := j_unif k ha pa hK
  let C := 2^k * k.factorial * jnorm k Complex.exp 0 * G^k * A
  refine ⟨max 1 C, lt_of_lt_of_le zero_lt_one (le_max_left ..), fun n hn p hp x hx => ?_⟩
  have dg : ContDiffAt ℝ k (g p) x :=
    ((contDiff_infty.mp hg k).comp₂ contDiff_const contDiff_id).contDiffAt
  have da : ContDiffAt ℝ k (a p) x :=
    ((contDiff_infty.mp ha k).comp₂ contDiff_const contDiff_id).contDiffAt
  let f := n • g p
  have df : ContDiffAt ℝ k f x := contDiffAt_const.smul dg
  have hn0 := zero_le_one.trans hn
  have hf : max 1 (jnorm k f x) ≤ n * G := by
    refine max_le (one_le_mul_of_one_le_of_one_le hn hG) ?_
    rw [show f = n • g p from rfl, jnorm_const_smul n dg, Real.norm_of_nonneg hn0]
    exact mul_le_mul_of_nonneg_left (bg _ hp _ hx) hn0
  have he := j_exp k (f x)
  have hre : (f x).re = n * (g p x).re := by simp [f, Complex.real_smul]
  rw [hre] at he
  have hi := jnorm_comp (g := Complex.exp) contDiff_id.cexp.contDiffAt df
  apply (jnorm_bilinear_of_le_one (ContinuousLinearMap.lsmul ℝ ℂ)
    ContinuousLinearMap.opNorm_lsmul_le df.cexp da).trans
  apply (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hi (by positivity))
    (jnorm_nonneg ..)).trans
  calc
    _ ≤ 2^k * (k.factorial * (jnorm k Complex.exp 0 * Real.exp (n * (g p x).re)) *
        (n * G)^k) * A := by
      have h0 := jnorm_nonneg k Complex.exp (f x)
      have ha0 := jnorm_nonneg k (a p) x
      have h1 := jnorm_nonneg k Complex.exp 0
      gcongr
      exact ba _ hp _ hx
    _ = C * n^k * Real.exp (n * (g p x).re) := by rw [mul_pow]; dsimp [C]; rarith
    _ ≤ _ := by gcongr; exact le_max_right ..

end

lemma F_periodic (b : Bool) (Z : Tw) (s : ℝ) : Periodic (F b Z s) jump := by
  intro x
  rw [F, F, jump, Pi.add_apply, tx_zero, sp_add, sp_tx, add_zero]
  push_cast
  rw [mul_add, Complex.exp_add,
    show -I * (2 * π) = -(2 * π * I) by ring,
    Complex.exp_neg, Complex.exp_two_pi_mul_I, inv_one, mul_one]

lemma amplitude_periodic (b : Bool) (Z : Tw) : Periodic (amplitude b Z) jump := by
  intro x
  rw [amplitude, amplitude, jump, Pi.add_apply, tx_zero, sp_add, sp_tx, add_zero]
  push_cast
  rw [mul_add, Complex.exp_add,
    show -3 * I * (2 * π) = ((3:ℕ):ℂ) * (-(2 * π * I)) by push_cast; ring,
    Complex.exp_nat_mul, Complex.exp_neg, Complex.exp_two_pi_mul_I, inv_one, one_pow, mul_one]

lemma profile_bound (b : Bool) (A : Arc) (k : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℝ, 1 ≤ n → ∀ r ∈ Icc (0 : ℝ) 1, ∀ s ∈ Icc (0 : ℝ) 1, ∀ x ∈ tube,
      jnorm k (profile b (A.point r) n s) x ≤ C * n ^ k * Real.exp (n * (F b (A.point r) s x).re) := by
  have hk : IsCompact ((A.point '' Icc 0 1) ×ˢ Icc (0:ℝ) 1) :=
    (isCompact_Icc.image A.cd.continuous).prod isCompact_Icc
  obtain ⟨C, hC, h⟩ := j_profile k (g := fun p : P => F b p.1 p.2) (cd_F b)
    (fun _ => F_periodic _ _ _) (a := fun p => amplitude b p.1) (cd_amplitude b)
    (fun _ => amplitude_periodic _ _) hk
  exact ⟨C, hC, fun n hn r hr s hs x hx => h n hn (A.point r, s) ⟨mem_image_of_mem _ hr, hs⟩ x hx⟩

/-! ## Absorbing powers of the weight

For valid Z we have -Re F = E gap, where E is its energy and the gap controls
both 1-s and squared distance from the exact ray. -/

def gap (p q : S3) (s : ℝ) : ℝ := 1 - s * (p.1 ⬝ᵥ q.1)

lemma gap_bounds (p q : S3) {s : ℝ} (hs : s ∈ Icc (0:ℝ) 1) :
    1 - s ≤ gap p q s ∧ rad (q.1 - p.1)^2 ≤ 4 * gap p q s := by
  have hm : rad (q.1 - p.1)^2 = 2 - 2 * (p.1 ⬝ᵥ q.1) := by
    rw [rad_sq, sub_dotProduct, dotProduct_sub, dotProduct_sub, p.2, q.2,
      dotProduct_comm q.1]; rarith
  have hp := sq_nonneg (rad (q.1 + p.1))
  rw [rad_sq, add_dotProduct, dotProduct_add, dotProduct_add, p.2, q.2,
    dotProduct_comm q.1] at hp
  have hk : 0 ≤ 1 - (p.1 ⬝ᵥ q.1) := by rarith [hm, sq_nonneg (rad (q.1 - p.1))]
  unfold gap
  constructor
  · rarith [mul_nonneg hs.1 hk]
  · -- 1/2(1+PQ)*(1-s) + 1/2 s (1-PQ)
    rarith [hm, mul_nonneg (sub_nonneg.mpr hs.2) hp, mul_nonneg hs.1 hk]

lemma real_F [RaysAPI] (b : Bool) {Z : Tw} (h : Valid Z) (s : ℝ) (x : V 4) :
    (F b Z s x).re = -(rtEnergy Z * gap (ray Z (x 0)).1 (sphere b (sp x)) s) := by
  rw [F, dot, (h.onRay _).beam_coord, gap, Complex.add_re, Complex.neg_re, Complex.ofReal_re,
    Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im]
  dsimp only
  rarith

local notation "σ" => (0.49995 : ℝ)

lemma fold_sphere (b : Bool) {x : V 3} (hx : x ∈ disk) : fold (sphere b x) = x := by
  cases b
  · exact fold_Q hx
  · exact (fold_mirror _).trans (fold_Q hx)

lemma weight_nonneg (W : Tw) {n s : ℝ} (hn : 0 ≤ n) (hs : s ≤ 1) (x : V 4) :
    0 ≤ weight W n s x := by
  have := sub_nonneg.mpr hs
  unfold weight
  positivity

lemma weight_gap (b : Bool) {n s : ℝ} (hn : 1 ≤ n) (hs : s ∈ Icc (0:ℝ) 1)
    {x : V 4} (hx : x ∈ tube) {Z W : Tw} {D : ℝ}
    (hw : n ^ σ * ‖path Z (x 0) - path W (x 0)‖ ≤ D) :
    weight W n s x ≤ 2 + D + 5 * n * gap (ray Z (x 0)).1 (sphere b (sp x)) s := by
  let p := (ray Z (x 0)).1
  let q := sphere b (sp x)
  let d := rad (q.1 - p.1)
  have hn0 := zero_le_one.trans hn
  have hb : ‖sp x - path Z (x 0)‖ ≤ 2 * d := by
    calc
      _ = ‖fold q - fold p‖ := by rw [show fold q = _ from fold_sphere b hx]; rfl
      _ ≤ _ := (fold_bound ..).trans (by gcongr; exact norm_le_rad _)
  have hc : n ^ σ * ‖sp x - path Z (x 0)‖ ≤ 1 + n * d ^ 2 := by
    calc
      _ ≤ √n * (2 * d) := by
        rw [Real.sqrt_eq_rpow]
        gcongr
        norm_num
      _ ≤ 1 + √n ^ 2 * d ^ 2 := by rarith [sq_nonneg (√n * d - 1)]
      _ = _ := by rw [Real.sq_sqrt hn0]
  have hd := mul_le_mul_of_nonneg_left (norm_sub_le_norm_sub_add_norm_sub (sp x)
    (path Z (x 0)) (path W (x 0))) (Real.rpow_nonneg hn0 σ)
  obtain ⟨h₁, h₂⟩ := gap_bounds p q hs
  unfold weight
  change _ ≤ _ + 5 * n * gap p q s
  change d ^ 2 ≤ _ at h₂
  rarith [hc, hw, hd, mul_le_mul_of_nonneg_left h₁ hn0, mul_le_mul_of_nonneg_left h₂ hn0]

lemma absorb (N : ℕ) {w z e D E : ℝ} (hw : 0 ≤ w) (hz : 0 ≤ z)
    (hD : 0 ≤ D) (hE : 0 < E) (he : E ≤ e) (h : w ≤ 2 + D + 5 * z) :
    Real.exp (-(e * z)) * w ^ N ≤
      (2 + D + 5 / E) ^ N * N.factorial * Real.exp 1 := by
  let C := 2 + D + 5 / E
  have hc : 0 ≤ C := by unfold C; positivity
  have hz' := mul_nonneg (hE.le.trans he) hz
  have hk : w ≤ C * (1 + e * z) := by
    rw [mul_add, mul_one]
    apply h.trans
    refine add_le_add (le_add_of_nonneg_right (by positivity)) ?_
    calc
      _ = (5 / E) * (E * z) := by rw [← mul_assoc, div_mul_cancel₀ _ hE.ne']
      _ ≤ _ := by
        gcongr
        exact le_add_of_nonneg_left (by positivity)
  have hb := Real.pow_div_factorial_le_exp (1 + e * z) (by positivity) N
  rw [div_le_iff₀ (by positivity)] at hb
  calc
    _ ≤ Real.exp (-(e * z)) * (C * (1 + e * z)) ^ N := by gcongr
    _ ≤ Real.exp (-(e * z)) * (C ^ N * (Real.exp (1 + e * z) * N.factorial)) := by
      rw [mul_pow]
      gcongr
    _ = C ^ N * N.factorial * (Real.exp (1 + e * z) * Real.exp (-(e * z))) := by ring
    _ = _ := by rw [← Real.exp_add, add_neg_cancel_right]

structure Fits (n r : ℝ) : Prop where
  hn : 1 ≤ n
  hr : r ∈ Icc (0:ℝ) 1
  tight : n ^ σ * r ≤ 1

section

variable [RaysAPI]

lemma absorbed (b : Bool) (A : Arc) (N : ℕ) :
    ∃ B : ℝ, 0 < B ∧ ∀ n r : ℝ, Fits n r → ∀ s ∈ Icc (0:ℝ) 1, ∀ x ∈ tube,
      Real.exp (n * (F b (A.point r) s x).re) * weight (A.point 0) n s x ^ N ≤ B := by
  obtain ⟨D, hD, hd⟩ := near_path A
  obtain ⟨r₀, -, he⟩ := isCompact_Icc.exists_isMinOn
    (nonempty_Icc.mpr (show (0:ℝ) ≤ 1 from zero_le_one))
    (cd_energy.comp A.cd).continuous.continuousOn
  have he0 := (A.valid r₀).energy_pos
  refine ⟨(2 + D + 5 / rtEnergy (A.point r₀)) ^ N * N.factorial * Real.exp 1,
    by positivity, fun n r h s hs x hx => ?_⟩
  have hn := zero_le_one.trans h.hn
  rw [real_F b (A.valid _), mul_neg, mul_left_comm n]
  refine absorb N (weight_nonneg _ hn hs.2 _) (mul_nonneg hn
    ((sub_nonneg.mpr hs.2).trans (gap_bounds _ _ hs).1)) hD he0 (he h.hr) ?_
  rw [← mul_assoc 5]
  apply weight_gap b h.hn hs hx
  apply (mul_le_mul_of_nonneg_left (hd _ h.hr _) (Real.rpow_nonneg hn _)).trans
  rw [mul_left_comm]
  exact mul_le_of_le_one_right hD h.tight

lemma profile_weighted (b : Bool) (A : Arc) (k N : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ n r : ℝ, Fits n r → ∀ s ∈ Icc (0:ℝ) 1, ∀ x ∈ tube,
      jnorm k (profile b (A.point r) n s) x * weight (A.point 0) n s x ^ N ≤ C * n ^ k := by
  obtain ⟨B, hB, hb⟩ := absorbed b A N
  obtain ⟨C, hC, hc⟩ := profile_bound b A k
  refine ⟨C * B, by positivity, fun n r h s hs x hx => ?_⟩
  have hn := zero_le_one.trans h.hn
  apply (mul_le_mul_of_nonneg_right (hc n h.hn _ h.hr _ hs _ hx)
    (pow_nonneg (weight_nonneg _ hn hs.2 _) N)).trans
  rw [mul_assoc, mul_right_comm C B]
  exact mul_le_mul_of_nonneg_left (hb n r h s hs x hx) (by positivity)

omit [RaysAPI] in
lemma pair_jet {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : Bool → ℝ → V 4 → E) (hf : ∀ b, ContDiff ℝ ∞ (uncurry (f b)))
    (k : ℕ) (c s : ℝ) (x : V 4) :
    jnorm k (fun y => (c • f false s y, c • f true s y)) x =
      ‖c‖ * max (jnorm k (f false s) x) (jnorm k (f true s) x) := by
  have h (b : Bool) : ContDiffAt ℝ k (f b s) x :=
    (contDiff_infty.mp ((hf b).comp₂ (contDiff_const (c := s)) contDiff_id) k).contDiffAt
  rw [← jnorm_prodMk (h false) (h true)]
  refine Eq.trans ?_ (jnorm_const_smul c ((h false).prodMk (h true)))
  exact congrArg (fun g => jnorm k g x) (funext fun _ => rfl)

lemma full_bound (A : Arc) (k N : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ n r : ℝ, Fits n r → ∀ c, ∀ s ∈ Icc (0:ℝ) 1, ∀ x ∈ tube,
      jnorm k (full (A.point r) n c s) x * weight (A.point 0) n s x ^ N ≤ ‖c‖ * (C * n ^ k) := by
  obtain ⟨C, hC, hc⟩ := profile_weighted false A k N
  obtain ⟨D, hD, hd⟩ := profile_weighted true A k N
  refine ⟨max C D, by positivity, fun n r h c s hs x hx => ?_⟩
  unfold full
  rw [pair_jet (fun b => profile b (A.point r) n) (fun b => cd_profile b _ _), mul_assoc]
  have hn := zero_le_one.trans h.hn
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  rcases le_total (jnorm k (profile false (A.point r) n s) x)
    (jnorm k (profile true (A.point r) n s) x) with hi|hi
  · rw [max_eq_right hi]
    exact (hd n r h s hs x hx).trans
      (mul_le_mul_of_nonneg_right (le_max_right ..) (by positivity))
  · rw [max_eq_left hi]
    exact (hc n r h s hs x hx).trans
      (mul_le_mul_of_nonneg_right (le_max_left ..) (by positivity))

end

/-! ## Launching the contracted state

Here L is the actual label. We vary the W parameter of the beam but keep
fixed both the Gaussian prefactor of the raw coherent and the normalization
at s = 1 after projection. -/

def normFactor (L : Tw) : ℝ := (Tree.Packet.weight L.1 L.2)⁻¹

def prefactor (L : Tw) : ℂ := (π : ℂ)⁻¹ * Complex.exp (-rtEnergy L)

def raw (L : Tw) (s : ℝ) : GravOsc :=
  prefactor L • Grav.beam (Grav.labelV L) ((s:ℂ) • Grav.labelW L)

def launch (L : Tw) (s : ℝ) : GravOsc := normFactor L • Grav.proj (raw L s)

def coeff (L : Tw) (n : ℝ) : ℝ := normFactor L * (8 * π) * n^2

lemma launch_one [OscAPI] (L : Tw) : launch L 1 = Tree.coherent L.1 L.2 := by
  have h : raw L 1 = Grav.coherent L.1 L.2 := by
    rw [Grav.coherent_label, raw, Complex.ofReal_one, one_smul, prefactor,
      Prod.mk.eta, pairing_prod, pairing_pi, pairing_pi, rtEnergy]
    push_cast
    rw [← add_div, neg_div]
  rw [launch, h]; rfl

lemma raw_rapid [SchAPI] [OscAPI] (L : Tw) (s : ℝ) : Rapid (raw L s) :=
  (Grav.rapid_beam ..).smul _

lemma launch_state [SchAPI] [OscAPI] (L : Tw) (s : ℝ) : Grav.State (launch L s) :=
  (Grav.state_proj (raw_rapid ..)).smul _

lemma launch_graviton [SchAPI] [OscAPI] [TT.Theory] (L : Tw) (s : ℝ) :
    graviton (launch L s) =
      (normFactor L : ℂ) • (prefactor L •
        Grav.beamField (Grav.labelV L) ((s:ℂ) • Grav.labelW L)) := by
  rw [launch, ← Complex.coe_smul,
    TT.Theory.graviton_smul _ (Grav.state_proj (raw_rapid ..)).rapid,
    TT.Theory.graviton_proj (raw_rapid ..),
    raw, TT.Theory.graviton_smul _ (Grav.rapid_beam ..), TT.Theory.graviton_beam]

lemma beam_formula (L : Tw) (s : ℝ) (b : Bool) (x : V 4) :
    prefactor L • Grav.beamField (Grav.labelV L) ((s:ℂ) • Grav.labelW L)
        (x 0, sphere b (sp x)) =
      ((8 * π : ℂ) * Complex.exp (F b L s x) * Complex.exp (-3 * I * x 0)) •
        pol (Delay.left L) := by
  unfold Grav.beamField
  rw [mulVec_smul]
  change prefactor L •
    ((8 * π ^ 2 * Complex.exp (-3 * I * x 0 + Complex.exp (-I * x 0) *
      (star ((s:ℂ) • Delay.right L) ⬝ᵥ ((qmat (sphere b (sp x)).1)ᴴ *ᵥ Delay.left L)))) •
        pol (Delay.left L)) = _
  rw [star_smul, Complex.star_def, Complex.conj_ofReal, smul_dotProduct, smul_eq_mul,
    smul_smul, prefactor, F, dot]
  congr 1
  rw [mul_left_comm (Complex.exp (-I * x 0)) s, Complex.exp_add, Complex.exp_add]
  have hp : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  field_simp

lemma left_scale (d : ℝ) (Z : Tw) : Delay.left (d • Z) = (d:ℂ) • Delay.left Z := by
  simp only [Delay.left, Prod.smul_fst, Prod.smul_snd, asSpin_smul]
  rw [← Complex.coe_smul, ← Complex.coe_smul, smul_comm I, ← smul_add,
    smul_comm _ (d:ℂ), mulVec_smul]

lemma right_scale (d : ℝ) (Z : Tw) : Delay.right (d • Z) = (d:ℂ) • Delay.right Z := by
  simp only [Delay.right, Prod.smul_fst, Prod.smul_snd, asSpin_smul]
  rw [← Complex.coe_smul, ← Complex.coe_smul, smul_comm I, ← smul_sub,
    smul_comm _ (d:ℂ), mulVec_smul]

lemma F_scale (d : ℝ) (Z : Tw) (s : ℝ) (b : Bool) (x : V 4) :
    F b (d • Z) s x = d ^ 2 • F b Z s x := by
  have h : rtEnergy (d • Z) = d ^ 2 * rtEnergy Z := by
    simp only [rtEnergy, Prod.smul_fst, Prod.smul_snd, smul_dotProduct,
      dotProduct_smul, smul_eq_mul]
    ring
  rw [F, F, h, dot, dot, left_scale, right_scale, star_smul, mulVec_smul,
    Complex.star_def, Complex.conj_ofReal, smul_dotProduct, dotProduct_smul,
    smul_eq_mul, smul_eq_mul, Complex.real_smul]
  push_cast
  ring

lemma launch_eval [SchAPI] [OscAPI] [TT.Theory] (d : ℝ) (Z : Tw) (s : ℝ) (b : Bool) (x : V 4) :
    graviton (launch (d • Z) s) (x 0, sphere b (sp x)) =
      (coeff (d • Z) (d ^ 2) : ℂ) • Complex.exp (d ^ 2 • F b Z s x) •
        Complex.exp (-3 * I * x 0) • pol (Delay.left Z) := by
  rw [launch_graviton, Pi.smul_apply, Pi.smul_apply, beam_formula, left_scale, pol_smul,
    F_scale]
  simp only [smul_smul]
  congr 1
  rw [coeff]
  push_cast
  ring

lemma mirror_smul (q : S3) (a : ℂ) (M : CM 3) :
    TT.mirrorPoint q (a • M) = a • TT.mirrorPoint q M := by
  simp only [TT.mirrorPoint, Matrix.mul_smul, Matrix.smul_mul]

lemma launch_pair [SchAPI] [OscAPI] [TT.Theory] (d : ℝ) (Z : Tw) (s : ℝ) :
    pair (launch (d • Z) s) = full Z (d ^ 2) (coeff (d • Z) (d ^ 2)) s := by
  funext x
  rw [pair, ESU.stereo_symm]
  change (graviton _ (x 0, sphere false (sp x)),
      TT.mirrorPoint (Q (sp x)) (graviton _ (x 0, sphere true (sp x)))) = _
  rw [launch_eval, launch_eval, mirror_smul, mirror_smul, mirror_smul,
    Complex.coe_smul, Complex.coe_smul]
  rfl

/-! ## The two scales -/

lemma n_eq (p m : ℕ) : n p m = ((m:ℝ)^p)^2 := by
  rw [n, mul_comm, pow_mul]

lemma n_ge (p : ℕ) {m : ℕ} (hm : 1 ≤ m) : 1 ≤ n p m := one_le_pow₀ (by exact_mod_cast hm)

lemma coeff_bound {p : ℕ} {a : V 4} {v : ℕ → V 4} (h : Tree.Packet.Normalized p a v) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ m : ℕ in atTop,
      ‖coeff ((m:ℝ) • a, v m) (n p m)‖ ≤ C * n p m ^ (2.25:ℝ) := by
  obtain ⟨C, hC, hc⟩ := h.bound
  refine ⟨C * (8 * π), by positivity, ?_⟩
  filter_upwards [hc, h.pos, eventually_ge_atTop 1] with m hb hp hm
  have hn := zero_lt_one.trans_le (n_ge p hm)
  have hw : √((m:ℝ)^p) = n p m ^ (1/4:ℝ) := by
    rw [Real.sqrt_eq_rpow, n_eq, ← Real.rpow_natCast_mul (show 0 ≤ (m:ℝ)^p by positivity)]
    norm_num
  simp only [coeff, normFactor]
  rw [Real.norm_of_nonneg (by positivity)]
  calc
    _ ≤ C * √((m:ℝ)^p) * (8 * π) * n p m ^ 2 := by gcongr
    _ = _ := by
      rw [hw, show (2.25:ℝ) = 1/4 + 2 by norm_num, Real.rpow_add hn, Real.rpow_two]
      ring

lemma contracts_arc [SchAPI] [OscAPI] [TT.Theory] [RaysAPI]
    {p : ℕ} {a : V 4} {v : ℕ → V 4} (h : Tree.Packet.Normalized p a v)
    (A : Arc) (r : ℕ → ℝ) (hr : ∀ m, 1 ≤ m → Fits (n p m) (r m))
    (hL : ∀ m : ℕ, ((m:ℝ) • a, v m) = (m:ℝ)^p • A.point (r m))
    {Z : Tw} (hZ : path Z = path (A.point 0)) :
    Contracts (fun m => Tree.coherent ((m:ℝ) • a) (v m)) Z p := by
  let L (m : ℕ) := ((m:ℝ) • a, v m)
  have e (m : ℕ) (s : ℝ) :
      pair (launch (L m) s) = full (A.point (r m)) (n p m) (coeff (L m) (n p m)) s := by
    unfold L; rw [hL m, n_eq, launch_pair]
  refine ⟨fun m => launch (L m), fun m => launch_one (L m), fun m => launch_state (L m),
    fun m => ?_, fun m s x => ?_, fun k N => ?_⟩
  · simp only [e]
    exact cd_full ..
  · simp only [e]
    exact full_deriv ..
  · obtain ⟨B, hB, hb⟩ := coeff_bound h
    obtain ⟨C, hC, hc⟩ := full_bound A k N
    refine ⟨B * C, by positivity, ?_⟩
    filter_upwards [hb, eventually_ge_atTop 1] with m hm hm' s hs x hx
    rw [e, show weight Z = weight (A.point 0) by funext n s x; rw [weight, weight, hZ]]
    apply (hc _ _ (hr m hm') _ s hs x hx).trans
    have hn := zero_lt_one.trans_le (n_ge p hm')
    rw [Real.rpow_add hn, Real.rpow_natCast]
    apply (mul_le_mul_of_nonneg_right hm (show 0 ≤ C * n p m ^ k by positivity)).trans
    exact le_of_eq (by ring)

lemma fits_high {p m : ℕ} (hp : 100000 ≤ p) (hm : 1 ≤ m) :
    Fits (n p m) ((m:ℝ) / m^p) := by
  have h : 1 ≤ (m:ℝ) := by exact_mod_cast hm
  have h0 := zero_lt_one.trans_le h
  have h1 : (m:ℝ) ≤ m^p := le_self_pow₀ h (by omega)
  refine ⟨n_ge _ hm, ⟨by positivity, (div_le_one (by positivity)).mpr h1⟩, ?_⟩
  rw [← mul_div_assoc, div_le_one (by positivity)]
  rw [n, ← Real.rpow_natCast_mul h0.le, ← Real.rpow_add_one h0.ne', ← Real.rpow_natCast]
  apply Real.rpow_le_rpow_of_exponent_le h
  push_cast
  have hp' : 100000 ≤ (p:ℝ) := by exact_mod_cast hp
  norm_num
  linarith only [hp']

lemma valid_high {a ξ : V 4} (hh : Tree.Horizontal a ξ) (h : Tree.rad ξ ≠ 0) (r : ℝ) :
    Valid (r • a, ξ) := by
  refine ⟨?_, fun he => Tree.ne_zero_of_rad h (congrArg Prod.snd he)⟩
  simp only [horizontal]
  rw [Matrix.star_dotProduct, asSpin_smul, ← Complex.coe_smul, dotProduct_smul,
    hh.dot_spin, smul_eq_mul, ← Complex.ofReal_mul, Complex.star_def, Complex.conj_ofReal,
    Complex.ofReal_im]

lemma reg_mirror {a : V 4} (h : Tree.rad a ≠ 0) (s : Bool) : Tree.rad (Tree.mirror s a) ≠ 0 := by
  cases s
  · exact h
  · rw [Tree.rad_mirror_true]
    exact neg_ne_zero.mpr h

lemma path_mirror [RaysAPI] {a b : V 4} (h : Valid (a, b)) (s : Bool) :
    path (a, b) = path (Tree.mirror s a, Tree.mirror s b) := by
  cases s
  · rfl
  · exact (path_flip h).symm

variable [RaysAPI] [SchAPI] [OscAPI] [TT.Theory]

theorem contracts_low {b : V 4} (h : Tree.rad b ≠ 0) (s : Bool) :
    Contracts (Tree.low (Tree.mirror s b)) (b, 0) 1 := by
  have hm := reg_mirror h s
  let A : Arc := ⟨fun _ => (Tree.mirror s b, 0), contDiff_const,
    fun _ => valid_left (Tree.ne_zero_of_rad hm)⟩
  refine contracts_arc (Tree.Packet.normalized_low hm) A (fun _ => 0)
    (fun m k => ⟨n_ge _ k, left_mem_Icc.mpr zero_le_one, by simp⟩) ?_ ?_
  · intro m
    simp [A]
  · rw [path_mirror (valid_left (Tree.ne_zero_of_rad h)) s, (Tree.lin_mirror s).map_zero]

theorem contracts_high {a ξ : V 4} {p : ℕ}
    (hp : 100000 ≤ p) (hh : Tree.Horizontal a ξ) (h : Tree.rad ξ ≠ 0) (s : Bool) :
    Contracts (Tree.high (Tree.mirror s a) (Tree.mirror s ξ) p) (0, ξ) p := by
  have hm := reg_mirror h s
  let A : Arc := ⟨fun r => (r • Tree.mirror s a, Tree.mirror s ξ),
    (contDiff_id.fun_smul contDiff_const).prodMk contDiff_const, valid_high (hh.mirror s) hm⟩
  refine contracts_arc (Tree.Packet.normalized_high (p := p) (by omega) (hh.mirror s) hm)
    A (fun m => (m:ℝ) / m ^ p) (fun _ => fits_high hp) ?_ ?_
  · intro m
    dsimp only [A]
    rw [Prod.smul_mk, smul_smul]
    by_cases k : m = 0
    · simp [k]
    rw [mul_div_cancel₀ _ (by positivity)]
  · dsimp only [A]
    rw [zero_smul, path_mirror (valid_right (Tree.ne_zero_of_rad h)) s,
      (Tree.lin_mirror s).map_zero]

end Probe
end

theorem makeProbeAPI [Delay.RaysAPI] [SchAPI] [OscAPI] [TT.Theory] : ProbeAPI where
  path_add_pi := Probe.path_add_pi
  path_disk := Probe.path_disk
  path_sep := Probe.path_sep
  contracts_low := Probe.contracts_low
  contracts_high := Probe.contracts_high

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Diamond.makeProbeAPI

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Diamond
