module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Gear.Thermal
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.WJ.LC.WaveTransportAPI

import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManODEBanach
import Mathlib.Analysis.ODE.Gronwall
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManCoordsIterated

/-!
# Safe prolongation

Commute a spacetime derivative into the wave-system slots. The resulting
system should retain negative thermal rate up to a loss ν. Critical:
the rate controls the **whole** evolution, not just constrained data.
Thus we add curl constraints producing a large scalar damping modulo the
null line. In the thermal transport for a new slot this leaves a rank one
feedback; we solve it explicitly, exploiting the evolution of the frequency
covector spanning that line.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Laser.Next.Slot

set_option autoImplicit false
set_option genInjectivity false
set_option genSizeOf false

@[expose] public section

noncomputable section

open SmoothBranching.Extensions Micro.Extensions
open scoped VacuumCollapse.Extensions.Matrix

open _root_.Set _root_.Filter Bichar Gear WJ
open scoped Topology _root_.ContDiff _root_.Matrix Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise

sb_fix_matrix
open scoped FastInstances.Normed

variable {s t ν c d : ℝ}

/-! ## Rank one feedback -/

section

open Real
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

private lemma forcing_bd {f f' : ℝ → E} (hst : s ≤ t) (hν : 0 < ν) (hd : 0 ≤ d)
    (h : ∀ u ∈ Icc s t, HasDerivWithinAt f (f' u) (Icc s t) u)
    (hs : f s = 0) (bd : ∀ u ∈ Icc s t, ‖f' u‖ ≤ d * exp (ν * (t - u))) :
    ‖f t‖ ≤ d / ν * exp (ν * (t - s)) := by
  have cmp (u : ℝ) : HasDerivAt
      (fun x => d / ν * exp (ν * (t - s)) - d / ν * exp (ν * (t - x)))
      (d * exp (ν * (t - u))) u := by
    convert! ((((hasDerivAt_id' u).const_sub t).const_mul ν).exp.const_mul (d / ν)).const_sub _
      using 1
    field_simp
  exact le_trans (image_norm_le_of_norm_deriv_right_le_deriv_boundary
    (fun _ hu => (h _ hu).continuousWithinAt)
    (fun _ hu => (h _ (Ico_subset_Icc_self hu)).mono_of_mem_nhdsWithin
      (Icc_mem_nhdsGE_of_mem hu))
    (by simp [hs]) cmp (fun _ hu => bd _ (Ico_subset_Icc_self hu)) ⟨hst, le_rfl⟩)
    (sub_le_self _ (by positivity))

variable {H : ℝ → E →L[ℝ] E} {z : E} [CompleteSpace E]

private lemma damped (hst : s ≤ t) (hz : ‖z‖ ≤ 1)
    (hH : ContinuousOn H (Icc s t)) (bd : ∀ u ∈ Icc s t, ‖H u‖ ≤ c) :
    ∃ w : ℝ → E, w s = z ∧
      (∀ u ∈ Icc s t, HasDerivWithinAt w (H u (w u) - c • w u) (Icc s t) u) ∧
      ∀ u ∈ Icc s t, ‖w u‖ ≤ 1 := by
  obtain ⟨w, ws, hw⟩ := exists_homogeneous_ode isPreconnected_Icc hH ⟨le_rfl, hst⟩ z
  refine ⟨fun u => exp (-(c * (u - s))) • w u, by simp [ws], ?_, ?_⟩
  · intro u hu
    convert! (((hasDerivWithinAt_id _ _).sub_const s).const_mul c).neg.exp.smul (hw u hu)
      using 1
    simp only [map_smul, Pi.neg_apply, id_eq]
    module
  · intro u hu
    have cmp := norm_le_gronwallBound_of_norm_deriv_right_le (K := c) (ε := 0)
      (fun _ hv => (hw _ hv).continuousWithinAt)
      (fun _ hv => (hw _ (Ico_subset_Icc_self hv)).mono_of_mem_nhdsWithin
        (Icc_mem_nhdsGE_of_mem hv)) (ws ▸ hz) (by
          intro v hv
          rw [add_zero]
          exact (H v).le_of_opNorm_le (bd _ (Ico_subset_Icc_self hv)) _) u hu
    rw [gronwallBound_ε0, one_mul] at cmp
    rwa [norm_smul, Real.norm_of_nonneg (exp_pos _).le, exp_neg,
      inv_mul_le_iff₀ (exp_pos _), mul_one]

private lemma feedback {k : ℝ → E} {T : ℝ → E →L[ℝ] ℝ}
    (hst : s ≤ t) (hz : ‖z‖ ≤ 1) (hν : 0 < ν) (hc : 0 ≤ c) (hd : 0 ≤ d)
    (hH : ContinuousOn H (Icc s t)) (bd : ∀ u ∈ Icc s t, ‖H u‖ ≤ c)
    (hk : ∀ u ∈ Icc s t, HasDerivWithinAt k (H u (k u)) (Icc s t) u)
    (hT : ContinuousOn T (Icc s t)) (unit : ∀ u ∈ Icc s t, T u (k u) = 1)
    (mild : ∀ u ∈ Icc s t, ‖T u‖ * ‖k t‖ ≤ d * exp (ν * (t - u))) :
    ∃ v : ℝ → E, v s = z ∧
      (∀ u ∈ Icc s t, HasDerivWithinAt v
        (H u (v u) - c • (v u - T u (v u) • k u)) (Icc s t) u) ∧
      ‖v t‖ ≤ (1 + c * d / ν) * exp (ν * (t - s)) := by
  obtain ⟨w, ws, hw, bw⟩ := damped hst hz hH bd
  obtain ⟨y, ys, hy⟩ := exists_linear_ode isPreconnected_Icc (A := fun _ => 0)
    continuousOn_const (continuousOn_const (c := c) |>.mul
      (hT.clm_apply (fun _ hu => (hw _ hu).continuousWithinAt))) ⟨le_rfl, hst⟩ 0
  simp only [zero_apply, zero_add, Pi.mul_apply] at hy
  refine ⟨fun u => w u + y u • k u, by simp [ys, ws], ?_, ?_⟩
  · intro u hu
    convert! (hw u hu).add ((hy u hu).smul (hk u hu)) using 1
    simp only [map_add, map_smul, unit u hu, smul_eq_mul]
    module
  · rw [add_mul, one_mul]
    refine (norm_add_le _ _).trans (add_le_add
      ((bw t ⟨hst, le_rfl⟩).trans (one_le_exp (mul_nonneg hν.le (sub_nonneg.mpr hst)))) ?_)
    refine forcing_bd hst hν (mul_nonneg hc hd) (fun u hu => (hy u hu).smul_const (k t))
      (by simp [ys]) ?_
    intro u hu
    rw [norm_smul, norm_mul, Real.norm_of_nonneg hc, mul_assoc, mul_assoc]
    exact mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_right
      ((T u).unit_le_opNorm _ (bw u hu)) (norm_nonneg _)).trans (mild _ hu)) hc

end

/-! ## Frequency evolution -/

variable {I : Type}

section

variable (a : Mat 4 4) (da : Fin 4 → Mat 4 4) (k : V 4)

/-- New-slot generator before damping. -/
def H : V 4 →L[ℝ] V 4 := LinearMap.toContinuousLinearMap {
  toFun x i := -bil (da i) k x / (2 * (a *ᵥ k) 0)
  map_add' x y := by
    funext i; simp only [bil_add_right, Pi.add_apply]; ring
  map_smul' r x := by
    funext i; simp only [bil_smul_right, Pi.smul_apply, RingHom.id_apply, smul_eq_mul]; ring
}

/-- Normalized clock row. -/
def T : V 4 →L[ℝ] ℝ := LinearMap.toContinuousLinearMap {
  toFun x := (a *ᵥ x) 0 / (a *ᵥ k) 0
  map_add' x y := by rw [Matrix.mulVec_add, Pi.add_apply, add_div]
  map_smul' r x := by
    rw [Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul, mul_div_assoc]
    rfl
}

lemma H_eq (x : V 4) (i) :
    H a da k x i = -bil (da i) k x / (2 * (a *ᵥ k) 0) := rfl
lemma T_eq (x : V 4) :
    T a k x = (a *ᵥ x) 0 / (a *ᵥ k) 0 := rfl

lemma H_scale {r : ℝ} (hr : r ≠ 0) : H a da (r • k) = H a da k := by
  ext x i
  rw [H_eq, H_eq, bil_smul_left, Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul,
    ← mul_neg, mul_left_comm 2, mul_div_mul_left _ _ hr]

lemma T_scale (r : ℝ) : T a (r • k) = r⁻¹ • T a k := by
  ext x
  rw [smul_apply, T_eq, T_eq, Matrix.mulVec_smul, Pi.smul_apply]
  simp only [smul_eq_mul, div_eq_mul_inv, mul_inv]
  ring

end

def slope (l : V 4 → LC I ℝ) (x : V 4) (i : Fin 4) : Mat 4 4 :=
  pd i (fun z => (l z).a) x

/-- Pack covector and slot rates. -/
def params (l : V 4 → LC I ℝ) (p : ℝ × Phase) :=
  let z := tx p.1 p.2.1
  let k := cov (LC.met l) p.1 p.2
  (k, H (l z).a (slope l z) k, T (l z).a k)

variable {l : V 4 → LC I ℝ} {e : Phase}

lemma cov_ode (h : Lives (LC.met l) s e t) :
    let p := fun u => params l (u, ray (LC.met l) s e u)
    HasDerivAt (fun u => (p u).1) ((p t).2.1 (p t).1) t := by
  convert! h.deriv_cov using 1
  have reg := h.finish.1
  funext i
  have eq : (fun y => (LC.met l y)⁻¹) =ᶠ[𝓝 (tx t (ray (LC.met l) s e t).1)]
      fun y => (l y).a := reg.sliced_near.mono fun _ hy => LC.inv_met hy
  simp only [params, H_eq, slope]
  rw [pushCov_apply reg h.finish.2, (eq.pd i).self_of_nhds, aff, LC.inv_met reg.sliced]
  rfl

private lemma post {A B D : Type} [TopologicalSpace A] [TopologicalSpace B]
    [TopologicalSpace D] {f : A → B} {g : B → D} {x : A}
    (h : ContinuousAt f x) (k : ContinuousAt g (f x)) :
    ContinuousAt (fun y => g (f y)) x :=
  k.comp h

private lemma cont_aux {A : Type} [TopologicalSpace A] {p : A} {a : A → Mat 4 4}
    {da : A → Fin 4 → Mat 4 4} {k : A → V 4}
    (ca : ContinuousAt a p) (cd : ContinuousAt da p) (ck : ContinuousAt k p)
    (nz : (a p *ᵥ k p) 0 ≠ 0) :
    ContinuousAt (fun y => (k y, H (a y) (da y) (k y), T (a y) (k y))) p := by
  have den := continuousAt_pi.mp (ca.matrix_mulVec ck) 0
  refine ck.prodMk (.prodMk (continuousAt_clm_apply.mpr fun x =>
    continuousAt_pi.mpr fun i => ?_) (continuousAt_clm_apply.mpr fun x => ?_))
  · simp only [H_eq]
    exact ((continuousAt_pi.mp cd i).bil ck continuousAt_const).neg.div
      (continuousAt_const.mul den) (mul_ne_zero (by norm_num) nz)
  · simp only [T_eq]
    exact (continuousAt_pi.mp (ca.matrix_mulVec continuousAt_const) 0).div den nz

lemma params_cont (h : (t, e) ∈ domain (LC.met l)) :
    ContinuousAt (params l) (t, e) := by
  have z : ContinuousAt (fun p : ℝ × Phase => tx p.1 p.2.1) (t, e) :=
    continuousAt_fst.tx continuousAt_snd.fst
  have a := LC.a_cd2 h.1
  have ca := post z a.continuousAt
  have k : ContinuousAt (fun p => cov (LC.met l) p.1 p.2) (t, e) := by
    unfold cov
    exact post ((post z h.1.cd.continuousAt).prodMk continuousAt_snd.snd)
      (cd_wav (n := 0) h.1.sliced h.2).continuousAt
  exact cont_aux ca (continuousAt_pi.mpr fun i => post z
    (a.pd i (show 1+1 ≤ (2:ℕ∞ω) from le_rfl)).continuousAt) k
    (neg_pos.mp (LC.speed_pos h)).ne

variable {P : ℝ} {K : Set (V 3)}

lemma slope_period (hp : Function.Periodic l (tx P 0)) :
    Function.Periodic (slope l) (tx P 0) := by
  intro x
  funext i
  unfold slope pd
  rw [← fderiv_comp_add_right]
  simp only [hp _]

lemma params_period (hp : Function.Periodic l (tx P 0)) (e : Phase) :
    Function.Periodic (fun u => params l (u, e)) P := by
  intro x
  simp only [params, cov, LC.met, ← tx_shift, hp _, slope_period hp _]

lemma params_scale {r : ℝ} (hr : 0 < r) :
    params l (t, rescale r e) = let p := params l (t, e)
      (r • p.1, p.2.1, r⁻¹ • p.2.2) := by
  simp only [params, cov, rescale_fst, rescale_snd, wav_smul _ _ hr.le, H_scale _ _ _ hr.ne',
    T_scale]

lemma params_bd (h : Zephyr P ν (LC.met l) K) (hp : Function.Periodic l (tx P 0))
    (hK : IsCompact K) :
    ∃ c : ℝ, 0 ≤ c ∧ ∀ t (e : Phase), e.1 ∈ K → e.2 ≠ 0 →
      let p := params l (t, e)
      ‖p.1‖ ≤ c * rad e.2 ∧ ‖p.2.1‖ ≤ c ∧ rad e.2 * ‖p.2.2‖ ≤ c := by
  obtain ⟨b, bd⟩ := (isCompact_Icc (a := 0) (b := 0 + P) |>.prod
    (hK.prod (isCompact_rad_eq 1))).exists_bound_of_continuousOn (f := params l) (by
      rintro ⟨t,e⟩ ⟨-, he, unit : rad e.2 = 1⟩
      exact (params_cont ⟨h.reg _ (by simpa using he),
        rad_pos_iff.mp (unit.symm ▸ one_pos)⟩).continuousWithinAt)
  refine ⟨max b 0, le_max_right .., fun t e he hn => ?_⟩
  obtain ⟨n, hn', -⟩ := existsUnique_add_zsmul_mem_Ico (lt_of_lt_of_le one_pos h.one) t 0
  have hb := (bd (t + n • P, normed e)
    ⟨Ico_subset_Icc_self hn', he, rad_normed hn⟩).trans (le_max_left _ (0:ℝ))
  have pos := rad_pos_iff.mpr hn
  have eq := (params_period hp (normed e)).zsmul n t
  rw [eq, normed, params_scale (inv_pos.mpr pos)] at hb
  simp only [inv_inv, Prod.norm_def, norm_smul, norm_inv, Real.norm_of_nonneg pos.le,
    max_le_iff, inv_mul_le_iff₀ pos] at hb
  exact ⟨hb.1.trans_eq (mul_comm _ _), hb.2⟩

/-- Damped slot generator. -/
def gen (c : ℝ) (a : Mat 4 4) (da : Fin 4 → Mat 4 4) (k x : V 4) :=
  H a da k x - c • (x - T a k x • k)

def slotRate (c : ℝ) (l : V 4 → LC I ℝ) (t : ℝ) (e : Phase) :=
  let z := tx t e.1
  gen c (l z).a (slope l z) (cov (LC.met l) t e)

private lemma slot_est {E M x y r q : ℝ} (hc : 0 ≤ c) (he : 0 ≤ E) (hx : 0 ≤ x)
    (hq : 0 ≤ q) (hy : y ≤ c * r) (hr : r ≤ M * E * q) (h : q * x ≤ c) :
    x * y ≤ c * |M| * c * E := calc
  _ ≤ x * (c * (|M| * E * q)) := mul_le_mul_of_nonneg_left (hy.trans
    (mul_le_mul_of_nonneg_left (hr.trans (by gcongr; exact le_abs_self M)) hc)) hx
  _ = c * |M| * (q * x) * E := by ring
  _ ≤ _ := by gcongr

private lemma slot_growth (h : Zephyr P ν (LC.met l) K) (hν : 0 < ν)
    (hp : Function.Periodic l (tx P 0)) (hK : IsCompact K) :
    ∃ c D : ℝ, 0 ≤ D ∧ ∀ {s t e} (_ : s ≤ t), Through (LC.met l) (sp ⁻¹' K) s e t →
      ∀ z : V 4, ‖z‖ ≤ 1 →
      ∃ v : ℝ → V 4, v s = z ∧
        (∀ u ∈ Icc s t, HasDerivWithinAt v
          (slotRate c l u (ray (LC.met l) s e u) (v u)) (Icc s t) u) ∧
        ‖v t‖ ≤ D * Real.exp (ν * (t - s)) := by
  obtain ⟨M, mild⟩ := h.mild
  obtain ⟨c, hc, bd⟩ := params_bd h hp hK
  refine ⟨c, 1 + c * (c * |M| * c) / ν, by positivity, ?_⟩
  intro s t e hst ht z hz
  have sub {u} (hu : u ∈ Icc s t) := ht.sub (show u ∈ uIcc s t by rwa [uIcc_of_le hst])
  let p := fun u => params l (u, ray (LC.met l) s e u)
  have ct : ContinuousOn p (Icc s t) := fun _ hu =>
    (post (continuousAt_id.prodMk (sub hu).lives.deriv.continuousAt)
      (params_cont (sub hu).lives.finish)).continuousWithinAt
  have b {u} (hu : u ∈ Icc s t) := bd u (ray (LC.met l) s e u)
    (by simpa using (sub hu).finish) (sub hu).lives.finish.2
  refine feedback (k := fun u => (p u).1) (d := c * |M| * c)
    hst hz hν hc (by positivity) ct.snd.fst (fun _ hu => (b hu).2.1)
    (fun _ hu => (cov_ode (sub hu).lives).hasDerivWithinAt) ct.snd.snd ?_ ?_
  · exact fun _ hu => div_self (neg_pos.mp (LC.speed_pos (sub hu).lives.finish)).ne
  intro u hu
  have step := mild _ _ _ ((sub hu).changeStart ht)
  rw [(sub hu).lives.comp ht.lives, abs_of_nonneg (sub_nonneg.mpr hu.2)] at step
  exact slot_est hc (Real.exp_pos _).le (norm_nonneg _) (rad_nonneg _)
    (b ⟨hst, le_rfl⟩).1 step (b hu).2.2

/-! ## Slot algebra -/

abbrev Up (I : Type) := Fin 4 × I
abbrev Slopes := Fin 4 → Mat 4 4

/-- Row projection to the old fiber. -/
def row (i : Fin 4) : (Up I → ℝ) →L[ℝ] (I → ℝ) :=
  ContinuousLinearMap.pi fun r => ContinuousLinearMap.proj (i, r)

def pure (x : V 4) (y : I → ℝ) : Up I → ℝ :=
  fun p => x p.1 * y p.2

lemma row_pure (x : V 4) (y : I → ℝ) (i) : row i (pure x y) = x i • y := rfl

lemma row_ext {z w : Up I → ℝ} (h : ∀ i, row i z = row i w) : z = w :=
  funext fun p => congrFun (h p.1) p.2

variable [Fintype I]

/-- First order contraction. -/
def first (l : LC I ℝ) (z : Fin 4 → I → ℝ) :=
  ∑ j, l.b j *ᵥ z j

lemma first_add (l : LC I ℝ) (z w) : first l (z + w) = first l z + first l w := by
  simp only [first, Pi.add_apply, Matrix.mulVec_add, Finset.sum_add_distrib]

lemma first_smul (l : LC I ℝ) (r : ℝ) (z) : first l (r • z) = r • first l z := by
  simp only [first, Pi.smul_apply, Matrix.mulVec_smul, Finset.smul_sum]

/-- First order contraction in new slot system. Add antisymmetric constraints
for damping; the `da` term corresponds to commuting a derivative. -/
def rhs (c : ℝ) (l : LC I ℝ) (da : Slopes) (z : Fin 4 → Up I → ℝ) (i : Fin 4) :=
  first l (fun j => row i (z j)) + boxJet (da i) (fun j k => row k (z j)) +
    (2 * c) • ∑ j, l.a 0 j • (row i (z j) - row j (z i))

def act (c : ℝ) (l : LC I ℝ) (da : Slopes) :
    (Fin 4 → Up I → ℝ) →ₗ[ℝ] Up I → ℝ where
  toFun z p := rhs c l da z p.1 p.2
  map_add' z w := row_ext fun i => by
    rw [map_add]
    change rhs c l da (z + w) i = rhs c l da z i + rhs c l da w i
    simp only [rhs, first, boxJet, Pi.add_apply, map_add, Matrix.mulVec_add, add_sub_add_comm,
      smul_add, Finset.sum_add_distrib]
    abel
  map_smul' r z := row_ext fun i => by
    rw [map_smul]
    change rhs c l da (r • z) i = r • rhs c l da z i
    simp only [rhs, first, boxJet, Pi.smul_apply, map_smul, Matrix.mulVec_smul,
      ← smul_sub, smul_comm _ r, ← Finset.smul_sum, ← smul_add]

lemma row_act (c) (l : LC I ℝ) (da z i) : row i (act c l da z) = rhs c l da z i := rfl

lemma act_add (c) (l m : LC I ℝ) (da ea) :
    act c (l + m) (da + ea) = act c l da + act c m ea := by
  refine LinearMap.ext fun z => row_ext fun i => ?_
  simp only [LinearMap.add_apply, map_add, row_act, rhs, first, boxJet, LC.a, LC.b,
    Prod.snd_add, Prod.fst_add, Pi.add_apply, Matrix.add_mulVec, Matrix.add_apply, add_smul,
    Finset.sum_add_distrib, smul_add]
  abel

lemma act_smul (c) (l : LC I ℝ) (da) (r : ℝ) :
    act c (r • l) (r • da) = r • act c l da := by
  refine LinearMap.ext fun z => row_ext fun i => ?_
  simp only [LinearMap.smul_apply, map_smul, row_act, rhs, first, boxJet, LC.a, LC.b,
    Prod.smul_snd, Prod.smul_fst, Pi.smul_apply, Matrix.smul_mulVec, Matrix.smul_apply,
    smul_assoc, ← Finset.smul_sum, smul_comm _ r, ← smul_add]

variable [DecidableEq I]

def raised (c : ℝ) : LC I ℝ × Slopes →L[ℝ] LC (Up I) ℝ :=
  LinearMap.toContinuousLinearMap {
    toFun p := (p.1.a, fun j => LinearMap.toMatrix'
      ((act c p.1 p.2).comp (LinearMap.single ℝ (fun _ : Fin 4 => Up I → ℝ) j)), 0)
    map_add' p q := Prod.ext rfl (Prod.ext (funext fun j => by
      simp [act_add, LinearMap.add_comp]) (by simp))
    map_smul' r p := Prod.ext rfl (Prod.ext (funext fun j => by
      simp [act_smul, LinearMap.smul_comp]) (by simp))
  }

lemma raised_a (c) (l : LC I ℝ) (da) : (raised c (l, da)).a = l.a := rfl
lemma raised_c (c) (l : LC I ℝ) (da) : (raised c (l, da)).c = 0 := rfl

lemma first_raised (c) (l : LC I ℝ) (da z) :
    first (raised c (l, da)) z = act c l da z := by
  have eq (j) : (raised c (l, da)).b j *ᵥ z j = act c l da (Pi.single j (z j)) :=
    LinearMap.toMatrix'_mulVec ((act c l da).comp
      (LinearMap.single ℝ (fun _ => Up I → ℝ) j)) _
  simp only [first, eq, ← map_sum, Finset.univ_sum_single]

lemma rate_mul (l : LC I ℝ) (div k y) :
    LC.rate l.a div l.b k *ᵥ y =
      (2 * (l.a *ᵥ k) 0)⁻¹ • ((div ⬝ᵥ k) • y - first l (fun j => k j • y)) := by
  simp only [LC.rate, Matrix.smul_mulVec, Matrix.sub_mulVec, Matrix.one_mulVec,
    Matrix.sum_mulVec, first, Matrix.mulVec_smul]

omit [DecidableEq I] in
lemma rhs_pure (c) (l : LC I ℝ) (da) (k x : V 4) (y : I → ℝ) (i) :
    rhs c l da (fun j => k j • pure x y) i =
      x i • first l (fun j => k j • y) + bil (da i) k x • y +
      (2 * c) • (((l.a *ᵥ k) 0 * x i - k i * (l.a *ᵥ x) 0) • y) := by
  simp only [rhs, map_smul, row_pure]
  refine congrArg₂ _ (congrArg₂ _ ?_ ?_) (congrArg _ ?_)
  · rw [← first_smul]
    exact congrArg _ (funext fun j => smul_comm ..)
  · simp only [boxJet, bil, Matrix.mulVec, dotProduct, Finset.mul_sum, Finset.sum_smul]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun m _ => ?_
    module
  · simp only [Matrix.mulVec, dotProduct, Finset.sum_mul, Finset.mul_sum,
      ← Finset.sum_sub_distrib, Finset.sum_smul]
    refine Finset.sum_congr rfl fun j _ => ?_
    module

lemma scale_gen (c) (a : Mat 4 4) (da) (k x : V 4) (i) (nz : (a *ᵥ k) 0 ≠ 0) :
    gen c a da k x i = (2 * (a *ᵥ k) 0)⁻¹ *
      (-bil (da i) k x - (2 * c) * ((a *ᵥ k) 0 * x i - k i * (a *ᵥ x) 0)) := by
  simp only [gen, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, H_eq, T_eq]
  field_simp

lemma rate_raised (c) (l : LC I ℝ) (da div) (k x : V 4) (y : I → ℝ)
    (nz : (l.a *ᵥ k) 0 ≠ 0) :
    let r := raised c (l, da)
    LC.rate r.a div r.b k *ᵥ pure x y =
      pure (gen c l.a da k x) y + pure x (LC.rate l.a div l.b k *ᵥ y) := by
  refine row_ext fun i => ?_
  rw [rate_mul, rate_mul, raised_a, map_add, map_smul, map_sub, map_smul, first_raised,
    row_act, rhs_pure, row_pure, row_pure, row_pure, scale_gen _ _ _ _ _ _ nz]
  module

def extend (c : ℝ) (l : V 4 → LC I ℝ) (x : V 4) :=
  raised c (l x, slope l x)

lemma rate_extend (c) (x y) (h : (t, e) ∈ domain (LC.met l)) :
    LC.fiberRate (extend c l) t e *ᵥ pure x y =
      pure (slotRate c l t e x) y + pure x (LC.fiberRate l t e *ᵥ y) :=
  rate_raised c _ _ (LC.divA l _) _ x y (neg_pos.mp (LC.speed_pos h)).ne

lemma extend_period (c) (h : Function.Periodic l (tx P 0)) :
    Function.Periodic (extend c l) (tx P 0) :=
  fun x => by rw [extend, extend, h x, slope_period h x]

lemma extend_cont (c) (h : ContDiff ℝ 2 l) : Continuous (extend c l) :=
  (raised c).continuous.comp (h.continuous.prodMk (continuous_iff_continuousAt.mpr fun _ =>
    continuousAt_pi.mpr fun i => (h.fst.contDiffAt.pd i
      (show 1+1 ≤ (2:ℕ∞ω) from le_rfl)).continuousAt))

/-! ## Thermal estimate for the prolonged system -/

lemma half_col (h : LC.Along l s e t) {u} (hu : u ∈ uIcc s t) (j : I) :
    HasDerivWithinAt (fun r => (LC.transportHalf l s e r).col j)
      (LC.fiberRate l u (ray (LC.met l) s e u) *ᵥ (LC.transportHalf l s e u).col j)
      (uIcc s t) u :=
  hasDerivWithinAt_pi.mpr fun i =>
    ((LC.Along.derivWithin (h.sub hu)).mono (fun _ hr => h.sub hr)).cmat_entry i j

lemma extended_col (h : Lives (LC.met l) s e t) (hl : ContDiff ℝ 2 l) (j : Up I)
    {v : ℝ → V 4} (vs : v s = Pi.single j.1 1)
    (hv : ∀ u ∈ uIcc s t, HasDerivWithinAt v
      (slotRate c l u (ray (LC.met l) s e u) (v u)) (uIcc s t) u) :
    (LC.transportHalf (extend c l) s e t).col j =
      pure (v t) ((LC.transportHalf l s e t).col j.2) := by
  have al : LC.Along l s e t := ⟨h, fun _ _ => hl.continuous.snd.fst.continuousAt⟩
  have ar : LC.Along (extend c l) s e t :=
    ⟨h, fun _ _ => (extend_cont c hl).snd.fst.continuousAt⟩
  let g u := pure (v u) ((LC.transportHalf l s e u).col j.2)
  have init : g s = Pi.single j 1 := by
    funext p
    simp [g, pure, vs, LC.transportHalf_self, Matrix.one_apply, Pi.single_apply,
      Prod.ext_iff, ite_and]
    split_ifs <;> rfl
  rw [← Matrix.mulVec_single_one, ← init]
  refine Micro.ampAlong_mulVec isPreconnected_uIcc ar.contOn (g := g) ?_
    left_mem_uIcc right_mem_uIcc
  intro u hu
  unfold g
  change HasDerivWithinAt _
    (LC.fiberRate (extend c l) u (ray (LC.met l) s e u) *ᵥ _) _ _
  rw [rate_extend _ _ _ (al.sub hu).lives.finish]
  exact hasDerivWithinAt_pi.mpr fun p =>
    (hasDerivWithinAt_pi.mp (hv u hu) p.1).mul
      (hasDerivWithinAt_pi.mp (half_col al hu j.2) p.2)

/-- One-step prolongation. -/
def prolong (c : ℝ) (m : Ground (LC I ℝ)) :=
  Ground.curry (extend c m.uncurry)

/-- Thermal margin for one prolongation. -/
theorem thermal {m : Ground (LC I ℝ)} {v : ℝ}
    (h : Zephyr P ν (LC.met m.uncurry) K) (hν : 0 < ν)
    (hp : Function.Periodic m.uncurry (tx P 0)) (hK : IsCompact K)
    (hc : ContDiff ℝ 2 m.uncurry)
    (ht : Thermal K m v) :
    ∃ c, Thermal K (prolong c m) (v + ν) := by
  obtain ⟨c, D, hd, slot⟩ := slot_growth h hν hp hK
  obtain ⟨B, bd⟩ := ht
  refine ⟨c, D * |B|, ?_⟩
  rw [prolong, Ground.uncurry_curry]
  intro s t e hst he
  change Through (LC.met m.uncurry) _ _ _ _ at he
  have old := bd _ _ _ hst he
  refine (Matrix.norm_le_iff (by positivity)).mpr fun i j => ?_
  obtain ⟨w, init, hw, bw⟩ := slot hst (he.mono (preimage_mono interior_subset))
    (Pi.single j.1 1) (by rw [Pi.norm_single, norm_one])
  change ‖(LC.transportHalf (extend c m.uncurry) s e t).col j i‖ ≤ _
  rw [extended_col (c := c) he.lives hc j init (by rwa [uIcc_of_le hst]), pure, norm_mul]
  rw [add_mul, Real.exp_add, mul_comm (Real.exp (v * _)), mul_mul_mul_comm D]
  exact mul_le_mul ((norm_le_pi_norm _ _).trans bw)
    ((Matrix.norm_entry_le_entrywise_sup_norm (i := i.2) (j := j.2) _).trans (old.trans
      (mul_le_mul_of_nonneg_right (le_abs_self _) (Real.exp_pos _).le)))
    (norm_nonneg _) (by positivity)

/-! ## Compatibility with commuting the wave equation -/

section Calculus
omit [DecidableEq I]

def atTwo {A B : Type} {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] (a : A) (b : B) :
    (A → B → E) →L[ℝ] E :=
  (ContinuousLinearMap.proj b : (B → E) →L[ℝ] E).comp (ContinuousLinearMap.proj a)

def bind : (Fin 4 → I → ℝ) →L[ℝ] (Up I → ℝ) :=
  ContinuousLinearMap.pi fun p => atTwo p.1 p.2

def jet (u : V 4 → I → ℝ) (x : V 4) := bind (grad u x)

variable {u : V 4 → I → ℝ} (h : ContDiff ℝ 3 u)

include h

lemma grad_cd : ContDiff ℝ 2 (grad u) :=
  contDiff_pi.mpr fun i => h.pd i le_rfl

lemma jet_cd : ContDiff ℝ 2 (jet u) :=
  (bind (I := I)).contDiff.comp (grad_cd h)

lemma jet_grad (i j : Fin 4) (x) :
    row i (grad (jet u) x j) = hess u x j i :=
  (pd_clm_comp (row i) (i := j) ((jet_cd h).differentiable (by decide) x)).symm

lemma symm (i j : Fin 4) (x) :
    hess u x i j = hess u x j i :=
  pd_comm (h.of_le (by decide)).contDiffAt _ _

lemma hess_diff : Differentiable ℝ (hess u) :=
  fun _ => (hess_cd (m := 1) h.contDiffAt le_rfl).differentiableAt (by decide)

lemma jet_hess (i j k : Fin 4) (x) :
    row i (hess (jet u) x j k) = pd i (hess u) x j k := by
  have eq : (fun y => row i (pd k (jet u) y)) = pd i (pd k u) :=
    funext fun y => (jet_grad h i k y).trans (symm h _ _ _)
  have d := ((jet_cd h).pd (m := 1) k le_rfl).differentiable (by decide) x
  change row i (pd j (pd k (jet u)) x) = _
  rw [← pd_clm_comp _ d, eq, pd_comm (h.pd k (m := 2) le_rfl |>.contDiffAt)]
  exact pd_clm_comp (i := i) (atTwo j k) (hess_diff h x)

end Calculus

def second (l : V 4 → LC I ℝ) (u : V 4 → I → ℝ) (x : V 4) :=
  boxJet (l x).a (hess u x)

/-- Second and first order terms (the wave operator for zero potential). -/
def wave (l : V 4 → LC I ℝ) (u : V 4 → I → ℝ) (x : V 4) :=
  -(second l u x + first (l x) (grad u x))

variable {u : V 4 → I → ℝ} {x : V 4}

omit [DecidableEq I] in
lemma second_diff (h : ContDiff ℝ 3 u) (hl : DifferentiableAt ℝ (fun y => (l y).a) x) :
    DifferentiableAt ℝ (second l u) x :=
  ((boxJetL (I → ℝ)).differentiableAt.comp x hl).clm_apply (hess_diff h x)

/-- Prolongation formula, before substituting nonlinear or linear equation. -/
lemma wave_extend (c) (i) (h : ContDiff ℝ 3 u)
    (hl : DifferentiableAt ℝ (fun y => (l y).a) x) :
    row i (wave (extend c l) (jet u) x) =
      -(pd i (second l u) x + first (l x) (pd i (grad u) x)) := by
  have hp : pd i (second l u) x = boxJet (slope l x i) (hess u x) +
      boxJet (l x).a (pd i (hess u) x) :=
    pd_bilinear (i := i) (boxJetL _) hl (hess_diff h x)
  have hb : row i (second (extend c l) (jet u) x) =
      boxJet (l x).a (pd i (hess u) x) := by
    simp only [second, extend, raised_a, boxJet, map_sum, map_smul, jet_hess h]
  have eq : (fun j => hess u x j i) = pd i (grad u) x := by
    funext j
    rw [symm h j i]
    exact pd_clm_comp (i := i) (ContinuousLinearMap.proj j)
      ((grad_cd h).differentiable (by decide) x)
  rw [wave, map_neg, map_add, hb, hp, extend, first_raised, row_act, rhs]
  simp only [jet_grad h, eq, show ∀ j, hess u x j i - hess u x i j = 0
    from fun j => sub_eq_zero.mpr (symm h _ _ _), smul_zero, Finset.sum_const_zero]
  abel

def firstL : LC I ℝ →L[ℝ] (Fin 4 → I → ℝ) →L[ℝ] (I → ℝ) :=
  bundle₂ first
    (by simp [first, LC.b, Matrix.add_mulVec, Finset.sum_add_distrib])
    (by simp [first, LC.b, Matrix.smul_mulVec, Finset.smul_sum])
    first_add first_smul

lemma commute (c) (i) (h : ContDiff ℝ 3 u) (hl : DifferentiableAt ℝ l x) :
    row i (wave (extend c l) (jet u) x) =
      pd i (wave l u) x + first (pd i l x) (grad u x) := by
  rw [wave_extend c i h hl.fst]
  have dg := (grad_cd h).differentiable (by decide) x
  change -(pd i (second l u) x + firstL (l x) (pd i (grad u) x)) =
    pd i (-(second l u + fun y => firstL (l y) (grad u y))) x + firstL _ _
  rw [pd_neg, pd_add (g := fun y => firstL (l y) (grad u y)) (second_diff h hl.fst)
      ((firstL.differentiableAt.comp x hl).clm_apply dg), pd_bilinear _ hl dg]
  abel

/-- Nonlinear prolongation: `l` taken with principal coefficient of the form,
`b` from the linearization, arbitrary potential. -/
lemma nonlinear {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : Form E I) {env : V 4 → E}
    (ha : ∀ y, (l y).a = f.a (env y, u y))
    (hb : (l x).b = f.linB (env x, j1 u x))
    (hf : f.smoothAt (env x, u x)) (de : DifferentiableAt ℝ env x)
    (h : ContDiff ℝ 3 u) (c i) :
    row i (wave (extend c l) (jet u) x) =
      pd i (fun y => f.resid (env y, j2 u y)) x -
      fderiv ℝ f.rhs (env x, j1 u x) (pd i env x, pd i u x, 0) := by
  let g := fun y => (env y, u y, grad u y)
  have df : DifferentiableAt ℝ f.rhs (g x) := (hf.2 _).differentiableAt (by decide)
  have du := h.differentiable (by decide) x
  have dg := (grad_cd h).differentiable (by decide) x
  have dp : DifferentiableAt ℝ g x := de.prodMk (du.prodMk dg)
  have da : DifferentiableAt ℝ (fun y => (l y).a) x := by
    simp only [ha]
    exact (hf.1.differentiableAt (by decide)).comp x (de.prodMk du)
  have eq : (fun y => f.resid (env y, j2 u y)) = -(second l u - f.rhs ∘ g) :=
    funext fun y => by rw [Pi.neg_apply, Pi.sub_apply, second, ha]; rfl
  have pg : pd i g x = (pd i env x, pd i u x, 0) + (0, 0, pd i (grad u) x) := by
    rw [pd_prodMk de (du.prodMk dg), pd_prodMk du dg]
    simp
  rw [wave_extend _ _ h da, eq, pd_neg, pd_sub (second_diff h da) (df.comp x dp),
    pd_comp df dp, pg, map_add, first, hb, Form.linB_contract]
  rw [show (env x, j1 u x) = g x from rfl]
  abel

omit [DecidableEq I] in
lemma wave_eq (h : (l x).c = 0) : wave l u x = (l x).resid (j2 u x) := by
  rw [LC.resid, LC.lower, h, Matrix.zero_mulVec, add_zero]
  rfl

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Laser.Next.Slot
