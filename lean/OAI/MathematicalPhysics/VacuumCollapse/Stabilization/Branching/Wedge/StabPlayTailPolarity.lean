module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.StabPlayTailSolver
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.StabPlayTailPolar
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManCoordsMatrix
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManCoordsTX
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Wedge

open scoped Names

open_stabilization_methods

/-!
# TT propagation from the tail

Cf. V.H5.3. We propagate Lorenz and TT identities, given only errors
dying off in the infinite past relative to the natural decay in
the tail. This works also to first order in a parameter: we establish
the identities at base, then the equation on the tangent error looks
the same as the base equation. This even works when the tangent grows,
as long as the errors die off.

-/

set_option autoImplicit false

@[expose] public section
noncomputable section

open SmoothBranching.Extensions
open scoped Extensions.Matrix SmoothBranching.Ultra.Grow
open SmoothBranching SmoothBranching.Wedge

open SmoothBranching.Ultra _root_.Set _root_.Filter Function
open scoped Topology _root_.ContDiff _root_.Matrix Matrix.Norms.Elementwise
open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Elementwise SmoothBranching.FastInstances.Normed

sb_fix_matrix

local notation "I" => Fin 10
local notation "Z" => V 4
local notation "N" => Mat 10 10
local notation "M₂" => Mat 2 2

/-! ## Calculus for first-order families -/

variable {X E F G : Type*}
  [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]

lemma Teq.mmul {i j k : Type} [Fintype i] [Fintype j] [Fintype k]
    {f g : ℝ → Matrix i j ℝ} {u v : ℝ → Matrix j k ℝ}
    (p : Teq f g) (q : Teq u v) :
    Teq (fun t => f t * u t) (fun t => g t * v t) :=
  p.bilinear matrixMulB q

lemma Teq.transpose {i j : Type} [Fintype i] [Fintype j] {f g : ℝ → Matrix i j ℝ}
    (p : Teq f g) : Teq (fun t => (f t)ᵀ) (fun t => (g t)ᵀ) :=
  p.comp (h := Matrix.transpose) differentiableAt_id.matrix_transpose

lemma Teq.sub_zero {f g : ℝ → E}
    (dg : DifferentiableAt ℝ g 0) (p : Teq (fun t => f t - g t) (fun _ => 0)) :
    Teq f g := by
  simpa only [sub_add_cancel, zero_add] using p.add (.refl dg)

/-- Regular enough to track directional derivatives through tangents. -/
structure Dir (v : ℝ → X) (x : X) (f : ℝ → X → E) (g : ℝ → E) : Prop where
  cd : ContDiffAt ℝ 2 (uncurry f) (0, x)
  eq : Teq (fun t => fderiv ℝ (f t) x (v t)) g

namespace Dir

variable {f : ℝ → X → E} {g g' : ℝ → E} {x : X} {v : ℝ → X}

lemma exact_dir (hf : ContDiffAt ℝ 2 (uncurry f) (0, x)) (hv : DifferentiableAt ℝ v 0) :
    Dir v x f (fun t => fderiv ℝ (f t) x (v t)) :=
  ⟨hf, .refl ((hasDerivAt_delta ((cd_fderiv hf (m := 1) (by norm_num)).differentiableAt
    (by simp))).differentiableAt.clm_apply hv)⟩

lemma trans (h : Dir v x f g) (p : Teq g g') : Dir v x f g' := ⟨h.cd, h.eq.trans p⟩

lemma deriv (h : Dir v x f g) :
    HasDerivAt (fun t => f t x) (delta f x) 0 := hasDerivAt_delta (h.cd.differentiableAt (by decide))

lemma diff (h : Dir v x f g) : DifferentiableAt ℝ (fun t => f t x) 0 :=
  h.deriv.differentiableAt

lemma refl (h : Dir v x f g) : Teq (fun t => f t x) (fun t => f t x) := .refl h.diff

lemma slices (h : Dir v x f g) : ∀ᶠ t in 𝓝 0, DifferentiableAt ℝ (f t) x :=
  ((tendsto_id.prodMk_nhds tendsto_const_nhds).eventually (h.cd.eventually (by decide))).mono
    fun t ht => (ht.differentiableAt (by decide)).comp _
      ((differentiableAt_const t).prodMk differentiableAt_id)

lemma map (L : E →L[ℝ] F) (h : Dir v x f g) :
    Dir v x (fun t y => L (f t y)) (fun t => L (g t)) := by
  refine ⟨L.contDiff.contDiffAt.comp _ h.cd, (h.eq.map L).congr_left ?_⟩
  filter_upwards [h.slices] with t ht using
    DFunLike.congr_fun (L.hasFDerivAt.comp _ ht.hasFDerivAt).fderiv _

lemma bilinear (L : E →L[ℝ] F →L[ℝ] G) {u : ℝ → X → F} {d : ℝ → F}
    (h : Dir v x f g) (k : Dir v x u d) :
    Dir v x (fun t y => L (f t y) (u t y))
      (fun t => L (g t) (u t x) + L (f t x) (d t)) := by
  refine ⟨(h.map L).cd.clm_apply k.cd,
    ((h.eq.bilinear L k.refl).add (h.refl.bilinear L k.eq)).congr_left ?_⟩
  filter_upwards [h.slices, k.slices] with t ht kt
  rw [add_comm]
  exact DFunLike.congr_fun
    ((L.hasFDerivAt.comp _ ht.hasFDerivAt).clm_apply kt.hasFDerivAt).fderiv _

section
variable {i j k : Type} [Fintype i] [Fintype j] [Fintype k]
variable {f : ℝ → X → Matrix i j ℝ} {g : ℝ → Matrix i j ℝ}

lemma transpose (h : Dir v x f g) :
    Dir v x (fun t y => (f t y)ᵀ) (fun t => (g t)ᵀ) :=
  h.map (Matrix.transposeLinearEquiv i j ℝ ℝ).toLinearMap.toContinuousLinearMap

lemma mmul {u : ℝ → X → Matrix j k ℝ} {d : ℝ → Matrix j k ℝ}
    (h : Dir v x f g) (q : Dir v x u d) :
    Dir v x (fun t y => f t y * u t y) (fun t => g t * u t x + f t x * d t) :=
  h.bilinear matrixMulB q

end

lemma delta_diff (h : Dir v x f g) : DifferentiableAt ℝ (delta f) x := by
  have d := ((h.cd.fderiv_right (m := 1) (by decide)).differentiableAt (by decide))
  have d' := d.comp (f := fun y => (0, y)) x ((differentiableAt_const _).prodMk differentiableAt_id)
  refine (d'.clm_apply (differentiableAt_const (1, 0))).congr_of_eventuallyEq ?_
  filter_upwards [(tendsto_const_nhds.prodMk_nhds tendsto_id).eventually
    (h.cd.eventually (by decide))] with y hy using delta_eq (hy.differentiableAt (by decide))

lemma tangent (h : Dir v x f g) (hv : DifferentiableAt ℝ v 0)
    (e : f 0 =ᶠ[𝓝 x] fun _ => 0) :
    fderiv ℝ (delta f) x (v 0) = _root_.deriv g 0 := by
  have d := hasDerivAt_delta ((cd_fderiv h.cd (m := 1) (by decide)).differentiableAt (by decide))
  have e' := d.clm_apply hv.hasDerivAt
  rw [delta_fderiv h.cd, e.fderiv_eq, fderiv_const_apply, zero_apply,
    add_zero] at e'
  exact e'.deriv.symm.trans h.eq.deriv

end Dir

/-- Bootstrap uniqueness to first order if the constraint and evolution
are homogeneous linear through first order. The hypothesis `small`
can be any linear-uniqueness class satisfied also by the tangent. -/
theorem tangent_zero {D : Set X} (op : IsOpen D)
    {f : ℝ → X → E} {v : X → ℝ → X} {c : X → ℝ → E →L[ℝ] E}
    {p : X → ℝ → E →L[ℝ] E}
    (dv : ∀ x ∈ D, DifferentiableAt ℝ (v x) 0)
    (dc : ∀ x ∈ D, DifferentiableAt ℝ (c x) 0)
    (dp : ∀ x ∈ D, DifferentiableAt ℝ (p x) 0)
    (e : ∀ x ∈ D, Dir (v x) x f (fun s => c x s (f s x)))
    (con : ∀ x ∈ D, Teq (fun s => p x s (f s x)) (fun s => f s x))
    {small : (X → E) → Prop} (hb : small (f 0)) (ht : small (delta f))
    (uniq : ∀ g : X → E, small g →
      (∀ x ∈ D, DifferentiableAt ℝ g x) →
      (∀ x ∈ D, fderiv ℝ g x (v x 0) = c x 0 (g x)) →
      (∀ x ∈ D, p x 0 (g x) = g x) → ∀ x ∈ D, g x = 0) :
    ∀ x ∈ D, Teq (fun s => f s x) (fun _ => 0) := by
  have b := uniq _ hb (fun x hx => (e x hx).slices.self_of_nhds)
    (fun x hx => (e x hx).eq.eq) (fun x hx => (con x hx).eq)
  have d (x : X) (hx : x ∈ D) {a : ℝ → E →L[ℝ] E}
      (ha : DifferentiableAt ℝ a 0) :
      deriv (fun s => a s (f s x)) 0 = a 0 (delta f x) := by
    rw [(ha.hasDerivAt.clm_apply (e x hx).deriv).deriv, b x hx, map_zero, zero_add]
  have t := uniq _ ht (fun x hx => (e x hx).delta_diff)
    (fun x hx => ((e x hx).tangent (dv x hx) (eventually_of_mem (op.mem_nhds hx) b)).trans
      (d x hx (dc x hx))) (fun x hx => (d x hx (dp x hx)).symm.trans (con x hx).deriv)
  exact fun x hx => Teq.of_hasDeriv (e x hx).deriv (hasDerivAt_const _ _) (b x hx) (t x hx)

/-! ## Polarization propagation -/

/-- Polarization law through first order. -/
structure TPolar (Q S dQ dS A : ℝ → N) (c : ℝ → ℝ) : Prop where
  proj : Teq (fun s => Q s * Q s) Q
  lor : Teq (fun s => (dQ s + Q s * A s) * (1 - Q s)) (fun _ => 0)
  gram : Teq (fun s => (1 - Q s)ᵀ * (dS s + (A s)ᵀ * S s + S s * A s - c s • S s) *
    (1 - Q s)) (fun _ => 0)

namespace TailRun
open SmoothBranching.Wedge.TailRun

/-- Remove the scalar part (use the first entry). -/
def nonscalar : M₂ →L[ℝ] M₂ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun m => m - m 0 0 • 1
      map_add' := fun _ _ => by rw [Matrix.add_apply, add_smul]; abel
      map_smul' := fun a m => by
        simp only [Matrix.smul_apply, RingHom.id_apply, smul_sub, smul_eq_mul, smul_smul] }

variable (r : TailRun I)

def dir (f : ℝ → Z → E) (s : ℝ) (z : Z) := fderiv ℝ (f s) z (r.vel s z)

def error (Q : ℝ → Z → N) (s : ℝ) (z : Z) := Q s z * r.L s z

def gram (S : ℝ → Z → N) (s : ℝ) (z : Z) := (r.L s z)ᵀ * S s z * r.L s z

def intensity (S : ℝ → Z → N) (s : ℝ) (z : Z) := r.gram S s z 0 0

def off (S : ℝ → Z → N) (s : ℝ) (z : Z) := nonscalar (r.gram S s z)

/-- Small on each ray relative to `a` along a sequence into the past. -/
def PastSmall (D : Set Z) (a : Z → ℝ) (f : Z → E) : Prop :=
  ∀ z ∈ D, ∃ t : Hy ℝ, Ev (t ≤ z 0) ∧ ‖f (tx t (sp z))‖ ≺ a (tx t (sp z))

structure Polarity (Q S : ℝ → Z → N) (c : ℝ → Z → ℝ) (D : Set Z) : Prop where
  cd_Q : ∀ z ∈ D, ContDiffAt ℝ 2 (uncurry Q) (0, z)
  cd_S : ∀ z ∈ D, ContDiffAt ℝ 2 (uncurry S) (0, z)
  diff_c : ∀ z ∈ D, DifferentiableAt ℝ (uncurry c) (0, z)
  law : ∀ z ∈ D, TPolar (fun s => Q s z) (fun s => S s z)
    (fun s => r.dir Q s z) (fun s => r.dir S s z) (fun s => r.rate s z) (fun s => c s z)
  nonzero : ∀ z ∈ D, ∃ t ≤ z 0, 0 < r.intensity S 0 (tx t (sp z))
  past_q : PastSmall D (fun y => r.M (y 0)) (r.error Q 0)
  past_dq : PastSmall D (fun y => r.M (y 0)) (delta (r.error Q))
  past_g : PastSmall D (r.intensity S 0) (r.off S 0)
  past_dg : PastSmall D (r.intensity S 0) (delta (r.off S))

open EAlg.Reduced

variable {r} {D : Set Z} {Q S : ℝ → Z → N} {c : ℝ → Z → ℝ} {x : Z}

private lemma mem (g : r.Good D) (hx : x ∈ D) {t : ℝ} (ht : t ≤ x 0) :
    tx t (sp x) ∈ D := g.openPast.past (by simpa) ht

private lemma onRay_deriv {f h : Z → E} (g : r.Good D)
    (df : ∀ y ∈ D, DifferentiableAt ℝ f y)
    (e : ∀ y ∈ D, fderiv ℝ f y (r.vel 0 y) = h y)
    (hx : x ∈ D) :
    ∀ t ∈ Iic (x 0), HasDerivWithinAt (onRay f (sp x)) (onRay h (sp x) t) (Iic (x 0)) t := by
  intro t ht
  have hy := mem g hx ht
  unfold onRay
  rw [← e _ hy, g.vel_zero hy]
  exact (hasDerivAt_tx_left (df _ hy)).hasDerivWithinAt

omit [NormedSpace ℝ E] in
private lemma onRay_ct {f : Z → E} (g : r.Good D)
    (cf : ∀ y ∈ D, ContinuousAt f y)
    (hx : x ∈ D) :
    ContinuousOn (onRay f (sp x)) (Iic (x 0)) :=
  fun _ ht => ((cf _ (mem g hx ht)).comp (f := fun t => tx t (sp x))
    (continuousAt_id.tx continuousAt_const)).continuousWithinAt

namespace Polarity
open SmoothBranching.Micro.Extensions

private def B (r : TailRun I) (Q : ℝ → Z → N) (s : ℝ) (x : Z) :=
  r.dir Q s x + Q s x * r.rate s x

variable [RetAPI] (p : r.Polarity Q S c D) (g : r.Good D)

include g

private lemma dvel (x : Z) (hx : x ∈ D) :
    DifferentiableAt ℝ (fun s => r.vel s x) 0 :=
  (hasDerivAt_delta (g.jet_vel (ev_const.mpr hx)).diff_here).differentiableAt

private lemma drate (hx : x ∈ D) : DifferentiableAt ℝ (fun s => r.rate s x) 0 :=
  (hasDerivAt_delta (g.jet_rate (ev_const.mpr hx)).diff_here).differentiableAt

private lemma L_dir (hx : x ∈ D) :
    Dir (fun s => r.vel s x) x r.L (fun s => r.rate s x * r.L s x) :=
  ⟨(g.jet_L (ev_const.mpr hx)).smooth_here.of_le (by decide), g.L_eq hx⟩

include p

private lemma Q_dir (hx : x ∈ D) :
    Dir (fun s => r.vel s x) x Q (fun s => r.dir Q s x) :=
  .exact_dir (p.cd_Q _ hx) (dvel g x hx)

private lemma S_dir (hx : x ∈ D) :
    Dir (fun s => r.vel s x) x S (fun s => r.dir S s x) :=
  .exact_dir (p.cd_S _ hx) (dvel g x hx)

private lemma dB (hx : x ∈ D) : DifferentiableAt ℝ (fun s => B r Q s x) 0 :=
  (p.Q_dir g hx).eq.right.add ((p.Q_dir g hx).diff.matrix_mul (drate g hx))

omit g [RetAPI] in
private lemma dc0 (x) (hx : x ∈ D) : ContinuousAt (c 0) x :=
  (p.diff_c x hx).continuousAt.comp (continuousAt_const.prodMk continuousAt_id)

private lemma ode (hx : x ∈ D) :
    PolarODE (Iic (x 0)) (onRay (Q 0) (sp x)) (onRay (S 0) (sp x))
      (onRay (r.dir Q 0) (sp x)) (onRay (r.dir S 0) (sp x))
      (onRay (r.rate 0) (sp x)) (onRay (c 0) (sp x)) where
  int := isPreconnected_Iic
  cA := onRay_ct g (fun y hy =>
    (ev_const.mp (g.jet_rate (ev_const.mpr hy)).base.oneDiff).continuousAt) hx
  cr := onRay_ct g p.dc0 hx
  q := onRay_deriv g (fun _ hy => (p.Q_dir g hy).slices.self_of_nhds) (fun _ _ => rfl) hx
  s := onRay_deriv g (fun _ hy => (p.S_dir g hy).slices.self_of_nhds) (fun _ _ => rfl) hx
  cdQ := by
    refine onRay_ct g (fun y hy => ?_) hx
    have q : ContDiffAt ℝ 2 (Q 0) y :=
      (p.cd_Q _ hy).comp y (contDiffAt_const.prodMk contDiffAt_id)
    exact (q.fderiv_right (m := 1) (by decide)).continuousAt.clm_apply
      (ev_const.mp (g.jet_vel (ev_const.mpr hy)).base.oneDiff).continuousAt
  law _ ht :=
    let l := p.law _ (mem g hx ht)
    ⟨l.lor.eq, l.gram.eq⟩

private lemma unique_error {f : Z → Mat 10 2}
    (small : PastSmall D (fun y => r.M (y 0)) f)
    (df : ∀ y ∈ D, DifferentiableAt ℝ f y)
    (de : ∀ y ∈ D, fderiv ℝ f y (r.vel 0 y) = B r Q 0 y * f y)
    (cst : ∀ y ∈ D, Q 0 y * f y = f y) (hx : x ∈ D) : f x = 0 := by
  let A := onRay (r.rate 0) (sp x)
  let m := onRay f (sp x)
  have o := p.ode g hx
  have d := onRay_deriv g df (h := fun y => B r Q 0 y * f y) de hx
  have eq (t) (ht : t ≤ x 0) :
      Q 0 x * (Micro.ampAlong A t (x 0) * m t) = f x := by
    have h := o.unique_error (v := fun u => Micro.ampAlong A t u * m t)
      (fun u hu => ?_) d ht self_mem_Iic ?_
    · simp only [onRay, tx_sp] at h
      exact h
    · have da := Micro.ampAlong_hasDerivWithinAt o.int o.cA ht hu
      have d := da.cmat_mul (hasDerivWithinAt_const u _ (m t))
      rw [Matrix.mul_zero, add_zero, Matrix.mul_assoc] at d
      exact d
    · rw [Micro.ampAlong_self, Matrix.one_mul]; exact cst _ (mem g hx ht)
  obtain ⟨t, ht, h⟩ := small x hx
  simp only [tx_zero] at h
  let U : Hy N := Micro.ampAlong A t (x 0)
  have gu : ‖U‖ ≲ Real.exp (r.μ*(x 0-t)) :=
    g.grows_rate (sp x) t (x 0) (ev_const.mpr (by rw [tx_sp]; exact hx)) ht
  have mul (a : Hy N) (b : Hy (Mat 10 2)) : ‖a * b‖ ≲ ‖a‖ * ‖b‖ := by
    change ‖matrixMulB a b‖ ≲ _
    exact Bound.trans (.of_le (.of_forall (norm_nonneg _)) (.of_forall (matrixMulB.le_opNorm₂ a b))) (by ugrow [])
  have h1 := mul U (m t)
  have h2 := (mul (Q 0 x) (U * m t)).congr
    (ht.mono fun ht => congrArg norm (eq _ ht)) (.of_forall rfl)
  have h3 : Real.exp (r.μ*(x 0-t)) * r.M t ≲ 1 := by
    refine Bound.trans (.of_ev_eq ?_) (.const (r.M (x 0)))
    apply Ev.of_forall
    intro; rw [M, M, ← Real.exp_add]; congr 1; ring
  by_contra ne
  have hn : 1 ≲ ‖f x‖ := by ugrow [show Ev (‖f x‖ ≠ 0) from .of_forall (norm_ne_zero_iff.mpr ne)]
  apply h
  change r.M t ≲ ‖m t‖
  ugrow [hn, h1, h2, h3, gu]

theorem lor (hx : x ∈ D) : Teq (fun s => Q s x * r.L s x) (fun _ => 0) := by
  let L : N →L[ℝ] Mat 10 2 →L[ℝ] Mat 10 2 := matrixMulB
  refine tangent_zero g.openPast.isOpen (f := r.error Q) (v := fun y s => r.vel s y)
    (c := fun y s => L (B r Q s y)) (p := fun y s => L (Q s y))
    (dvel g)
    (fun _ hy => L.differentiableAt.comp _ (p.dB g hy))
    (fun _ hy => L.differentiableAt.comp _ (p.Q_dir g hy).diff)
    (fun y hy => ?_) (fun y hy => ?_)
    p.past_q p.past_dq
    (fun _ sm df de cst _ hz => p.unique_error g sm df de cst hz) x hx
  · have dL := L_dir g hy
    have dQ := p.Q_dir g hy
    apply (dQ.mmul dL).trans
    have e : Teq (fun s => B r Q s y) (fun s => B r Q s y * Q s y) := by
      refine Teq.sub_zero ((p.dB g hy).matrix_mul dQ.diff) ?_
      have h := (p.law y hy).lor
      simp only [Matrix.mul_sub, Matrix.mul_one] at h
      exact h
    have h := e.mmul dL.refl
    simp only [B, Matrix.add_mul, Matrix.mul_assoc] at h
    change Teq _ (fun s => B r Q s y * (Q s y * r.L s y))
    simp only [B, Matrix.add_mul, Matrix.mul_assoc]
    exact h
  · have h := (p.law y hy).proj.mmul (L_dir g hy).refl
    simp only [Matrix.mul_assoc] at h
    exact h

omit p g [RetAPI] in
private lemma sandwich {m : ℕ} {L : ℝ → Mat 10 m} {Q K : ℝ → N}
    (hL : Teq L L) (hK : Teq K K) (hQL : Teq (fun s => Q s * L s) (fun _ => 0))
    (h : Teq (fun s => (1-Q s)ᵀ * K s * (1-Q s)) (fun _ => 0)) :
    Teq (fun s => (L s)ᵀ * K s * L s) (fun _ => 0) := by
  have t : Teq (fun s => (1-Q s) * L s) L := by
    simpa only [Matrix.sub_mul, Matrix.one_mul, sub_zero] using hL.sub hQL
  refine ((t.symm.transpose.mmul hK).mmul t.symm).trans ?_
  simpa only [Matrix.transpose_mul, Matrix.mul_assoc, Matrix.zero_mul, Matrix.mul_zero] using
    (hL.transpose.mmul h).mmul hL

private lemma gram_dir (hx : x ∈ D) :
    Dir (fun s => r.vel s x) x (r.gram S) (fun s => c s x • r.gram S s x) := by
  have L := L_dir g hx
  have ds := p.S_dir g hx
  let K (s : ℝ) := r.dir S s x + (r.rate s x)ᵀ * S s x + S s x * r.rate s x - c s x • S s x
  have hc := (hasDerivAt_delta (p.diff_c x hx)).differentiableAt
  have k : DifferentiableAt ℝ K 0 :=
    ((ds.eq.right.add ((drate g hx).matrix_transpose.matrix_mul ds.diff)).add
      (ds.diff.matrix_mul (drate g hx))).sub (hc.smul ds.diff)
  have e := sandwich L.refl (.refl k) (p.lor g hx) (p.law x hx).gram
  have d := (L.transpose.mmul ds).mmul L
  refine d.trans (Teq.sub_zero (hc.smul d.diff) (e.congr_left ?_))
  unfold gram
  filter_upwards with s
  simp only [K, Matrix.transpose_mul, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub,
    Matrix.sub_mul, Matrix.mul_assoc, Matrix.mul_smul, Matrix.smul_mul]
  abel

private def factor (c : ℝ → Z → ℝ) (x : Z) (t : ℝ) :=
  Real.exp (∫ u in t..x 0, onRay (c 0) (sp x) u)

omit [RetAPI] in
private lemma propagate {f : Z → E}
    (df : ∀ y ∈ D, DifferentiableAt ℝ f y)
    (de : ∀ y ∈ D, fderiv ℝ f y (r.vel 0 y) = c 0 y • f y)
    (hx : x ∈ D) {t} (ht : t ≤ x 0) :
    f x = factor c x t • f (tx t (sp x)) := by
  have e := solve_rate_ode isPreconnected_Iic (onRay_ct g p.dc0 hx)
    (onRay_deriv g df (h := fun y => c 0 y • f y) de hx) ht self_mem_Iic
  simpa only [factor, onRay, tx_sp] using e

private lemma intensity_eq (hx : x ∈ D) {t} (ht : t ≤ x 0) :
    r.intensity S 0 x = factor c x t * r.intensity S 0 (tx t (sp x)) :=
  congrArg (fun m => m 0 0)
    (p.propagate g (f := r.gram S 0)
      (fun _ hy => (p.gram_dir g hy).slices.self_of_nhds)
      (fun _ hy => (p.gram_dir g hy).eq.eq) hx ht)

theorem intensity_pos (hx : x ∈ D) : 0 < r.intensity S 0 x := by
  obtain ⟨t, ht, h⟩ := p.nonzero x hx
  rw [p.intensity_eq g hx ht]
  exact mul_pos (Real.exp_pos _) h

private lemma unique_rate {f : Z → E}
    (small : PastSmall D (r.intensity S 0) f)
    (df : ∀ y ∈ D, DifferentiableAt ℝ f y)
    (de : ∀ y ∈ D, fderiv ℝ f y (r.vel 0 y) = c 0 y • f y)
    (hx : x ∈ D) : f x = 0 := by
  obtain ⟨t, ht, h⟩ := small x hx
  by_contra ne
  apply h
  have a : ‖f x‖ ≲ factor c x t * ‖f (tx t (sp x))‖ := by
    refine .of_ev_eq ?_
    filter_upwards [ht] with i hi
    rw [p.propagate g df de hx hi, norm_smul, factor, Real.norm_of_nonneg (Real.exp_pos _).le]
  have b : factor c x t * r.intensity S 0 (tx t (sp x)) ≲ 1 :=
    Bound.trans (.of_ev_eq (ht.mono fun hi => (p.intensity_eq g hx hi).symm)) (.const _)
  ugrow [a, b, show Ev (‖f x‖ ≠ 0) from .of_forall (norm_ne_zero_iff.mpr ne)]

private lemma off_zero (hx : x ∈ D) : Teq (fun s => r.off S s x) (fun _ => 0) := by
  let L := ContinuousLinearMap.lsmul (E := M₂) ℝ ℝ
  have d (x) (hx : x ∈ D) :
      Dir (fun s => r.vel s x) x (r.off S) (fun s => L (c s x) (r.off S s x)) := by
    have h := (p.gram_dir g hx).map nonscalar
    simp only [map_smul] at h
    exact h
  exact tangent_zero g.openPast.isOpen (f := r.off S) (v := fun y s => r.vel s y)
    (c := fun y s => L (c s y)) (p := fun _ _ => ContinuousLinearMap.id ℝ _)
    (dvel g)
    (fun _ hy => L.differentiableAt.comp _ (hasDerivAt_delta (p.diff_c _ hy)).differentiableAt)
    (fun _ _ => differentiableAt_const _)
    d (fun _ hy => (d _ hy).refl) p.past_g p.past_dg
    (fun _ sm df de _ _ hz => p.unique_rate g sm df de hz) x hx

/-- Conformal Gram matrix through first order. -/
theorem gram_scalar (hx : x ∈ D) :
    Teq (fun s => (r.L s x)ᵀ * S s x * r.L s x) (fun s => r.intensity S s x • 1) := by
  let a : M₂ →L[ℝ] ℝ := LinearMap.toContinuousLinearMap
    { toFun := fun m => m 0 0, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
  have d : DifferentiableAt ℝ (fun s => r.intensity S s x) 0 :=
    ((p.gram_dir g hx).map a).diff
  exact Teq.sub_zero (d.smul (differentiableAt_const _)) (p.off_zero g hx)

end Polarity
end TailRun

/-! ## Past matching

Low-order errors used to verify the past conditions. Red (model)
data may not be smooth to all orders, so we track just the values and
first derivatives, not full `TJetAt`.
-/

structure TSize (w a : Hy ℝ) (f : Hy (ℝ → E)) : Prop where
  diff : Ev (DifferentiableAt ℝ f 0)
  base : ‖f 0‖ ≲ a
  tan : ‖deriv f 0‖ ≲ w * a

structure TPair (w η a : Hy ℝ) (f g : Hy (ℝ → E)) : Prop where
  left : TSize w a f
  right : TSize w a g
  error : TSize w (a * η) (fun s => f s - g s)

variable {w η a b : Hy ℝ}

lemma TJetAt.size {f : Hy (ℝ → X → E)} {x : Hy X}
    (h : TJetAt .base w a f x) :
    TSize w a (fun s => f s x) :=
  ⟨h.diff.mono fun hi => (hasDerivAt_delta hi).differentiableAt,
    Budget.bound_base.mp h.base.val, Budget.bound_base.mp h.tan.val⟩

namespace TSize

variable {f g : Hy (ℝ → E)}

lemma mono (h : TSize w a f) (hab : a ≲ b) : TSize w b f :=
  ⟨h.diff, h.base.trans hab, h.tan.trans (.mul (.refl _) hab)⟩

lemma congr (h : TSize w a f) (e : Ev (Teq f g)) : TSize w a g :=
  ⟨e.mono fun p => p.right, h.base.congr (e.mono fun p => congrArg norm p.eq) (.of_forall rfl),
    h.tan.congr (e.mono fun p => congrArg norm p.deriv) (.of_forall rfl)⟩

private def aff (f : ℝ → E) (s : ℝ) (_ : ℝ) := f 0 + s • deriv f 0

private lemma jet (h : TSize w a f) : TJetAt .base w a (aff f) 0 :=
  TJetAt.linearize (.const (Budget.bound_base.mpr h.base)) (.const (Budget.bound_base.mpr h.tan))

lemma add (h : TSize w a f) (k : TSize w a g) : TSize w a (fun s => f s + g s) := by
  refine (h.jet.add k.jet).size.congr ?_
  filter_upwards [h.diff, k.diff] with i hi ki using ((Teq.linearize hi).add (Teq.linearize ki)).symm

lemma map (L : E →L[ℝ] F) (h : TSize w a f) : TSize w a (fun s => L (f s)) :=
  (h.jet.map L).size.congr (h.diff.mono fun hi => (Teq.linearize hi).symm.map L)

lemma neg (h : TSize w a f) : TSize w a (fun s => -f s) :=
  h.map (-ContinuousLinearMap.id ℝ _)

lemma sub (h : TSize w a f) (k : TSize w a g) : TSize w a (fun s => f s - g s) := by
  simp only [sub_eq_add_neg]
  exact h.add k.neg

lemma prod {g : Hy (ℝ → F)} (h : TSize w a f) (k : TSize w a g) :
    TSize w a (fun s => (f s, g s)) := by
  refine (h.jet.prodMk k.jet).size.congr ?_
  filter_upwards [h.diff, k.diff] with i hi ki using ((Teq.linearize hi).prodMk (Teq.linearize ki)).symm

lemma bilinear (L : E →L[ℝ] F →L[ℝ] G) {g : Hy (ℝ → F)}
    (h : TSize w a f) (k : TSize w b g) : TSize w (a*b) (fun s => L (f s) (g s)) := by
  refine (h.jet.bilinear L k.jet).size.congr ?_
  filter_upwards [h.diff, k.diff] with i hi ki using
    ((Teq.linearize hi).bilinear L (Teq.linearize ki)).symm

lemma smooth {ψ : E → F} {x : E} (h : TSize w 1 f)
    (hx : Near (𝓝 x) (f 0)) (hψ : ContDiffAt ℝ ∞ ψ x) :
    TSize w 1 (fun s => ψ (f s)) := by
  have c := hψ.of_le (show 1 ≤ (∞ : ℕ∞ω) by decide)
  refine (h.jet.smooth hψ (by simpa only [aff, zero_smul, add_zero])).size.congr ?_
  filter_upwards [h.diff, hx.ev (c.eventually (by decide))] with i hi d using
    ((Teq.linearize hi).comp (d.differentiableAt (by decide))).symm

lemma smooth_sub [FiniteDimensional ℝ E] [CompleteSpace F]
    {ψ : E → F} {x : E} (h : TSize w 1 f) (k : TSize w 1 g)
    (e : TSize w η (fun s => f s - g s)) (hx : Near (𝓝 x) (f 0)) (hy : Near (𝓝 x) (g 0))
    (hψ : ∀ᶠ z in 𝓝 x, ContDiffAt ℝ ∞ ψ z) :
    TSize w η (fun s => ψ (f s) - ψ (g s)) := by
  have d : TJetAt .base w η (fun s t => aff f s t - aff g s t) 0 := by
    refine e.jet.cong ?_
    filter_upwards [h.diff, k.diff] with i hi ki s t
    simp only [aff, deriv_fun_sub hi ki, smul_sub]
    abel
  have mf : Near (𝓝 x) (aff f 0 0) := by simpa only [aff, zero_smul, add_zero]
  have mg : Near (𝓝 x) (aff g 0 0) := by simpa only [aff, zero_smul, add_zero]
  refine (h.jet.smooth_sub k.jet d mf mg hψ).size.congr ?_
  filter_upwards [h.diff, k.diff, hx.ev hψ, hy.ev hψ] with i hi ki df dg using
    (((Teq.linearize hi).comp (df.differentiableAt (by decide))).sub
      ((Teq.linearize ki).comp (dg.differentiableAt (by decide)))).symm

lemma zero : TSize w a (fun _ => (0:E)) :=
  (TJetAt.zero (B := .base) (x := (0:Hy ℝ))).size

end TSize

namespace TPair

variable {f g : Hy (ℝ → E)}

lemma refl (h : TSize w a f) : TPair w η a f f :=
  ⟨h, h, by simp only [sub_self]; exact .zero⟩

lemma of_right (k : TSize w a g) (e : TSize w (a*η) (fun s => f s - g s))
    (hη : η ≲ 1) : TPair w η a f g :=
  ⟨by simpa only [sub_add_cancel] using (e.mono (by ugrow [hη])).add k, k, e⟩

lemma mono (p : TPair w η a f g) (h : a ≲ b) : TPair w η b f g :=
  ⟨p.left.mono h, p.right.mono h, p.error.mono (.mul h (.refl _))⟩

lemma map (L : E →L[ℝ] F) (p : TPair w η a f g) :
    TPair w η a (fun s => L (f s)) (fun s => L (g s)) :=
  ⟨p.left.map L, p.right.map L, by simpa only [map_sub] using p.error.map L⟩

lemma prod {u v : Hy (ℝ → F)} (p : TPair w η a f g) (q : TPair w η a u v) :
    TPair w η a (fun s => (f s, u s)) (fun s => (g s, v s)) :=
  ⟨p.left.prod q.left, p.right.prod q.right, p.error.prod q.error⟩

lemma congr {u v : Hy (ℝ → E)} (p : TPair w η a f g) (l : Ev (Teq f u)) (r : Ev (Teq g v)) :
    TPair w η a u v :=
  ⟨p.left.congr l, p.right.congr r, p.error.congr (by
    filter_upwards [l, r] with i hi ki using hi.sub ki)⟩

lemma of_zero (p : TPair w η a f g) (e : Ev (Teq g (fun _ => 0))) : TSize w (a*η) f := by
  have h := (p.congr (p.left.diff.mono fun d => Teq.refl d) e).error
  simpa only [sub_zero] using h

lemma bilinear (L : E →L[ℝ] F →L[ℝ] G) {u v : Hy (ℝ → F)}
    (p : TPair w η a f g) (q : TPair w η b u v) :
    TPair w η (a*b) (fun s => L (f s) (u s)) (fun s => L (g s) (v s)) := by
  refine ⟨p.left.bilinear L q.left, p.right.bilinear L q.right, ?_⟩
  simpa only [map_sub, sub_apply, sub_add_sub_cancel] using
    ((p.error.bilinear L q.left).mono (b := a*b*η) (by ugrow [])).add
      ((p.right.bilinear L q.error).mono (by ugrow []))

lemma smooth [FiniteDimensional ℝ E] [CompleteSpace F]
    {ψ : E → F} {x : E} (p : TPair w η 1 f g)
    (hx : Near (𝓝 x) (f 0)) (hy : Near (𝓝 x) (g 0))
    (hψ : ∀ᶠ z in 𝓝 x, ContDiffAt ℝ ∞ ψ z) :
    TPair w η 1 (fun s => ψ (f s)) (fun s => ψ (g s)) :=
  ⟨p.left.smooth hx hψ.self_of_nhds, p.right.smooth hy hψ.self_of_nhds,
    p.left.smooth_sub p.right p.error hx hy hψ⟩

variable {i j k : Type} [Fintype i] [Fintype j] [Fintype k]
  {f g : Hy (ℝ → Matrix i j ℝ)}

lemma transpose (p : TPair w η a f g) :
    TPair w η a (fun s => (f s)ᵀ) (fun s => (g s)ᵀ) :=
  p.map (Matrix.transposeLinearEquiv i j ℝ ℝ).toLinearMap.toContinuousLinearMap

lemma mmul {u v : Hy (ℝ → Matrix j k ℝ)}
    (p : TPair w η a f g) (q : TPair w η b u v) :
    TPair w η (a*b) (fun s => f s * u s) (fun s => g s * v s) :=
  p.bilinear matrixMulB q

end TPair

namespace TailRun
open SmoothBranching.Wedge.TailRun

/-- Matching to red data at a point in the far past. -/
structure RedMatch (r : TailRun I)
    (Q S : ℝ → Z → N) (z : Hy Z) (Q₀ S₀ : Hy (ℝ → N)) : Prop where
  near_past : Near atBot (z 0)
  q : TPair (r.v (z 0)) (r.η (z 0)) 1 (fun s => Q s z) Q₀
  s : TPair (r.v (z 0)) (r.η (z 0)) 1 (fun s => S s z) S₀
  lor : Ev (Teq (fun s => Q₀ s * r.J s (z 0)) (fun _ => 0))
  gram : Ev (Teq (fun s => nonscalar ((r.J s (z 0))ᵀ * S₀ s * r.J s (z 0))) (fun _ => 0))
  pos : Ev (0 < ((r.J 0 (z 0))ᵀ * S₀ 0 * r.J 0 (z 0)) 0 0)
  lower : (r.M (z 0))^2 ≲ ((r.J 0 (z 0))ᵀ * S₀ 0 * r.J 0 (z 0)) 0 0

variable {r : TailRun I} {D : Set Z} {Q S : ℝ → Z → N}

private lemma exp_small {t : Hy ℝ} {a : ℝ} (ht : Near atBot t) (ha : 0 < a) :
    Real.exp (a*t) ≺ 1 := by
  have h := near_nhds_iff.mp ((ht.map (tendsto_id.const_mul_atBot ha)).map Real.tendsto_exp_atBot)
  simpa only [id_eq, dist_zero_right, Real.norm_eq_abs, Real.abs_exp] using h

lemma Good.small {t : Hy ℝ} (g : r.Good D) (ht : Near atBot t) :
    r.η t ≺ 1 ∧ r.v t * r.η t ≺ 1 := by
  simpa only [η, v, add_mul, Real.exp_add] using And.intro (exp_small ht g.pos) (exp_small ht g.add_pos)

private lemma rel_pos {x y : Hy ℝ} (h' : ‖x - y‖ ≺ y) (p : Ev (0 < y)) : Ev (0 < x) ∧ y ≲ x := by
  have h : x - y ≺ y := Bound.trans_strict (.of_abs_le (.of_forall (by simp))) h'
  constructor
  · filter_upwards [p, h.lt] with i hi e
    rw [abs_of_pos hi] at e
    linarith [(abs_lt.mp e).1]
  · by_contra n
    have : y ≺ y := by simpa using (show x ≺ y from n).sub h
    exact this (.refl _)

variable [RetAPI]

omit [RetAPI] in
private lemma TSize_small {f : Hy (ℝ → E)} (h : TSize w (a*η) f)
    (ha : Ev (a ≠ 0)) (e : η ≺ 1) (v : w * η ≺ 1) :
    ‖f 0‖ ≺ a ∧ ‖deriv f 0‖ ≺ a :=
  ⟨h.base.trans_strict (by ugrow [ha, e]), h.tan.trans_strict (by ugrow [ha, v])⟩

lemma RedMatch.estimates {z : Hy Z} {Q₀ S₀ : Hy (ℝ → N)}
    (m : RedMatch r Q S z Q₀ S₀) (g : r.Good D) (hz : Ev (z ∈ D)) :
    Ev (0 < r.intensity S 0 z) ∧
    ‖r.error Q 0 z‖ ≺ r.M (z 0) ∧ ‖delta (r.error Q) z‖ ≺ r.M (z 0) ∧
    ‖r.off S 0 z‖ ≺ r.intensity S 0 z ∧ ‖delta (r.off S) z‖ ≺ r.intensity S 0 z := by
  obtain ⟨e, v⟩ := g.small m.near_past
  have p : TPair (r.v (z 0)) (r.η (z 0)) (r.M (z 0)) (fun s => r.L s z) (fun s => r.J s (z 0)) :=
    ⟨(g.jet_L hz).size, (g.jet_J hz).size, (g.L_sub hz).size.mono (by ugrow [])⟩
  have E := ((m.q.mmul p).mono (b := r.M (z 0)) (by ugrow [])).of_zero m.lor
  have G := ((p.transpose.mmul m.s).mmul p).mono (b := (r.M (z 0))^2) (by ugrow [])
  have hn : Ev ((r.M (z 0))^2 ≠ 0) := .of_forall (pow_ne_zero _ (Real.exp_pos _).ne')
  let a : M₂ →L[ℝ] ℝ := LinearMap.toContinuousLinearMap
    { toFun := fun m => m 0 0, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
  have h := (TSize_small (G.map a).error hn e v).1
  change ‖r.intensity S 0 z - _‖ ≺ _ at h
  obtain ⟨hp, hl⟩ := rel_pos (h.trans_bound m.lower) m.pos
  obtain ⟨o, o'⟩ := TSize_small ((G.map nonscalar).of_zero m.gram) hn e v
  obtain ⟨k, k'⟩ := TSize_small E (.of_forall (Real.exp_pos _).ne') e v
  exact ⟨hp, k, k', o.trans_bound (m.lower.trans hl), o'.trans_bound (m.lower.trans hl)⟩

theorem Polarity.of_match {c : ℝ → Z → ℝ} (g : r.Good D)
    (cq : ∀ z ∈ D, ContDiffAt ℝ 2 (uncurry Q) (0, z))
    (cs : ∀ z ∈ D, ContDiffAt ℝ 2 (uncurry S) (0, z))
    (dc : ∀ z ∈ D, DifferentiableAt ℝ (uncurry c) (0, z))
    (law : ∀ z ∈ D, TPolar (fun s => Q s z) (fun s => S s z)
      (fun s => r.dir Q s z) (fun s => r.dir S s z) (fun s => r.rate s z) (fun s => c s z))
    (m : ∀ x ∈ D, ∀ t : Hy ℝ, Near atBot t →
      ∃ Q₀ S₀ : Hy (ℝ → N), RedMatch r Q S (tx t (sp x)) Q₀ S₀) :
    Polarity r Q S c D := by
  obtain ⟨t, ht⟩ := exists_near (atBot : Filter ℝ)
  have e (x : Z) : Ev (t ≤ x 0) := ht.ev (eventually_le_atBot _)
  have a (x) (hx : x ∈ D) := ((m x hx t ht).choose_spec.choose_spec).estimates g
    ((e x).mono fun h => mem g hx h)
  refine ⟨cq, cs, dc, law, fun x hx => ev_const.mp ?_,
    fun x hx => ⟨t, e x, (a x hx).2.1⟩, fun x hx => ⟨t, e x, (a x hx).2.2.1⟩,
    fun x hx => ⟨t, e x, (a x hx).2.2.2.1⟩, fun x hx => ⟨t, e x, (a x hx).2.2.2.2⟩⟩
  filter_upwards [e x, (a x hx).1] with i hi ki using ⟨t, hi, ki⟩

end TailRun

end
end

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Wedge
