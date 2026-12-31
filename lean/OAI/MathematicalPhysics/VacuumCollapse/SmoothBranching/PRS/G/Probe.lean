module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.G.Probe.Probe
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManODEPath
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManTendsCompact
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManCoordsIterated
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.TensorRing.Gen
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.TacticTangent

/-!
# Geometric probe by radial prediction

Here `a` and `b` usually denote the background metric and its tangent.
Try predicting a solution of the Lie equation with zero rim value.
Along rays from a point in the rim we integrate the prolonged
equation — a first-order ODE for value and derivative. Stability
wherever this is safe yields an open test. In the absence of a
`LinProbe`, prediction succeeds on any regular slab.

Exponential decay (with derivatives) for the solution on an
echoing background with fast tangent follows by rescaling and applying the same
radial stability argument on a compactum.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.G.Probe

set_option autoImplicit false

noncomputable section
section
open SmoothBranching.Extensions
open scoped Extensions.Matrix SmoothAt TangentTactic TensorRing.Gen

open _root_.Set _root_.Filter
open scoped Topology Matrix Matrix.Norms.Elementwise _root_.ContDiff
open scoped FastInstances FastInstances.Elementwise FastInstances.Normed

sb_fix_matrix

/-! ## Rays -/

def rim : Set (V 4) := {x | 0.12 < rad (sp x)}

lemma isOpen_dom {T : ℝ} : IsOpen (dom T) :=
  (isOpen_lt (continuous_apply 0) continuous_const).inter
    (isOpen_lt (continuous_rad.comp continuous_sp) continuous_const)

lemma isOpen_rim : IsOpen rim :=
  isOpen_lt continuous_const (continuous_rad.comp continuous_sp)

lemma dom_mono {T T' : ℝ} (h : T ≤ T') : dom T ⊆ dom T' :=
  fun _ hx => ⟨hx.1.trans_le h, hx.2⟩

lemma dom_shift {x : V 4} {T : ℝ} (hx : x ∈ dom T) (u : ℝ) :
    x + tx u 0 ∈ dom (T + u) := by
  simpa only [dom, mem_ofPred, Pi.add_apply, tx_zero, sp_add,
    sp_tx, add_zero, add_lt_add_iff_right] using hx

def base (x : V 4) : V 4 :=
  tx (x 0) (Pi.single 0 0.1205)

def dirTo (x : V 4) := x - base x

def ray (x : V 4) (s : ℝ) : V 4 :=
  base x + s • dirTo x

lemma ray_one (x : V 4) : ray x 1 = x := by simp [ray, dirTo]

lemma rad_base (x : V 4) : rad (sp (base x)) = 0.1205 := by
  rw [base, sp_tx]
  unfold rad
  rw [dotProduct_single, Pi.single_eq_same, Real.sqrt_mul_self (by norm_num)]

lemma ray_zero_rim (x : V 4) : ray x 0 ∈ rim := by
  rw [ray, zero_smul, add_zero]
  change 0.12 < rad _
  rw [rad_base]
  norm_num

variable {x : V 4} {T : ℝ} {k : ℕ∞ω}

lemma ray_mem {s : ℝ} (hx : x ∈ dom T) (hs : s ∈ uIcc (0 : ℝ) 1) :
    ray x s ∈ dom T := by
  constructor
  · simpa only [ray, dirTo, base, Pi.add_apply, Pi.smul_apply, Pi.sub_apply, tx_zero,
      sub_self, smul_zero, add_zero] using hx.1
  rw [uIcc_of_le zero_le_one] at hs
  have e : ray x s = (1 - s) • base x + s • x := by
    rw [ray, dirTo, smul_sub, sub_smul, one_smul]; abel
  rw [e, sp_add, sp_smul, sp_smul]
  apply (rad_add_le ..).trans_lt
  rw [rad_smul, rad_smul, rad_base, abs_of_nonneg hs.1,
    abs_of_nonneg (sub_nonneg.mpr hs.2)]
  rcases hs.1.eq_or_lt with h | h
  · rw [← h]; norm_num
  · linarith only [mul_lt_mul_of_pos_left hx.2 h, hs.2]

lemma hasDerivAt_ray (x : V 4) (s : ℝ) : HasDerivAt (ray x) (dirTo x) s := by
  have h := ((hasDerivAt_id' s).smul_const (dirTo x)).const_add (base x)
  rwa [one_smul] at h

lemma cd_base : ContDiffAt ℝ k base x :=
  (contDiffAt_apply ..).tx contDiffAt_const

lemma cd_dirTo : ContDiffAt ℝ k dirTo x := contDiffAt_id.sub cd_base

lemma cd_ray {p} : ContDiffAt ℝ k (Function.uncurry ray) p :=
  (cd_base.comp p contDiffAt_fst).add
    (contDiffAt_snd.smul (cd_dirTo.comp p contDiffAt_fst))

/-! ## Lie solutions and robust obstructions -/

variable {ι : Type} {l : Filter ι} {a b : Field} {T' : ℝ} {Y : V 4 → V 4}

structure Solution (T : ℝ) (a b : Field) (Y : V 4 → V 4) : Prop where
  symm : ∀ x ∈ dom T, (a x).IsSymm
  cd : ∀ x ∈ dom T, ContDiffAt ℝ 2 Y x
  zero : ∀ x ∈ dom T, x ∈ rim → Y x = 0
  lie : EqOn b (Lie a Y) (dom T)

lemma PureLie.solution (h : PureLie T a b) : ∃ Y, Solution T a b Y := by
  obtain ⟨ha, Y, hy, hr, hb⟩ := h
  exact ⟨Y, ha, hy, hr, hb⟩

lemma Solution.pure (h : Solution T a b Y) : PureLie T a b :=
  ⟨h.symm, Y, h.cd, h.zero, h.lie⟩

lemma Solution.mono (h : Solution T a b Y) (hle : T' ≤ T) : Solution T' a b Y where
  symm x hx := h.symm x (dom_mono hle hx)
  cd x hx := h.cd x (dom_mono hle hx)
  zero x hx := h.zero x (dom_mono hle hx)
  lie := h.lie.mono (dom_mono hle)

lemma Solution.shift {u : ℝ} (h : Solution (T + u) a b Y) :
    Solution T (view u a) (view u b) (Y ∘ (· + tx u 0)) where
  symm x hx := (h.symm _ (dom_shift hx u)).smul _
  cd x hx := (h.cd _ (dom_shift hx u)).comp x (contDiffAt_id.add contDiffAt_const)
  zero x hx hr := h.zero _ (dom_shift hx u) (by simpa [rim, sp_add] using hr)
  lie := by
    intro x hx
    have he : jacmat (Y ∘ (· + tx u 0)) x = jacmat Y (x + tx u 0) := by
      ext i j
      simp [jacmat_apply, pd, Function.comp_def, fderiv_comp_add_right]
    rw [view, h.lie (dom_shift hx u), Lie, Lie, he]
    rw [show view u a = Real.exp (-2 * u) • (fun x => a (x + tx u 0)) from rfl,
      fderiv_const_smul_field, Pi.smul_apply, fderiv_comp_add_right]
    simp [smul_add]

lemma Solution.smul (h : Solution T a b Y) (c : ℝ) : Solution T a (c • b) (c • Y) where
  symm := h.symm
  cd x hx := contDiffAt_const.smul (h.cd x hx)
  zero x hx hr := by rw [Pi.smul_apply, h.zero x hx hr, smul_zero]
  lie := by
    intro x hx
    rw [Pi.smul_apply, h.lie hx, Lie, Lie]
    have he : jacmat (c • Y) x = c • jacmat Y x := by
      ext i j
      simp [jacmat_apply, pd, fderiv_const_smul_field]
    rw [he]
    simp [smul_add]

lemma PureLie.mono (h : PureLie T a b) (hle : T' ≤ T) : PureLie T' a b :=
  h.solution.elim fun _ hy => (hy.mono hle).pure

lemma PureLie.shift {u : ℝ} (h : PureLie (T + u) a b) : PureLie T (view u a) (view u b) :=
  h.solution.elim fun _ hy => hy.shift.pure

lemma Solution.congr {c d} (h : Solution T a b Y) (ha : EqOn a c (dom T))
    (hb : EqOn b d (dom T)) : Solution T c d Y := by
  refine ⟨fun _ hx => ha hx ▸ h.symm _ hx, h.cd, h.zero, fun x hx => ?_⟩
  have he : a =ᶠ[𝓝 x] c := (isOpen_dom.eventually_mem hx).mono fun _ hx => ha hx
  rw [← hb hx, h.lie hx, Lie, Lie, he.fderiv_eq, ha hx]

lemma PureLie.congr {c d} (h : PureLie T a b) (ha : EqOn a c (dom T))
    (hb : EqOn b d (dom T)) : PureLie T c d :=
  h.solution.elim fun _ hy => (hy.congr ha hb).pure
lemma LinProbe.persist {a' b' : ι → Field} (h : LinProbe T a b)
    (ha : TendsCOn 3 l a' a (dom T)) (hb : TendsCOn 3 l b' b (dom T)) :
    ∀ᶠ i in l, LinProbe T (a' i) (b' i) := by
  obtain ⟨P, hs, hp, hn⟩ := h
  filter_upwards [hs hp ha hb] with i hi using ⟨P, hs, hi, hn⟩

lemma LinProbe.mono (h : LinProbe T a b) (hle : T ≤ T') : LinProbe T' a b := by
  obtain ⟨P, hs, hp, hn⟩ := h
  refine ⟨P, ?_, hp, fun _ _ hm h => hn _ _ hm (h.mono hle)⟩
  intro _ _ _ _ _ _ h ha hb
  exact hs h (ha.mono (dom_mono hle)) (hb.mono (dom_mono hle))

lemma tends_congr {a' : ι → Field} (ha : TendsCOn k l a' a (dom T))
    (he : EqOn a b (dom T)) : TendsCOn k l a' b (dom T) :=
  fun _ hx => (ha _ hx).congr (.of_forall fun _ => rfl)
    ((isOpen_dom.eventually_mem hx).mono fun _ hy => he hy)

lemma LinProbe.congr {c d} (h : LinProbe T a b) (ha : EqOn a c (dom T))
    (hb : EqOn b d (dom T)) : LinProbe T c d := by
  obtain ⟨P, hs, hp, hn⟩ := h
  refine ⟨fun c d => ∃ a b, EqOn c a (dom T) ∧ EqOn d b (dom T) ∧ P a b, ?_,
    ⟨_, _, ha.symm, hb.symm, hp⟩, ?_⟩
  · rintro _ _ _ _ _ _ ⟨_, _, hc, hd, hp⟩ hc' hd'
    filter_upwards [hs hp (tends_congr hc' hc) (tends_congr hd' hd)] with i hi
    exact ⟨_, _, fun _ _ => rfl, fun _ _ => rfl, hi⟩
  · rintro _ _ ⟨_, _, hc, hd, hp⟩ h
    exact hn _ _ hp (h.congr hc hd)

lemma tends_shift {u : ℝ} {a' : ι → Field} (h : TendsCOn k l a' a (dom (T + u))) :
    TendsCOn k l (fun i => view u (a' i)) (view u a) (dom T) := by
  intro x hx
  have t := (tendsCAt_id (x := x) (n := k) (l := l)).add
    (tendsCAt_fixed (c := tx u 0))
  exact (tendsCAt_fixed (c := Real.exp (-2 * u))).smul
    (t.andThen (h _ (dom_shift hx u)))

lemma LinProbe.of_shift {u : ℝ} (h : LinProbe T (view u a) (view u b)) :
    LinProbe (T + u) a b := by
  obtain ⟨P, hs, hp, hn⟩ := h
  exact ⟨fun a b => P (view u a) (view u b),
    fun h ha hb => hs h (tends_shift ha) (tends_shift hb), hp,
    fun _ _ hp h => hn _ _ hp h.shift⟩

lemma view_cancel (u : ℝ) (a : Field) : view (-u) (view u a) = a := by
  funext x
  have he : (tx (-u) 0 : V 4) = -tx u 0 := by simpa using tx_neg (n := 3) u 0
  rw [view, view, he, neg_add_cancel_right, smul_smul, ← Real.exp_add,
    mul_neg, neg_add_cancel, Real.exp_zero, one_smul]

lemma linProbe_shift_iff {u : ℝ} :
    LinProbe T (view u a) (view u b) ↔ LinProbe (T + u) a b := by
  refine ⟨LinProbe.of_shift, fun h => ?_⟩
  rw [← add_neg_cancel_right T u]
  apply LinProbe.of_shift
  rwa [view_cancel, view_cancel]

lemma LinProbe.smul {c : ℝ} (h : LinProbe T a b) (hc : c ≠ 0) : LinProbe T a (c • b) := by
  obtain ⟨P, hs, hp, hn⟩ := h
  refine ⟨fun a b => P a (c⁻¹ • b), ?_, by beta_reduce; rwa [inv_smul_smul₀ hc], ?_⟩
  · intro _ _ _ _ _ _ hp ha hb
    exact hs hp ha (fun x hx => (tendsCAt_fixed (c := c⁻¹)).smul (hb x hx))
  · intro _ _ hp h
    exact hn _ _ hp (h.solution.elim fun _ hy => (hy.smul c⁻¹).pure)

/-! ## Prolonging the Lie equation -/

abbrev State := V 4 × Mat 4 4

abbrev D1 := Fin 4 → Mat 4 4
abbrev D2 := Fin 4 → D1

/-- The differentiated right-hand side for
`g_lj * ∂_i J^l_k + g_kl * ∂_i J^l_j`. -/
def force (da : D1) (dda : D2) (db : D1) (q : State) (i : Fin 4) : Mat 4 4 :=
  db i - (∑ s, (q.1 s • dda i s + q.2 s i • da s)) - (q.2)ᵀ * da i - da i * q.2

/-- ODE in direction v for `(Y, J=∂Y)`. -/
def prolonged (a : Mat 4 4) (f : D1) (J : Mat 4 4) (v : V 4) : State :=
  (J *ᵥ v, Matrix.of fun k j => ∑ i, ∑ s,
    v i * a⁻¹ k s * ((f i s j + f j s i - f s i j) / 2))

abbrev Data := Mat 4 4 × D1 × D2 × D1

def law (d : Data) (v : V 4) (q : State) :=
  prolonged d.1 (force d.2.1 d.2.2.1 d.2.2.2 q) q.2 v

def payload (a b : Field) (x : V 4) : Data :=
  (a x, fun i => pd i a x, fun i j => pd i (pd j a) x, fun i => pd i b x)

def jet (Y : V 4 → V 4) (x : V 4) : State := (Y x, jacmat Y x)

def pdLie (a b : Field) (Y : V 4 → V 4) (x : V 4) (i : Fin 4) : Mat 4 4 :=
  force (payload a b x).2.1 (payload a b x).2.2.1 (payload a b x).2.2.2 (jet Y x) i

lemma Solution.dt (h : Solution T a b Y) (hx : x ∈ dom T)
    (ha : ContDiffAt ℝ 2 a x) (i : Fin 4) :
    pdLie a b Y x i = (pd i (jacmat Y) x)ᵀ * a x + a x * pd i (jacmat Y) x := by
  have he : b =ᶠ[𝓝 x] fun x =>
      (∑ s, Y x s • pd s a x) + ((jacmat Y x)ᵀ * a x + a x * jacmat Y x) := by
    filter_upwards [isOpen_dom.eventually_mem hx] with y hy
    rw [h.lie hy, Lie, fderiv_apply_eq_sum_pd]
  have hY := h.cd _ hx
  have dj : DifferentiableAt ℝ (jacmat Y) x :=
    (hY.jacmat (r := 1) le_rfl).differentiableAt (by decide)
  dsimp [pdLie, force, payload, jet]
  rw [he.pd_eq]
  tangent_deriv
  · simp only [Finset.sum_add_distrib, jacmat_apply]
    abel
  · exact hY.differentiableAt (by decide)
  · intro j
    exact (ha.pd j (show (1 : ℕ∞ω) + 1 ≤ 2 from le_rfl)).differentiableAt (by decide)
  · exact dj
  · exact ha.differentiableAt (by decide)

lemma cd_jet (h : ContDiffAt ℝ 2 Y x) : ContDiffAt ℝ 1 (jet Y) x :=
  (h.of_le (by decide)).prodMk (h.jacmat le_rfl)

lemma mixed_jac (h : ContDiffAt ℝ 2 Y x) (i k j : Fin 4) :
    pd i (jacmat Y) x k j = pd j (jacmat Y) x k i := by
  have he (i j) : pd i (jacmat Y) x k j = pd i (pd j Y) x k := by
    calc
      _ = pd i (fun z => jacmat Y z k j) x := by
        tangent_deriv
        rfl
        exact (h.jacmat (r := 1) le_rfl).differentiableAt (by decide)
      _ = _ := pd_apply ((h.pd j (show (1 : ℕ∞ω) + 1 ≤ 2 from le_rfl)).differentiableAt
        (by decide)) k
  rw [he, he, pd_comm h]

lemma Solution.prolong (h : Solution T a b Y) (hx : x ∈ dom T)
    (ha : ContDiffAt ℝ 2 a x) (hd : (a x).det ≠ 0) (v : V 4) :
    fderiv ℝ (jet Y) x v = law (payload a b x) v (jet Y x) := by
  have hy := h.cd x hx
  change _ = prolonged (a x) (pdLie a b Y x) (jacmat Y x) v
  unfold prolonged jet
  tangent_deriv
  · rw [jacmat_mulVec, Prod.mk.injEq, and_iff_right rfl]
    rw [fderiv_apply_eq_sum_pd]
    ext k j
    simp only [Matrix.sum_apply, Matrix.smul_apply, Matrix.of_apply, h.dt hx ha,
      Matrix.add_apply, Matrix.mul_apply, Matrix.transpose_apply]
    have he (i j) : ∑ k, (a x)⁻¹ i k * a x k j = if i = j then 1 else 0 := by
      rw [← Matrix.mul_apply, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hd),
        Matrix.one_apply]
    tensor_ring! [mixed_jac hy, (h.symm x hx).apply, he]
  · exact hy.differentiableAt (by decide)
  · exact (hy.jacmat (r := 1) le_rfl).differentiableAt (by decide)

lemma affine_ode {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (f : ℝ → E → E) {I} {s : ℝ} (hI : IsPreconnected I) (hs : s ∈ I)
    (hf : ∀ t ∈ I, ContDiffAt ℝ 1 (Function.uncurry f) (t, 0))
    (he : ∀ (t r : ℝ) (v : E), f t (r • v) = r • f t v + (1 - r) • f t 0) :
    ∃ γ, γ s = 0 ∧ ∀ t ∈ I, HasDerivWithinAt γ (f t (γ t)) I t := by
  have hA : ContinuousOn (fun t => fderiv ℝ (f t) 0) I :=
    fun t ht => ((hf t ht).fderiv contDiffAt_const
      (by decide : (0 : ℕ∞ω) + 1 ≤ 1)).continuousAt.continuousWithinAt
  have hb : ContinuousOn (fun t => f t 0) I :=
    fun t ht => ((hf t ht).comp t (g := Function.uncurry f)
      (contDiffAt_id.prodMk contDiffAt_const)).continuousAt.continuousWithinAt
  obtain ⟨γ, hz, hγ⟩ := exists_linear_ode hI hA hb hs 0
  refine ⟨γ, hz, fun t ht => ?_⟩
  have hd : DifferentiableAt ℝ (f t) 0 := ((hf t ht).comp (0 : E)
    (contDiffAt_const.prodMk contDiffAt_id)).differentiableAt (by decide)
  have e (v : E) := congrArg (fun h => deriv h (0 : ℝ)) (funext (fun r => he t r v))
  have e := e (γ t)
  tangent_deriv at e
  · simp [← sub_eq_add_neg] at e
    rw [← eq_sub_iff_add_eq.mp e]
    exact hγ _ ht
  · rwa [zero_smul]

lemma force_scale (da : D1) (dda : D2) (db : D1) (q : State) (r : ℝ) (i) :
    force da dda db (r • q) i = r • force da dda db q i +
      (1 - r) • force da dda db 0 i := by
  simp [force, smul_add, smul_sub, sub_smul, Finset.smul_sum, smul_eq_mul, smul_smul]
  abel

lemma law_scale (d : Data) (v : V 4) (q : State) (r : ℝ) :
    law d v (r • q) = r • law d v q + (1 - r) • law d v 0 := by
  unfold law prolonged
  simp_rw [force_scale]
  apply Prod.ext
  · simp only [Prod.fst_add, Prod.smul_fst, Prod.smul_snd, Matrix.smul_mulVec, Prod.snd_zero,
      Matrix.zero_mulVec, smul_zero, add_zero]
  · ext i j
    simp only [Prod.snd_add, Prod.smul_snd, Matrix.of_apply, Matrix.add_apply, Matrix.smul_apply]
    tensor_ring

lemma cd_law {z : Data × V 4 × State} (h : z.1.1.det ≠ 0) :
    ContDiffAt ℝ k (fun z : Data × V 4 × State => law z.1 z.2.1 z.2.2) z := by
  unfold law prolonged force
  smooth_at
  exact h

/-! ## Radial prediction -/

def field (a b : Field) (x : V 4) (t : ℝ) (q : State) :=
  law (payload a b (ray x t)) (dirTo x) q

def rhs (a b : Field) (z : ℝ × V 4 × State) : V 4 × State :=
  (0, field a b z.2.1 z.1 z.2.2)

def prediction (a b : Field) (x : V 4) : V 4 :=
  ((odeC (rhs a b)).flow 0 (x, 0) 1).2.1

def Regular (a b : Field) (x : V 4) :=
  ContDiffAt ℝ 3 a x ∧ ContDiffAt ℝ 3 b x ∧ (a x).det ≠ 0

def Safe (a b : Field) (x : V 4) :=
  ∀ t ∈ uIcc (0 : ℝ) 1, Regular a b (ray x t)

variable {a' b' : ι → Field}

lemma tends_payload (ha : TendsCAt (k + 1 + 1) l a' a x) (hb : TendsCAt (k + 1 + 1) l b' b x) :
    TendsCAt k l (fun i => payload (a' i) (b' i)) (payload a b) x := by
  have u : k ≤ k + 1 := le_self_add
  have hd i : TendsCAt (k + 1) l (fun j => pd i (a' j)) (pd i a) x :=
    (ha.fderiv_right le_rfl).clm_apply tendsCAt_fixed
  refine .prodMk (ha.of_le (u.trans le_self_add)) ((TendsCAt.pi fun i => (hd i).of_le u).prodMk ?_)
  refine .prodMk (.pi fun i => .pi fun j => ?_) (.pi fun i => ?_)
  · exact ((hd j).fderiv_right le_rfl).clm_apply tendsCAt_fixed
  · exact (hb.fderiv_right le_self_add).clm_apply tendsCAt_fixed

lemma tends_rhs {t : ℝ} {q : State}
    (ha : TendsCAt (k + 1 + 1) l a' a (ray x t)) (hb : TendsCAt (k + 1 + 1) l b' b (ray x t))
    (hd : (a (ray x t)).det ≠ 0) :
    TendsCAt k l (fun i => rhs (a' i) (b' i)) (rhs a b) (t, x, q) := by
  have hr : ContDiffAt ℝ k (fun z => ray z.2.1 z.1) (t, x, q) :=
    cd_ray.comp _ (contDiffAt_snd.fst.prodMk contDiffAt_fst)
  have hv : ContDiffAt ℝ k (fun z => (dirTo z.2.1, z.2.2)) (t, x, q) :=
    (cd_dirTo.comp _ contDiffAt_snd.fst).prodMk contDiffAt_snd.snd
  exact tendsCAt_fixed.prodMk (((hr.tendsCAt.andThen (tends_payload ha hb)).prodMk
    hv.tendsCAt).post (cd_law hd))

lemma Safe.cd_rhs (h : Safe a b x) {t} (ht : t ∈ uIcc (0 : ℝ) 1) (q) :
    ContDiffAt ℝ 1 (rhs a b) (t, x, q) := by
  obtain ⟨ha, hb, hd⟩ := h t ht
  exact (tends_rhs (l := pure ()) (a' := fun _ => a) (b' := fun _ => b)
    ha.tendsCAt hb.tendsCAt hd).contDiffAt

def Trajectory (a b : Field) (x : V 4) (γ : ℝ → State) : Prop :=
  γ 0 = 0 ∧ ∀ t ∈ uIcc (0 : ℝ) 1, HasDerivWithinAt γ (field a b x t (γ t)) (uIcc (0 : ℝ) 1) t

variable {γ : ℝ → State}

lemma Safe.exists_trajectory (h : Safe a b x) : ∃ γ, Trajectory a b x γ := by
  refine affine_ode _ isPreconnected_uIcc left_mem_uIcc ?_ (fun _ _ _ => law_scale ..)
  intro t ht
  exact ((h.cd_rhs ht 0).comp (t, 0)
    (contDiffAt_fst.prodMk (contDiffAt_const.prodMk contDiffAt_snd))).snd

lemma Trajectory.sol (h : Trajectory a b x γ) (hs : Safe a b x) :
    (odeC (rhs a b)).Sol (fun t => (x, γ t)) (uIcc (0 : ℝ) 1) :=
  fun t ht => ⟨mem_ofPred.mpr (hs.cd_rhs ht _),
    (hasDerivWithinAt_const ..).prodMk (h.2 t ht)⟩

lemma Trajectory.flow (h : Trajectory a b x γ) (hs : Safe a b x) {t} (ht : t ∈ uIcc (0 : ℝ) 1) :
    (odeC (rhs a b)).flow 0 (x, 0) t = (x, γ t) := by
  rw [← h.1]
  exact (odeC_good _).eq_of_sol isPreconnected_uIcc (h.sol hs) left_mem_uIcc ht

lemma Trajectory.prediction (h : Trajectory a b x γ) (hs : Safe a b x) :
    prediction a b x = (γ 1).1 := by
  rw [Probe.prediction, h.flow hs right_mem_uIcc]

lemma Safe.tends_prediction (h : Safe a b x) (hx : x ∈ dom T)
    (ha : TendsCOn (k + 1 + 1) l a' a (dom T)) (hb : TendsCOn (k + 1 + 1) l b' b (dom T))
    (hk : 1 ≤ k) (hk' : k ≠ ω) :
    TendsCAt k l (fun i => prediction (a' i) (b' i)) (prediction a b) x := by
  obtain ⟨γ, hγ⟩ := h.exists_trajectory
  have hl : (odeC (rhs a b)).Lives 0 (x, 0) 1 := ⟨_, hγ.sol h, Prod.ext rfl hγ.1⟩
  have hh (t) (ht : t ∈ uIcc (0 : ℝ) 1) :
      TendsCAt k l (fun i => rhs (a' i) (b' i)) (rhs a b)
        (t, (odeC (rhs a b)).flow 0 (x, 0) t) := by
    rw [hγ.flow h ht]
    exact tends_rhs (ha _ (ray_mem hx ht)) (hb _ (ray_mem hx ht)) (h t ht).2.2
  obtain ⟨d, _⟩ := (odeC_good _).tendsCAt_flowMap hl
    (.of_forall fun i => odeC_good (rhs (a' i) (b' i))) hk hk'
    (fun t ht => (hh t ht).eventually_contDiffAt hk (by decide)) hh
  have dc : ContDiffAt ℝ k (fun y => ((0 : ℝ), (y, (0 : State)), (1 : ℝ))) x :=
    contDiffAt_const.prodMk ((contDiffAt_id.prodMk contDiffAt_const).prodMk contDiffAt_const)
  exact (dc.tendsCAt.andThen d).snd.fst

lemma Safe.persist (h : Safe a b x) {x' : ι → V 4} (hx : Tendsto x' l (𝓝 x))
    (hr : ∀ t ∈ uIcc (0 : ℝ) 1,
      TendsCAt 3 l a' a (ray x t) ∧ TendsCAt 3 l b' b (ray x t)) :
    ∀ᶠ i in l, Safe (a' i) (b' i) (x' i) := by
  refine isCompact_uIcc.eventually_all (fun t ht => ?_)
  obtain ⟨ha, hb⟩ := hr t ht
  have hc := (cd_ray (p := (x, t)) (k := 0)).continuousAt
  have hh := (tendsto_fst (f := l)).prodMk
    (hc.tendsto.comp ((hx.comp tendsto_fst).prodMk_nhds tendsto_snd))
  have hd := (ha.post contDiffAt_id.matrix_det).tendsto
  exact hh.eventually ((ha.eventually_contDiffAt le_rfl (by decide)).and
    ((hb.eventually_contDiffAt le_rfl (by decide)).and
      (hd.eventually (eventually_ne_nhds (h t ht).2.2))))

lemma Safe.near (h : Safe a b x) : ∀ᶠ y in 𝓝 x, Safe a b y :=
  h.persist tendsto_id (fun t ht => ⟨(h t ht).1.tendsCAt, (h t ht).2.1.tendsCAt⟩)

lemma jac_zero : jacmat (fun _ => (0 : V 4)) x = 0 := by
  ext i j
  simp [jacmat_apply, pd]

lemma Solution.prediction_eq (h : Solution T a b Y) (hx : x ∈ dom T) (hs : Safe a b x) :
    prediction a b x = Y x := by
  have hγ : Trajectory a b x (jet Y ∘ ray x) := by
    constructor
    · have he : Y =ᶠ[𝓝 (ray x 0)] fun _ => 0 := by
        filter_upwards [isOpen_dom.eventually_mem (ray_mem hx left_mem_uIcc),
          isOpen_rim.eventually_mem (ray_zero_rim x)] using h.zero
      rw [Function.comp_apply, jet, he.eq_of_nhds, he.jacmat_eq, jac_zero]
      rfl
    · intro t ht
      have hy := ray_mem hx ht
      obtain ⟨ha, _, hd⟩ := hs t ht
      have dj := (cd_jet (h.cd _ hy)).differentiableAt (by decide)
      rw [Function.comp_apply, field, ← h.prolong hy (ha.of_le (by decide)) hd]
      exact (dj.hasFDerivAt.comp_hasDerivAt t (hasDerivAt_ray x t)).hasDerivWithinAt
  rw [hγ.prediction hs, Function.comp_apply, ray_one, jet]

lemma zero_law (a : Field) (x v : V 4) : law (payload a 0 x) v 0 = 0 := by
  simp [law, payload, prolonged, force, pd]
  rfl

lemma prediction_zero (h : Safe a 0 x) : prediction a 0 x = 0 := by
  have hγ : Trajectory a 0 x (fun _ => 0) := by
    refine ⟨rfl, fun t _ => ?_⟩
    rw [field, zero_law]
    exact hasDerivWithinAt_const ..
  exact hγ.prediction h

/-! ## A stable test -/

lemma tends_lie {Y' : ι → V 4 → V 4}
    (ha : TendsCAt (k + 1) l a' a x) (hy : TendsCAt (k + 1) l Y' Y x) :
    TendsCAt k l (fun i => Lie (a' i) (Y' i)) (Lie a Y) x := by
  have hj : TendsCAt k l (fun i => jacmat (Y' i)) (jacmat Y) x := by
    apply TendsCAt.pi
    intro i
    apply TendsCAt.pi
    intro j
    exact (((hy.fderiv_right le_rfl).clm_apply (tendsCAt_fixed (c := Pi.single j 1))).post
      (contDiffAt_apply ℝ ℝ i _))
  exact ((ha.fderiv_right le_rfl).clm_apply (hy.of_le le_self_add)).add
    (((ha.of_le le_self_add).prodMk hj).post
      ((contDiffAt_snd.matrix_transpose.matrix_mul contDiffAt_fst).add
        (contDiffAt_fst.matrix_mul contDiffAt_snd)))

/-- Failure of any of these pointwise conditions is a stable test,
provided the ray is safe. -/
def Pass (a b : Field) (x : V 4) : Prop :=
  (a x).IsSymm ∧ b x = Lie a (prediction a b) x ∧ (x ∈ rim → prediction a b x = 0)

lemma PureLie.pass (h : PureLie T a b) (hx : x ∈ dom T) (hs : Safe a b x) : Pass a b x := by
  obtain ⟨Y, h⟩ := h.solution
  have he : prediction a b =ᶠ[𝓝 x] Y := by
    filter_upwards [isOpen_dom.eventually_mem hx, hs.near] using fun _ => h.prediction_eq
  rw [Pass, Lie, he.eq_of_nhds, he.jacmat_eq]
  exact ⟨h.symm x hx, h.lie hx, h.zero x hx⟩

lemma stable_test (hx : x ∈ dom T) : Stable T (fun a b => Safe a b x ∧ ¬ Pass a b x) := by
  rintro ι l a b a' b' ⟨hs, hm⟩ ha hb
  refine (hs.persist tendsto_const_nhds
    (fun _ ht => ⟨ha _ (ray_mem hx ht), hb _ (ray_mem hx ht)⟩)).and ?_
  have hy := hs.tends_prediction (k := 1) hx ha hb le_rfl (by decide)
  rcases not_and_or.mp hm with hm|hm
  · have hh := (((ha x hx).post contDiffAt_id.matrix_transpose).sub
      (ha x hx)).tendsto_apply tendsto_const_nhds
    filter_upwards [hh.eventually_ne (sub_ne_zero.mpr hm)] with i hi p
    exact (sub_ne_zero.mp hi) p.1
  rcases not_and_or.mp hm with hm|hm
  · have hh := tends_lie (k := 0) ((ha x hx).of_le (by decide)) hy
    have hd := (((hb x hx).of_le (by decide)).sub hh).tendsto_apply tendsto_const_nhds
    filter_upwards [hd.eventually_ne (sub_ne_zero.mpr hm)] with i hi p
    exact (sub_ne_zero.mp hi) p.2.1
  · obtain ⟨hr, hm⟩ := Classical.not_imp.mp hm
    filter_upwards [(hy.tendsto_apply tendsto_const_nhds).eventually_ne hm] with i hi p
    exact hi (p.2.2 hr)

lemma pass_of_no_probe (h : ¬ LinProbe T a b) (hx : x ∈ dom T) (hs : Safe a b x) :
    Pass a b x := by
  by_contra hm
  exact h ⟨_, stable_test hx, ⟨hs, hm⟩, fun _ _ p h => p.2 (h.pass hx p.1)⟩

/-! ## Exponential decay

The scaled field tends to zero with an extra tiny multiplier. In the
criterion below it's enough to have this convergence for *extensions*
of the scaled field: control translates back to a bound on the entire
original domain, right up to its top.
-/

section Decay

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {β : ℝ} {r : ℕ} {Z : V 4 → E}

def scale (β δ u : ℝ) (Z : V 4 → E) : V 4 → E :=
  (δ * Real.exp (-(β * u))) • (fun x => Z (x + tx u 0))

lemma cd_scale {u : ℝ} (β δ : ℝ) (h : ContDiffAt ℝ k Z (x + tx u 0)) :
    ContDiffAt ℝ k (scale β δ u Z) x :=
  contDiffAt_const.smul (h.comp x (contDiffAt_id.add contDiffAt_const))

lemma scale_bound_iff {u δ C : ℝ} {j : ℕ} (β : ℝ) (hδ : δ ≠ 0)
    (h : ContDiffAt ℝ j Z (x + tx u 0)) :
    ‖iteratedFDeriv ℝ j (scale β δ u Z) x‖ ≤ |δ| * C * Real.exp (β * x 0) ↔
    ‖iteratedFDeriv ℝ j Z (x + tx u 0)‖ ≤ C * Real.exp (β * (x + tx u 0 : V 4) 0) := by
  have hc : ContDiffAt ℝ j (fun z => Z (z + tx u 0)) x :=
    h.comp x (contDiffAt_id.add contDiffAt_const)
  rw [scale, iteratedFDeriv_const_smul_apply hc, iteratedFDeriv_comp_add_right,
    norm_smul, Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _),
    mul_assoc, mul_assoc, mul_le_mul_iff_right₀ (abs_pos.mpr hδ),
    Real.exp_neg, inv_mul_le_iff₀ (Real.exp_pos _),
    Pi.add_apply, tx_zero, mul_add, Real.exp_add]
  rw [← mul_assoc C, mul_comm (Real.exp (β * u))]

lemma Fast.cd (h : Fast β T Z r) (hx : x ∈ dom T) : ContDiffAt ℝ r Z x :=
  (h.choose_spec x hx).1

def small : Filter (ℝ × ℕ) := 𝓝[≠] 0 ×ˢ ⊤

lemma Fast.small_scale (h : Fast β T Z r) {u : ℕ → ℝ} (hu : ∀ i, u i ≤ 0) :
    TendsCOn r small (fun z => scale β z.1 (u z.2) Z) 0 (dom T) := by
  obtain ⟨C, h⟩ := h
  have hm (i : ℕ) {x} (hx : x ∈ dom T) : x + tx (u i) 0 ∈ dom T :=
    dom_mono ((add_le_add_right (hu i) T).trans (add_zero T).le) (dom_shift hx _)
  intro x hx
  refine ⟨contDiffAt_const, fun hk _ => ?_, ?_⟩
  · filter_upwards [tendsto_snd.eventually (isOpen_dom.eventually_mem hx)] with z hz
    exact (cd_scale _ _ (h _ (hm z.1.2 hz)).1).of_le hk
  intro j hj
  have hd : Tendsto (fun z => z.1.1) (small ×ˢ 𝓝 x) (𝓝[≠] 0) := tendsto_fst.fst
  rw [iteratedFDeriv_zero, Pi.zero_apply]
  refine squeeze_zero_norm' (a := fun z => |z.1.1| * C * Real.exp (β * z.2 0)) ?_ ?_
  · filter_upwards [tendsto_snd.eventually (isOpen_dom.eventually_mem hx),
      hd.eventually self_mem_nhdsWithin] with z hz hδ
    obtain ⟨hc, hb⟩ := h _ (hm z.1.2 hz)
    exact (scale_bound_iff _ hδ (hc.of_le hj)).mpr (hb j (Nat.cast_le.mp hj))
  · have ht := (continuous_apply 0).continuousAt (x := x)
    have hk := ((hd.mono_right nhdsWithin_le_nhds).abs.mul_const C).mul
      ((ht.tendsto.comp tendsto_snd).const_mul β).rexp
    simpa only [abs_zero, zero_mul] using! hk

def step (p : ℝ) (i : ℕ) : ℝ := -(i : ℝ) * p

lemma slab {p : ℝ} (hp : 0 < p) :
    ∃ K : Set (V 4), IsCompact K ∧ K ⊆ dom 1 ∧
      ∀ x ∈ dom 0, x ∉ rim → ∃ y ∈ K, ∃ i, x = y + tx (step p i) 0 := by
  let f (z : ℝ × V 3) := tx z.1 z.2
  refine ⟨f '' (Icc (-p) 0 ×ˢ {y | rad y ≤ 0.12}),
    (isCompact_Icc.prod (isCompact_rad_le _)).image (continuous_fst.tx continuous_snd),
    ?_, ?_⟩
  · rintro _ ⟨⟨t, y⟩, ⟨ht, hy⟩, rfl⟩
    change tx t y 0 < 1 ∧ rad (sp (tx t y)) < 0.121
    rw [tx_zero, sp_tx]
    exact ⟨ht.2.trans_lt zero_lt_one, lt_of_le_of_lt hy (by norm_num)⟩
  intro x hx hr
  let i := ⌊-(x 0) / p⌋₊
  have hl := (le_div_iff₀ hp).mp (Nat.floor_le
    (div_nonneg (neg_nonneg.mpr hx.1.le) hp.le))
  have hu := (div_lt_iff₀ hp).mp (Nat.lt_floor_add_one (-(x 0) / p))
  have ht : x 0 - step p i ∈ Icc (-p) 0 := by
    unfold step i
    constructor <;> linarith only [hl, hu]
  refine ⟨_, ⟨(_, sp x), ⟨ht, show rad (sp x) ≤ _ from le_of_not_gt hr⟩, rfl⟩, i, ?_⟩
  simp only [f, ← tx_add, add_zero, sub_add_cancel, tx_sp]

lemma fast_of_small_scale {p : ℝ} (hp : 0 < p)
    (hc : ∀ x ∈ dom 0, ContDiffAt ℝ r Z x)
    (hr : ∀ x ∈ dom 0, x ∈ rim → Z x = 0)
    {proxy : ℝ × ℕ → V 4 → E}
    (ht : TendsCOn r small proxy 0 (dom 1))
    (hpredict : ∀ z x, x ∈ dom 1 → x + tx (step p z.2) 0 ∈ dom 0 →
      scale β z.1 (step p z.2) Z x = proxy z x) :
    Fast β 0 Z r := by
  obtain ⟨K, hk, hk', hs⟩ := slab hp
  have he : ∀ᶠ z in small, ∀ j ∈ Iic r, ∀ x ∈ K,
      ‖iteratedFDeriv ℝ j (proxy z) x‖ ≤ Real.exp (β * x 0) := by
    rw [eventually_all_finite (finite_Iic r)]
    intro j hj
    apply hk.eventually_all
    intro x hx
    have hn := ((ht x (hk' hx)).tendsto_jet j (Nat.cast_le.mpr hj)).norm
    rw [iteratedFDeriv_zero, Pi.zero_apply, norm_zero] at hn
    exact (hn.eventually_lt
      ((((continuous_apply 0).continuousAt (x := x)).tendsto.comp
        tendsto_snd).const_mul β).rexp (Real.exp_pos _)).mono fun _ => le_of_lt
  obtain ⟨_, ha, _, hb, hab⟩ := eventually_prod_iff.mp he
  obtain ⟨δ, ha, hδ⟩ := (ha.and self_mem_nhdsWithin).exists
  change δ ≠ 0 at hδ
  refine ⟨|δ|⁻¹, fun x hx => ⟨hc x hx, fun j hj => ?_⟩⟩
  by_cases hm : x ∈ rim
  · have hz : Z =ᶠ[𝓝 x] 0 := by
      filter_upwards [isOpen_dom.eventually_mem hx, isOpen_rim.eventually_mem hm] with y hx hm
      exact hr y hx hm
    rw [(hz.iteratedFDeriv ℝ j).eq_of_nhds, iteratedFDeriv_zero, Pi.zero_apply, norm_zero]
    positivity
  obtain ⟨y, hy, i, rfl⟩ := hs x hx hm
  apply (scale_bound_iff _ hδ ((hc _ hx).of_le (Nat.cast_le.mpr hj))).mp
  rw [mul_inv_cancel₀ (abs_ne_zero.mpr hδ), one_mul]
  have hm : scale β δ (step p i) Z =ᶠ[𝓝 y] proxy (δ, i) := by
    filter_upwards [isOpen_dom.eventually_mem (hk' hy),
      (continuousAt_id.add continuousAt_const).eventually (isOpen_dom.eventually_mem hx)]
      using hpredict (δ, i)
  rw [(hm.iteratedFDeriv ℝ j).eq_of_nhds]
  exact hab ha (eventually_top.mp hb i) j hj y hy

end Decay

lemma rescaled (h : Solution 0 a b Y) (β δ u : ℝ) (he : EqOn (view u a) a (dom 1)) :
    Solution (min 1 (-u)) a (scale (β + 2) δ u b) (scale β δ u Y) := by
  have hg : scale (β + 2) δ u b = (δ * Real.exp (-(β * u))) • view u b := by
    funext x
    rw [scale, Pi.smul_apply, Pi.smul_apply, view, smul_smul,
      mul_assoc, ← Real.exp_add, add_mul, neg_add, neg_mul]
  have hl : min 1 (-u) + u ≤ 0 := by
    simpa using add_le_add_left (min_le_right 1 (-u)) u
  rw [hg]
  exact (((h.mono hl).shift.smul _).congr (he.mono (dom_mono (min_le_left ..))) (fun _ _ => rfl))

def Healthy (a : Field) :=
  ∀ x ∈ dom 1, ContDiffAt ℝ 50 a x ∧ (a x).det ≠ 0

lemma Healthy.safe (h : Healthy a) (hb : ∀ x ∈ dom 1, ContDiffAt ℝ 50 b x)
    (hx : x ∈ dom 1) : Safe a b x := by
  intro t ht
  have hy := ray_mem hx ht
  exact ⟨(h _ hy).1.of_le (by decide), (hb _ hy).of_le (by decide), (h _ hy).2⟩

lemma Healthy.tends_prediction (h : Healthy a)
    (hb : TendsCOn 50 l b' b (dom 1)) :
    TendsCOn 40 l (fun i => prediction a (b' i)) (prediction a b) (dom 1) := by
  intro x hx
  apply (h.safe (fun x hx => (hb x hx).contDiffAt) hx).tends_prediction hx
    (a' := fun _ => a) (b' := b') _ _ (by decide) (by decide)
  · exact fun x hx => ((h x hx).1.of_le (by decide)).tendsCAt
  · exact fun x hx => (hb x hx).of_le (by decide)

lemma Healthy.cd_prediction (h : Healthy a) (hb : ∀ x ∈ dom 1, ContDiffAt ℝ 50 b x)
    (hx : x ∈ dom 1) : ContDiffAt ℝ 40 (prediction a b) x :=
  (h.tends_prediction (l := pure ()) (b' := fun _ => b)
    (fun x hx => (hb x hx).tendsCAt) x hx).contDiffAt

theorem detect (hw : Witness a b) : LinProbe 0 a b := by
  by_contra hn
  obtain ⟨β, p, hb, ha, hp, he, hno⟩ := hw
  change Healthy a at ha
  have hc x (hx : x ∈ dom 1) : ContDiffAt ℝ 50 b x := hb.cd hx
  have cd x (hx : x ∈ dom 0) := ha.cd_prediction hc (dom_mono zero_le_one hx)
  have pass x (hx : x ∈ dom 0) :=
    pass_of_no_probe hn hx (ha.safe hc (dom_mono zero_le_one hx))
  have h : Solution 0 a b (prediction a b) :=
    ⟨fun _ hx => (pass _ hx).1, fun _ hx => (cd _ hx).of_le (by decide),
      fun _ hx => (pass _ hx).2.2, fun _ hx => (pass _ hx).2.1⟩
  refine hno _ ?_ h.zero h.lie
  have hu (i) : step p i ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (Nat.cast_nonneg _)) hp.le
  refine fast_of_small_scale hp cd h.zero
    (proxy := fun z => prediction a (scale (β + 2) z.1 (step p z.2) b)) ?_ ?_
  · intro x hx
    refine (ha.tends_prediction (hb.small_scale hu) x hx).congr (.of_forall fun _ => rfl) ?_
    filter_upwards [isOpen_dom.eventually_mem hx] with y hy
    exact prediction_zero (ha.safe (fun _ _ => contDiffAt_const) hy)
  · intro z x hx hx'
    let u := step p z.2
    have hs := rescaled h β z.1 u (he z.2)
    symm
    refine hs.prediction_eq ⟨lt_min hx.1 ?_, hx.2⟩ (ha.safe ?_ hx)
    · rw [lt_neg_iff_add_neg]
      simpa [u] using hx'.1
    · have hle : 1 + u ≤ 1 := by simpa using hu z.2
      exact fun y hy => cd_scale _ _ (hc _ (dom_mono hle (dom_shift hy u)))

public theorem makeAPI : API where
  of_witness := detect
  rescale := LinProbe.smul
  isOpen := LinProbe.persist
  larger := LinProbe.mono
  congr := LinProbe.congr
  view_iff := linProbe_shift_iff

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.PRS] attribute [instance] SmoothBranching.PRS.G.Probe.makeAPI

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.G.Probe
