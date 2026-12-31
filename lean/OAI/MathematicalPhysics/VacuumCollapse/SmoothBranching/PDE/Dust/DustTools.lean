module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PDE.VarSymAPI
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManTendsCompact
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManTendsOps
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManCoordsMatrix
import Mathlib.Analysis.Calculus.SmoothSeries
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PDE.Periodize
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManCoordsTX
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManCoordsBasic
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PDE.Dust.DustAPI
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PDE.PropagateProofs

/-!
# Tools for the dusty symmetric systems

For the dust solver we also use a support property following from energy
uniqueness in the positive region of a barrier function. Here's a proof
using only *local* uniqueness (from `Propagate.Proofs`):

Suppose for example we're solving from t = τ down towards t = a, φ has
nonnegative flux symbol, and vanishing fails somewhere with φ > 0.
Maximize (t − a) φ on the support. A positive maximum where u ≠ 0
would contradict strict positivity of the symbol of this function.
So at any contact in the interior we have vanishing on the level
surface; locally propagate beyond it for a contradiction. The
boundary at t = τ works similarly by propagating from the initial surface.

We start with some translations to the bilinear language used by
the local propagation lemma (and also later for existence).

Then we describe how a stability problem with varying nonlinearities
can be reduced to one with a single extra parameter in the system.
We extract a sequence that admits smooth interpolation on a given
compact set, with the interpolation preserving convex conditions.
Finally we pass to the `VarSym` format.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PDE.Dust

open scoped VacuumCollapse.Extensions.Matrix

set_option autoImplicit false
sb_fix_matrix

@[expose] public section
noncomputable section

open SmoothBranching.Extensions

open _root_.Filter _root_.Set
open scoped Topology _root_.ContDiff _root_.Matrix Matrix.Norms.Elementwise
  FastInstances FastInstances.Normed FastInstances.Elementwise

variable {ι : Type} [Fintype ι]

local notation "E" => ι → ℝ
local notation "M" => Matrix ι ι ℝ
local notation "Form" => (ι → ℝ) →L[ℝ] (ι → ℝ) →L[ℝ] ℝ

def lin : M ≃L[ℝ] (E) →L[ℝ] (E) := by
  classical
  exact (Matrix.toLin'.trans LinearMap.toContinuousLinearMap).toContinuousLinearEquiv

lemma lin_apply (A : M) (v : E) : lin A v = A *ᵥ v := rfl

open ContinuousLinearMap in
def dot : Form :=
  ∑ i, (proj i).smulRight (proj i)

lemma dot_apply (v w : E) : dot v w = v ⬝ᵥ w := by
  simp only [dot, sum_apply]; rfl

def form : M →L[ℝ] Form :=
  (ContinuousLinearMap.compL ℝ _ _ _ dot).comp lin.toContinuousLinearMap

lemma form_apply (A : M) (v : E) : form A v = dot (A *ᵥ v) := rfl

lemma form_eval (A : M) (v w : E) : form A v w = w ⬝ᵥ (A *ᵥ v) :=
  (dot_apply ..).trans (dotProduct_comm ..)

lemma form_symm {A : M} (h : A.IsSymm) (v w : E) :
    form A v w = form A w v := by
  rw [form_eval, form_eval, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, h.eq,
    dotProduct_comm]

private def symForm (s : ℝ) (A : M) : Form :=
  form ((s/2) • (A + Aᵀ))

private lemma symForm_symm (s : ℝ) (A : M) (v w : E) :
    symForm s A v w = symForm s A w v := by
  apply form_symm
  exact ((show (A+Aᵀ).IsSymm by rw [Matrix.IsSymm, Matrix.transpose_add,
    Matrix.transpose_transpose, add_comm])).smul _

private lemma symForm_cd (s : ℝ) : ContDiff ℝ 1 (symForm (ι := ι) s) := by
  have h : ContDiff ℝ 1 (form (ι := ι)) := by apply ContinuousLinearMap.contDiff
  exact h.comp ((contDiff_id.add contDiff_id.matrix_transpose).const_smul (s/2))

private lemma symForm_eq {A : M} (h : A.IsSymm) (s : ℝ) : symForm s A = s • form A := by
  rw [symForm, h.eq, ← two_smul ℝ A, smul_smul, div_mul_cancel₀ _ (by norm_num), map_smul]

/-- Local vanishing past the level through x, given vanishing at it. -/
private lemma onward {A : V 4 → Fin 4 → M} {u : V 4 → E} {ψ : V 4 → ℝ}
    {f : V 4 × (E) → E} {x : V 4} {s : ℝ}
    (hu : ContDiffAt ℝ 1 u x)
    (ha : ContDiffAt ℝ 1 A x)
    (hf : ContDiffAt ℝ 1 f (x, 0))
    (hp : ContDiffAt ℝ 1 ψ x)
    (pos : ∀ v, v ≠ 0 → 0 < s * ∑ i, pd i ψ x * (v ⬝ᵥ (A x i *ᵥ v)))
    (he : ∀ᶠ y in 𝓝 x, ψ x ≤ ψ y →
      (∀ i, (A y i).IsSymm) ∧ f (y, 0) = 0 ∧ ∑ i, A y i *ᵥ pd i u y = f (y, u y))
    (hz : ∀ᶠ y in 𝓝 x, ψ y = ψ x → u y = 0) :
    ∀ᶠ y in 𝓝 x, ψ x ≤ ψ y → u y = 0 := by
  obtain ⟨C, V, hV, lip⟩ := hf.exists_lipschitzOnWith
  let D := s • dot (ι := ι)
  refine sym_zero_future (A := fun i y => symForm s (A y i)) (C := ‖D‖ * C)
    hp hu (fun i => (symForm_cd (ι := ι) s).contDiffAt.comp _ ((contDiffAt_pi.mp ha) i))
    (.of_forall fun y i => symForm_symm _ _) ?_ ?_ hz
  · intro v hv
    have sy := (he.self_of_nhds le_rfl).1
    simp only [symForm_eq (sy _), smul_apply, form_eval, smul_eq_mul]
    simp_rw [mul_left_comm _ s, ← Finset.mul_sum]
    exact pos v hv
  · have hV' : V ∈ 𝓝 (x, u x) := by rw [hz.self_of_nhds rfl]; exact hV
    filter_upwards [he, (continuousAt_id.prodMk hu.continuousAt) hV',
      (continuousAt_id.prodMk continuousAt_const) hV] with y hy vy wy xp
    obtain ⟨sy, f0, eq⟩ := hy xp
    simp only [symForm_eq (sy _), smul_apply, form_apply]
    have l := lip.dist_le_mul (y, u y) vy (y, 0) wy
    rw [f0, dist_zero_right, Prod.dist_eq] at l
    simp only [dist_self, dist_zero_right, max_eq_right (norm_nonneg _)] at l
    change ‖∑ i, D (A y i *ᵥ pd i u y)‖ ≤ _
    rw [← map_sum, eq, mul_assoc]
    exact (D.le_opNorm _).trans (mul_le_mul_of_nonneg_left l (norm_nonneg _))
/-! ## The negative gap to the terminal time -/

variable {a τ : ℝ} {x : V 4}

private def clock (a τ : ℝ) (x : V 4) := (a - τ) * (x 0 - a)

private lemma clock_cd : ContDiff ℝ 1 (clock a τ) :=
  contDiff_const.mul ((contDiff_apply ..).sub contDiff_const)

private lemma pd_clock (a τ : ℝ) (i : Fin 4) (x : V 4) :
    pd i (clock a τ) x = if i = 0 then a - τ else 0 := by
  let L : V 4 →L[ℝ] ℝ := ContinuousLinearMap.proj 0
  have d := ((L.hasFDerivAt (x := x)).sub_const a).const_smul (a - τ)
  unfold pd
  change HasFDerivAt (clock a τ) _ x at d
  rw [d.fderiv]
  change (a - τ) * (Pi.single i 1 : V 4) 0 = _
  simp [Pi.single_apply, eq_comm]

private lemma slab_clock (ha : a ≠ τ) :
    x ∈ slab (uIcc a τ) ↔ clock a τ x ∈ Icc ((a-τ) * (τ-a)) 0 := by
  let f : ℝ → ℝ := fun t => (a - τ) * (t - a)
  have h0 : f a = 0 := by simp [f]
  rw [← h0]
  change x 0 ∈ uIcc a τ ↔ f τ ≤ f (x 0) ∧ f (x 0) ≤ f a
  rcases lt_or_gt_of_ne ha with h | h
  · have m : StrictAnti f := fun _ _ h' =>
      mul_lt_mul_of_neg_left (sub_lt_sub_right h' _) (sub_neg.mpr h)
    rw [uIcc_of_le h.le, m.le_iff_ge, m.le_iff_ge, and_comm]
    rfl
  · have m : StrictMono f := fun _ _ h' =>
      mul_lt_mul_of_pos_left (sub_lt_sub_right h' _) (sub_pos.mpr h)
    rw [uIcc_of_ge h.le, m.le_iff_le, m.le_iff_le]; rfl

private lemma clock_low (ha : a ≠ τ) : (a-τ) * (τ-a) < 0 := by
  rw [← neg_sub a τ, mul_neg, neg_neg_iff_pos]
  exact mul_self_pos.mpr (sub_ne_zero.mpr ha)

private lemma clock_first (ha : a ≠ τ) (h : clock a τ x = (a-τ) * (τ-a)) : x 0 = τ :=
  sub_left_inj.mp (mul_left_cancel₀ (sub_ne_zero.mpr ha) h)

private lemma clock_neg_frequently (ha : a ≠ τ) (hx : x ∈ slab (uIcc a τ)) :
    ∃ᶠ y in 𝓝 x, y ∈ slab (uIcc a τ) ∧ clock a τ y < 0 := by
  rcases ((slab_clock ha).mp hx).2.lt_or_eq with h | h
  · exact fun h' => h'.self_of_nhds ⟨hx, h⟩
  intro he
  have hx0 : (a-τ) * (τ-a) < clock a τ x := h.symm ▸ clock_low ha
  have m : IsLocalMin (clock a τ) x := by
    filter_upwards [he, clock_cd.continuous.continuousAt (lt_mem_nhds hx0)] with y he hy
    rw [h]
    exact le_of_not_gt fun hn => he ⟨(slab_clock ha).mpr ⟨hy.le, hn.le⟩, hn⟩
  apply sub_ne_zero.mpr ha
  simpa [pd_clock] using show pd 0 (clock a τ) x = 0 by rw [pd, m.fderiv_eq_zero]; rfl
private def Strict (s : ℝ) (ψ : V 4 → ℝ) (x : V 4) (A : Fin 4 → M) : Prop :=
  ∀ v, v ≠ 0 → 0 < s * ∑ i, pd i ψ x * (v ⬝ᵥ (A i *ᵥ v))

private lemma clock_strict (ha : a ≠ τ) {A : Fin 4 → M}
    (p : ∀ v, v ≠ 0 → 0 < v ⬝ᵥ (A 0 *ᵥ v)) :
    Strict (a - τ) (clock a τ) x A := by
  intro v hv
  simp only [pd_clock, ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  rw [← mul_assoc]
  exact mul_pos (mul_self_pos.mpr (sub_ne_zero.mpr ha)) (p v hv)

private lemma mul_strict {A : Fin 4 → M} {φ : V 4 → ℝ}
    (np : clock a τ x ≤ 0) (p : Strict (a - τ) (clock a τ) x A)
    (s : Sign (τ - a) φ x A) (d : ContDiffAt ℝ 1 φ x) (b : 0 < φ x) :
    Strict (a - τ) (clock a τ * φ) x A := by
  have prod (i) : pd i (clock a τ * φ) x =
      clock a τ x * pd i φ x + φ x * pd i (clock a τ) x := by
    rw [pd, fderiv_mul (clock_cd.differentiable one_ne_zero x) (d.differentiableAt one_ne_zero)]
    rfl
  intro v hv
  simp_rw [prod, add_mul, Finset.sum_add_distrib, mul_assoc, ← Finset.mul_sum]
  rw [mul_add, mul_left_comm _ (φ x), mul_left_comm _ (clock ..)]
  refine add_pos_of_nonneg_of_pos (mul_nonneg_of_nonpos_of_nonpos np ?_) (mul_pos b (p v hv))
  rw [← neg_sub τ a, neg_mul]
  exact neg_nonpos.mpr (s v)

theorem barrierProof : Barrier where
  zero {ι _ a τ K} hc hk {u φ A f} hu hφ hA hf sym pos sign eqn hom data lateral x hx bx := by
    by_cases ha : a = τ
    · exact data x hx bx (by simpa [ha, slab] using hk hx)
    by_contra nx
    let g := clock a τ
    let ψ := g * φ
    have dψ y (hy : y ∈ K) : ContDiffAt ℝ 1 ψ y :=
      clock_cd.contDiffAt.mul (hφ y hy)
    have low y (hy : y ∈ K) : g y ∈ Icc ((a-τ) * (τ-a)) 0 :=
      (slab_clock ha).mp (hk hy)
    let W := {y ∈ K | u y ≠ 0}
    have wk : closure W ⊆ K := closure_minimal (fun _ h => h.1) hc.isClosed
    have wc := hc.of_isClosed_subset isClosed_closure wk
    obtain ⟨p, cp, min⟩ := wc.exists_isMinOn
      ⟨x, subset_closure (show x ∈ W from ⟨hx, nx⟩)⟩
      (show ContinuousOn ψ (closure W) from fun y hy =>
        (dψ y (wk hy)).continuousAt.continuousWithinAt)
    have kp := wk cp
    have fp : ∃ᶠ y in 𝓝 p, y ∈ W := mem_closure_iff_frequently.mp cp
    -- Strictly negative minimum: even a nonzero value at the
    -- terminal slice gives nearby ones at earlier times.
    have neg : g p * φ p < 0 := by
      have openX := (lateral x hx bx).resolve_right fun z => nx z.self_of_nhds
      have ev : ∀ᶠ y in 𝓝 x, y ∈ slab (uIcc a τ) → y ∈ W ∧ 0 < φ y := by
        filter_upwards [eventually_nhdsWithin_iff.mp openX, (hu x hx).continuousAt.eventually_ne nx,
          (hφ x hx).continuousAt (lt_mem_nhds bx)] with y h n b t
        exact ⟨⟨h t, n⟩, b⟩
      obtain ⟨y, ⟨ty, ny⟩, ey⟩ := ((clock_neg_frequently ha (hk hx)).and_eventually ev).exists
      exact lt_of_le_of_lt (min (subset_closure (ey ty).1))
        (mul_neg_of_neg_of_pos ny (ey ty).2)
    obtain ⟨gp, bp⟩ := (mul_neg_iff.mp neg).resolve_left fun h => (low p kp).2.not_gt h.1

    -- The PDE and symmetry hold locally at p in the slab.
    have openP := (lateral p kp bp).resolve_right fun z => fp (z.mono fun _ hz h => h.2 hz)
    have nb : ∀ᶠ y in 𝓝 p, (a-τ) * (τ-a) ≤ g y → y ∈ K ∧ 0 < φ y := by
      filter_upwards [eventually_nhdsWithin_iff.mp openP, (hφ p kp).continuousAt (lt_mem_nhds bp),
        clock_cd.continuous.continuousAt (gt_mem_nhds gp)] with y h by' gy hy
      exact ⟨h ((slab_clock ha).mpr ⟨hy, gy.le⟩), by'⟩
    have go {T : V 4 → ℝ} (dt : ContDiffAt ℝ 1 T p) (s : Strict (a-τ) T p (A p))
        (ok : ∀ᶠ y in 𝓝 p, T p ≤ T y → y ∈ K ∧ 0 < φ y)
        (zero : ∀ᶠ y in 𝓝 p, T y = T p → u y = 0)
        (lo : ∀ y ∈ W, T p ≤ T y) : False := by
      have pr : ∀ᶠ y in 𝓝 p, T p ≤ T y → u y = 0 := by
        refine onward (hu p kp) (hA p kp) (hf p kp) dt s ?_ zero
        filter_upwards [ok] with y h hy
        obtain ⟨ky, by'⟩ := h hy
        exact ⟨sym y ky, hom y ky by', eqn y ky by'⟩
      exact fp (pr.mono fun y h hw => hw.2 (h (lo y hw)))
    have not_initial : (a-τ) * (τ-a) < g p := by
      refine (low p kp).1.lt_of_ne fun e => ?_
      refine go (T := g) clock_cd.contDiffAt (clock_strict ha (pos p kp)) (by rw [← e]; exact nb)
        ?_ fun y hy => e ▸ (low y hy.1).1
      filter_upwards [nb] with y h hp
      obtain ⟨ky, by'⟩ := h (e.trans hp.symm).le
      exact data y ky by' (clock_first ha (hp.trans e.symm))
    have n : ∀ᶠ y in 𝓝 p, y ∈ K ∧ 0 < φ y := by
      filter_upwards [nb, clock_cd.continuous.continuousAt (lt_mem_nhds not_initial)] with y n h
      exact n h.le
    have strict y (ky : y ∈ K) (by' : 0 < φ y) : Strict (a-τ) ψ y (A y) :=
      mul_strict (low y ky).2 (clock_strict ha (pos y ky)) (sign y ky by') (hφ y ky) by'
    refine go (dψ p kp) (strict p kp bp) (n.mono fun _ h _ => h)
      ?_ fun _ hy => min (subset_closure hy)
    -- Vanishing on the contact level. A nonzero value would
    -- give a critical point.
    filter_upwards [n.eventually_nhds] with y nh e
    obtain ⟨ky, by'⟩ := nh.self_of_nhds
    by_contra ny
    have m : IsLocalMin ψ y := by
      filter_upwards [nh, (hu y ky).continuousAt.eventually_ne ny] with z hz nz
      exact e.trans_le (min (subset_closure (show z ∈ W from ⟨hz.1, nz⟩)))
    simpa [pd, m.fderiv_eq_zero] using strict y ky by' (u y) ny

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.PDE.Dust.barrierProof

/-! ## Consequences for the WP interface -/

variable {I : Set ℝ} {L : Law ι} {R : ℝ} {u v : V 4 → ι → ℝ} {φ : V 4 → ℝ}

lemma domain_open (ho : IsOpen I) : IsOpen (domain (ι := ι) I) :=
  ((isOpen_slab ho).preimage continuous_fst).inter (isOpen_lt continuous_snd.norm continuous_const)

lemma compact_ball {J : Set ℝ} (hc : IsCompact J) (r : ℝ) :
    IsCompact {x ∈ slab J | ‖sp x‖ ≤ r} := by
  convert (hc.prod (isCompact_closedBall (0 : V 3) r)).image
    (continuous_fst.tx continuous_snd) using 1
  ext x
  constructor
  · exact fun ⟨t, b⟩ => ⟨(x 0, sp x), ⟨t, mem_closedBall_zero_iff.mpr b⟩, tx_sp _⟩
  · rintro ⟨⟨t, z⟩, ⟨ht, hz⟩, rfl⟩
    exact ⟨ht, mem_closedBall_zero_iff.mp hz⟩

lemma Sol.cd (hu : Sol L I R τ u) (ho : IsOpen I) (hx : x ∈ slab I) :
    ContDiffAt ℝ ∞ u x :=
  hu.smooth.contDiffAt ((isOpen_slab ho).mem_nhds hx)
lemma compare (ho : IsOpen I) (hi : uIcc a τ ⊆ I) (h : Good L I R) (hu : Sol L I R τ u)
    (hv : ContDiffOn ℝ ∞ v (slab I))
    (vs : ∀ x ∈ slab I, ‖v x‖ < 1)
    (vf : ∀ x ∈ slab I, R ≤ ‖sp x‖ → v x = 0)
    (vd : ∀ x, x 0 = τ → v x = 0)
    (hφ : ∀ x ∈ slab (uIcc a τ), ContDiffAt ℝ 1 φ x)
    (sign : ∀ x ∈ slab (uIcc a τ), 0 < φ x → Sign (τ - a) φ x (L.A (x, u x)))
    (eqn : ∀ x ∈ slab (uIcc a τ), 0 < φ x → ∑ i, L.A (x, v x) i *ᵥ pd i v x = L.f (x, v x)) :
    ∀ x ∈ slab (uIcc a τ), 0 < φ x → u x = v x := by
  let K := {x ∈ slab (uIcc a τ) | ‖sp x‖ ≤ R + 1}
  have incl : K ⊆ slab I := fun _ hx => hi hx.1
  have ux x (hx : x ∈ K) : (x, u x) ∈ domain I := ⟨incl hx, hu.small _ (incl hx)⟩
  have cu x (hx : x ∈ K) := hu.cd ho (incl hx)
  have cv x (hx : x ∈ K) := hv.contDiffAt ((isOpen_slab ho).mem_nhds (incl hx))
  have ff x (hx : x ∈ slab I) (far : R ≤ ‖sp x‖) : u x = v x := by
    rw [hu.far x hx far, vf x hx far]
  intro x hx px
  rcases le_or_gt R ‖sp x‖ with far | near
  · exact ff _ (hi hx) far
  let e (p : V 4 × (E)) := (p.1, p.2 + v p.1)
  let F (p : V 4 × (E)) := L.f (e p) - ∑ i, L.A (e p) i *ᵥ pd i v p.1
  refine sub_eq_zero.mp (barrierProof.zero (u := u - v) (A := fun x => L.A (x, u x))
    (f := F) (K := K) (compact_ball isCompact_uIcc _) (fun _ h => h.1)
    (fun _ hy => ((cu _ hy).sub (cv _ hy)).of_le (by decide)) (fun _ hy => hφ _ hy.1)
    ?_ ?_ (fun _ hy => h.sym _ (ux _ hy)) (fun _ hy => h.pos _ (ux _ hy))
    (fun _ hy => sign _ hy.1) ?_ ?_ ?_ ?_
    x ⟨hx, near.le.trans (le_add_of_nonneg_right zero_le_one)⟩ px)
  · intro y hy
    exact ((h.smooth_A.contDiffAt ((domain_open ho).mem_nhds (ux y hy))).comp (f := fun x => (x, u x)) y
      (contDiffAt_id.prodMk (cu y hy))).of_le (by decide)
  · intro y hy
    have ce : ContDiffAt ℝ ∞ e (y, 0) :=
      contDiffAt_fst.prodMk (contDiffAt_snd.add ((cv y hy).comp _ contDiffAt_fst))
    have nb : domain I ∈ 𝓝 (e (y, 0)) :=
      (domain_open ho).mem_nhds (by unfold e; simp only [zero_add]; exact ⟨incl hy, vs _ (incl hy)⟩)
    have ca := contDiffAt_pi.mp ((h.smooth_A.contDiffAt nb).comp _ ce)
    refine ContDiffAt.of_le ?_ (by decide : 1 ≤ (∞ : ℕ∞ω))
    refine ((h.smooth_f.contDiffAt nb).comp _ ce).sub (.sum fun i _ => ?_)
    exact (lin.contDiff.contDiffAt.comp _ (ca i)).clm_apply
      (((cv y hy).pd i (by decide)).comp _ contDiffAt_fst)
  · intro y hy _
    have d (i) : pd i (u - v) y = pd i u y - pd i v y := by
      rw [pd, fderiv_sub ((cu y hy).differentiableAt (by decide))
        ((cv y hy).differentiableAt (by decide))]
      rfl
    simp only [d, Matrix.mulVec_sub, Finset.sum_sub_distrib, hu.eqn y (incl hy), F, e,
      Pi.sub_apply, sub_add_cancel]
  · intro y hy py
    simp only [F, e, zero_add, eqn y hy.1 py, sub_self]
  · intro y _ _ hd
    rw [Pi.sub_apply, hu.data y hd, vd y hd, sub_self]
  · intro y hy _
    rcases le_or_gt ‖sp y‖ R with n | s
    · left
      apply eventually_nhdsWithin_iff.mpr
      filter_upwards [continuous_sp.norm.continuousAt (gt_mem_nhds (n.trans_lt (lt_add_one _)))]
        with z hz tz
      exact ⟨tz, hz.le⟩
    · right
      filter_upwards [(isOpen_slab ho).mem_nhds (incl hy),
        continuous_sp.norm.continuousAt (lt_mem_nhds s)] with z hz sz
      exact sub_eq_zero.mpr (ff _ hz sz.le)
lemma support (ho : IsOpen I) (hi : uIcc a τ ⊆ I) (h : Good L I R) (hu : Sol L I R τ u)
    (hφ : ∀ x ∈ slab (uIcc a τ), ContDiffAt ℝ 1 φ x)
    (sign : ∀ x ∈ slab (uIcc a τ), 0 < φ x → Sign (τ - a) φ x (L.A (x, u x)))
    (hom : ∀ x ∈ slab (uIcc a τ), 0 < φ x → L.f (x, 0) = 0) :
    ∀ x ∈ slab (uIcc a τ), 0 < φ x → u x = 0 :=
  compare (v := fun _ => 0) ho hi h hu contDiffOn_const (by simp) (by simp) (by simp)
    hφ sign (fun x hx px => by simp [hom x hx px, pd])

lemma unique (ho : IsOpen I) (hc : I.OrdConnected) (ht : τ ∈ I)
    (h : Good L I R) (hu : Sol L I R τ u) (hv : Sol L I R τ v) :
    EqOn u v (slab I) := by
  intro x hx
  have hi : uIcc (x 0) τ ⊆ I := hc.uIcc_subset hx ht
  exact compare (φ := fun _ => 1) ho hi h hu hv.smooth hv.small hv.far hv.data
    (fun _ _ => contDiffAt_const) (by simp [Sign, pd]) (fun y hy _ => hv.eqn _ (hi hy))
    x left_mem_uIcc zero_lt_one

/-! ## A curve lemma with convex interpolation -/

namespace Curve

variable {X Y : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
  {α : Type} {l : Filter α}
  {D : Set X} {f : α → X → Y} {f₀ : X → Y}

omit [CompleteSpace Y] in
private lemma term {K : Set X} (kc : IsCompact K) (ho : IsOpen D) (ks : K ⊆ D)
    (ht : TendsCOn ∞ l f f₀ D) (cd : ∀ᶠ i in l, ContDiffOn ℝ ∞ (f i) D)
    (n : ℕ) (P : α → Prop) (fr : ∃ᶠ i in l, P i)
    {t a b : ℝ} (hs : t ∈ Ioo a b) :
    ∃ i, ∃ g : ℝ × X → Y, P i ∧
      ContDiff ℝ ∞ g ∧
      (∀ k : ℕ, k ≤ n → ∀ p, ‖iteratedFDeriv ℝ k g p‖ ≤ (2⁻¹:ℝ)^n) ∧
      (∀ p, p.1 ∉ Ioo a b → g p = 0) ∧
      (∀ x ∈ K, g (t,x) = f i x - f₀ x) ∧
      (∀ p, ∃ r ∈ Icc (0:ℝ) 1, g p = r • (f i p.2 - f₀ p.2)) := by
  obtain ⟨C, hc, near, sub⟩ := exists_compact_between (isCompact_singleton.prod kc)
    (isOpen_Ioo.prod ho) (prod_mono (singleton_subset_iff.mpr hs) ks)
  obtain ⟨χ, hχ, range, one, zero⟩ := exists_contDiff_cutoff_of_isClosed
    (isClosed_singleton.prod kc.isClosed) isOpen_interior.isClosed_compl
    (disjoint_compl_right.mono_left near)
  let G (i : α) (p : ℝ × X) := χ p • (f i p.2 - f₀ p.2)
  have off i {p} (hp : p ∉ C) : G i =ᶠ[𝓝 p] fun _ => 0 :=
    (zero.filter_mono (nhds_le_nhdsSet (show p ∈ (interior C)ᶜ from fun h => hp (interior_subset h)))).mono
      fun _ z => by simp only [G, z, zero_smul]
  have bound : ∀ᶠ i in l, ∀ k : ℕ, k ≤ n → ∀ p ∈ C, ‖iteratedFDeriv ℝ k (G i) p‖ ≤ 2⁻¹ ^ n := by
    apply (eventually_all_finite (finite_Iic n)).mpr
    intro k _
    apply hc.eventually_all
    intro p hp
    have t := ht _ (sub hp).2
    have h : TendsCAt ∞ l G (fun _ => 0) p := by
      exact (hχ.contDiffAt.tendsCAt.smul (contDiffAt_snd.tendsCAt.andThen
        (t.sub t.contDiffAt.tendsCAt))).congr (.of_forall fun _ => rfl)
          (.of_forall fun _ => by simp only [sub_self, smul_zero])
    exact (h.tendsto_jet k (WithTop.coe_le_coe.mpr le_top)).norm.eventually
      (ge_mem_nhds (show _ < (2:ℝ)⁻¹ ^ n from by
        rw [iteratedFDeriv_fun_zero, Pi.zero_apply, norm_zero]; positivity))
  obtain ⟨i, hi, c, b⟩ := (fr.and_eventually (cd.and bound)).exists
  refine ⟨i, G i, hi, contDiff_iff_contDiffAt.mpr fun p => ?_, fun k hk p => ?_,
    fun p hp => (off i (fun h => hp (sub h).1)).self_of_nhds, fun x hx => ?_,
    fun p => ⟨_, range p, rfl⟩⟩
  · by_cases hp : p ∈ C
    · exact hχ.contDiffAt.smul (((c.contDiffAt (ho.mem_nhds (sub hp).2)).sub
        (ht _ (sub hp).2).contDiffAt).comp p contDiffAt_snd)
    · exact contDiffAt_const.congr_of_eventuallyEq (off i hp)
  · by_cases hp : p ∈ C
    · exact b k hk p hp
    rw [((off i hp).iteratedFDeriv ℝ k).self_of_nhds, iteratedFDeriv_fun_zero, Pi.zero_apply, norm_zero]
    positivity
  · have o : χ (t, x) = 1 := one.self_of_nhdsSet _ ⟨rfl, hx⟩
    simp [G, o]

theorem extract {K : Set X} (kc : IsCompact K) (ho : IsOpen D) (ks : K ⊆ D)
    (ht : TendsCOn ∞ l f f₀ D) (cd : ∀ᶠ i in l, ContDiffOn ℝ ∞ (f i) D)
    (P : ℕ → α → Prop) (fr : ∀ n, ∃ᶠ i in l, P n i) :
    ∃ i : ℕ → α, (∀ n, P n (i n)) ∧
    ∃ t : ℕ → ℝ, Tendsto t atTop (𝓝 0) ∧
    ∃ F : ℝ × X → Y,
      (∀ p, p.2 ∈ D → ContDiffAt ℝ ∞ F p) ∧
      (∀ x, F (0, x) = f₀ x) ∧
      (∀ n x, x ∈ K → F (t n, x) = f (i n) x) ∧
      (∀ a x, ∃ n, ∃ r ∈ Icc (0:ℝ) 1, F (a,x) = (1-r) • f₀ x + r • f (i n) x) := by
  obtain ⟨s, m, pos, tr⟩ := exists_seq_strictAnti_tendsto (0:ℝ)
  let J (n : ℕ) := Ioo (s (n+1)) (s n)
  choose t wt using show ∀ n, ∃ t, t ∈ J n from fun n => exists_between (m (Nat.lt_succ_self n))
  have tt : Tendsto t atTop (𝓝 0) :=
    squeeze_zero (fun n => ((pos _).trans (wt n).1).le) (fun n => (wt n).2.le) tr
  have uniq {a : ℝ} {n k : ℕ} (h : a ∈ J n) (h' : a ∈ J k) : n = k := by
    rcases lt_trichotomy n k with hlt|he|hgt
    · exact ((h.1.trans h'.2).not_ge (m.antitone hlt)).elim
    · exact he
    · exact ((h'.1.trans h.2).not_ge (m.antitone hgt)).elim
  choose i g stamp smooth bound off hit val using
    fun n => term kc ho ks ht cd n (P n) (fr n) (wt n)
  let H (p : ℝ × X) := ∑' n, g n p
  have hh : ContDiff ℝ ∞ H := by
    refine contDiff_tsum_of_eventually (v := fun _ n => 2⁻¹ ^ n) smooth
      (fun _ _ => summable_geometric_of_lt_one (by positivity) (by norm_num)) ?_
    intro k _
    rw [Nat.cofinite_eq_atTop]
    exact (eventually_ge_atTop k).mono fun n hn => bound n k hn
  have core {p : ℝ × X} {n : ℕ} (h : p.1 ∈ J n) : H p = g n p :=
    tsum_eq_single n (fun k hk => off k p fun h' => hk (uniq h' h))
  have outside {p : ℝ × X} (h : ∀ n, p.1 ∉ J n) : H p = 0 := by
    unfold H; simp only [off _ p (h _), tsum_zero]
  refine ⟨i, stamp, t, tt, fun p => f₀ p.2 + H p,
    fun p hp => ((ht _ hp).contDiffAt.comp p contDiffAt_snd).add hh.contDiffAt,
    fun x => ?_, fun n x hx => ?_, fun a x => ?_⟩
  · change f₀ x + H (0, x) = _
    rw [outside (p := (0,x)) (fun n h => (pos _).not_ge h.1.le), add_zero]
  · change f₀ x + H (t n, x) = _
    rw [core (p := (t n,x)) (wt n), hit n x hx, add_sub_cancel]
  · by_cases h : ∃ n, a ∈ J n
    · obtain ⟨n, hn⟩ := h
      obtain ⟨r, hr, e⟩ := val n (a,x)
      refine ⟨n,r,hr, ?_⟩
      change f₀ x + H (a, x) = _
      rw [core (p := (a,x)) hn, e, smul_sub, sub_smul, one_smul, ← add_sub_assoc,
        add_sub_right_comm]
    · exact ⟨0, 0, left_mem_Icc.mpr zero_le_one,
        by simp [outside (p := (a,x)) (not_exists.mp h)]⟩

end Curve
/-! ## Normalizing the time matrix -/

section

def Positive (A : M) : Prop :=
  ∀ v, v ≠ 0 → 0 < v ⬝ᵥ (A *ᵥ v)

lemma Positive.injective {A : Matrix ι ι ℝ} (p : Positive A) :
    Function.Injective (lin A) := by
  refine (injective_iff_map_eq_zero _).mpr fun v h => ?_
  rw [lin_apply] at h
  by_contra hv
  simpa [h] using p v hv

variable [DecidableEq ι]

lemma Positive.det {A : Matrix ι ι ℝ} (p : Positive A) : A.det ≠ 0 := by
  exact ((Matrix.isUnit_iff_isUnit_det _).mp
    (Matrix.mulVec_injective_iff_isUnit (A := A) |>.mp p.injective)).ne_zero

lemma Positive.cancel {A : M} (p : Positive A) (v : E) :
    lin A (lin A⁻¹ v) = v := by
  rw [lin_apply, lin_apply, Matrix.mulVec_mulVec,
    Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr p.det), Matrix.one_mulVec]

lemma Positive.cancel_neg {A : M} (p : Positive A) (B : M) (v : E) :
    A *ᵥ (-(lin (A⁻¹ * B))) v = -(B *ᵥ v) := by
  change A *ᵥ (-((A⁻¹ * B) *ᵥ v)) = _
  rw [Matrix.mulVec_neg, ← Matrix.mulVec_mulVec]
  exact congrArg Neg.neg (p.cancel _)

end

def Law.pack (L : Law ι) (p : V 4 × (E)) := (L.A p, L.f p)

structure Ribbon (law : ℝ → Law ι) (T : Set (V 4 × (E))) : Prop where
  ho : IsOpen T
  cd : ∀ p : ℝ × (V 4 × (E)), p.2 ∈ T → ContDiffAt ℝ ∞ (fun q => (law q.1).pack q.2) p
  sym : ∀ s p, p ∈ T → ∀ i, ((law s).A p i).IsSymm
  pos : ∀ s p, p ∈ T → Positive ((law s).A p 0)

namespace Ribbon
abbrev Space := ℝ × V 4

def swap (p : Space × (E)) : ℝ × (V 4 × (E)) := (p.1.1, p.1.2, p.2)

def stamp (s : ℝ) (x : V 4) : Space := (s, x)

variable {law : ℝ → Law ι} {T : Set (V 4 × (ι → ℝ))}

def A (law : ℝ → Law ι) (p : Space × (E)) := (law p.1.1).A (p.1.2,p.2)
def f (law : ℝ → Law ι) (p : Space × (E)) := (law p.1.1).f (p.1.2,p.2)

variable (r : Ribbon law T)
include r

lemma fields (p : Space × (E)) (hp : (p.1.2,p.2) ∈ T) :
    Positive (A law p 0) ∧
    (∀ i, ContDiffAt ℝ ∞ (fun q => A law q i) p) ∧ ContDiffAt ℝ ∞ (f law) p := by
  have sw : ContDiffAt ℝ ∞ swap p :=
    contDiffAt_fst.fst.prodMk (contDiffAt_fst.snd.prodMk contDiffAt_snd)
  have h := (r.cd (swap p) hp).comp p sw
  exact ⟨r.pos _ _ hp, contDiffAt_pi.mp h.fst, h.snd⟩

variable [DecidableEq ι]

def system (r : Ribbon law T) : VarSymSystem Space (E) where
  dom := {p | (p.1.2,p.2) ∈ T}
  A i p := -(lin ((A law p 0)⁻¹ * A law p i.succ))
  F p := lin (A law p 0)⁻¹ (f law p)
  B p := form (A law p 0)
  open_dom := r.ho.preimage (continuous_fst.snd.prodMk continuous_snd)
  smooth_A i p hp := by
    obtain ⟨pos, d, _⟩ := r.fields p hp
    have g := ((d 0).matrix_inv pos.det).matrix_mul (d i.succ)
    let l := lin (ι := ι)
    exact (l.contDiff.contDiffAt.comp p g).neg.contDiffWithinAt
  smooth_F p hp := by
    obtain ⟨pos, d, df⟩ := r.fields p hp
    let l := lin (ι := ι)
    exact ((l.contDiff.contDiffAt.comp p ((d 0).matrix_inv pos.det)).clm_apply df).contDiffWithinAt
  smooth_B p hp := by
    have cd : ContDiff ℝ ∞ (form (ι := ι)) := by apply ContinuousLinearMap.contDiff
    exact (cd.contDiffAt.comp p ((r.fields p hp).2.1 0)).contDiffWithinAt
  energy p hp := ⟨form_symm (r.sym _ _ hp 0), fun v hv => by
    rw [form_eval]; exact r.pos _ _ hp _ hv⟩
  sym i p hp := by
    intro v w
    have s (j) : (A law p j).IsSymm := r.sym _ _ hp j
    rw [form_symm (s 0) v]
    have q := (r.fields p hp).1
    rw [form_eval, q.cancel_neg, form_eval, q.cancel_neg,
      dotProduct_neg, dotProduct_neg, ← form_eval, ← form_eval, form_symm (s _)]

lemma resid (s : ℝ) {u : V 4 → E} (hp : (x, u x) ∈ T) :
    r.system.resid (stamp s) u x = 0 ↔
      ∑ i, (law s).A (x,u x) i *ᵥ pd i u x = (law s).f (x,u x) := by
  let p := (stamp s x, u x)
  have q := (r.fields p hp).1
  rw [← q.injective.eq_iff, map_zero, VarSymSystem.resid, map_sub, map_sub, map_sum]
  have e (i) (v : E) : lin (A law p 0) (r.system.A i (stamp s x, u x) v) = -(A law p i.succ *ᵥ v) :=
    q.cancel_neg _ _
  have f : lin (A law p 0) (r.system.F p) = (law s).f (x,u x) := q.cancel _
  rw [f]
  simp_rw [e]
  rw [Finset.sum_neg_distrib, sub_neg_eq_add, sub_eq_zero]
  conv_rhs => rw [Fin.sum_univ_succ]
  rfl

end Ribbon

variable {α : Type} {l : Filter α} {N : α → Law ι}

lemma ribbon {K : Set (V 4 × (E))}
    (ho : IsOpen I) (kc : IsCompact K) (ks : K ⊆ domain I)
    (hl : Good L I R) (hg : ∀ᶠ i in l, Good (N i) I R)
    (ha : TendsCOn ∞ l (fun i => (N i).A) L.A (domain I))
    (hf : TendsCOn ∞ l (fun i => (N i).f) L.f (domain I))
    (P : ℕ → α → Prop) (fr : ∀ n, ∃ᶠ i in l, P n i) :
    ∃ i : ℕ → α, (∀ n, P n (i n) ∧ Good (N (i n)) I R) ∧
    ∃ t : ℕ → ℝ, Tendsto t atTop (𝓝 0) ∧
    ∃ law T, K ⊆ T ∧ T ⊆ domain I ∧ Ribbon law T ∧ law 0 = L ∧
      ∀ n, EqOn (law (t n)).pack (N (i n)).pack T := by
  obtain ⟨C, cc, cs, sub⟩ := exists_compact_between kc (domain_open ho) ks
  have ht : TendsCOn ∞ l (fun i => (N i).pack) L.pack (domain I) :=
    fun _ hx => (ha _ hx).prodMk (hf _ hx)
  obtain ⟨i, hi, t, tt, F, cd, f0, hit, val⟩ := Curve.extract cc (domain_open ho) sub ht
    (hg.mono fun _ h => h.smooth_A.prodMk h.smooth_f) _ (fun n => (fr n).and_eventually hg)
  let law (s : ℝ) : Law ι := ⟨fun p => (F (s,p)).1, fun p => (F (s,p)).2⟩
  have zero : law 0 = L := by
    unfold law
    simp_rw [f0]
    rfl
  have part s p (hp : p ∈ interior C) j :
      ((law s).A p j).IsSymm ∧ (j = 0 → Positive ((law s).A p j)) := by
    have hx := sub (interior_subset hp)
    obtain ⟨n, r, ⟨h0,h1⟩, e⟩ := val s p
    have g := (hi n).2
    have e' : (law s).A p j = (1-r) • L.A p j + r • (N (i n)).A p j :=
      congrFun (congrArg Prod.fst e) _
    rw [e']
    refine ⟨((hl.sym _ hx _).smul _).add ((g.sym _ hx _).smul _), ?_⟩
    rintro rfl v hv
    rcases h0.eq_or_lt with he|hr
    · rw [← he, sub_zero, zero_smul, one_smul, add_zero]
      exact hl.pos _ hx v hv
    rw [Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec,
      dotProduct_add, dotProduct_smul, dotProduct_smul]
    exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.mpr h1) (hl.pos _ hx v hv).le)
      (mul_pos hr (g.pos _ hx v hv))
  exact ⟨i, hi, t, tt, law, interior C, cs, interior_subset.trans sub,
    ⟨isOpen_interior, fun _ hp => cd _ (sub (interior_subset hp)),
      fun s p hp j => (part s p hp j).1, fun s p hp => (part s p hp 0).2 rfl⟩,
    zero, fun n x hx => hit n x (interior_subset hx)⟩

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PDE.Dust
