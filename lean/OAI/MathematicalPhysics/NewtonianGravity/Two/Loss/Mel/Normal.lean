module

public import OAI.MathematicalPhysics.NewtonianGravity.Two.Loss.Mel.Basis
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import OAI.MathematicalPhysics.NewtonianGravity.AutoDiffSpecial
import OAI.MathematicalPhysics.NewtonianGravity.Extension
import OAI.MathematicalPhysics.NewtonianGravity.CAt
import OAI.MathematicalPhysics.NewtonianGravity.Primitive
import OAI.MathematicalPhysics.NewtonianGravity.Poincare
import OAI.MathematicalPhysics.NewtonianGravity.Symp.Flow
import OAI.MathematicalPhysics.NewtonianGravity.VectorTactic.Vector

/-!
# Finite normalization of the early Hamiltonian

We solve Hamilton-Jacobi to high order (analytic germs, averaging over imaginary
time to solve the linearized equation). This is followed by a cutoff construction
on the high-order residual. The final result here is `normal`.
-/

noncomputable section

open Set Filter
open scoped Topology ContDiff OAI.MathematicalPhysics.NewtonianGravity.FastNormed
    OAI.MathematicalPhysics.NewtonianGravity.FastBox

/-!
## A midpoint Hamilton-Jacobi transformation

We work at fixed parameter j. Suppose a generating function U (possibly depending on
time μ) is given on *midpoints* between old and new coordinates, such that:

* new − old is the Hamiltonian vector of U,
* K(new) − H(old) is the partial time derivative of U,

where H is the original Hamiltonian and K the desired reduced one. Then the
transformation intertwines the dynamics.

We use this to reduce the normalization problem to finding one scalar function
satisfying an approximate Hamilton-Jacobi equation in rescaled variables.
-/

namespace OAI.MathematicalPhysics.NewtonianGravity.Two.Loss.Mel

open Symp

/-! ### Midpoint identity -/

def mid (p : Event) (w : Z) : Event :=
  p.put ((2 : ℝ)⁻¹ • (p.z + w))

lemma polar (x y u v : Z) :
    Ω (x - u) ((2 : ℝ)⁻¹ • (y + v)) - Ω (y - v) ((2 : ℝ)⁻¹ • (x + u)) =
      Ω x y - Ω u v := by
  vector [symp.skew]

/-- The midpoint criterion. -/
lemma criterion {p : Event} {K H U : Event → ℝ} {g : Event → Z}
    (hK : DifferentiableAt ℝ K p) (hH : DifferentiableAt ℝ H (onEvent g p))
    (hg : DifferentiableAt ℝ g p) (hU : ContDiffAt ℝ 2 U (mid p (g p)))
    (he : ∀ᶠ q in 𝓝 p, ∀ b : Event, b.j = 0 →
      fderiv ℝ U (mid q (g q)) b =
        Ω (q.z - g q) b.z + b.μ * (K q - H (onEvent g q))) :
    Intertwines K H g p := by
  let D := fderiv ℝ g p
  have dg (a : Event) : Dx p a g (D a) := Dx.fderiv hg a
  let D' := D.comp Event.vert
  let vK := vx Event.vert K p
  let vH := vx Event.vert H (onEvent g p)
  have key (a : Event) (ha : a.j = 0) (y : Z) :
      Ω a.z y - Ω (D a) (D' y) = a.μ * (Ω vK y - Ω vH (D' y)) := by
    -- Differentiate and use symmetry.
    have hess (v w : Event) (hw : w.j = 0) :
        fderiv ℝ (fderiv ℝ U) (mid p (g p)) (mid v (D v)) w =
          Ω (v.z - D v) w.z +
            w.μ * (fderiv ℝ K p v - fderiv ℝ H (onEvent g p) (v.put (D v))) := by
      have i := AutoDiff.diffEq ℝ
        (show (fun q => fderiv ℝ U (mid q (g q)) w) =ᶠ[𝓝 p]
          (fun q => Ω (q.z - g q) w.z + w.μ * (K q - H (onEvent g q))) from
          he.mono fun _ h => h _ hw) v
      unfold mid onEvent Event.put Event.z Event.j Event.μ at i
      fd [hU, hK, hH, hg] at i
      · exact i
      all_goals rfl
    let b := Event.vert y
    have s := (hU.isSymmSndFDerivAt (by simp)).eq (mid a (D a)) (mid b (D b))
    rw [hess _ _ rfl, hess b (mid a (D a)) ha, show (mid b (D b)).μ = 0 from rfl, zero_mul, add_zero] at s
    rw [← polar]
    unfold vK vH
    rw [Ω_vx, Ω_vx]
    exact sub_eq_iff_eq_add'.mpr s
  have hD : Preserves Ω Ω D' := by
    intro x y
    have h := key (Event.vert x) rfl y
    rw [show (Event.vert x).μ = 0 from rfl, zero_mul] at h
    exact (sub_eq_zero.mp h).symm
  refine ⟨hD, (dg (1, 0, vK)).congr (symp.ext_right fun y => ?_)⟩
  obtain ⟨z, rfl⟩ := (hD.isInvertible symp).surjective y
  have h := key (1, 0, vK) rfl z
  rw [show Event.μ (1, 0, vK) = 1 from rfl, one_mul] at h
  exact sub_right_inj.mp h

/-! ### Graph derivative -/

/-- Weights of the diagonal part, acting on Z. -/
def weights (z : Z) : Z := ((0, z.1.2), 3 * z.2.1, -2 * z.2.2)

/-- Euler field, including a nilpotent term in the logarithmic coordinate. -/
def euler (p : Res) : Res :=
  (p.μ, p.v + p.μ, 3 * p.j, weights p.z)

lemma graph_deriv {p : Event} (hp : p.μ ≠ 0) (b : Event) (hb : b.j = 0) :
    fderiv ℝ graph p b = (b.μ / p.μ) • euler (graph p) + Res.vert (δZ p.μ b.z) := by
  unfold graph
  simp only [euler, δ_apply, δZ_apply, Res.μ, Res.v, Res.j, Res.z,
    Event.μ, Event.z, weights, Res.vert_apply]
  unfold Event.μ at hp; unfold Event.j at hb
  fd
  · vector [hp, hb]
  · exact hp
  · exact pow_ne_zero _ hp

lemma graph_differential {p : Event} {W : Res → ℝ} {a : ℝ} {x : Z}
    (hp : p.μ ≠ 0) (hW : DifferentiableAt ℝ W (graph p))
    (ha : fderiv ℝ W (graph p) (euler (graph p)) = p.μ * a)
    (hx : δZ p.μ x = p.μ • vx Res.vert W (graph p))
    (b : Event) (hb : b.j = 0) :
    fderiv ℝ (W ∘ graph) p b = Ω x b.z + b.μ * a := by
  have d : ContDiffAt ℝ ω graph p := contDiffAt_graph hp
  fd lhs [hW, d]
  rw [graph_deriv hp b hb]
  vector [ha, hx, hp, Ω_δZ p.μ x b.z, Ω_vx Res.vert W (graph p) (δZ p.μ b.z)]

/-! ### Transfer from a scaled Hamilton-Jacobi equation -/

lemma transfer {k h W : Res → ℝ} {m g : Res → Z}
    (hk : ContDiffAt ℝ ω k 0) (hh : ContDiffAt ℝ ω h 0)
    (hW : ContDiffAt ℝ ω W 0)
    (hm : IsChange ω m) (hg : IsChange ω g)
    (he : ∀ᶠ p in 𝓝 0,
      m p = (2 : ℝ)⁻¹ • (p.z + g p) ∧
      p.z - g p = p.μ • vx Res.vert W (onRes m p) ∧
      fderiv ℝ W (onRes m p) (euler (onRes m p)) = p.μ * (k p - h (onRes g p))) :
    Reduces (k ∘ graph) (h ∘ graph) := by
  have d {f : Res → ℝ} (hf : ContDiffAt ℝ ω f 0) :
      ∀ᶠ p in edge, DifferentiableAt ℝ (f ∘ graph) p := by
    filter_upwards [eventually_positive, tendsto_graph.eventually (hf.eventually (by decide))]
      with p hp hd
    exact (hd.comp p (contDiffAt_graph hp.ne')).differentiableAt (by decide)
  let M (p : Event) := mid p (unscale g p)
  have hmid : ∀ᶠ p in edge,
      ContDiffAt ℝ 2 (W ∘ graph) (M p) ∧
      ∀ b : Event, b.j = 0 →
      fderiv ℝ (W ∘ graph) (M p) b = Ω (p.z - unscale g p) b.z +
        b.μ * (k (graph p) - h (graph (onEvent (unscale g) p))) := by
    filter_upwards [eventually_positive, tendsto_graph.eventually he,
      (hm.tendsto.comp tendsto_graph).eventually (hW.eventually (by decide))]
      with p hp hp' hcd
    have hμ : (M p).μ ≠ 0 := hp.ne'
    have hm' : graph (M p) = onRes m (graph p) := by
      rw [onRes, hp'.1]
      dsimp only [M, mid]
      rw [graph_put, map_smul, map_add, unscale, δZ_inv_cancel' hp.ne']
      rfl
    have hw : ContDiffAt ℝ ω W (graph (M p)) := by rw [hm']; exact hcd
    refine ⟨(hw.comp _ (contDiffAt_graph hμ)).of_le le_top, ?_⟩
    apply graph_differential hμ (hw.differentiableAt (by decide))
    · rw [hm', graph_unscale _ hp.ne']
      exact hp'.2.2
    · rw [hm', show (M p).μ = p.μ from rfl, map_sub, unscale, δZ_inv_cancel' hp.ne']
      exact hp'.2.1
  refine ⟨g, hg.of_le le_top, ?_⟩
  filter_upwards [d hk, hg.edge.eventually (d hh), hg.unscale_smooth (by decide),
      eventually_edge_nhds hmid] with p h1 h2 h3 h4
  exact criterion h1 h2 (h3.differentiableAt (by decide)) h4.self_of_nhds.1
    (h4.mono fun _ => And.right)

/-! ### Midpoint moves -/

variable {W : Res → ℝ}

/-- A move from the midpoint variables to new (s = 1/2) or old (s = −1/2) variables. -/
def move (W : Res → ℝ) (s : ℝ) (p : Res) : Z :=
  p.z + s • p.μ • vx Res.vert W p

lemma analytic_diff {p : Res} (d : ContDiffAt ℝ ω W p) :
    ∀ᶠ q in 𝓝 p, DifferentiableAt ℝ W q :=
  (d.eventually (by decide)).mono fun _ h => h.differentiableAt (by decide)

open ContinuousLinearMap in
lemma Small.vx {n : ℕ} (h : Small ω n W) : Small ω n (vx Res.vert W) := by
  obtain ⟨A, B, dA, dB, he⟩ := h
  refine ⟨_, _, contDiffAt_vx Res.vert dA le_top, contDiffAt_vx Res.vert dB le_top, ?_⟩
  filter_upwards [analytic_diff dA, analytic_diff dB,
    eventually_eventually_nhds.mpr he] with p hA hB he
  refine symp.ext_right fun u => ?_
  simp only [map_smul, map_add, smul_apply, add_apply, Ω_vx]
  change W =ᶠ[𝓝 p] (fun y => y.μ ^ n • (y.μ • A y + y.v • B y)) at he
  rw [he.fderiv_eq, Res.vert_apply]
  unfold Res.μ Res.v
  fd lhs [hA, hB]
  vector

lemma Small.time_smul {n : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : Res → E} (h : Small ω n f) : Small ω (n + 1) (fun p => p.μ • f p) := by
  obtain ⟨A, B, dA, dB, he⟩ := h
  refine ⟨A, B, dA, dB, ?_⟩
  filter_upwards [he] with p hp
  rw [hp, pow_succ', mul_smul]

lemma Invariant.derivative (d : ContDiffAt ℝ ω W 0) (h : Invariant W) :
    ∀ᶠ p in 𝓝 0, ∀ u : Res, fderiv ℝ W (flipR p) (flipR u) = fderiv ℝ W p u := by
  filter_upwards [tendsto_flipR.eventually (analytic_diff d),
    eventually_eventually_nhds.mpr h] with p hp he u
  change (fun y => W (flipR y)) =ᶠ[𝓝 p] W at he
  rw [((Dx.fderiv hp _).comp (Dx.clm p u flipR)).eq.symm, he.fderiv_eq]

lemma Invariant.vx (d : ContDiffAt ℝ ω W 0) (h : Invariant W) :
    Equivariant (vx Res.vert W) := by
  filter_upwards [h.derivative d] with p hp
  refine symp.ext_right fun u => ?_
  rw [← reflect_reflect u, Ω_reflect, Ω_vx, Ω_vx]
  have h0 (v : Z) : Res.vert (reflect v) = flipR (Res.vert v) := by
    simp only [flipR_apply, Res.vert_apply, Res.μ, Res.v, Res.j, Res.z, neg_zero]
  rw [h0, hp]

lemma move_isChange (h : Small ω 1 W) (he : Invariant W) (s : ℝ) :
    IsChange ω (move W s) := by
  constructor
  · exact (h.vx.time_smul.const_smul s).congr (.of_forall fun _ => add_sub_cancel_left _ _)
  · filter_upwards [he.vx h.smooth] with p hp
    rw [move, move, map_add, map_smul, map_smul, hp]
    rfl

lemma Invariant.comp {m : Res → Z} (h : Invariant W) (hm : IsChange ω m) :
    Invariant (W ∘ onRes m) := by
  filter_upwards [hm.equiv.lift, hm.tendsto.eventually h] with p hp hp'
  rw [Function.comp_apply, hp, hp']
  rfl

/-! ### Reduction from the approximate Hamilton-Jacobi equation -/

/-- The residual to be killed up to high order in μ. -/
def residual (h W : Res → ℝ) (p : Res) : ℝ :=
  fderiv ℝ W p (euler p) + p.μ ^ 2 * h (onRes (move W (-2⁻¹)) p)

/-- An approximate solution of the Hamilton-Jacobi equation with
remainder divisible in analytic germs. -/
def ApproxHJ (h : Res → ℝ) (n : ℕ) : Prop :=
  ∃ W k : Res → ℝ, Small ω 1 W ∧ Invariant W ∧
    ContDiffAt ℝ ω k 0 ∧ Invariant k ∧
    ∀ᶠ p in 𝓝 0, residual h W p = p.μ ^ n * k p

lemma two_sides {p x y z : Z}
    (hx : p + (2 : ℝ)⁻¹ • z = x) (hy : p + (-(2 : ℝ)⁻¹) • z = y) :
    p = (2 : ℝ)⁻¹ • (x + y) ∧ x - y = z := by
  constructor <;> vector [hx, hy]

/-- The reduction step from an approximate solution. -/
lemma ApproxHJ.reduction {h : Res → ℝ} {n : ℕ} (hj : ApproxHJ h (n + 1))
    (dh : ContDiffAt ℝ ω h 0) :
    ∃ k : Res → ℝ, ContDiffAt ℝ ω k 0 ∧ Invariant k ∧
      Reduces (fun p => p.μ ^ n * k (graph p)) (fun p => p.μ * h (graph p)) := by
  obtain ⟨W, k₀, hW, eW, dk₀, ek₀, hr⟩ := hj
  have mv := move_isChange hW eW
  obtain ⟨m, hm, hi⟩ := (mv 2⁻¹).exists_inverse (by decide)
  let g := move W (-2⁻¹) ∘ onRes m
  have hg : IsChange ω g := (mv _).comp hm
  let k := k₀ ∘ onRes m
  have dk : ContDiffAt ℝ ω k 0 := cdcomp (g := k₀) (f := onRes m) dk₀ hm.lift_cd hm.lift_zero
  refine ⟨k, dk, ek₀.comp hm, ?_⟩
  have dμ : ContDiffAt ℝ ω Res.μ 0 := contDiffAt_fst
  refine transfer ((dμ.pow n).mul dk) (dμ.mul dh) hW.smooth hm hg ?_
  filter_upwards [hi, hm.tendsto.eventually hr] with p hp hp'
  have hal : m p = (2 : ℝ)⁻¹ • (p.z + g p) ∧
      p.z - g p = p.μ • vx Res.vert W (onRes m p) :=
    two_sides hp rfl
  refine ⟨hal.1, hal.2, ?_⟩
  change _ = p.μ * (p.μ ^ n * k p - p.μ * h (onRes g p))
  rw [mul_sub, ← mul_assoc, ← pow_succ', ← mul_assoc, ← pow_two]
  exact eq_sub_of_add_eq hp'

end OAI.MathematicalPhysics.NewtonianGravity.Two.Loss.Mel

/-!
## Homological equation at the outgoing corner

Construction of the analytic approximate solution of the Hamilton-Jacobi equation,
to depth arbitrarily high in explicit powers of μ. The linear part is weighted
Euler, plus a shift in the free log variable. The semisimple equation is inverted
(modulo resonances) analytically by continuing the real analytic data through one
imaginary-time period. The resonant terms are integrated using the shift.
-/

namespace OAI.MathematicalPhysics.NewtonianGravity.Two.Loss.Mel

namespace Generation

local notation "J" => (uIcc (0 : ℝ) 1)

def w : ℝ := 2 * Real.pi
def iw : ℂ := w * Complex.I
def ph (a t : ℝ) : ℂ := Complex.exp (iw * a * t)

lemma w_ne : w ≠ 0 := mul_ne_zero (by norm_num) Real.pi_ne_zero

lemma ph_zero (a : ℝ) : ph a 0 = 1 := by simp [ph]

lemma ph_one (m : ℤ) : ph m 1 = 1 := by
  unfold ph iw w
  push_cast
  rw [mul_one, mul_comm _ (m : ℂ), Complex.exp_int_mul_two_pi_mul_I]

lemma ph_cd (a : ℝ) : ContDiff ℝ ω (ph a) := by
  change ContDiff ℝ ω (fun t => Complex.exp (iw * a * Complex.ofRealCLM t))
  exact Complex.contDiff_exp.comp (by cd)

lemma ph_deriv (a t : ℝ) : HasDerivAt (ph a) (ph a t * (iw * a)) t := by
  have : HasDerivAt (fun r => iw * a * Complex.ofRealCLM r) (iw * a) t := by
    cd
    simp
  exact this.cexp

section

variable {E F : Type} [FastBox E] [FastBox F]

-- A complexification of the real flow in imaginary time.
def Circle (A : E → E) : Prop :=
  ∃ r : E × ℝ → Cplx E, ContDiff ℝ ω r ∧
    (∀ x, r (x, 0) = Cplx.ofReal x) ∧ (∀ x, r (x, 1) = Cplx.ofReal x) ∧
    (∀ t, r (0, t) = 0) ∧
    ∀ x t, fderiv ℝ r (x, t) (0, 1) = iw • fderiv ℝ r (x, t) (A x, 0)

lemma circle_real (m : ℤ) : Circle (fun x : ℝ => m * x) := by
  let C : ℂ →L[ℂ] Cplx ℝ := Cplx.realEquiv.symm.toContinuousLinearEquiv
  refine ⟨fun p => C.restrictScalars ℝ (ph m p.2 * Complex.ofRealCLM p.1), ?_,
    fun x => ?_, fun x => ?_, fun t => ?_, fun x t => ?_⟩
  · cd [ph_cd m]
  · simp only [ph_zero, one_mul]; rfl
  · simp only [ph_one, one_mul]; rfl
  · simp
  · fd [ph_deriv m t]
    simp
    rw [← map_smul, smul_eq_mul]
    congr 1
    ring

lemma Circle.prod {A : E → E} {B : F → F} (hA : Circle A) (hB : Circle B) :
    Circle (fun x => (A x.1, B x.2)) := by
  obtain ⟨r, dr, r0, r1, rz, ra⟩ := hA
  obtain ⟨s, ds, s0, s1, sz, sb⟩ := hB
  let C : Cplx E × Cplx F →L[ℂ] Cplx (E × F) :=
    Cplx.prodEquiv.symm.toContinuousLinearEquiv.toContinuousLinearMap
  refine ⟨fun p => C.restrictScalars ℝ (r (p.1.1, p.2), s (p.1.2, p.2)), ?_,
    fun x => ?_, fun x => ?_, fun t => ?_, fun x t => ?_⟩
  · cd [dr, ds]
  · simp only [r0, s0]; rfl
  · simp only [r1, s1]; rfl
  · simp [rz, sz]
    exact map_zero C
  · fd [dr, ds]
    simp [ra, sb]
    rw [← map_smul C]; rfl

lemma extension {g : E → ℝ} (hg : ContDiffAt ℝ ω g 0) :
    ∃ h : Cplx E → ℂ, ContDiffAt ℂ ω h 0 ∧ ∀ x, h (Cplx.ofReal x) = g x := by
  have d := AnalyticAt.extend hg.analyticAt
  rw [Cplx.ofReal_zero] at d
  let L : Cplx ℝ →L[ℂ] ℂ := Cplx.realEquiv.toContinuousLinearEquiv
  refine ⟨fun z => L (Cplx.extend g z), by cd [d], fun x => ?_⟩
  simp only [Cplx.extend_ofReal]
  rfl

lemma wave {A : E → E} {g : E → ℝ} (hA : Circle A)
    (hg : ContDiffAt ℝ ω g 0) (n : ℕ) :
    ∃ u : E × ℝ → ℂ, (∀ x, u (x, 0) = g x) ∧ (∀ x, u (x, 1) = g x) ∧
      ∀ᶠ x in 𝓝 0, ∀ t ∈ J, ContDiffAt ℝ ω u (x, t) ∧
        fderiv ℝ u (x, t) (0, 1) = iw * (n * u (x, t) + fderiv ℝ u (x, t) (A x, 0)) := by
  obtain ⟨r, d, r0, r1, rz, e⟩ := hA
  obtain ⟨h, dh, w⟩ := extension hg
  have ph1 : ph n 1 = 1 := by simpa using ph_one n
  have h0 : ∀ᶠ x in 𝓝 0, ∀ t ∈ J, ContDiffAt ℂ ω h (r (x, t)) := by
    refine isCompact_uIcc.eventually_forall_of_forall_eventually fun t _ => ?_
    exact (cdtendsto d.contDiffAt (rz t)).eventually (dh.eventually (by decide))
  refine ⟨fun p => ph n p.2 * h (r p), by simp [r0, w, ph_zero], by simp [r1, w, ph1], ?_⟩
  filter_upwards [h0] with x hx
  intro t ht
  constructor
  · cd [ph_cd (n : ℝ), d, (hx t ht).restrict_scalars ℝ]
  · have D := ((hx t ht).differentiableAt (by decide)).hasFDerivAt.restrictScalars ℝ
    fd [ph_deriv (n : ℝ) t, d, D]
    simp [e]
    ring

def avg (a : E × ℝ → ℝ) (x : E) : ℝ := ∫ t in (0 : ℝ)..1, a (x, t)

lemma avg_cd {a : E × ℝ → ℝ} {x : E} (da : ∀ t ∈ J, ContDiffAt ℝ ω a (x, t)) :
    ContDiffAt ℝ ω (avg a) x := by
  unfold avg
  exact contDiffAt_intervalIntegral da

open intervalIntegral MeasureTheory in
lemma avg_deriv {a : E × ℝ → ℝ} {x v : E} {n : ℝ}
    (da : ∀ t ∈ J, ContDiffAt ℝ ω a (x, t))
    (b c : ℝ → ℝ) (hc : ∀ t ∈ J, ContDiffAt ℝ ω c t)
    (h : ∀ t ∈ J, HasDerivAt b
      (fderiv ℝ (fun y => a (y, t)) x v + n * a (x, t) + c t) t) :
    fderiv ℝ (avg a) x v + n * avg a x = b 1 - b 0 - ∫ t in (0 : ℝ)..1, c t := by
  have i : ContinuousOn (fun t => fderiv ℝ (fun y => a (y, t)) x v) J := by
    intro t ht
    refine (show ContDiffAt ℝ ω _ t from ?_).continuousAt.continuousWithinAt
    cd [da t ht]
  have j : ContinuousOn (fun t => n * a (x, t)) J := by
    intro t ht
    refine (show ContDiffAt ℝ ω _ t from ?_).continuousAt.continuousWithinAt
    cd [da t ht]
  have l : ContinuousOn c J := fun t ht => (hc t ht).continuousAt.continuousWithinAt
  unfold avg
  rw [fderiv_intervalIntegral, ← intervalIntegral.integral_const_mul,
    ← intervalIntegral.integral_add i.intervalIntegrable j.intervalIntegrable,
    eq_sub_iff_add_eq]
  · exact (intervalIntegral.integral_add (i.add j).intervalIntegrable
        l.intervalIntegrable).symm.trans
      (integral_eq_sub_of_hasDerivAt h (((i.add j).add l).intervalIntegrable))
  · exact fun t ht => (da t ht).of_le le_top

-- p is the real part of the mean. To get q, integrate -w t times the imaginary
-- part. Then (A + n)q gives g - p by integration by parts.
lemma semisimple {A : E → E} {g : E → ℝ} (hA : Circle A)
    (hg : ContDiffAt ℝ ω g 0) (n : ℕ) :
    ∃ p q : E → ℝ, ContDiffAt ℝ ω p 0 ∧ ContDiffAt ℝ ω q 0 ∧
      ∀ᶠ x in 𝓝 0,
        fderiv ℝ p x (A x) + n * p x = 0 ∧
        fderiv ℝ q x (A x) + n * q x = g x - p x := by
  obtain ⟨u, e0, e1, h⟩ := wave hA hg n
  let a (y : E × ℝ) := Complex.reCLM (u y)
  let b (y : E × ℝ) := -w * y.2 * Complex.imCLM (u y)
  have da {y} (d : ContDiffAt ℝ ω u y) : ContDiffAt ℝ ω a y := by unfold a; cd [d]
  have db {y} (d : ContDiffAt ℝ ω u y) : ContDiffAt ℝ ω b y := by unfold b; cd [d]
  refine ⟨avg a, avg b, avg_cd (fun t ht => da (h.self_of_nhds t ht).1),
    avg_cd (fun t ht => db (h.self_of_nhds t ht).1), ?_⟩
  filter_upwards [h] with x hx
  constructor
  · rw [avg_deriv (fun t ht => da (hx t ht).1)
      (fun t => w⁻¹ * Complex.imCLM (u (x, t))) (fun _ => 0) (fun _ _ => contDiffAt_const)]
    · simp [e0, e1]
    · intro t ht
      obtain ⟨d, e⟩ := hx t ht
      unfold a
      fd [d]
      cd [d]
      simp [e, iw]
      vector [w_ne]
  · have hc : ∀ t ∈ J, ContDiffAt ℝ ω (fun s => a (x, s)) t := by
      intro t ht
      cd [da (hx t ht).1]
    rw [avg_deriv (fun t ht => db (hx t ht).1)
      (fun t => t * a (x, t)) _ hc]
    · simp [a, e1, avg]
    · intro t ht
      obtain ⟨d, e⟩ := hx t ht
      unfold a b
      fd [d]
      cd [d]
      simp [e, iw]
      vector

end

def diag (x : Res) : Res := (x.μ, x.v, 3 * x.j, weights x.z)

lemma circle_diag : Circle diag := by
  have h := (circle_real 1).prod ((circle_real 1).prod ((circle_real 3).prod
    (((circle_real 0).prod (circle_real 1)).prod ((circle_real 3).prod (circle_real (-2))))))
  norm_num only [Int.cast_neg, Int.cast_one, Int.cast_zero, Int.cast_ofNat, one_mul, zero_mul] at h
  exact h

def ev : Res := (0, 1, 0)

lemma euler_diag (x : Res) : euler x = diag x + x.μ • ev := by
  simp [euler, diag, ev]

def σ (y : Res × ℝ) : Res := (y.1.μ, y.2 * y.1.v, y.1.2.2)

lemma σ_one (x : Res) : σ (x, 1) = x := by simp [σ, Res.μ, Res.v]

lemma σ_cd : ContDiff ℝ ω σ := by unfold σ Res.μ Res.v; cd

lemma σ_x (x : Res) (t : ℝ) :
    fderiv ℝ σ (x, t) (euler x, 0) = diag (σ (x, t)) + (x.μ * t) • ev := by
  unfold σ Res.μ Res.v
  fd
  simp [euler, diag, ev, add_mul, Res.v, Res.μ, mul_comm t]

lemma σ_t (x : Res) (t : ℝ) :
    fderiv ℝ σ (x, t) (0, 1) = x.v • ev := by
  unfold σ Res.μ Res.v
  fd
  simp [ev]

-- For the resonance p, integrate p from 0 to v in the v-coordinate.
-- Writing vb for this primitive:
--   (diag + n - 1)(vb) = 0,  μ ∂ᵥ(vb) = μp.
lemma resonance {p : Res → ℝ} (dp : ContDiffAt ℝ ω p 0) {n : ℝ}
    (hp : ∀ᶠ x in 𝓝 0, fderiv ℝ p x (diag x) + n * p x = 0) :
    ∃ b : Res → ℝ, ContDiffAt ℝ ω b 0 ∧
      ∀ᶠ x in 𝓝 (0 : Res), fderiv ℝ (fun y : Res => y.v * b y) x (euler x) +
        (n - 1) * (x.v * b x) = x.μ * p x := by
  have h : ∀ᶠ x in 𝓝 0, ∀ t ∈ J,
      ContDiffAt ℝ ω p (σ (x, t)) ∧
      fderiv ℝ p (σ (x, t)) (diag (σ (x, t))) + n * p (σ (x, t)) = 0 := by
    refine isCompact_uIcc.eventually_forall_of_forall_eventually fun t _ => ?_
    have hz : σ (0, t) = 0 := by simp [σ, Res.μ, Res.v]
    exact (cdtendsto σ_cd.contDiffAt hz).eventually ((dp.eventually (by decide)).and hp)
  let b := avg (p ∘ σ)
  let a (y : Res × ℝ) := y.1.v * p (σ y)
  have e : (fun x : Res => x.v * b x) = avg a := by
    funext x
    exact (intervalIntegral.integral_const_mul x.v (fun t => p (σ (x, t)))).symm
  refine ⟨b, avg_cd (fun t ht => by cd [(h.self_of_nhds t ht).1, σ_cd]), ?_⟩
  filter_upwards [h] with x hx
  have da : ∀ t ∈ J, ContDiffAt ℝ ω a (x, t) := by
    intro t ht
    unfold a Res.v
    cd [(hx t ht).1, σ_cd]

  have ex : x.v * b x = avg a x := congrFun e x
  rw [e, ex, avg_deriv da (fun t => x.μ * t * p (σ (x, t)))
    (fun _ => 0) (fun _ _ => contDiffAt_const)]
  · simp [σ_one]
  intro t ht
  obtain ⟨d, k⟩ := hx t ht
  unfold a Res.v
  fd [d, σ_cd]
  cd [d, σ_cd]
  rw [σ_x, σ_t]
  rw [show (euler x).2.1 = x.v + x.μ from rfl]
  unfold Res.v
  vector [k]

-- Integrate a residual to first order.
lemma homological {g : Res → ℝ} (dg : ContDiffAt ℝ ω g 0) (n : ℕ) :
    ∃ C R : Res → ℝ, Small ω (n + 1) C ∧ ContDiffAt ℝ ω R 0 ∧
      ∀ᶠ x in 𝓝 0, fderiv ℝ C x (euler x) = x.μ ^ (n + 2) * (g x + x.μ * R x) := by
  obtain ⟨p, q, dp, dq, h⟩ := semisimple circle_diag dg (n + 2)
  obtain ⟨b, db, hb⟩ := resonance dp (h.mono fun _ hx => hx.1)
  let s (x : Res) := x.v * b x
  have ds : ContDiffAt ℝ ω s 0 := by unfold s Res.v; cd [db]
  refine ⟨fun x => x.μ ^ (n + 1) * (x.μ * q x + s x), fun x => fderiv ℝ q x ev,
    ⟨q, b, dq, db, Eventually.of_forall fun x => rfl⟩, by cd [dq], ?_⟩
  filter_upwards [h, hb, dq.eventually (by decide), ds.eventually (by decide)]
    with x hx k dq' ds'
  change fderiv ℝ s x (euler x) + _ * s x = _ at k
  unfold Res.μ
  fd [dq', ds']
  rw [show (euler x).1 = x.1 from rfl, Nat.add_sub_cancel, eq_sub_iff_add_eq.mpr k,
    euler_diag, map_add, map_smul, smul_eq_mul, eq_sub_iff_add_eq.mpr hx.2]
  unfold Res.μ
  push_cast
  ring

lemma euler_flip (x : Res) : euler (flipR x) = flipR (euler x) := by
  simp [euler, weights, flipR_apply, Res.μ, Res.v, Res.j, Res.z, reflect_apply]

def sym (f : Res → ℝ) (x : Res) : ℝ :=
  2⁻¹ * (f x + f (flipR x))

lemma sym_invariant (f : Res → ℝ) : Invariant (sym f) := by
  exact Eventually.of_forall fun x => by rw [sym, sym, flipR_invol, add_comm]

lemma sym_cd {f : Res → ℝ} (d : ContDiffAt ℝ ω f 0) : ContDiffAt ℝ ω (sym f) 0 := by
  unfold sym
  cd [d]
  exact map_zero _

lemma sym_fderiv {f : Res → ℝ} (d : ContDiffAt ℝ ω f 0) :
    ∀ᶠ x in 𝓝 0, fderiv ℝ (sym f) x (euler x) =
      sym (fun y => fderiv ℝ f y (euler y)) x := by
  filter_upwards [d.eventually (by decide), tendsto_flipR.eventually (d.eventually (by decide))]
    with x d₁ d₂
  let s := {y | ContDiffAt ℝ ω f y}
  have dd : ∀ y ∈ s, ContDiffAt ℝ ω f y := fun _ h => h
  unfold sym
  fd lhs [dd]
  · rw [euler_flip]
  · exact d₁
  · exact d₂

lemma correction {g : Res → ℝ} (dg : ContDiffAt ℝ ω g 0) (ig : Invariant g) (n : ℕ) :
    ∃ C R : Res → ℝ, Small ω (n + 1) C ∧ Invariant C ∧ ContDiffAt ℝ ω R 0 ∧
      ∀ᶠ x in 𝓝 0, fderiv ℝ C x (euler x) = x.μ ^ (n + 2) * (-g x + x.μ * R x) := by
  obtain ⟨C, R, c, d, h⟩ := homological (g := fun x => -g x) dg.neg n
  refine ⟨sym C, sym R, ?_, sym_invariant _, sym_cd d, ?_⟩
  · have c' : Small ω (n + 1) (C ∘ flipR) :=
      c.comp flipR.contDiff.contDiffAt (map_zero _) (fun _ => rfl) (fun _ => rfl)
    exact (c.add c').const_smul (2⁻¹ : ℝ)
  · filter_upwards [sym_fderiv c.smooth, h, tendsto_flipR.eventually h, ig] with x e a b i
    rw [e, sym, a, b, i, sym, show (flipR x).μ = x.μ from rfl]
    vector

variable {h W C : Res → ℝ} {n : ℕ}

lemma lower (c : Small ω (n + 1) C) : Small ω 1 C := by
  obtain ⟨a, b, da, db, e⟩ := c
  refine ⟨fun x => x.μ ^ n * a x, fun x => x.μ ^ n * b x, ?_, ?_, ?_⟩
  · unfold Res.μ; cd [da]
  · unfold Res.μ; cd [db]
  · filter_upwards [e] with x hx
    rw [hx, pow_succ]
    vector

lemma move_diff (w : Small ω 1 W) (c : Small ω (n + 1) C) (s : ℝ) :
    Small ω (n + 2) (fun x => move (W + C) s x - move W s x) := by
  refine (c.vx.time_smul.const_smul s).congr ?_
  filter_upwards [w.smooth.eventually (by decide), c.smooth.eventually (by decide)]
    with x dx dc
  have e : vx Res.vert (W + C) x = vx Res.vert W x + vx Res.vert C x := by
    apply symp.ext_right
    intro v
    rw [Ω_vx, map_add, add_apply, Ω_vx, Ω_vx,
      fderiv_add (dx.differentiableAt (by decide)) (dc.differentiableAt (by decide))]
    rfl
  rw [move, move]
  vector [e]

lemma shift {f g : Res → Z} (dh : ContDiffAt ℝ ω h 0)
    (cf : IsChange ω f) (cg : IsChange ω g) (d : Small ω n (fun x => g x - f x)) :
    ∃ b : Res → ℝ, ContDiffAt ℝ ω b 0 ∧
      ∀ᶠ x in 𝓝 0, h (onRes g x) - h (onRes f x) = x.μ ^ n * b x := by
  obtain ⟨a, b, da, db, e⟩ := d
  let r (x : Res) := x.μ • a x + x.v • b x
  refine ⟨fun x => secantL h (onRes f x) (onRes g x) (Res.vert (r x)), ?_, ?_⟩
  · unfold r Res.μ Res.v
    cd [cf.lift_cd, cg.lift_cd, (ContDiffAt.secantL (m := ω) dh) le_top, da, db]
    rw [cf.lift_zero, cg.lift_zero]
  · filter_upwards [e, (cf.tendsto.prodMk_nhds cg.tendsto).eventually
      (ContDiffAt.eventually_secantL_apply dh (by decide))] with x hx k
    have sub : onRes g x - onRes f x = x.μ ^ n • Res.vert (r x) := by
      rw [← map_smul, show x.μ ^ n • r x = _ from hx.symm]
      simp [onRes, Res.put, Res.vert_apply]
    rw [← k, sub, map_smul]
    rfl

lemma residual_invariant (ih : Invariant h) (w : Small ω 1 W) (i : Invariant W) :
    Invariant (residual h W) := by
  filter_upwards [ih.comp (move_isChange w i (-2⁻¹)), i.derivative w.smooth]
    with x hx dx
  simp only [Function.comp_apply] at hx
  rw [residual, residual, euler_flip, dx, hx]
  rfl

lemma approx_of (ih : Invariant h) (w : Small ω 1 W) (i : Invariant W)
    {k : Res → ℝ} (dk : ContDiffAt ℝ ω k 0)
    (hk : ∀ᶠ x in 𝓝 0, residual h W x = x.μ ^ n * k x) : ApproxHJ h n := by
  refine ⟨W, sym k, w, i, sym_cd dk, sym_invariant _, ?_⟩
  filter_upwards [residual_invariant ih w i, hk, tendsto_flipR.eventually hk]
    with x hx h1 h2
  rw [hx, show (flipR x).μ = x.μ from rfl] at h2
  rw [sym]
  vector [h1, h2]

lemma approx_base (dh : ContDiffAt ℝ ω h 0) (ih : Invariant h) :
    ApproxHJ h 2 := by
  refine ⟨fun _ => 0, h, Small.zero, Eventually.of_forall (fun x => rfl), dh, ih, ?_⟩
  exact Eventually.of_forall fun x => by simp [residual, onRes, move, vx_zero]

-- Adding the correction to W changes the argument in the nonlinear term,
-- but this affects only higher orders.
lemma approx_step (dh : ContDiffAt ℝ ω h 0) (ih : Invariant h)
    (ha : ApproxHJ h (n + 2)) : ApproxHJ h (n + 3) := by
  obtain ⟨W, g, w, i, dg, ig, hg⟩ := ha
  obtain ⟨C, R, c, j, dR, e⟩ := correction dg ig n
  have w' : Small ω 1 (W + C) := w.add (lower c)
  have i' : Invariant (W + C) := by
    filter_upwards [i, j] with x h1 h2
    exact congrArg₂ (· + ·) h1 h2
  obtain ⟨b, db, hb⟩ := shift dh (move_isChange w i (-2⁻¹)) (move_isChange w' i' _)
    (move_diff w c _)
  refine approx_of (k := fun x => R x + x.μ * b x) ih w' i' ?_ ?_
  · unfold Res.μ
    cd [dR, db]
  · filter_upwards [hg, e, hb, w.smooth.eventually (by decide), c.smooth.eventually (by decide)]
      with x old corr diff dw dc
    unfold residual at old ⊢
    rw [fderiv_add (dw.differentiableAt (by decide)) (dc.differentiableAt (by decide)), add_apply]
    linear_combination old + corr + x.μ ^ 2 * diff

end Generation

lemma generate {h : Res → ℝ} (dh : ContDiffAt ℝ ω h 0) (ih : Invariant h) (n : ℕ) :
    ApproxHJ h (n + 2) := by
  induction n with
  | zero => exact Generation.approx_base dh ih
  | succ _ ha => exact Generation.approx_step dh ih ha

end OAI.MathematicalPhysics.NewtonianGravity.Two.Loss.Mel

/-!
## Cutting off the high-order Hamiltonian

We can dispense with the high-order remainder in the normal form by a second
transformation, the exact flow from μ = 0 of the remainder itself, smoothly cut off
beyond the region of interest.  Here we show that the cutoff Hamiltonian has good
regularity up to μ = 0, also in the family including rescaled Hamiltonians at
all smaller scales.  This uses the support restriction in the expanding variable
(`f` coordinate).
-/

namespace OAI.MathematicalPhysics.NewtonianGravity.Two.Loss.Mel

namespace Cutoff

variable {E : Type} [FastBox E]

local notation "X" => ℝ × E
local notation "Y" => ((ℝ × E) × ℝ) × ℝ

def pack (c : (X) →L[ℝ] ℝ) (p : X) : Y :=
  ((p, p.1 * Real.log p.1), p.1⁻¹ ^ 2 * c p)

def taper (c : (X) →L[ℝ] ℝ) (n : ℕ) (f : (Y) → ℝ) (p : X) : ℝ :=
  p.1 ^ n * f (pack c p)

structure Good (f : (Y) → ℝ) : Prop where
  smooth : ContDiff ℝ ∞ f
  supp : ∃ K : Set ℝ, IsCompact K ∧ ∀ y, y.2 ∉ K → f y = 0

variable (c : (ℝ × E) →L[ℝ] ℝ) (n : ℕ)
  {f : (((ℝ × E) × ℝ) × ℝ) → ℝ}

lemma estimate (hf : Good f) (p : X) :
    taper c n f =O[𝓝 p] (fun q => q.1 ^ n) := by
  obtain ⟨K, hk, hs⟩ := hf.supp
  have hc : Continuous (fun q => (pack c q).1) :=
    continuous_id.prodMk (Real.continuous_mul_log.comp continuous_fst)
  obtain ⟨C, hC⟩ := ((isCompact_closedBall (pack c p).1 1).prod hk)
    |>.exists_bound_of_continuousOn hf.smooth.continuous.continuousOn
  rw [Asymptotics.isBigO_iff]
  refine ⟨max C 0, ?_⟩
  filter_upwards [hc.continuousAt (x := p) (Metric.closedBall_mem_nhds _ zero_lt_one)]
    with q hq
  rw [taper, norm_mul, mul_comm]
  refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
  by_cases h : (pack c q).2 ∈ K
  · exact (hC _ ⟨hq, h⟩).trans (le_max_left ..)
  · rw [hs _ h, norm_zero]
    exact le_max_right ..

lemma deriv_zero (hf : Good f) {p : X} (hp : p.1 = 0) :
    HasFDerivAt (taper c (n + 2) f) (0 : (X) →L[ℝ] ℝ) p := by
  have h : HasFDerivAt (fun q : X => q.1 ^ (n + 2)) (0 : (X) →L[ℝ] ℝ) p := by
    cd
    intro v
    simp [hp]
  rw [hasFDerivAt_iff_isLittleO] at h ⊢
  have e : taper c (n + 2) f p = 0 := by simp [taper, hp]
  simp [hp, e] at h ⊢
  exact (estimate c (n + 2) hf p).trans_isLittleO h

-- Derivative of pack in direction s² • v
def speed (v : X) (y : Y) : Y :=
  let s := y.1.1.1
  ((s ^ 2 • v, s * v.1 * (y.1.2 + s)), c v - 2 * s * v.1 * y.2)

lemma pack_diff {p : X} (hp : p.1 ≠ 0) : DifferentiableAt ℝ (pack c) p := by
  unfold pack
  cd [Real.hasDerivAt_log hp]
  exact hp

lemma pack_deriv {p : X} (hp : p.1 ≠ 0) (v : X) :
    fderiv ℝ (pack c) p (p.1 ^ 2 • v) = speed c v (pack c p) := by
  unfold pack speed
  fd [Real.hasDerivAt_log hp]
  · vector [hp]
  · exact hp

def next (f : (Y) → ℝ) (v : X) (y : Y) : ℝ :=
  n * y.1.1.1 * v.1 * f y + fderiv ℝ f y (speed c v y)

lemma good_next (hf : Good f) (v : X) : Good (next c n f v) := by
  constructor
  · unfold next speed
    cd [hf.smooth]
  · obtain ⟨K, hk, hs⟩ := hf.supp
    refine ⟨K, hk, fun y hy => ?_⟩
    have e : f =ᶠ[𝓝 y] (fun _ => 0) := by
      filter_upwards [continuousAt_snd (hk.isClosed.isOpen_compl.mem_nhds hy)] with z hz
      exact hs z hz
    rw [next, hs y hy, e.fderiv_eq]
    simp

lemma differentiable (hf : Good f) : Differentiable ℝ (taper c (n + 2) f) := by
  intro p
  by_cases hp : p.1 = 0
  · exact (deriv_zero c n hf hp).differentiableAt
  · unfold taper
    cd [hf.smooth, pack_diff c hp]

lemma deriv (hf : Good f) (hn : n ≠ 0) (v : X) :
    (fun p => fderiv ℝ (taper c (n + 2) f) p v) =
      taper c n (next c (n + 2) f v) := by
  funext p
  by_cases hp : p.1 = 0
  · rw [(deriv_zero c n hf hp).fderiv, taper]
    simp [hp, hn]
  · unfold taper
    fd [hf.smooth, pack_diff c hp]
    rw [next, ← pack_deriv c hp]
    simp only [map_smul, smul_eq_mul, show n + 2 - 1 = n + 1 by omega]
    rw [show (pack c p).1.1 = p from rfl]
    ring

lemma smooth (hf : Good f) :
    ContDiff ℝ n (taper c (2 * n + 2) f) := by
  induction n generalizing f with
  | zero =>
    rw [Nat.cast_zero, contDiff_zero]
    exact (differentiable c _ hf).continuous
  | succ n ih =>
    rw [Nat.cast_succ, contDiff_succ_iff_fderiv_apply, Nat.mul_succ]
    refine ⟨differentiable c _ hf, by simp, fun v => ?_⟩
    rw [deriv c _ hf (by omega)]
    exact ih (good_next c _ hf v)

end Cutoff

lemma bump {h : Res → ℝ} (dh : ContDiffAt ℝ ω h 0) (ih : Invariant h) :
    ∃ k : Res → ℝ, ContDiff ℝ ∞ k ∧ k =ᶠ[𝓝 0] h ∧ (∀ p, k (flipR p) = k p) ∧
      ∃ J : Set Res, IsCompact J ∧ ∀ p ∉ J, k p = 0 := by
  obtain ⟨r, hr, hb⟩ := Metric.nhds_basis_closedBall.mem_iff.mp
    (show ∀ᶠ p in 𝓝 0, ContDiffAt ℝ ω h p ∧ h (flipR p) = h p from
      (dh.eventually (by decide)).and ih)
  let b : ContDiffBump (0 : Res) := ⟨r / 2, r, half_pos hr, half_lt_self hr⟩
  have db : ContDiff ℝ ∞ b := b.contDiff
  rw [show r = b.rOut from rfl, ← b.tsupport_eq] at hb
  refine ⟨fun p => b p * b (flipR p) * h p, ?_, ?_, ?_, ?_⟩
  · rw [contDiff_iff_contDiffAt]
    intro p
    by_cases hp : p ∈ tsupport b
    · cd [(hb hp).1, db]
    · refine contDiffAt_const (c := (0 : ℝ)) |>.congr_of_eventuallyEq ?_
      filter_upwards [notMem_tsupport_iff_eventuallyEq.mp hp] with q (hq : b q = 0)
      simp [hq]
  · filter_upwards [b.eventuallyEq_one, tendsto_flipR.eventually b.eventuallyEq_one] with p h₁ h₂
    simp [h₁, h₂]
  · intro p
    dsimp only
    rw [flipR_invol, mul_comm _ (b p)]
    by_cases hp : p ∈ tsupport b
    · rw [(hb hp).2]
    · simp [image_eq_zero_of_notMem_tsupport hp]
  · refine ⟨tsupport b, ?_, fun p hp => by simp [image_eq_zero_of_notMem_tsupport hp]⟩
    rw [b.tsupport_eq]
    exact isCompact_closedBall ..

def approach (s : ℝ) (p : Res) : Res :=
  (s * p.μ, s * p.v + (s * Real.log s) * p.μ, δ s p.2.2)

lemma approach_graph (s : ℝ) (p : Event) :
    approach s (graph p) = graph (s * p.μ, p.2) := by
  unfold approach graph
  dsimp only [Res.μ, Res.v, Event.μ]
  rw [δ_mul]
  congr 2
  by_cases hs : s = 0
  · simp [hs]
  by_cases hp : p.1 = 0
  · simp [hp]
  rw [Real.log_mul hs hp]
  ring

lemma approach_flip (s : ℝ) (p : Res) :
    approach s (flipR p) = flipR (approach s p) := by
  exact Prod.ext rfl (Prod.ext rfl (δ_reflectAll _ _))

def family (k : Res → ℝ) (x : ℝ × Res) : ℝ :=
  x.1 ^ 34 * (x.2.μ ^ 33 * k (approach x.1 x.2))

lemma family_smooth {k : Res → ℝ} {J : Set Res}
    (dk : ContDiff ℝ ∞ k) (hj : IsCompact J) (hs : ∀ p ∉ J, k p = 0) :
    ContDiff ℝ 16 (family k) := by
  let A (s : ℝ) (p : Res) (a b : ℝ) : Res :=
    (s * p.μ, s * p.v + a * p.μ, s ^ 3 * p.j, (p.z.1.1, s * p.z.1.2), s ^ 3 * p.z.2.1, b)
  let f (y : ((ℝ × Res) × ℝ) × ℝ) :=
    y.1.1.2.μ ^ 33 * k (A y.1.1.1 y.1.1.2 y.1.2 y.2)

  let B : Res →L[ℝ] ℝ :=
    { toFun := fun p => p.z.2.2, map_add' := by intros; rfl, map_smul' := by intros; rfl
      cont := continuous_id.snd.snd.snd.snd.snd }
  let c := B.comp (ContinuousLinearMap.snd ℝ ℝ Res)
  have hf : Cutoff.Good f := by
    constructor
    · unfold f A Res.μ Res.v Res.j Res.z
      cd [dk]
    · refine ⟨B '' J, hj.image B.continuous, fun y hy => ?_⟩
      unfold f
      rw [hs, mul_zero]
      intro h
      exact hy ⟨_, h, rfl⟩
  have e : family k = Cutoff.taper c (2 * 16 + 2) f := by
    funext x
    unfold Cutoff.taper f Cutoff.pack
    dsimp only
    rw [inv_pow]
    rfl
  rw [e]
  exact Cutoff.smooth c 16 hf

/-- Remainder Hamiltonian and its family of rescalings, smooth on the entire space. -/
structure Remainder (K : Event → ℝ) (κ : ℝ × Res → ℝ) : Prop where
  smooth : ContDiff ℝ 16 κ
  even (s : ℝ) (p : Res) : κ (s, flipR p) = κ (s, p)
  scale (s : ℝ) (p : Event) : K (s * p.μ, p.2) = p.μ * κ (s, graph p)

lemma cutoff {h : Res → ℝ} (dh : ContDiffAt ℝ ω h 0) (ih : Invariant h) :
    ∃ K κ, Remainder K κ ∧ K =ᶠ[edge] fun p => p.μ ^ 34 * h (graph p) := by
  obtain ⟨k, dk, e, ik, J, hj, hs⟩ := bump dh ih
  refine ⟨fun p => p.μ ^ 34 * k (graph p), family k, ⟨family_smooth dk hj hs, ?_, ?_⟩, ?_⟩
  · intro s p
    dsimp only [family]
    rw [approach_flip, ik]
    rfl
  · intro s p
    dsimp only [family, Event.μ]
    rw [approach_graph]
    change (s * p.μ) ^ 34 * _ = p.μ * (s ^ 34 * (p.μ ^ 33 * k (graph (s * p.μ, p.2))))
    ring
  · filter_upwards [tendsto_graph.eventually e] with p hp
    rw [hp]

end OAI.MathematicalPhysics.NewtonianGravity.Two.Loss.Mel

/-!
## Absorbing the residual term

After cutting off the high-order Hamiltonian it remains to solve its flow from
μ = 0, to get a trivializing transformation. The use of a family of rescaled
Hamiltonians ensures the needed regularity/expansion of that transformation
in the scaled variables.
-/

namespace OAI.MathematicalPhysics.NewtonianGravity.Two.Loss.Mel

open Symp

section

variable {P E : Type} [FastBox P] [FastBox E]

structure Solution (z : P → E) (v : (ℝ × P) × E → E) (g : ℝ × P → E)
    (D : Set (ℝ × P)) : Prop where
  zero (p) : g (0, p) = z p
  isOpen : IsOpen D
  seg {t p} : (t, p) ∈ D → ∀ s ∈ uIcc (0 : ℝ) t, (s, p) ∈ D
  smooth {x} : x ∈ D → ContDiffAt ℝ 15 g x
  deriv {t p} : (t, p) ∈ D →
    HasDerivAt (fun s => g (s, p)) (v ((t, p), g (t, p))) t
  unit {t p} (a : ℝ → E) : a 0 = z p →
    (∀ s ∈ uIcc (0 : ℝ) 1, HasDerivAt a (t • v ((s * t, p), a s)) s) →
    (t, p) ∈ D ∧ g (t, p) = a 1

lemma solution
    {z : P → E} {v : (ℝ × P) × E → E}
    (hz : ContDiff ℝ 15 z) (hv : ContDiff ℝ 15 v) :
    ∃ g D, Solution z v g D := by
  have hd : ContDiffOn ℝ 15 (fun u => (((1 : ℝ), (0 : P)), v u)) univ := by
    apply ContDiff.contDiffOn
    cd [hv]
  let X : VF ((ℝ × P) × E) := ⟨_, _, isOpen_univ, hd.of_le (by decide)⟩
  let q (p : P) := (((0 : ℝ), p), z p)
  let launch (x : ℝ × P) := (x.1, q x.2)
  have hl : ContDiff ℝ 15 launch := by
    unfold launch q
    cd [hz]
  let g (x : ℝ × P) := (X.flow x.1 (q x.2)).2
  refine ⟨g, launch ⁻¹' X.domain, ?_⟩
  constructor
  · intro p
    simp [g, q]
  · exact X.isOpen_domain.preimage hl.continuous
  · intro t p ht s hs
    exact X.uIcc_subset_times (show t ∈ X.times (q p) from ht) hs
  · intro x hx
    have d := X.contDiffAt_flow hd (show x.1 ∈ X.times (q x.2) from hx)
    exact (d.comp x hl.contDiffAt).snd
  · intro t p ht
    change t ∈ X.times (q p) at ht
    have dc : ∀ s ∈ uIcc 0 t, HasDerivAt (fun r => (X.flow r (q p)).1) (1, 0) s := by
      intro s hs
      exact (X.hasDerivAt_flow (X.uIcc_subset_times ht hs)).fst

    have he : X.flow t (q p) = ((t, p), g (t, p)) := by
      refine Prod.ext ?_ rfl
      have e := intervalIntegral.integral_eq_sub_of_hasDerivAt dc intervalIntegrable_const
      rw [intervalIntegral.integral_const, X.flow_zero, eq_sub_iff_add_eq] at e
      rw [← e]
      simp [q]
    rw [← he]
    exact (X.hasDerivAt_flow ht).snd
  · intro t p a ha da
    let b (s : ℝ) := ((s * t, p), a s)
    have h0 : b 0 = q p := by simp [b, q, ha]
    have db : ∀ s ∈ Icc (0 : ℝ) 1, HasDerivWithinAt b (t • X.vec (b s)) (Icc 0 1) s := by
      intro s hs
      apply HasDerivAt.hasDerivWithinAt
      change HasDerivAt b (t • (1, 0), t • v ((s * t, p), a s)) s
      unfold b
      cd [da s (by simpa using hs)]
      simp
    obtain ⟨ht, he⟩ := X.flow_of_unit (fun _ _ => mem_univ _) db h0
    exact ⟨ht, congrArg Prod.snd he⟩

end

def plain (K : Event → ℝ) (p : Event × Z) : Z :=
  vx Event.vert K (p.1.put p.2)

abbrev Ordinary (K : Event → ℝ) (g : Event → Z) (D : Set Event) : Prop :=
  Solution Prod.snd (plain K) g D

lemma ordinary {K : Event → ℝ} (d : ContDiff ℝ 16 K) :
    ∃ g D, Ordinary K g D := by
  refine solution (by cd) ?_
  have dv : ContDiff ℝ 15 (vx Event.vert K) :=
    contDiff_iff_contDiffAt.mpr (fun _ => contDiffAt_vx _ d.contDiffAt (by decide))
  unfold plain Event.put Event.μ Event.j
  cd [dv]

lemma plain_hasFDerivAt {K : Event → ℝ} (d : ContDiff ℝ 16 K) (p : Event) (z : Z) :
    HasFDerivAt (fun y => K (p.put y)) (Ω (plain K (p, z))) z := by
  unfold plain Event.put
  cd [d]
  intro v
  exact (Ω_vx Event.vert K (p.put z) v).symm

lemma Ordinary.intertwines {K : Event → ℝ} {g : Event → Z} {D : Set Event}
    (sol : Ordinary K g D) (d : ContDiff ℝ 16 K) {p : Event} (hp : p ∈ D) :
    Intertwines (fun _ => 0) K g p := by
  rcases p with ⟨t, j, z⟩
  have dg := sol.smooth hp
  constructor
  · let f (s : ℝ) (y : Z) := g (s, j, y)
    have can : Preserves Ω Ω (fderiv ℝ (f t) z) := by
      refine preserves_of_hamilton (Ω := fun _ => Ω) (a := 0)
        (H := fun s y => K (s, j, y)) (fun _ _ => isClosedAt_const symp.skew _) ?_ ?_ ?_
      · intro s hs
        unfold f
        cd [sol.smooth (sol.seg hp s hs)]
      · intro s hs
        have hc : ContinuousAt (fun y : Z => (s, j, y)) z :=
          continuousAt_const.prodMk (continuousAt_const.prodMk continuousAt_id)
        filter_upwards [hc (sol.isOpen.mem_nhds (sol.seg hp s hs))]
          with y (hy : (s, j, y) ∈ D)
        have e : vel f s y = plain K ((s, j, y), f s y) := (sol.deriv hy).deriv
        rw [e]
        exact plain_hasFDerivAt d (s, j, y) _
      · exact Eventually.of_forall fun y => sol.zero (j, y)
    have e (v : Z) : fderiv ℝ g (t, j, z) (Event.vert v) = fderiv ℝ (f t) z v := by
      unfold f
      fd rhs [dg]
      rfl
    intro u v
    rw [e, e]
    exact can u v

  · rw [vx_zero]
    have e : HasDerivAt (fun s => g (s, j, z)) (fderiv ℝ g (t, j, z) (1, 0, 0)) t := by
      cd [dg]
      rfl
    exact Dx.mk (dg.differentiableAt (by decide)) (e.unique (sol.deriv hp))

abbrev PhaseR := ℝ × Res

def vertR : Z →L[ℝ] PhaseR := ContinuousLinearMap.prod 0 Res.vert

def reduced (κ : PhaseR → ℝ) (x : PhaseR × Z) : Z :=
  vx vertR κ (x.1.1, x.1.2.put x.2)

def scaled (κ : PhaseR → ℝ) (x : PhaseR × Z) : Z :=
  x.1.2.μ ^ 3 • reduced κ x

abbrev Scaled (κ : PhaseR → ℝ) (G : PhaseR → Z) (D : Set PhaseR) : Prop :=
  Solution Res.z (scaled κ) G D

namespace Remainder

variable {K : Event → ℝ} {κ : PhaseR → ℝ}

lemma smooth_plain (h : Remainder K κ) : ContDiff ℝ 16 K := by
  have e : K = fun p => κ (p.μ, 1, 0, p.2) := by
    funext p
    simpa [graph, Event.μ] using h.scale p.μ (1, p.2)
  rw [e]
  unfold Event.μ
  cd [h.smooth]

lemma reduced_cd (h : Remainder K κ) : ContDiff ℝ 15 (reduced κ) := by
  have dv : ContDiff ℝ 15 (vx vertR κ) :=
    contDiff_iff_contDiffAt.mpr (fun _ => contDiffAt_vx _ h.smooth.contDiffAt (by decide))
  unfold reduced Res.put Res.μ Res.v Res.j
  cd [dv]

lemma scaled_solution (h : Remainder K κ) : ∃ G D, Scaled κ G D := by
  refine solution (by unfold Res.z; cd) ?_
  unfold scaled Res.μ
  cd [h.reduced_cd]

lemma leaf (h : Remainder K κ) (s : ℝ) (p : Res) (z : Z) :
    HasFDerivAt (fun y => κ (s, p.put y)) (Ω (reduced κ ((s, p), z))) z := by
  unfold reduced Res.put
  cd [h.smooth]
  intro v
  exact (Ω_vx vertR κ (s, p.put z) v).symm

lemma scaled_flip (h : Remainder K κ) (s : ℝ) (p : Res) (z : Z) :
    scaled κ ((s, flipR p), reflect z) = reflect (scaled κ ((s, p), z)) := by
  unfold scaled
  rw [map_smul]
  refine congrArg (p.μ ^ 3 • ·) ?_
  have e : (fun y => κ (s, (flipR p).put y)) ∘ reflect = (fun y => κ (s, p.put y)) :=
    funext fun y => h.even s (p.put y)
  have d := (h.leaf s (flipR p) _).comp z reflect.hasFDerivAt
  rw [e] at d
  have w := d.unique (h.leaf s p z)
  apply symp.ext_right
  intro v
  rw [← reflect_reflect v, Ω_reflect]
  exact DFunLike.congr_fun w (reflect v)

lemma scaled_plain (h : Remainder K κ) (s : ℝ) {p : Event} (hp : p.μ ≠ 0) (z : Z) :
    δZ p.μ⁻¹ (scaled κ ((s, graph p), z)) =
      p.μ • plain K ((s * p.μ, p.2), δZ p.μ⁻¹ z) := by
  let y := δZ p.μ⁻¹ z
  let q : Event := (s * p.μ, p.2)
  have e : (fun y => K (q.put y)) =
      (fun y => p.μ * κ (s, (graph p).put (δZ p.μ y))) := by
    funext u
    simpa only [graph_put] using h.scale s (p.put u)
  have w (v) : Ω (plain K (q, y)) v = p.μ * Ω (reduced κ ((s, graph p), z)) (δZ p.μ v) := by
    rw [← (plain_hasFDerivAt h.smooth_plain q y).fderiv, e]
    fd [h.leaf s (graph p) z]
    exact δZ_inv_cancel' hp z
  apply symp.ext_right
  intro v
  apply mul_left_cancel₀ hp
  rw [← Ω_δZ, δZ_inv_cancel' hp]
  change Ω (p.μ ^ 3 • reduced κ ((s, graph p), z)) _ = p.μ * Ω (p.μ • plain K (q, y)) v
  vector [w v]

variable {G : PhaseR → Z} {D : Set PhaseR}

lemma near_zero (sol : Scaled κ G D) : ∀ᶠ p in 𝓝 (0 : Res), (1, p) ∈ D := by
  have h0 : (1, 0) ∈ D := by
    refine (sol.unit (fun _ => 0) rfl ?_).1
    intro s _
    rw [scaled]
    change HasDerivAt _ ((1 : ℝ) • (0 : ℝ) ^ 3 • _) _
    simp
    exact hasDerivAt_const _ _
  exact (continuousAt_const.prodMk continuousAt_id) (sol.isOpen.mem_nhds h0)

lemma equivariant (h : Remainder K κ) (sol : Scaled κ G D) :
    Equivariant (fun p => G (1, p)) := by
  filter_upwards [near_zero sol] with p hp
  refine (sol.unit (fun s => reflect (G (s, p))) ?_ ?_).2
  · rw [sol.zero]; rfl
  · intro s hs
    rw [mul_one, one_smul, h.scaled_flip]
    exact reflect.hasFDerivAt.comp_hasDerivAt s (sol.deriv (sol.seg hp s hs))

lemma compare (h : Remainder K κ) (sol : Scaled κ G D)
    {g : Event → Z} {d : Set Event} (u : Ordinary K g d) :
    ∀ᶠ p in edge, p ∈ d ∧ g p = unscale (fun r => G (1, r)) p := by
  filter_upwards [eventually_positive, tendsto_graph.eventually (near_zero sol)] with p hp hx
  refine u.unit (fun s => δZ p.μ⁻¹ (G (s, graph p))) ?_ ?_
  · rw [sol.zero]
    exact δZ_inv_cancel hp.ne' p.z
  · intro s hs
    rw [← h.scaled_plain s hp.ne']
    exact (δZ _).hasFDerivAt.comp_hasDerivAt s (sol.deriv (sol.seg hx s hs))

lemma change_end (h : Remainder K κ) (sol : Scaled κ G D) :
    IsChange 15 (fun p => G (1, p)) := by
  let f (p : Res) (s : ℝ) := reduced κ ((s, p), G (s, p))
  have df {p} (hp : (1, p) ∈ D) :
      ∀ s ∈ uIcc 0 1, ContDiffAt ℝ 15 (Function.uncurry f) (p, s) := by
    intro s hs
    unfold f
    cd [h.reduced_cd, sol.smooth (sol.seg hp s hs)]
  refine ⟨?_, h.equivariant sol⟩
  refine ⟨_, (fun _ => 0), contDiffAt_intervalIntegral (df (near_zero sol).self_of_nhds),
    contDiffAt_const, ?_⟩
  filter_upwards [near_zero sol] with p hp
  have w : ∀ s ∈ uIcc (0 : ℝ) 1,
      HasDerivAt (fun r => G (r, p)) (p.μ ^ 3 • f p s) s :=
    fun s hs => sol.deriv (sol.seg hp s hs)
  have c : ContinuousOn (fun s => p.μ ^ 3 • f p s) (uIcc 0 1) := by
    intro s hs
    have : ContDiffAt ℝ 15 (fun t => p.μ ^ 3 • f p t) s := by cd [df hp s hs]
    exact this.continuousAt.continuousWithinAt
  have e := intervalIntegral.integral_eq_sub_of_hasDerivAt w c.intervalIntegrable
  rw [intervalIntegral.integral_smul, sol.zero] at e
  rw [smul_zero, add_zero, smul_smul, ← pow_succ]
  exact e.symm

end Remainder

lemma Remainder.reduces {K : Event → ℝ} {κ : (ℝ × Res) → ℝ} (h : Remainder K κ) :
    Reduces (fun _ => 0) K := by
  obtain ⟨G, D, sol⟩ := h.scaled_solution
  refine ⟨_, h.change_end sol, ?_⟩
  obtain ⟨g, d, u⟩ := ordinary h.smooth_plain
  filter_upwards [eventually_edge_nhds (h.compare sol u)] with p hp
  refine (u.intertwines h.smooth_plain hp.self_of_nhds.1).congr ?_
  exact hp.mono fun _ w => w.2.symm

end OAI.MathematicalPhysics.NewtonianGravity.Two.Loss.Mel

namespace OAI.MathematicalPhysics.NewtonianGravity.Two.Loss.Mel

public theorem normal : NormalSpec := by
  intro h dh ih
  obtain ⟨k, dk, ik, a⟩ := ApproxHJ.reduction (n := 34) (generate dh ih 33) dh
  obtain ⟨K, κ, rem, eq⟩ := cutoff dk ik
  exact rem.reduces.trans (a.congr_source eq)

end OAI.MathematicalPhysics.NewtonianGravity.Two.Loss.Mel
