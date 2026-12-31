module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.NP.Alt.Sphere.Paneitz
public import OAI.MathematicalPhysics.VacuumCollapse.NullInfinity.Radiation.Frames.Basic

/-!
# Inhomogeneous term in the shear transformation

At a fixed angle it is affine in the generator parameter; if
tending to zero in the past, it's identically zero. We use only
the equal-step midpoint identity.

-/

namespace OAI.MathematicalPhysics.VacuumCollapse.NullInfinity.Radiation.Frames.Label

open scoped Extensions.Matrix

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false
sb_fix_matrix

noncomputable section

open SmoothBranching.News SmoothBranching.NP Set Filter
open scoped Topology ContDiff Matrix Matrix.Norms.Elementwise
open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Elementwise SmoothBranching.FastInstances.Normed

open SmoothBranching SmoothBranching.Extensions

@[expose] public section

variable (l : Label)

/-- Old time shift tangent to a cut (times conformal factor). -/
def drift (i : Fin 3) (p : V 4) : ℝ := l.a (sp p) * da i l.u p

def error (p : V 4) : Mat 3 3 :=
  Matrix.of fun i j =>
    -(da j (l.a ∘ sp) p * da i l.u p + sp p j * l.drift i p + da i (l.drift j) p)

/-- Preserve just the trace-free part. -/
def offset (p : V 4) : Mat 3 3 :=
  l.error p - ((l.error p).trace / 2) • q p

lemma cd_drift (i : Fin 3) {p : V 4} (hp : p ∈ cyl) : ContDiffAt ℝ ∞ (l.drift i) p :=
  ((l.cd_a hp).comp p contDiff_sp.contDiffAt).mul (cd_da (l.cd_u hp) (by decide) i)

end

open SmoothBranching.NP.Alt SmoothBranching.NP.Alt.Sphere

variable (l : Label)

public lemma offset_formula (t : ℝ) {n} (hn : n ∈ sky) :
    l.offset (tx t n) =
      (l.u (tx t n) / 2) • HH l.a n - (1/2 : ℝ) • HH (l.a * l.c) n := by
  let f := l.a * l.c
  let U := fun x => l.u (tx t x)
  have ha : Sm l.a := fun _ h => l.cd_a h
  have hf : Sm f := fun _ h => (ha _ h).mul (l.cd_c h)
  have hs : Sm U := fun _ h => (l.cd_u (tx_mem_cyl.mpr h)).comp _
    (contDiffAt_const.tx contDiffAt_id)
  have du {x} (h : x ∈ sky) :=
    (l.cd_u ((tx_mem_cyl (t := t)).mpr h)).differentiableAt infinity
  have eq : EqOn (fun x => l.a x * U x) (fun x => f x + t) sky := by
    intro x h
    simp only [U, u, a, sp_tx, tx_zero, mul_add, inv_mul_cancel_left₀ (l.pos h).ne']
    exact add_comm ..
  have drift i {x} (h : x ∈ sky) :
      l.drift i (tx t x) = grad f x i - U x * grad l.a x i := by
    have d := da3_congr h eq.eventuallyEq_nhdsWithin
      ((ha.df h).mul (hs.df h)) ((hf.df h).add_const _) i
    rw [drift, sp_tx, ← da3_cyl t (du h)]
    simp only [da3, fderiv_fun_mul (ha.df h) (hs.df h), fderiv_add_const,
      add_apply, smul_apply, smul_eq_mul] at d
    exact eq_sub_of_add_eq d
  let X := (U n / 2) • HH l.a n - (1/2 : ℝ) • HH f n
  let c := (U n * lap l.a n - lap f n) / 2
  have e : l.error (tx t n) = X + c • q (tx t n) := by
    ext i j
    have d := (l.cd_drift j ((tx_mem_cyl (t := t)).mpr hn)).differentiableAt infinity
    have da := differentiableAt_pi.mp (ha.grad.df hn) j
    have df := differentiableAt_pi.mp (hf.grad.df hn) j
    have dc : DifferentiableAt ℝ (l.a ∘ sp) (tx t n) :=
      DifferentiableAt.comp _ (ha.df (by rwa [sp_tx])) (differentiable_sp _)
    rw [error, Matrix.of_apply, sp_tx, drift _ hn, ← da3_cyl t dc, ← da3_cyl t (du hn),
      ← da3_cyl t d,
      da3_congr hn (f := fun x => l.drift j (tx t x))
        (g := fun x => grad f x j - U x * grad l.a x j)
        (eventually_mem_nhdsWithin.mono fun _ => drift j) (d.comp _
        ((differentiableAt_const _).tx differentiableAt_id))
        (df.sub ((hs.df hn).mul da))]
    simp only [Function.comp_apply, sp_tx, X, c, HH,
      Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.of_apply, da3,
      fderiv_fun_sub df ((hs.df hn).fun_mul da), fderiv_fun_mul (hs.df hn) da,
      fderiv_apply (ha.grad.df hn), fderiv_apply (hf.grad.df hn),
      sub_apply, add_apply, smul_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.proj_apply, smul_eq_mul]
    rw [show q (tx t n) = Alt.proj n from by simp only [Alt.proj, q, sp_tx]]
    ring!
  have hz : X.trace = 0 := by
    unfold X
    rw [Matrix.trace_sub, Matrix.trace_smul, Matrix.trace_smul,
      (tt_HH ha).trace n hn, (tt_HH hf).trace n hn, smul_zero, smul_zero, sub_zero]
  have hq : (q (tx t n)).trace = 2 := q_trace (tx_mem_cyl.mpr hn)
  rw [offset, e, Matrix.trace_add, hz, zero_add, Matrix.trace_smul, hq,
    smul_eq_mul, mul_div_cancel_right₀ _ two_ne_zero, add_sub_cancel_right]

public lemma offset_zero {p} (hp : p ∈ cyl)
    (h : Tendsto (fun t => l.offset (tx t (sp p))) atTop (𝓝 0)) :
    l.offset p = 0 := by
  have twice : Tendsto (fun t => (t+t)-(p 0)) atTop atTop :=
    tendsto_atTop_add_const_right _ _ (tendsto_id.atTop_add_atTop tendsto_id)
  have e := tendsto_nhds_unique ((h.comp twice).add_const (l.offset p))
    ((h.add h).congr (fun t => by
      rw [Function.comp_apply, ← congrArg l.offset (tx_sp p)]
      simp only [offset_formula _ _ hp, u, sp_tx, tx_zero, sub_add_sub_comm, ← add_smul]
      ring_nf))
  rwa [zero_add, zero_add] at e

end

end OAI.MathematicalPhysics.VacuumCollapse.NullInfinity.Radiation.Frames.Label
