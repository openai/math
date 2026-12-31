module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManODEParam

/-!
# A shortcut for `odeC` with parameters
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching

set_option autoImplicit false

open Filter Set
open scoped ContDiff

/-- Parametric convergence theorem for `odeC`, around a living trajectory. -/
public lemma tendsCAt_odeC_param
    {A E : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A] [CompleteSpace A]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {ι : Type*} {l : Filter ι} {k : ℕ∞ω} {s t : ℝ} {x : E} {a : A}
    {v : A → ℝ × E → E} {w : ι → A → ℝ × E → E}
    (hl : (odeC (v a)).Lives s x t) (hk : 1 ≤ k) (hk' : k ≠ ω)
    (hv : ∀ u ∈ uIcc s t, TendsCAt k l (fun i => Function.uncurry (w i))
      (Function.uncurry v) (a, u, (odeC (v a)).flow s x u)) :
    TendsCAt k l (fun i p => (odeC (w i p.1)).flowMap p.2)
      (fun p => (odeC (v p.1)).flowMap p.2) (a, s, x, t) := by
  let D (f : ℝ × E → E) := {z | ContDiffAt ℝ 1 f z}
  have mem {f : A → ℝ × E → E} {z}
      (h : ContDiffAt ℝ 1 (Function.uncurry f) z) : z.2 ∈ D (f z.1) :=
    h.comp (f := fun y => (z.1, y)) z.2 (contDiffAt_const.prodMk contDiffAt_id)
  exact (tendsCAt_flowMap_param
    (D := fun b => D (v b)) (D' := fun i b => D (w i b))
    hl (.of_forall fun _ => odeC_good _) (.of_forall fun _ => odeC_good _) hk hk'
    (fun u hu => (((hv u hu).contDiffAt.of_le hk).eventually (by decide)).mono fun _ => mem)
    (fun u hu => ((hv u hu).eventually_contDiffAt hk (by decide)).mono fun _ => mem)
    hv).1

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching
