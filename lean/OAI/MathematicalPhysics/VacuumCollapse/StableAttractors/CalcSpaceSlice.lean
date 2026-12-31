module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcX
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcBasic
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcAxes
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcDirections

/-!
# Spacetime slicing

Differentiate with the time or space variable fixed. See also `Directions` (e.g.
`DifferentiableAt.along_time`), `XLemmas` (e.g. `X.fderiv_cons`), and
`Sphere.Angular` (angular derivatives on the slice).
-/

public section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors

set_option autoImplicit false

open Extensions

variable {d : ℕ} {k : ℕ∞} {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  (i : Fin d) {x : X d} {f : X (d+1) → E} {t : ℝ}

lemma X.axis_zero : axis (X (d+1)) 0 = cons 1 0 :=
  X.cons_one_zero.symm

lemma X.axis_succ : axis (X (d+1)) i.succ = cons 0 (axis _ i) := by
  funext j; cases j using Fin.cases <;> simp [Ne.symm (Fin.succ_ne_zero i)]

lemma CAt.slice (hf : CAt k f (X.cons t x)) :
    CAt k (fun y => f (X.cons t y)) x :=
  hf.comp x (contDiffAt_const.xcons contDiffAt_id)

lemma CAt.time (hf : CAt k f (X.cons t x)) :
    CAt k (fun s => f (X.cons s x)) t :=
  hf.comp t (contDiffAt_id.xcons contDiffAt_const)

lemma fderiv_slice (hf : DifferentiableAt ℝ f (X.cons t x)) (v : X d) :
    fderiv ℝ (fun y => f (X.cons t y)) x v =
      fderiv ℝ f (X.cons t x) (X.cons 0 v) := by
  rw [fderiv_fun_comp (f := X.cons t) x hf (by fun_prop), ContinuousLinearMap.comp_apply,
    X.fderiv_cons (g := fun y => y) (differentiableAt_const t) differentiableAt_id]
  simp

lemma pd_slice (hf : DifferentiableAt ℝ f (X.cons t x)) :
    pd i (fun y => f (X.cons t y)) x = pd i.succ f (X.cons t x) := by
  rw [pd, pd, fderiv_slice hf, X.axis_succ]

lemma deriv_time (hf : DifferentiableAt ℝ f (X.cons t x)) :
    deriv (fun s => f (X.cons s x)) t = pd 0 f (X.cons t x) :=
  hf.along_time.deriv

lemma pd_xcons (t : ℝ) (i : Fin d) (x : X d) :
    pd i (X.cons t) x = axis _ i.succ := by
  simpa only [pd, fderiv_id, ContinuousLinearMap.id_apply] using!
    pd_slice (x := x) (t := t) i differentiableAt_id

/-- Slice inclusion on phase space: spatial position and momentum as variables. -/
lemma pd_phaseSlice (t : ℝ) (i : Fin d ⊕ Fin d) (w : X d × X d) :
    pd i (fun y => (X.cons t y.1, y.2)) w = axis _ (Sum.map Fin.succ id i) := by
  rw [pd, DifferentiableAt.fderiv_prodMk (by fun_prop) differentiableAt_snd,
    ContinuousLinearMap.prod_apply,
    X.fderiv_cons (differentiableAt_const t) differentiableAt_fst]
  cases i <;> simp [fderiv_fst, fderiv_snd, X.axis_succ]

lemma pd_spacePhase {f : X (d+1) × X d → E} {z : X (d+1) × X d} (i : Fin d ⊕ Fin d)
    (hf : DifferentiableAt ℝ f z) :
    pd i (fun y => f (X.cons (z.1 0) y.1, y.2)) (X.tail z.1, z.2) =
      pd (Sum.map Fin.succ id i) f z := by
  let a (y : X d × X d) := (X.cons (z.1 0) y.1, y.2)
  let w := (X.tail z.1, z.2)
  have e : a w = z := Prod.ext (X.cons_tail _) rfl
  have hfa : DifferentiableAt ℝ f (a w) := e.symm ▸ hf
  change pd i (f ∘ a) w = _
  rw [pd, pd, fderiv_comp w hfa (by unfold a; fun_prop), e, ContinuousLinearMap.comp_apply]
  exact congrArg _ (pd_phaseSlice _ i w)

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors
