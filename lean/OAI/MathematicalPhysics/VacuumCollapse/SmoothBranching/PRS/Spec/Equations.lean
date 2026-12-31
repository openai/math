module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Spec.State
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Spec.Tempo

/-!
# Coefficients of the radial equations

PRS I.C.2 and SB Rb4. This file gives the algebraic formulas: what
the linearized Einstein and gas equations are in this gauge.
We also give some rescaled forms that are better behaved on a
similarity horizon. A separate file proves the Ricci formula;
the gas formulas are justified in the physical dictionary.

At fixed cutoff these are matrices between finite dimensional
spaces. We need analytic dependence on parameters, and regularity
as coefficients in (sometimes singular) ODEs in Banach spaces.
Here we directly bundle as CLMs and prove they are entire families.

* Angular operators (`spin`, `moment0`, `gr`, `lap`, etc.).
* `gasSource` in the Vlasov equation and `stressInt` the stress integrand.
  We use z = minus reciprocal radial momentum at unit angular momentum;
  integrate against R² dz/z.
* `ric`: Ricci variation. We read covariant tensor components in the
  panel with the common temporal mode factor suppressed.
* Subset of the Ricci equations used as evolution equations, in
  terms of `evolveW` and `drive` (see `ric_fst_iff`, `ric_tf_iff`).
* `rapid` and `fast_eq_rapid`: frequency-independent evolution
  equations available when all Ricci equations hold.
* `watch`: remaining slots (see `ric_watch`, `watch_inj`).
* Scaling laws (see `gasSource_scale`, `stressInt_scale`,
  `evolveW_squeeze`, `drive_squeeze`).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Spec

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

open scoped VacuumCollapse.Extensions.Matrix

open Sphere Set Filter Matrix
open scoped ContDiff Topology Matrix.Norms.Elementwise FastInstances FastInstances.Elementwise
sb_fix_matrix

/-!
## Angular operators

We define angular operations occurring in PRS I.C and SB Rb:
horizontal differentiation, moments around the fiber circle, and
round gradients, Hessians, divergences, etc.

At this level we use collocation to project back to the appropriate
space at the angular cutoff. For interpreting the equations we
prove separately that these projections are harmless.
-/

@[expose] public section

noncomputable section

variable {m : ℕ}

/-- A useful way to define an operation by its action at each frame. -/
def project {b c : Fiber} (L : SO → Angular b m →L[ℂ] c.E) :
    Angular b m →L[ℂ] Angular c m :=
  (Angular.pick _ _).comp (ContinuousLinearMap.pi L)

theorem project_apply {b c : Fiber} (L : SO → Angular b m →L[ℂ] c.E) (u) :
    project L u = Angular.pick c m (fun g => L g u) := rfl

namespace Angular
open SmoothBranching.Extensions
variable {b : Fiber}

/-- Evaluation in a moving frame in a stereographic chart. -/
def read (u : Angular b m) (g : SO) (x : V 2) : b.E :=
  u (g * SO.r x)

@[simp] theorem read_zero (u : Angular b m) (g : SO) : read u g 0 = u g := by
  simp [read]

theorem contDiff_read {k : ℕ∞ω} (u : Angular b m) (g : SO) :
    ContDiff ℝ k (read u g) :=
  contDiff_iff_contDiffAt.mpr fun _ => contDiffAt_val contDiffAt_const
    (contDiffAt_const.matrix_mul SO.contDiff_r.contDiffAt)

theorem read_add (u v : Angular b m) (g : SO) :
    read (u + v) g = read u g + read v g :=
  funext fun _ => add_apply ..

theorem read_smul (c : ℂ) (u : Angular b m) (g : SO) :
    read (c • u) g = c • read u g :=
  funext fun _ => smul_apply ..

theorem d_read (u : Angular b m) (g : SO) : Differentiable ℝ (read u g) :=
  (contDiff_read u g).differentiable one_ne_zero

theorem d_pd (u : Angular b m) (g : SO) (i : Fin 2) :
    Differentiable ℝ (pd i (read u g)) :=
  ((contDiff_read u g).pd _ le_rfl).differentiable one_ne_zero

private theorem pd_scalar (c : ℂ) (u : V 2 → b.E) (i : Fin 2) :
    pd i (c • u) = c • pd i u := by
  funext x
  rw [pd, fderiv_const_smul_field]; rfl

/-- Horizontal derivative component at a frame. -/
def D (g : SO) (i : Fin 2) : Angular b m →L[ℂ] b.E :=
  LinearMap.toContinuousLinearMap
    { toFun := fun u => pd i (read u g) 0
      map_add' := by
        intro u v
        rw [read_add]
        exact pd_add (d_read ..) (d_read ..)
      map_smul' := by
        intro c u
        rw [read_smul, pd_scalar]; rfl }

/-- Second derivative of the frame values in these coordinates. -/
def DD (g : SO) (i j : Fin 2) : Angular b m →L[ℂ] b.E :=
  LinearMap.toContinuousLinearMap
    { toFun := fun u => pd i (pd j (read u g)) 0
      map_add' := by
        intro u v
        rw [read_add, show pd j (read u g + read v g) =
          pd j (read u g) + pd j (read v g) from
          funext fun _ => pd_add (d_read ..) (d_read ..)]
        exact pd_add (d_pd ..) (d_pd ..)
      map_smul' := by
        intro c u
        rw [read_smul, pd_scalar, pd_scalar]; rfl }

theorem D_apply (g : SO) (i : Fin 2) (u : Angular b m) :
    D g i u = pd i (read u g) 0 := rfl

theorem DD_apply (g : SO) (i j : Fin 2) (u : Angular b m) :
    DD g i j u = pd i (pd j (read u g)) 0 := rfl

private theorem poly_pd_aux (f : SO → V 2 → b.E) (hd : ∀ g, Differentiable ℝ (f g))
    (hp : ∀ x, APoly m (fun g => f g x)) (i : Fin 2) (x : V 2) :
    APoly m (fun g => pd i (f g) x) := by
  have H := IsPoly.fderiv (a := fun x g => f g x)
    (Eventually.of_forall hp) (fun g => hd g x)
  exact H.map (ContinuousLinearMap.apply ℝ b.E (Pi.single i 1)).toLinearMap

theorem poly_read (u : Angular b m) (x : V 2) : APoly m (fun g => read u g x) :=
  u.poly.rot_right _

theorem poly_pd (u : Angular b m) (i : Fin 2) (x : V 2) :
    APoly m (fun g => pd i (read u g) x) :=
  poly_pd_aux _ u.d_read u.poly_read i x

theorem poly_D (u : Angular b m) (i : Fin 2) :
    APoly m (fun g => D g i u) := u.poly_pd _ _

theorem poly_DD (u : Angular b m) (i j : Fin 2) :
    APoly m (fun g => DD g i j u) :=
  poly_pd_aux _ (fun _ => u.d_pd _ j) (u.poly_pd j) i 0

end Angular

open Angular (D DD)

/-- Horizontal derivative in the first axis direction. -/
def spin : Gas m →L[ℂ] Gas m :=
  project fun g => D g 0

theorem spin_apply (u : Gas m) (g : SO) :
    spin u g = D g 0 u :=
  Angular.pick_apply (u.poly_D 0) trivial g

private def rayRead {b : Fiber} (L : b.E →L[ℂ] ℂ) :
    Angular b m →L[ℂ] Gas m :=
  project fun g => L.comp (Angular.eval g)

private theorem ray_apply {b : Fiber} (L : b.E →L[ℂ] ℂ) (u : Angular b m) (g : SO) :
    rayRead L u g = L (u g) :=
  Angular.pick_apply (b := gasFiber) (u.poly.map (L.restrictScalars ℝ).toLinearMap) trivial g

def compV (i : Fin 2) : CV 2 →L[ℂ] ℂ :=
  ContinuousLinearMap.proj i

def compH (i j : Fin 2) : CMat 2 2 →L[ℂ] ℂ :=
  (compV j).comp (ContinuousLinearMap.proj i)

theorem compV_apply (i : Fin 2) (x) : compV i x = x i := rfl

theorem compH_apply (i j : Fin 2) (x) : compH i j x = x i j := rfl

@[no_expose] def val0 : Scalar m →L[ℂ] Gas m :=
  rayRead (.id ℂ ℂ)

/-- Contraction with first axis. -/
@[no_expose] def val1 : Vec m →L[ℂ] Gas m :=
  rayRead (compV 0)

/-- Double contraction with first axis. -/
@[no_expose] def val2 : TF m →L[ℂ] Gas m :=
  rayRead (compH 0 0)

@[simp] theorem val0_apply (u : Scalar m) (g : SO) :
    val0 u g = u g := ray_apply ..

@[simp] theorem val1_apply (u : Vec m) (g : SO) :
    val1 u g = u g 0 := ray_apply ..

@[simp] theorem val2_apply (u : TF m) (g : SO) :
    val2 u g = u g 0 0 := ray_apply ..

/-! ## Differential operators -/

/-- TF part (on symmetric tensors). -/
def tf : CMat 2 2 →L[ℂ] CMat 2 2 :=
  LinearMap.toContinuousLinearMap
    { toFun := fun T => T - (T.trace / 2) • 1
      map_add' := by
        intro T U
        rw [trace_add, add_div, add_smul, sub_add_sub_comm]
      map_smul' := by
        intro a T
        rw [trace_smul, smul_div_assoc, RingHom.id_apply, smul_assoc, smul_sub] }

theorem tf_apply (T) : tf T = T - (T.trace / 2) • 1 := rfl

open ContinuousLinearMap (pi)

/-- Round gradient. -/
def gr : Scalar m →L[ℂ] Vec m :=
  project fun g => pi (D g)

/-- Divergence of angular covector. -/
def dv : Vec m →L[ℂ] Scalar m :=
  project fun g => ∑ i, (compV i).comp (D g i)

/-- Divergence of TF tensor. -/
def dvt : TF m →L[ℂ] Vec m :=
  project fun g => pi fun i => ∑ j, (compH j i).comp (D g j)

/-- TF symmetrized gradient, using half-sum. -/
def symGr : Vec m →L[ℂ] TF m :=
  project fun g => tf.comp (pi fun i => pi fun j =>
    (2⁻¹:ℂ) • ((compV j).comp (D g i) + (compV i).comp (D g j)))

/-- Scalar Laplacian. -/
def lap : Scalar m →L[ℂ] Scalar m :=
  project fun g => ∑ i, DD g i i

/-- TF Hessian. -/
def hes : Scalar m →L[ℂ] TF m :=
  project fun g => tf.comp (pi fun i => pi (DD g i))

/-- Double divergence. For a TF field, at stereographic center, the
lower order correction is proportional to trace, hence vanishes. -/
def dvdv : TF m →L[ℂ] Scalar m :=
  project fun g => ∑ i, ∑ j, (compH i j).comp (DD g i j)

/-- δd on angular one-forms. The half-term comes from second
derivatives of the chart conformal scale. -/
def rotrot : Vec m →L[ℂ] Vec m :=
  project fun g => (pi fun i => ∑ j, ((compV j).comp (DD g j i) -
    (compV i).comp (DD g j j))) + (2⁻¹:ℂ) • Angular.eval g

/-! ## Moments around the fiber -/

open MeasureTheory
open scoped Real

/-- Unit angular vector at phase `t`. -/
def dir (t : ℝ) : CV 2 :=
  (complexMat (SO.rot2 t)).col 0

theorem continuous_dir : Continuous dir := by
  apply continuous_pi
  intro i
  fin_cases i
  · exact Complex.continuous_ofReal.comp Real.continuous_cos
  · exact Complex.continuous_ofReal.comp Real.continuous_sin

def quad (t : ℝ) : CMat 2 2 :=
  tf (vecMulVec (dir t) (dir t))

theorem continuous_quad : Continuous quad :=
  tf.continuous.comp (continuous_dir.matrix_vecMulVec continuous_dir)

theorem continuous_phase_read {b : Fiber} (u : Angular b m) (g : SO) :
    Continuous (fun t => u (g * SO.phase t)) :=
  (u.poly.continuous rotCoord_continuous).comp (continuous_const.mul SO.continuous_phase)

section
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {w : ℝ → E}

theorem moment_integrable (hw : Continuous w) (u : Gas m) (g : SO) :
    IntegrableOn (fun t => u (g * SO.phase t) • w t) (Ioc (-π) π) :=
  ((continuous_phase_read u g).smul hw).integrableOn_Icc.mono_set Ioc_subset_Icc_self

/-- Integration with a weight `w`. Normalized by dividing by π
(as in the stress). -/
def moment (hw : Continuous w) (g : SO) : Gas m →L[ℂ] E :=
  (π:ℂ)⁻¹ • LinearMap.toContinuousLinearMap
    { toFun := fun u => ∫ t in Ioc (-π) π, u (g * SO.phase t) • w t
      map_add' := by
        intro u v
        rw [← integral_add (moment_integrable hw u g) (moment_integrable hw v g)]
        simp only [Angular.add_apply, add_smul]
      map_smul' := by
        intro a u
        rw [RingHom.id_apply, ← integral_smul]
        simp only [Angular.smul_apply, smul_assoc] }

theorem moment_apply (hw : Continuous w) (g : SO) (u : Gas m) :
    moment hw g u =
      (π:ℂ)⁻¹ • ∫ t in Ioc (-π) π, u (g * SO.phase t) • w t := rfl

end

def moment0 : Gas m →L[ℂ] Scalar m :=
  project (moment (w := fun _ => 1) continuous_const)

def moment1 : Gas m →L[ℂ] Vec m :=
  project (moment continuous_dir)

def moment2 : Gas m →L[ℂ] TF m :=
  project (moment continuous_quad)

end
end

open scoped FastInstances.Normed Tempo

/-! ## Building matrix families -/

noncomputable section

variable {P E F G : Type} [NormedAddCommGroup P] [NormedAddCommGroup E]
  [NormedAddCommGroup F] [NormedAddCommGroup G]
  [NormedSpace ℂ P] [NormedSpace ℂ E] [NormedSpace ℂ F] [NormedSpace ℂ G]

private def Family (f : P → E → F) : Prop :=
  ∃ L : P → E →L[ℂ] F, ContDiff ℂ ω L ∧ ∀ x u, L x u = f x u

namespace Family

variable {f g : P → E → F}

private def clm (h : Family f) : P → E →L[ℂ] F := h.choose

private theorem clm_apply (h : Family f) (x u) :
    clm h x u = f x u := h.choose_spec.2 x u

private theorem cd (h : Family f) :
    ContDiff ℂ ω (clm h) := h.choose_spec.1

private theorem id :
    Family (fun _ : P => fun x : E => x) :=
  ⟨fun _ => .id ℂ E, contDiff_const, fun _ _ => rfl⟩

private theorem add (h : Family f) (k : Family g) :
    Family (fun x u => f x u + g x u) :=
  ⟨_, h.cd.add k.cd, fun x u => congrArg₂ (· + ·) (h.clm_apply x u) (k.clm_apply x u)⟩

private theorem sub (h : Family f) (k : Family g) :
    Family (fun x u => f x u - g x u) :=
  ⟨_, h.cd.sub k.cd, fun x u => congrArg₂ (· - ·) (h.clm_apply x u) (k.clm_apply x u)⟩

private theorem neg (h : Family f) :
    Family (fun x u => -f x u) :=
  ⟨_, h.cd.neg, fun x u => congrArg Neg.neg (h.clm_apply x u)⟩

private theorem smul {a : P → ℂ} (ha : ContDiff ℂ ω a) (h : Family f) :
    Family (fun x u => a x • f x u) :=
  ⟨_, ha.smul h.cd, fun x u => congrArg (a x • ·) (h.clm_apply x u)⟩

private theorem map (L : F →L[ℂ] G) (h : Family f) :
    Family (fun x u => L (f x u)) :=
  ⟨fun x => L.comp (h.clm x), contDiff_const.clm_comp h.cd,
    fun x u => congrArg L (h.clm_apply x u)⟩

private theorem prod {g : P → E → G} (h : Family f) (k : Family g) :
    Family (fun x u => (f x u, g x u)) :=
  ⟨_, (ContinuousLinearMap.prodL ℂ
      (𝕜 := ℂ) (E := E) (F := F) (G := G)).contDiff.comp (h.cd.prodMk k.cd),
    fun x u => Prod.ext (h.clm_apply x u) (k.clm_apply x u)⟩

private theorem fst {f : P → E → F × G} (h : Family f) :
    Family (fun x u => (f x u).1) :=
  h.map (ContinuousLinearMap.fst ..)

private theorem snd {f : P → E → F × G} (h : Family f) :
    Family (fun x u => (f x u).2) :=
  h.map (ContinuousLinearMap.snd ..)

private theorem scalar_id :
    ContDiff ℂ ω (fun x : P => x) := contDiff_id

end Family
end

meta section
open Lean Meta

-- Dispatch rules by head symbol in a family or scalar expression.

private def familyRule? (type : Expr) : Option Name := do
  if type.isAppOf ``Family then
    let t := (mkApp2 type.appArg! (.bvar 1) (.bvar 0)).headBeta
    if t.isBVar then return ``Family.id
    match t.getAppFn.constName? with
    | some ``Prod.mk => return ``Family.prod
    | some ``Prod.fst => return ``Family.fst
    | some ``Prod.snd => return ``Family.snd
    | some ``HAdd.hAdd => return ``Family.add
    | some ``HSub.hSub => return ``Family.sub
    | some ``Neg.neg => return ``Family.neg
    | some ``HSMul.hSMul => return ``Family.smul
    | _ => return ``Family.map
  if type.isAppOf ``ContDiff then
    let t := (mkApp type.appArg! (.bvar 0)).headBeta
    if t.isBVar then return ``Family.scalar_id
    if !t.hasLooseBVars then return ``contDiff_const
    match t.getAppFn.constName? with
    | some ``Prod.fst => return ``ContDiff.fst
    | some ``Prod.snd => return ``ContDiff.snd
    | some ``HAdd.hAdd => return ``ContDiff.add
    | some ``HSub.hSub => return ``ContDiff.sub
    | some ``Neg.neg => return ``ContDiff.neg
    | some ``HMul.hMul => return ``ContDiff.mul
    | some ``HPow.hPow => return ``ContDiff.pow
    | some ``HDiv.hDiv => return ``ContDiff.div_const
    | _ => none
  none

-- Within one context (no binders introduced). Closed goals only.

private partial def solveFamily (goal : MVarId) :
    StateRefT (Std.HashMap Expr MVarId) MetaM Unit := withIncRecDepth do
  let target ← instantiateMVars (← goal.getType)
  if target.hasMVar then throwError "unexpected metavariables: {target}"
  if let some solved := (← get)[target]? then
    goal.assign (.mvar solved)
    return
  let some rule := familyRule? target | throwError "no rule for {target}"
  for sub in ← goal.applyConst rule do
    solveFamily sub
  modify (·.insert target goal)

end

open Lean.Meta in
local elab "family" : tactic =>
  Lean.Elab.Tactic.liftMetaTactic fun g => g.withContext do
    withImplicit ((solveFamily g).run' {})
    return []

@[expose] public section

noncomputable section

variable {m : ℕ}

/-! ## Matter terms -/

/-- `(z, 1/z, energy)` (energy signed). -/
abbrev Ray := ℂ × ℂ × ℂ

/-- `(Ψ, Ψ_y, z Ψ_z)`, background root and derivatives. -/
abbrev Particle := ℂ × ℂ × ℂ

namespace Formula

/-- Minus the variation of the Hamiltonian (for `x=1`). -/
def ham (x : ℂ) (r : Ray) (u : Polar m) : Gas m :=
  r.2.1 • val0 u.1.2.1 + x • (val1 u.1.2.2 + (r.1/2) • val2 u.2)

/-- The same multiplied by z, canceling the pole. -/
def zham (r : Ray) (u : Polar m) : Gas m :=
  val0 u.1.2.1 + r.1 • (val1 u.1.2.2 + (r.1/2) • val2 u.2)

/-- Minus the variation of the Hamiltonian vector field applied to
the root (at unit scale). -/
def emit (x : ℂ) (r : Ray) (j : Particle) (u du : Polar m) : Gas m :=
  -j.2.1 • (val0 u.1.2.1 - (r.1^2/2) • val2 u.2)
  - j.2.2 • zham r du
  + (2*j.1-j.2.2) • spin (ham x r u)

def derived (l : ℂ) (s : State m) : Polar m :=
  (s.2.1, s.2.2 - l • s.1.2)

/-- Integrated over fiber: y row, then (half angular trace,
ss, s-angular), then TF block. At unit scale, the covector has
s and y components `-e` and `-i`; we integrate

β k ⊗ k + γ (ds ⊗ k + k ⊗ ds)

against dθ/π. -/
def tensor (x : ℂ) (r : Ray) (β γ : Gas m) : Source m :=
  let i := r.2.1
  let e := r.2.2
  (((i^2) • moment0 β,
    i • ((x*e) • moment0 β - moment0 γ),
    (-(x*i)) • moment1 β),
   ((x/2) • moment0 β,
    (x*e^2) • moment0 β - (2*e) • moment0 γ,
    (-(x*e)) • moment1 β + moment1 γ),
   moment2 β)

def beta (Ψ : ℂ) (u : Polar m) (g : Gas m) : Gas m :=
  (2*Ψ) • (g - Ψ • val0 u.1.1)

def gamma (x : ℂ) (r : Ray) (Ψ : ℂ) (u : Polar m) : Gas m :=
  (Ψ^2) • ham x r u

end Formula

open Formula

private theorem emit_family :
    Family (fun p : ℂ × ℂ × Ray × Particle => fun s : State m =>
      emit p.1 p.2.2.1 p.2.2.2 s.1
        (derived p.2.1 (p.1 • s.1, s.2))) := by
  dsimp only [emit, ham, zham, derived, Prod.smul_snd]
  family

/-- The Vlasov source in rescaled form (`x=1` is ordinary). -/
@[no_expose] def gasScale (x l : ℂ) (r : Ray) (j : Particle) :
    State m →L[ℂ] Gas m :=
  emit_family.clm (x, l, r, j)

theorem gasScale_apply (x l : ℂ) (r : Ray) (j : Particle) (s : State m) :
    gasScale x l r j s = emit x r j s.1 (du l (x • s.1, s.2)) :=
  emit_family.clm_apply (x,l,r,j) s

theorem contDiff_gasScale :
    ContDiff ℂ ω (fun p : ℂ × ℂ × Ray × Particle =>
      gasScale (m := m) p.1 p.2.1 p.2.2.1 p.2.2.2) :=
  emit_family.cd

/-- The Vlasov source. -/
def gasSource (l : ℂ) (r : Ray) (j : Particle) :
    State m →L[ℂ] Gas m :=
  gasScale 1 l r j

theorem gasSource_apply (l : ℂ) (r : Ray) (j : Particle) (s : State m) :
    gasSource l r j s = emit 1 r j s.1 (du l s) := by
  rw [gasSource, gasScale_apply, one_smul]

private theorem tensor_family :
    Family (fun p : ℂ × Ray × ℂ => fun a : Polar m × Gas m =>
      tensor p.1 p.2.1 (beta p.2.2 a.1 a.2) (gamma p.1 p.2.1 p.2.2 a.1)) := by
  dsimp only [tensor, beta, gamma, ham]
  family

/-- Stress variation integrand in rescaled form (`x=1` ordinary). -/
@[no_expose] def stressScale (x : ℂ) (r : Ray) (Ψ : ℂ) :
    (Polar m × Gas m) →L[ℂ] Source m :=
  tensor_family.clm (x, r, Ψ)

theorem stressScale_apply (x : ℂ) (r : Ray) (Ψ : ℂ) (a : Polar m × Gas m) :
    stressScale x r Ψ a =
      tensor x r (beta Ψ a.1 a.2) (gamma x r Ψ a.1) :=
  tensor_family.clm_apply (x,r,Ψ) a

theorem contDiff_stressScale :
    ContDiff ℂ ω (fun p : ℂ × Ray × ℂ =>
      stressScale (m := m) p.1 p.2.1 p.2.2) :=
  tensor_family.cd

/-- Stress variation integrand, to integrate against `R² dz/z`. -/
def stressInt (r : Ray) (Ψ : ℂ) :
    (Polar m × Gas m) →L[ℂ] Source m :=
  stressScale 1 r Ψ

theorem stressInt_apply (r : Ray) (Ψ : ℂ) (a : Polar m × Gas m) :
    stressInt r Ψ a =
      tensor 1 r (beta Ψ a.1 a.2) (gamma 1 r Ψ a.1) :=
  stressScale_apply 1 r Ψ a

/-! ## Metric coefficients -/

/-- Background parameters `(q,k,l,l',k')`. Recall k = -q'. -/
abbrev Params := ℂ × ℂ × ℂ × ℂ × ℂ

def Params.q (p : Params) := p.1
def Params.k (p : Params) := p.2.1
def Params.l (p : Params) := p.2.2.1
def Params.dl (p : Params) := p.2.2.2.1
def Params.dk (p : Params) := p.2.2.2.2

/-- Indicial coefficient in the TF angular equation. -/
def alpha (lam : ℂ) (p : Params) : ℂ :=
  lam + p.k + 1 - p.q * p.l

namespace Formula

/- The Ricci formulas below use

* `u = ((f,v,Z),H)`
* `w = (f',v',Z')`, `d = H'+lH`
* `P = -λ f`, `J = λ f'` to separate temporal derivatives.

`F` is the conformal correction scalar □φ+2|dφ|² at the
background; its variation is `2J + B - 2q f''`.
-/

def F (p : Params) : ℂ :=
  -2 * (p.q * p.dl - p.k * p.l) + 4 * p.l * (1 - p.q * p.l)

def B (p : Params) (u : Polar m) (w : Data m) (P : Scalar m) : Scalar m :=
  (-2:ℂ) • (-p.k • w.1 + p.dl • u.1.2.1 + p.l • w.2.1)
    + lap u.1.1 + p.l • dv u.1.2.2
    + (4*(1-2*p.q*p.l)) • w.1 - (4*p.l) • P - (4*p.l^2) • u.1.2.1

def tfRest (p : Params) (u : Polar m) (w : Data m) : TF m :=
  (1 - F p - p.q*p.dl - (-p.k-1+p.q*p.l)*p.l) • u.2
    - (2:ℂ) • hes u.1.1 - symGr w.2.2 - (2*p.l) • symGr u.1.2.2

/-- Part of (yy,sy,yA) without second radial derivatives. -/
def reg (p : Params) (u : Polar m) (w : Data m) (d : TF m)
    (P J : Scalar m) : Data m :=
  ((4*p.l) • w.1,
   (2⁻¹:ℂ) • dv w.2.2 + (4:ℂ) • J
    - (2*(1-p.k)) • w.1 - (2*p.l) • w.2.1 + (2*p.l) • P + B p u w P,
   (2⁻¹:ℂ) • dvt (d - p.l • u.2)
    - (2:ℂ) • gr w.1 - p.l • w.2.2 + (2*p.l) • gr u.1.1)

/-- Radial second derivative coefficient. -/
def symb (q : ℂ) (dw : Data m) : Data m :=
  ((-2:ℂ) • dw.1, -dw.2.1 - (2*q) • dw.1, (-(2⁻¹):ℂ) • dw.2.2)

def symbInv (q : ℂ) (t : Data m) : Data m :=
  ((-(2⁻¹):ℂ) • t.1, q • t.1 - t.2.1, (-2:ℂ) • t.2.2)

/-- Part of half angular trace apart from `-2J`. Last input `q f''`. -/
def atr (p : Params) (u : Polar m) (w : Data m) (P r : Scalar m) : Scalar m :=
  (2⁻¹:ℂ) • (dvdv u.2 - dv w.2.2)
    - lap u.1.1 - p.l • dv u.1.2.2 - B p u w P + (2:ℂ) • r

/-- (half angular trace,ss,sA). These slots depend on remaining state
derivatives only via `qdw = q w'`; they do not use `d` either. -/
def read (lam : ℂ) (p : Params) (u : Polar m) (w qdw : Data m) : Data m :=
  let P := (-lam) • u.1.1
  let J := lam • w.1
  let D := (2:ℂ) • J + B p u w P - (2:ℂ) • qdw.1
  let v := u.1.2.1
  let Z := u.1.2.2
  (atr p u w P qdw.1 - (2:ℂ) • J,
   (2:ℂ) • qdw.2.1 - (2*p.dk) • v - lap v - (lam-p.k) • dv Z
    + (2*(lam-p.k-2)) • P - (4*p.q*p.k) • w.1 - (2:ℂ) • w.2.1
    + (2*p.l) • ((lam-2*p.k) • v + (2*p.q) • w.2.1)
    - (2*F p) • v - (2*p.q) • D,
   qdw.2.2 - gr w.2.1 - (lam/2) • dvt u.2 + (2⁻¹:ℂ) • rotrot Z
    - (lam/2+1) • w.2.2 - (2:ℂ) • gr P
    + (2*p.l) • (-(gr v) + p.q • w.2.2)
    - (2:ℂ) • gr u.1.1 - F p • Z)

def actualReg (lam : ℂ) (p : Params) (s : State m) : Data m :=
  reg p s.1 s.2.1 s.2.2 ((-lam) • s.1.1.1) (lam • s.2.1.1)

def ricci (lam : ℂ) (p : Params) (s : State m) (dw : Data m) (dd : TF m) :
    Source m :=
  (actualReg lam p s + symb p.q dw,
   read lam p s.1 s.2.1 (p.q • dw),
   tfRest p s.1 s.2.1 - alpha lam p • s.2.2 + p.q • dd)

/-- Using yy to obtain f'', then angular trace to obtain J. -/
def solveJ (p : Params) (u : Polar m) (w : Data m) (P : Scalar m)
    (t : Source m) : Scalar m :=
  let r := (-(2⁻¹):ℂ) • (t.1.1 - (4*p.l) • w.1)
  (2⁻¹:ℂ) • (atr p u w P (p.q • r) - t.2.1.1)

end Formula

/-- The regular variables in the high-frequency estimate: u,w,P. -/
abbrev Speed (m : ℕ) := Polar m × Data m × Scalar m

def Formula.high (p : Params) (a : Speed m) (d : TF m) (t : Source m) :
    Speed m :=
  let J := solveJ p a.1 a.2.1 a.2.2 t
  (derived p.l (a.1,a.2.1,d),
   symbInv p.q (t.1 - reg p a.1 a.2.1 d a.2.2 J),
   -J)

private theorem ric_family :
    Family (fun p : ℂ × Params => fun a : State m × Data m × TF m =>
      ricci p.1 p.2 a.1 a.2.1 a.2.2) := by
  dsimp only [ricci, actualReg, reg, symb, Formula.read, tfRest, alpha, atr, F, B,
    Params.q, Params.k, Params.l, Params.dk, Params.dl]
  family

/-- The linearized Ricci tensor in the panel (temporal mode
factor suppressed). Input is state (u,w,d), w', d'. It is
assumed we have u' prescribed by `du`. -/
@[no_expose] def ric (lam : ℂ) (p : Params) :
    (State m × Data m × TF m) →L[ℂ] Source m :=
  ric_family.clm (lam,p)

theorem ric_apply (lam : ℂ) (p : Params) (a : State m × Data m × TF m) :
    ric lam p a = ricci lam p a.1 a.2.1 a.2.2 :=
  ric_family.clm_apply (lam,p) a

theorem contDiff_ric :
    ContDiff ℂ ω (fun p : ℂ × Params => ric (m := m) p.1 p.2) :=
  ric_family.cd

private theorem evolveFamily :
    Family (fun p : ℂ × Params => fun a : State m × Source m =>
      symbInv p.2.q (a.2.1 - actualReg p.1 p.2 a.1)) := by
  dsimp only [symbInv, actualReg, reg, B, Params.q, Params.k, Params.l, Params.dl]
  family

/-- Evolution RHS for w. -/
@[no_expose] def evolveW (lam : ℂ) (p : Params) :
    (State m × Source m) →L[ℂ] Data m :=
  evolveFamily.clm (lam,p)

theorem evolveW_apply (lam : ℂ) (p : Params) (a : State m × Source m) :
    evolveW lam p a = symbInv p.q (a.2.1 - actualReg lam p a.1) :=
  evolveFamily.clm_apply (lam,p) a

theorem contDiff_evolveW :
    ContDiff ℂ ω (fun p : ℂ × Params => evolveW (m := m) p.1 p.2) :=
  evolveFamily.cd

private theorem driveFamily :
    Family (fun p : Params => fun a : Polar m × Data m × TF m =>
      tfRest p a.1 a.2.1 - a.2.2) := by
  dsimp only [tfRest, F, Params.q, Params.k, Params.l, Params.dl]
  family

/-- Non-diagonal term in the evolution of d:
`(-q) d' = -α d + drive (u,w,T_tf)`. -/
@[no_expose] def drive (p : Params) :
    (Polar m × Data m × TF m) →L[ℂ] TF m :=
  driveFamily.clm p

theorem drive_apply (p : Params) (a : Polar m × Data m × TF m) :
    drive p a = tfRest p a.1 a.2.1 - a.2.2 :=
  driveFamily.clm_apply p a

theorem contDiff_drive :
    ContDiff ℂ ω (drive (m := m)) :=
  driveFamily.cd

private theorem rapidFamily :
    Family (fun p : Params => fun a : Speed m × TF m × Source m =>
      high p a.1 a.2.1 a.2.2) := by
  dsimp only [high, solveJ, reg, symbInv, derived, atr, B,
    Params.q, Params.k, Params.l, Params.dl]
  family

/-- Evolution RHS for regular variables at high frequency
(on full solutions). It has no frequency parameter. -/
@[no_expose] def rapid (p : Params) :
    (Speed m × TF m × Source m) →L[ℂ] Speed m :=
  rapidFamily.clm p

theorem rapid_apply (p : Params) (a : Speed m × TF m × Source m) :
    rapid p a = high p a.1 a.2.1 a.2.2 :=
  rapidFamily.clm_apply p a

theorem contDiff_rapid :
    ContDiff ℂ ω (rapid (m := m)) :=
  rapidFamily.cd

private theorem watchFamily :
    Family (fun p : ℂ × Params => fun a : Polar m × Data m × Data m =>
      Formula.read p.1 p.2 a.1 a.2.1 a.2.2) := by
  dsimp only [Formula.read, atr, B, F, Params.q, Params.k, Params.l, Params.dl, Params.dk]
  family

/-- Constraint slots of Ricci; the third input is q w'. -/
@[no_expose] def watch (lam : ℂ) (p : Params) :
    (Polar m × Data m × Data m) →L[ℂ] Data m :=
  watchFamily.clm (lam,p)

theorem watch_apply (lam : ℂ) (p : Params) (a : Polar m × Data m × Data m) :
    watch lam p a = Formula.read lam p a.1 a.2.1 a.2.2 :=
  watchFamily.clm_apply (lam,p) a

theorem contDiff_watch :
    ContDiff ℂ ω (fun p : ℂ × Params => watch (m := m) p.1 p.2) :=
  watchFamily.cd

theorem contDiff_du :
    ContDiff ℂ ω (du (m := m)) := by
  have h : Family (derived (m := m)) := by
    unfold derived
    family
  have e : du (m := m) = h.clm :=
    funext fun x => ContinuousLinearMap.ext fun u => (h.clm_apply x u).symm
  rw [e]
  exact h.cd

private theorem fastFamily :
    Family (fun lam : ℂ => fun s : State m =>
      (s.1,s.2.1,(-lam) • s.1.1.1)) := by
  family

/-- The regular variables u,w,P. -/
@[no_expose] def fast (lam : ℂ) : State m →L[ℂ] Speed m :=
  fastFamily.clm lam

theorem fast_apply (lam : ℂ) (s : State m) :
    fast lam s = (s.1,s.2.1,(-lam) • s.1.1.1) :=
  fastFamily.clm_apply lam s

theorem contDiff_fast :
    ContDiff ℂ ω (fast (m := m)) :=
  fastFamily.cd

/-! ## Algebraic properties -/

private theorem symb_inverse (q : ℂ) (u : Data m) :
    symb q (symbInv q u) = u := by
  simp only [symb, symbInv]
  refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> dsimp <;> module

private theorem inverse_symb (q : ℂ) (u : Data m) :
    symbInv q (symb q u) = u := by
  simp only [symbInv, symb]
  refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> dsimp <;> module

section

variable (lam : ℂ) (p : Params)
  (s : State m) (dw : Data m) (dd : TF m) (t : Source m)

/-- Equivalence for the y row of the Einstein equations. -/
theorem ric_fst_iff :
    (ric lam p (s,dw,dd)).1 = t.1 ↔ dw = evolveW lam p (s,t) := by
  simp only [ric_apply, ricci, evolveW_apply, ← eq_sub_iff_add_eq']
  constructor
  · intro h
    rw [← h, inverse_symb]
  · intro h
    rw [h, symb_inverse]

/-- Equivalence for the angular TF block. -/
theorem ric_tf_iff :
    (ric lam p (s,dw,dd)).2.2 = t.2.2 ↔
      (-p.q) • dd = -alpha lam p • s.2.2 + drive p (s.1,s.2.1,t.2.2) := by
  simp only [ric_apply, ricci, drive_apply, neg_smul]
  constructor
  · intro h
    rw [← h]; abel
  · intro h
    rw [neg_eq_iff_eq_neg] at h
    rw [h]; abel

theorem ric_watch :
    (ric lam p (s,dw,dd)).2.1 = watch lam p (s.1,s.2.1,p.q • dw) := by
  rw [ric_apply, watch_apply]; rfl

variable {lam p s dw dd t}

theorem solveJ_eq (h : ric lam p (s,dw,dd) = t) :
    solveJ p s.1 s.2.1 ((-lam) • s.1.1.1) t = lam • s.2.1.1 := by
  have hr : dw.1 = (-(2⁻¹):ℂ) • (t.1.1 - (4*p.l) • s.2.1.1) := by
    rw [(ric_fst_iff ..).mp (congrArg Prod.fst h), evolveW_apply]
    rfl
  simp only [solveJ, ← hr]
  rw [← h]
  simp only [ric_apply, ricci, Formula.read, Prod.smul_fst]
  rw [sub_sub_cancel, smul_smul, inv_mul_cancel₀ (NeZero.ne _), one_smul]

/-- The regular variables obey this frequency-independent evolution. -/
theorem fast_eq_rapid (h : ric lam p (s,dw,dd) = t) :
    fast lam (du p.l s, dw, dd) = rapid p (fast lam s, s.2.2, t) := by
  simp only [fast_apply, rapid_apply, high, solveJ_eq h]
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · rfl
  · exact ((ric_fst_iff ..).mp (congrArg Prod.fst h)).trans (evolveW_apply lam p (s,t))
  · exact neg_smul ..

variable (lam p t)

/-- Direct forcing term in evolution. -/
theorem evolveW_source :
    evolveW lam p (0,t) =
      ((-(2⁻¹):ℂ) • t.1.1, p.q • t.1.1 - t.1.2.1, (-2:ℂ) • t.1.2.2) := by
  have h₁ : actualReg lam p (0 : State m) = 0 := by
    simp [actualReg, reg, B]
  simp only [evolveW_apply, h₁, sub_zero, symbInv]

theorem watch_horizon (w : Data m) (hq : p.q = 0) :
    watch lam p (0,w,0) =
      ((-(2⁻¹):ℂ) • dv w.2.2 - (2*(lam+p.k+2)) • w.1 + (2*p.l) • w.2.1,
       (-2:ℂ) • w.2.1,
       (-(lam/2+1)) • w.2.2 - gr w.2.1) := by
  simp [watch_apply, Formula.read, atr, B, hq]
  constructor <;> module

variable {lam p}

/-- Horizon recovery of w. No hypothesis on d. -/
theorem watch_inj (hRe : 0 ≤ lam.re) (hk : -1 ≤ p.k.re) (hq : p.q = 0)
    (w : Data m) (hw : watch lam p (0,w,0) = 0) : w = 0 := by
  rw [watch_horizon _ _ _ hq, Prod.ext_iff, Prod.ext_iff] at hw
  simp only [Prod.fst_zero, Prod.snd_zero] at hw
  obtain ⟨h₁,h₂,h₃⟩ := hw
  have h₂' : w.2.1 = 0 :=
    (smul_eq_zero.mp h₂).resolve_left (neg_ne_zero.mpr (NeZero.ne _))
  rw [h₂', map_zero, sub_zero] at h₃
  have h₃' : w.2.2 = 0 := by
    refine (smul_eq_zero.mp h₃).resolve_left (neg_ne_zero.mpr ?_)
    apply Complex.ne_zero_of_re_pos
    simp; linarith only [hRe]
  rw [h₂', h₃', map_zero, smul_zero, smul_zero, add_zero, zero_sub, neg_eq_zero] at h₁
  refine Prod.ext ((smul_eq_zero.mp h₁).resolve_left ?_) (Prod.ext h₂' h₃')
  refine mul_ne_zero (NeZero.ne _) (Complex.ne_zero_of_re_pos ?_)
  simp; linarith only [hRe,hk]

end

/-! ## Scaling laws -/

/-- Scale the parameters obtained from second derivatives of
the background metric. Coefficients are affine in this scale. -/
def Params.squeeze (p : Params) (x : ℂ) : Params :=
  (p.q,p.k,p.l,x*p.dl,x*p.dk)

private theorem evolveW_squeeze_aux (lam x : ℂ) (p : Params)
    (s : State m) (t : Source m) :
    evolveW lam (p.squeeze x) (s,t) =
      evolveW lam p (s,t) + (0, (-(2*(x-1)*p.dl)) • s.1.1.2.1, 0) := by
  have h (u : Polar m) w P :
      B (p.squeeze x) u w P =
        B p u w P + (-(2*(x-1)*p.dl)) • u.1.2.1 := by
    simp only [B, Params.q, Params.k, Params.l, Params.dl, Params.squeeze]
    module
  simp only [evolveW_apply, symbInv, Prod.fst_sub, Prod.snd_sub, Prod.mk_add_mk,
    add_zero, actualReg, reg, h]
  rw [← add_assoc _ (B ..)]
  rw [← sub_sub, sub_sub_eq_add_sub]
  rw [add_sub_right_comm]
  rfl

theorem evolveW_squeeze (lam x : ℂ) (p : Params) :
    x • evolveW (m := m) lam p =
      evolveW lam (p.squeeze x) + (x-1) • evolveW lam (p.squeeze 0) := by
  apply ContinuousLinearMap.ext
  rintro ⟨s,t⟩
  simp only [_root_.smul_apply, _root_.add_apply,
    evolveW_squeeze_aux]
  refine Prod.ext ?_ (Prod.ext ?_ ?_) <;>
    simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, add_zero] <;>
    module

theorem drive_squeeze (x : ℂ) (p : Params) :
    x • drive (m := m) p =
      drive (p.squeeze x) + (x-1) • drive (p.squeeze 0) := by
  apply ContinuousLinearMap.ext
  intro u
  simp only [_root_.smul_apply, _root_.add_apply,
    drive_apply, tfRest, F, Params.squeeze, Params.q, Params.k, Params.l, Params.dl]
  module

theorem gasSource_scale {x : ℂ} (hx : x ≠ 0) (P l z i e Ψ a b : ℂ)
    (s : State m) :
    gasSource l (z,i/x,e) (P*Ψ,P*(a/x),P*b) s =
      P • gasScale x l (z,i,e) (Ψ,a,b) (x⁻¹ • s.1,s.2) := by
  simp only [gasSource_apply, gasScale_apply, smul_inv_smul₀ hx]
  have h : ham 1 (z,i/x,e) s.1 = ham x (z,i,e) (x⁻¹ • s.1) := by
    simp only [ham, Prod.smul_fst, Prod.smul_snd, map_smul]
    match_scalars <;> field_simp
  simp only [emit, zham, h, Prod.smul_fst, Prod.smul_snd, map_smul]
  match_scalars <;> field_simp

theorem stressInt_scale {x : ℂ} (hx : x ≠ 0) (P z i e Ψ : ℂ)
    (u : Polar m) (g : Gas m) :
    stressInt (z,i/x,e) (P*Ψ) (u,g) =
      let T := stressScale x (z,i,e) Ψ (P • u,g)
      ((P/x^2) • T.1, (P/x) • T.2.1, P • T.2.2) := by
  have hb : beta (P*Ψ) u g = P • beta Ψ (P • u) g := by
    simp only [beta, Prod.smul_fst, map_smul]
    module
  have hc : gamma 1 (z,i/x,e) (P*Ψ) u = (P/x) • gamma x (z,i,e) Ψ (P • u) := by
    simp only [gamma, ham, Prod.smul_fst, Prod.smul_snd, map_smul]
    match_scalars <;> field_simp
  simp only [stressInt_apply, stressScale_apply, hb, hc, tensor, map_smul, Prod.smul_mk]
  refine Prod.ext (Prod.ext ?_ (Prod.ext ?_ ?_))
    (Prod.ext (Prod.ext ?_ (Prod.ext ?_ ?_)) rfl) <;> dsimp only
  all_goals match_scalars <;> field_simp

theorem gasScale_zero (x l : ℂ) (r : Ray) :
    gasScale (m := m) x l r 0 = 0 := by
  apply ContinuousLinearMap.ext
  intro s
  simp [gasScale_apply, emit]

theorem gasSource_zero (l : ℂ) (r : Ray) :
    gasSource (m := m) l r 0 = 0 :=
  gasScale_zero 1 _ _

theorem stressScale_zero (x : ℂ) (r : Ray) :
    stressScale (m := m) x r 0 = 0 := by
  apply ContinuousLinearMap.ext
  intro s
  simp [stressScale_apply, beta, gamma, tensor]

theorem stressInt_zero (r : Ray) :
    stressInt (m := m) r 0 = 0 :=
  stressScale_zero 1 _

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Spec
