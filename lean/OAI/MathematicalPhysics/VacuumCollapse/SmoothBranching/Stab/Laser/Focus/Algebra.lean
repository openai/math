module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.WJ.StabLaserFocusPush
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.VGrow
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Laser.Focus.Theory
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Laser.Focus.Geometry
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManCoordsMatrix
import Mathlib.Analysis.Calculus.LineDeriv.Basic

/-!
# Calculus of the focusing coefficients

Tools for [V] L4:

* Scaling the pushed linearization as a smooth function `op` on a jet space.
* The collinear mixed identity, by differentiating at zero scaling.
* Panning with a fast phase: a local conormal estimate robust under e.g.
  differentiation and angular momentum.
* A tactic wrapper for local estimates with matrices and wave symbols.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Laser.Focus

set_option autoImplicit false

@[expose] public section
noncomputable section

open scoped Extensions.Matrix Ultra.Grow

open WJ Ultra
open Filter
open scoped Topology ContDiff Matrix Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise FastInstances.Normed

sb_fix_matrix

section Algebra

namespace FCalc

variable {i j k : Type*} [Fintype i] [Fintype j] [Fintype k]
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

def mulMat : Matrix i j ℝ →L[ℝ] Matrix j k ℝ →L[ℝ] Matrix i k ℝ :=
  bundle₂ (· * ·) Matrix.add_mul (fun _ _ _ => Matrix.smul_mul ..) Matrix.mul_add
    (fun _ _ _ => Matrix.mul_smul ..)

def mulVec : Matrix i j ℝ →L[ℝ] (j → ℝ) →L[ℝ] (i → ℝ) :=
  bundle₂ (· *ᵥ ·) Matrix.add_mulVec (fun _ _ _ => Matrix.smul_mulVec ..)
    Matrix.mulVec_add Matrix.mulVec_smul

def tr : Matrix i j ℝ →L[ℝ] Matrix j i ℝ :=
  (Matrix.transposeLinearEquiv ..).toLinearMap.toContinuousLinearMap

def ofMat : (i → j → ℝ) →L[ℝ] Matrix i j ℝ :=
  (Matrix.ofLinearEquiv ..).toLinearMap.toContinuousLinearMap

def dot : (i → ℝ) →L[ℝ] (i → ℝ) →L[ℝ] ℝ :=
  bundle₂ (· ⬝ᵥ ·) add_dotProduct (fun _ _ _ => smul_dotProduct ..)
    dotProduct_add (fun _ _ _ => dotProduct_smul ..)

def outer : (i → ℝ) →L[ℝ] E →L[ℝ] (i → E) :=
  bundle₂ (fun x u k => x k • u) (fun _ _ _ => funext fun _ => add_smul ..)
    (fun _ _ _ => funext fun _ => mul_smul ..)
    (fun _ _ _ => funext fun _ => smul_add ..)
    (fun _ _ _ => funext fun _ => smul_comm ..)

def outerPair : Hess ℝ →L[ℝ] E →L[ℝ] Hess E :=
  bundle₂ (fun x u i j => x i j • u) (fun _ _ _ => funext fun _ => funext fun _ => add_smul ..)
    (fun _ _ _ => funext fun _ => funext fun _ => mul_smul ..)
    (fun _ _ _ => funext fun _ => funext fun _ => smul_add ..)
    (fun _ _ _ => funext fun _ => funext fun _ => smul_comm ..)

/-! CLM versions of the operations. Used for definitional simplification in
the growth tactic. -/

lemma r_tx {n : ℕ} (t : ℝ) (x : V n) :
    tx t x = (txCLE n).toContinuousLinearMap (t,x) := rfl

lemma r_sp {n : ℕ} (x : V (n+1)) : sp x = spCLM n x := rfl

lemma r_mm (a : Matrix i j ℝ) (b : Matrix j k ℝ) : a * b = mulMat a b := rfl

lemma r_mv (a : Matrix i j ℝ) (x : j → ℝ) : a *ᵥ x = mulVec a x := rfl

lemma r_tr (a : Matrix i j ℝ) : aᵀ = tr a := rfl

lemma r_of (f : i → j → ℝ) : Matrix.of f = ofMat f := rfl

lemma r_dot (x y : i → ℝ) : x ⬝ᵥ y = dot x y := rfl

lemma r_jac (f : Jet1 X) : f.jac = (Matrix.of f.2)ᵀ := rfl

lemma r_mod (x : X) (u : E) : modGrad x u = outer x u := rfl

lemma r_box (a : Mat 4 4) (h : Hess E) : boxJet a h = boxJetL E a h := rfl

lemma r_sym (a : Mat 4 4) (x : X) : symb a x = boxJet a (outer x x) := rfl

lemma r_top (x : X) (u : E) : topHess x u = outerPair (outer x x) u := rfl

def resid : LC i ℝ →L[ℝ] Jet2 (i → ℝ) →L[ℝ] (i → ℝ) := LC.residL i ℝ

lemma r_res (l : LC i ℝ) (u : Jet2 (i → ℝ)) : l.resid u = resid l u := rfl

omit [Fintype i] in
lemma r_a (l : LC i ℝ) : l.a = l.1 := rfl

omit [Fintype i] in
lemma r_b (l : LC i ℝ) : l.b = l.2.1 := rfl

omit [Fintype i] in
lemma r_c (l : LC i ℝ) : l.c = l.2.2 := rfl

end FCalc

meta section

open Lean Meta Elab Tactic

def fastCtx : MetaM Simp.Context := do
  let mut s : SimpTheorems := {}
  for n in [``FCalc.r_tx, ``FCalc.r_sp, ``FCalc.r_mm, ``FCalc.r_mv, ``FCalc.r_tr, ``FCalc.r_of,
      ``FCalc.r_dot, ``FCalc.r_jac, ``FCalc.r_mod, ``FCalc.r_box, ``FCalc.r_sym, ``FCalc.r_top,
      ``FCalc.r_res, ``FCalc.r_a, ``FCalc.r_b, ``FCalc.r_c] do
    s ← s.addConst n
  Simp.mkContext (config := { eta := false, etaStruct := .none, proj := false })
    (simpTheorems := #[s])

def runGrowth (hs : Array Term) (jet : Bool) : TacticM Unit :=
  closeMainGoalUsing `runGrowth fun goal _ => do
    let ctx ← fastCtx
    let clean : Expr → MetaM Expr := fun e => return (← dsimp e ctx).1
    let hs ← hs.mapM fun stx => elabTerm stx none
    let hs ← hs.mapM fun h => do
      mkExpectedTypeHint (← instantiateMVars h) (← clean (← instantiateMVars (← inferType h)))
    let g ← clean (← instantiateMVars goal)
    if jet then JGrow.prove g hs #[] Grow.vecHook
    else Grow.proveVec g hs Grow.vecHook

scoped elab "fjgrow" "[" hs:term,* "]" : tactic => runGrowth hs.getElems true
scoped elab "fvgrow" "[" hs:term,* "]" : tactic => runGrowth hs.getElems false

end

/-! ## Scaling -/

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

lemma scaleJ_add (s : ℝ) (g h : Jet2 E) :
    scaleJ s (g + h) = scaleJ s g + scaleJ s h := by
  simp [scaleJ, smul_add]

lemma scaleJ_sub (s : ℝ) (g h : Jet2 E) :
    scaleJ s (g - h) = scaleJ s g - scaleJ s h := by
  simp [scaleJ, smul_sub]

lemma scaleJ_zero (s : ℝ) : scaleJ s (0 : Jet2 E) = 0 := by
  simp [scaleJ]

lemma scaleJ_smul (s t : ℝ) (g : Jet2 E) :
    scaleJ s (t • g) = t • scaleJ s g := by
  simp [scaleJ, smul_comm _ t]

lemma scaleJ_one (g : Jet2 E) : scaleJ 1 g = g := by simp [scaleJ]

lemma scaleJ_mul (s t : ℝ) (g : Jet2 E) :
    scaleJ (s * t) g = scaleJ s (scaleJ t g) := by
  simp [scaleJ, mul_pow, smul_smul]

lemma scaleJ_surjective {s : ℝ} (hs : s ≠ 0) :
    Function.Surjective (scaleJ s (E := E)) :=
  fun g => ⟨scaleJ s⁻¹ g, by rw [← scaleJ_mul, mul_inv_cancel₀ hs, scaleJ_one]⟩

/-- Scaling for a chart jet. -/
def scaleChart (s : ℝ) (j : Jet2 X) : Jet2 X := (j.1, s • j.2)

lemma scaleJ_comp (s : ℝ) (g : Jet2 E) (j : Jet2 X) :
    scaleJ s (g.comp j) = (scaleJ s g).comp (scaleChart s j) := by
  simp only [scaleJ, Jet2.comp, Jet1.comp, scaleChart, pow_two]
  refine Prod.ext (Prod.ext rfl (funext fun i => ?_)) (funext fun i => funext fun k => ?_)
  · simp only [Pi.smul_apply, Finset.smul_sum]
    exact Finset.sum_congr rfl fun _ _ => smul_comm ..
  · simp only [Pi.smul_apply, smul_add, smul_eq_mul, Finset.smul_sum]
    apply congrArg₂ (· + ·)
    · exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => smul_comm ..
    · refine Finset.sum_congr rfl fun _ _ => ?_
      rw [mul_smul, mul_smul, smul_comm s _ (g.1.2 _)]

variable {I : Type}
local notation "U" => (I → ℝ)

def scaleLC (s : ℝ) (l : LC I ℝ) : LC I ℝ :=
  (l.a, s • l.b, s^2 • l.c)

lemma scaleLC_add (s : ℝ) (l m : LC I ℝ) :
    scaleLC s (l + m) = scaleLC s l + scaleLC s m :=
  Prod.ext rfl <| Prod.ext (smul_add ..) (smul_add ..)

lemma scaleLC_sub (s : ℝ) (l m : LC I ℝ) :
    scaleLC s (l - m) = scaleLC s l - scaleLC s m :=
  Prod.ext rfl <| Prod.ext (smul_sub ..) (smul_sub ..)

lemma scaleLC_smul (s t : ℝ) (l : LC I ℝ) :
    scaleLC s (t • l) = t • scaleLC s l :=
  Prod.ext rfl <| Prod.ext (smul_comm ..) (smul_comm ..)

lemma scaleLC_mul (s t : ℝ) (l : LC I ℝ) :
    scaleLC (s * t) l = scaleLC s (scaleLC t l) := by
  simp [scaleLC, LC.b, LC.c, LC.a, mul_pow, smul_smul]

variable [Fintype I]

lemma scale_resid (s : ℝ) (l : LC I ℝ) (g : Jet2 U) :
    (scaleLC s l).resid (scaleJ s g) = s^2 • l.resid g := by
  simp only [LC.resid, LC.lower, LC.a, LC.b, LC.c, scaleLC, scaleJ,
    ← boxJetL_apply, map_smul, Pi.smul_apply, Matrix.smul_mulVec, Matrix.mulVec_smul,
    smul_neg, smul_add, Finset.smul_sum, smul_smul, pow_two]

lemma scale_transport (s : ℝ) (l : LC I ℝ) (ξ : Cov) (w : Jet1 U) :
    (scaleLC s l).transport (scaleCov s ξ) (w.1, s • w.2) = s • l.transport ξ w := by
  simp only [LC.transport, LC.resid, LC.lower, crossJet, LC.a, LC.b, LC.c, scaleLC,
    scaleCov, Matrix.mulVec_zero, add_zero, Pi.smul_apply, Matrix.smul_mulVec,
    ← Finset.smul_sum, smul_neg, smul_add]
  simp only [← boxJetL_apply, ← map_smul]
  apply congrArg (fun t => -(t + _))
  apply congrArg (boxJetL U l.1)
  funext i j
  simp only [Pi.smul_apply, smul_add, smul_eq_mul]
  rw [mul_smul, smul_comm _ s, smul_comm (ξ.1 j) s]

variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
variable {F : QForm P I}

private lemma linDer {y : P} {g : Jet2 U} (h : F.Smooth (y, g.1.1)) (s : ℝ) (v : Jet2 U) :
    HasDerivAt (fun t : ℝ => (F.form s).resid (y, g + t • v))
      (((F.form s).lin (y, g)).resid v) 0 := by
  rw [(h.form s).lin_resid]
  have d := ((h.form s).resid (z := (y,g))).differentiableAt (by decide)
  simpa only [HasLineDerivAt, Prod.smul_mk, Prod.mk_add_mk, smul_zero, add_zero] using
    d.hasFDerivAt.hasLineDerivAt (0, v)

lemma scale_lin {y : P} {g : Jet2 U} (h : F.Smooth (y, g.1.1)) {t : ℝ} (ht : t ≠ 0)
    (s : ℝ) : scaleLC t ((F.form s).lin (y,g)) =
      (F.form (t*s)).lin (y, scaleJ t g) := by
  refine LC.ext_resid_a rfl fun z => ?_
  obtain ⟨v, rfl⟩ := scaleJ_surjective ht z
  rw [scale_resid]
  have d := (linDer (g := g) h s v).const_smul (t^2)
  change HasDerivAt (fun a : ℝ => t^2 • (F.form s).resid (y, g + a • v)) _ 0 at d
  simp_rw [← QForm.scale_resid, scaleJ_add, scaleJ_smul] at d
  exact d.unique (linDer (g := scaleJ t g) h (t*s) (scaleJ t v))

lemma smooth_lin {x : E} {s : E → ℝ} {y : E → P} {g : E → Jet2 U}
    (h : F.Smooth (y x, (g x).1.1)) (hs : ContDiffAt ℝ ∞ s x)
    (hy : ContDiffAt ℝ ∞ y x) (hg : ContDiffAt ℝ ∞ g x) :
    ContDiffAt ℝ ∞ (fun z => (F.form (s z)).lin (y z, g z)) x := by
  classical
  have R : ContDiffAt ℝ ∞ (fun z => fderiv ℝ (F.form (s z)).rhs (y z, (g z).1)) x := by
    refine ContDiffAt.fderiv ?_ (hy.prodMk hg.fst) (n := ∞) (by decide)
    exact QForm.Smooth.rhs h (hs.fun_comp _ contDiffAt_fst) contDiffAt_snd
  refine (h.1.fun_comp x (hy.prodMk hg.fst.fst)).prodMk (ContDiffAt.prodMk ?_ ?_)
  · refine contDiffAt_pi.mpr fun i => contDiffAt_matrix.mpr fun r k => ?_
    exact (contDiffAt_pi.mp (R.clm_apply (contDiffAt_const
      (c := (0, 0, Pi.single i (Pi.single k 1))))) r).neg
  · refine contDiffAt_matrix.mpr fun r k => ?_
    have A := (h.1.fderiv_right (m := ∞) (by decide)).fun_comp x (hy.prodMk hg.fst.fst)
    have d := A.clm_apply (contDiffAt_const (c := (0, Pi.single k 1)))
    have b := R.clm_apply (contDiffAt_const (c := (0, Pi.single k 1, 0)))
    have p := ((boxJetL U).contDiff.contDiffAt.fun_comp x d).clm_apply hg.snd
    exact contDiffAt_pi.mp (p.sub b) r

/-- Inputs to `op`, in order: parameter, scale, jet of the pushforward
coordinates, scalar multiplier, jet of the state (in the new coordinates). -/
abbrev Ins (P I : Type) := ((P × ℝ) × Jet2 X × ℝ) × Jet2 (I → ℝ)

def state (b : Ins P I) : P × U := (b.1.1.1, b.2.1.1)

def scaleIn (t : ℝ) (b : Ins P I) : Ins P I :=
  (((b.1.1.1, t * b.1.1.2), scaleChart t b.1.2.1, b.1.2.2), scaleJ t b.2)

section
variable [DecidableEq I]

/-- Linearize at a given jet and scale, then push to new coordinates. -/
def op (F : QForm P I) (b : Ins P I) : LC I ℝ :=
  let j := b.1.2.1
  b.1.2.2 • (((F.form b.1.1.2).lin (b.1.1.1, b.2.comp j)).push j)

lemma op_a (F : QForm P I) (b : Ins P I) :
    (op F b).a = b.1.2.2 • (b.1.2.1.1.jac * F.a (state b) * b.1.2.1.1.jacᵀ) := rfl

lemma scale_push {t : ℝ} (ht : t ≠ 0) (l : LC I ℝ) (j : Jet2 X) :
    scaleLC t (l.push j) = (scaleLC t l).push (scaleChart t j) := by
  refine LC.ext_resid_a rfl fun v => ?_
  obtain ⟨g, rfl⟩ := scaleJ_surjective ht v
  rw [scale_resid, LC.resid_push, LC.resid_push, ← scaleJ_comp, scale_resid]

lemma scale_op {t : ℝ} (ht : t ≠ 0) {b : Ins P I} (h : F.Smooth (state b)) :
    scaleLC t (op F b) = op F (scaleIn t b) := by
  dsimp only [op, scaleIn]
  rw [scaleLC_smul, scale_push ht, scale_lin (g := b.2.comp _) h ht, scaleJ_comp]

lemma smooth_op {b : Ins P I} (h : F.Smooth (state b)) :
    ContDiffAt ℝ ∞ (op F) b := by
  have i : ContDiffAt ℝ ∞ (fun x => x) b := contDiffAt_id
  have j := i.fst.snd.fst
  have v := smooth_lin (F := F) (by exact h) i.fst.fst.snd i.fst.fst.fst
    (Jet2.comp_cd.contDiffAt.fun_comp b (i.snd.prodMk j))
  have r := i.fst.snd.snd.smul (LC.push_cd.contDiffAt.fun_comp b (v.prodMk j))
  dsimp only [Prod.fst, Prod.snd] at r
  exact r

end

/-! ## Mixed identity

Differentiate the linearization itself at constant state and scale zero.
-/

def cst (v : E) : Jet2 E := ((v, 0), 0)

lemma cst_comp (v : E) (j : Jet2 X) : (cst v).comp j = cst v := by
  simp [cst, Jet2.comp, Jet1.comp]
  exact ⟨rfl, rfl⟩

lemma resid_cst (l : LC I ℝ) (v : U) : l.resid (cst v) = -(l.c *ᵥ v) := by
  simp [LC.resid, LC.lower, cst, boxJet]

section

-- Align general-calculus derivative signatures with the normed-space instance path.

@[reducible] local instance (priority := 1100) (G : Type*) [NormedAddCommGroup G] :
    TopologicalSpace G := PseudoMetricSpace.toUniformSpace.toTopologicalSpace

variable {Z G : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
  [NormedAddCommGroup G] [NormedSpace ℝ G]

private lemma path {z : Z} {f : Z → E} (h : ContDiffAt ℝ ∞ f z) (v : Z) :
    HasDerivAt (fun t : ℝ => f (z + t • v)) (fderiv ℝ f z v) 0 :=
  (h.differentiableAt (by decide)).hasFDerivAt.hasLineDerivAt v

private lemma clm_mix {z : Z} {f : Z → G →L[ℝ] E} (L : Z →L[ℝ] G)
    (hf : ContDiffAt ℝ ∞ f z) (hz : L z = 0) (v w : Z) :
    HasDerivAt
      (fun t : ℝ => fderiv ℝ (fun x => f x (L x)) (z + t • v) w)
      (fderiv ℝ f z v (L w) + fderiv ℝ f z w (L v)) 0 := by
  have m := (hf.fderiv_right (m := ∞) (by decide)).clm_apply (contDiffAt_const (c := w))
  have d := ((path hf v).clm_apply (hasDerivAt_const 0 (L w))).add
    ((path m v).clm_apply (path (z := z) L.contDiff.contDiffAt v))
  simp only [zero_smul, add_zero, hz, map_zero, zero_add, L.fderiv] at d
  refine d.congr_of_eventuallyEq ?_
  have c : Tendsto (fun t : ℝ => z + t • v) (𝓝 0) (𝓝 z) := by
    simpa using (path (contDiffAt_id (x := z)) v).continuousAt.tendsto
  filter_upwards [c.eventually ((hf.of_le (m := 1) (by decide)).eventually (by decide))]
    with t ht
  exact DFunLike.congr_fun
    (((ht.differentiableAt (by decide)).hasFDerivAt.clm_apply L.hasFDerivAt).fderiv) w

private lemma quad_mix {z : Z} {f : Z → G →L[ℝ] G →L[ℝ] E} (L : Z →L[ℝ] G)
    (hf : ContDiffAt ℝ ∞ f z) (hz : L z = 0) (v w : Z) :
    HasDerivAt (fun t : ℝ => fderiv ℝ (fun x => f x (L x) (L x)) (z + t • v) w)
      (f z (L v) (L w) + f z (L w) (L v)) 0 := by
  have d := clm_mix L (hf.clm_apply L.contDiff.contDiffAt) hz v w
  rw [((hf.differentiableAt (by decide)).hasFDerivAt.clm_apply L.hasFDerivAt).fderiv,
      hz, map_zero, add_zero] at d
  exact d

variable {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]

private lemma box_mix (L : G →L[ℝ] H →L[ℝ] E) {f : Z → G} {z : Z}
    (hf : ContDiffAt ℝ ∞ f z) (v w : Z) (v' w' : H) :
    HasDerivAt
      (fun t : ℝ =>
        L (f (z + t • v)) w' +
        L (fderiv ℝ f (z + t • v) w) (0 + t • v'))
      (L (fderiv ℝ f z v) w' + L (fderiv ℝ f z w) v') 0 := by
  have left := (L.flip w').hasFDerivAt.comp_hasDerivAt _ (path hf v)
  have m := (hf.fderiv_right (m := ∞) (by decide)).clm_apply (contDiffAt_const (c := w))
  have right := (L.hasFDerivAt.comp_hasDerivAt _ (path m v)).clm_apply
    ((hasDerivAt_id' (0 : ℝ)).smul_const v')
  simp only [Function.comp_apply, zero_smul, add_zero, one_smul, map_zero, zero_add] at right
  simp only [zero_add]
  exact left.add right

end

private lemma rhs_mix {y : P} {u : U} (h : F.Smooth (y,u)) (v w : Jet1 U) :
    HasDerivAt
      (fun t : ℝ => fderiv ℝ (F.form 0).rhs ((y,u,0) + t • (0,v)) (0,w))
      (F.q (y,u) v.2 w.2 + F.q (y,u) w.2 v.2) 0 := by
  rw [show (F.form 0).rhs = fun z => F.q (z.1, z.2.1) z.2.2 z.2.2 from by
    funext ⟨_,_,_⟩
    simp [QForm.form_rhs]]
  have i : ContDiffAt ℝ ∞ (fun z => z) ((y,u,0) : P × Jet1 U) := contDiffAt_id
  have q := h.2.2.2.fun_comp ((y,u,0) : P × Jet1 U) (i.fst.prodMk i.snd.fst)
  have r := quad_mix ((ContinuousLinearMap.snd ..).comp (ContinuousLinearMap.snd ..))
    q rfl (0,v) (0,w)
  dsimp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_snd'] at r
  exact r

/-- Symmetric bilinear interaction of two jets in the zero-scale limit. -/
def mixed (F : QForm P I) (base : P × U) (v w : Jet2 U) : U :=
  -(boxJet (fderiv ℝ F.a base (0, v.1.1)) w.2 +
    boxJet (fderiv ℝ F.a base (0, w.1.1)) v.2 -
    (F.q base v.1.2 w.1.2 + F.q base w.1.2 v.1.2))

private lemma lin_mix {y : P} {u : U} (h : F.Smooth (y,u)) (v w : Jet2 U) :
    HasDerivAt
      (fun t : ℝ => ((F.form 0).lin (y, cst u + t • v)).resid w)
      (mixed F (y,u) v w) 0 := by
  suffices HasDerivAt
      (fun t : ℝ => ((F.form 0).lin ((y, cst u) + t • (0,v))).resid w)
      (mixed F (y,u) v w) 0 by
    simpa only [Prod.smul_mk, smul_zero, Prod.mk_add_mk, add_zero] using this
  simp only [LC.resid, Form.lin_lower, ← add_sub_assoc]
  exact ((box_mix (boxJetL U) h.1 (0,v.1.1) (0,w.1.1) v.2 w.2).sub
    (rhs_mix h v.1 w.1)).neg

def flat (base : P × U) (j : Jet1 X) (ρ : ℝ) : Ins P I :=
  (((base.1, 0), (j,0), ρ), cst base.2)

def lead [DecidableEq I] (F : QForm P I) (base : P × U) (j : Jet1 X) (ρ : ℝ)
    (v : Jet2 U) : LC I ℝ :=
  fderiv ℝ (op F) (flat base j ρ) (0,v)

lemma lead_resid [DecidableEq I] {base : P × U} (h : F.Smooth base) (j : Jet1 X)
    (ρ : ℝ) (v w : Jet2 U) :
    (lead F base j ρ v).resid w = ρ • mixed F base (v.comp (j,0)) (w.comp (j,0)) := by
  have l := ((LC.residL I ℝ).flip w).hasFDerivAt.comp_hasDerivAt _
    (path (smooth_op (b := flat base j ρ) h) (0,v))
  change HasDerivAt (fun t : ℝ => (op F (flat base j ρ + t • (0,v))).resid w)
    ((lead F base j ρ v).resid w) 0 at l
  simp only [flat, Prod.smul_mk, smul_zero, Prod.mk_add_mk, add_zero,
    op, LC.smul_resid, LC.resid_push, Jet2.add_comp, Jet2.smul_comp, cst_comp] at l
  exact l.unique ((lin_mix h _ _).const_smul ρ)

open scoped Real

/-- Jet from a plane wave. -/
def carrier (ξ : X) (A : E × E) (θ : ℝ) : Jet2 E :=
  ((wavelet A θ, modGrad ξ (wavelet A (θ + π/2))), topHess ξ (-wavelet A θ))

lemma ideal_carrier (K : ℝ) (i : Bool) (x : X) (A : E × E) :
    ideal K i x A = carrier (grad (cone i) x) A (K * cone i x + π/2) := by
  rw [carrier, wavelet_pow_shift]
  rfl

lemma carrier_comp (ξ : X) (A : E × E) (θ : ℝ) (j : Jet1 X) :
    (carrier ξ A θ).comp (j,0) = carrier (j.jacᵀ *ᵥ ξ) A θ := by
  refine Prod.ext (Prod.ext rfl (funext fun i => ?_)) (funext fun i => funext fun k => ?_) <;>
    simp only [carrier, Jet2.comp, Jet1.comp, Pi.zero_apply, zero_mul, zero_smul, Finset.sum_const_zero,
      add_zero, topHess, modGrad, Matrix.mulVec, dotProduct,
      Matrix.transpose_apply, Jet1.jac_apply, smul_smul, Finset.sum_smul]
  rw [Finset.sum_mul]
  simp only [Finset.mul_sum, Finset.sum_smul]
  refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => ?_
  rw [mul_mul_mul_comm]

lemma hasDerivAt_wavelet (A : E × E) (θ : ℝ) :
    HasDerivAt (wavelet A) (wavelet A (θ + π/2)) θ := by
  simp only [wavelet, Real.cos_add_pi_div_two, Real.sin_add_pi_div_two]
  exact ((Real.hasDerivAt_cos θ).smul_const _).add ((Real.hasDerivAt_sin θ).smul_const _)

lemma Context.Collinear.smul {C : Context P I} {z q : X} {A : U × U}
    (h : C.Collinear z q A) (c : ℝ) : C.Collinear z q (c • A) := by
  intro θ
  constructor
  · rw [wavelet_smul,
      show ((0 : P), c • wavelet A θ) = c • (0, wavelet A θ) from
        Prod.ext (smul_zero c).symm rfl, map_smul, symb_smul, (h θ).1, mul_zero]
  · have e := (h θ).2
    simp only [wavelet_smul, FCalc.r_mod, map_smul, smul_apply] at e ⊢
    rw [e]

lemma mixed_carrier {C : Context P I} {z q : X} {A : U × U}
    (h : C.Collinear z q A) (θ : ℝ) :
    mixed C.F (C.base z) (carrier q A θ) (carrier q A (θ + π/2)) = 0 := by
  simp only [mixed, carrier, boxJet_topHess, (h _).1, zero_smul, add_zero, zero_sub, neg_neg]
  have d := (FCalc.outer q).hasFDerivAt.comp_hasDerivAt _ (hasDerivAt_wavelet A (θ + π/2))
  have l := ((C.F.q (C.base z)).hasFDerivAt.comp_hasDerivAt _ d).clm_apply d
  rw [add_comm]
  refine l.unique ?_
  refine (hasDerivAt_const _ _).congr_of_eventuallyEq (Eventually.of_forall fun t => (h t).2)

variable [DecidableEq I]

lemma lead_cross {C : Context P I} {z : X} {A : U × U}
    (h : C.F.Smooth (C.base z)) (j : Jet1 X) (ρ : ℝ) (ξ : X)
    (col : C.Collinear z (j.jacᵀ *ᵥ ξ) A) (θ : ℝ) :
    (lead C.F (C.base z) j ρ (carrier ξ A θ)).resid (carrier ξ A (θ + π/2)) = 0 := by
  rw [lead_resid h, carrier_comp, carrier_comp, mixed_carrier col, smul_zero]

def weight (F : QForm P I) (base : P × U) (q : X) (ρ : ℝ) : U :=
  fun i => -(ρ * symb (fderiv ℝ F.a base (0, Pi.single i 1)) q)

private lemma basis_dot (l : U →L[ℝ] ℝ) (w : U) :
    (fun i => l (Pi.single i 1)) ⬝ᵥ w = l w := by
  rw [show l w = l (∑ i, Pi.single i (w i)) by rw [Finset.univ_sum_single], map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [mul_comm, ← smul_eq_mul, ← map_smul, ← Pi.single_smul, smul_eq_mul, mul_one]

lemma weight_dot (F : QForm P I) (base : P × U) (q : X) (ρ : ℝ) (w : U) :
    weight F base q ρ ⬝ᵥ w = -(ρ * symb (fderiv ℝ F.a base (0,w)) q) := by
  let s := (boxJetL ℝ).flip (FCalc.outer q q)
  let a := (fderiv ℝ F.a base).comp (ContinuousLinearMap.inr ℝ P U)
  exact basis_dot (-(ρ • s.comp a)) w

lemma lead_c {base : P × U} (h : F.Smooth base)
    (j : Jet1 X) (ρ : ℝ) (ξ : X) (A : U × U) (θ : ℝ) (w : U) :
    (lead F base j ρ (carrier ξ A θ)).c *ᵥ w =
      (weight F base (j.jacᵀ *ᵥ ξ) ρ ⬝ᵥ w) • wavelet A θ := by
  rw [weight_dot, neg_smul, ← neg_eq_iff_eq_neg, ← resid_cst, lead_resid h,
    carrier_comp, cst_comp]
  simp only [mixed, cst, carrier, boxJet_topHess]
  simp [← boxJetL_apply, mul_smul]

end Algebra

/-! ## Panning with the phase -/

/-- Location, magnification and choice of panning (typically a cone,
or just time). `r` and `s` are the spatial and temporal scales. -/
structure Stage (_W : Scale) where
  x : Hy X
  r : Hy ℝ
  s : Hy ℝ
  μ : Hy (X → ℝ)

namespace Stage
open scoped Ultra.JGrow

variable {W : Scale} (l : Stage W)
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

abbrev Mag := Magnify (E := E) W.sub l.s l.r l.x

structure OK (k : Hy ℝ) : Prop where
  r_le : l.r ≲[W.sub] l.s
  low : k⁻¹ ≲[W.sub] l.r
  k_ge : W.K ≲[W.sub] k
  cd : Ev (ContDiffAt ℝ ∞ l.μ l.x)
  grad : l.Mag 1 (grad l.μ)
  rot : Ev (∀ i j, rot i j l.μ l.x = 0)
  line : Ev (∀ t, l.μ (tx (l.x 0 + t) (sp l.x)) = l.μ l.x + t)

abbrev Valid := l.OK W.K
variable {k : Hy ℝ}
local notation "D" => X × ℝ

abbrev sight : Hy (D → X) := fun p => zoom l.s l.r l.x p.1

def angle : Hy (ℝ → D → ℝ) :=
  fun θ p => θ + p.2 - W.K * (l.μ (l.sight p) - l.μ l.x)

/-- Estimate on a family indexed by an angle shift. While the family
itself may oscillate on the wavelength scale, we measure jets on larger
scales by panning with phase μ. -/
abbrev Pan (θ A : Hy ℝ) (f : Hy (ℝ → X → E)) : Prop :=
  SmoothJetAt W.sub A (fun p => f (l.angle θ p) (l.sight p)) 0

variable {l} {θ A : Hy ℝ} {f : Hy (ℝ → X → E)}

lemma Pan.value (h : l.Pan θ A f) : ‖f θ l.x‖ ≲[W.sub] A := by
  simpa [angle,sight] using h.val

lemma Pan.still (θ : Hy ℝ) {f : Hy (X → E)} (h : l.Mag A f) :
    l.Pan θ A (fun _ => f) :=
  ((sj_id_zero (D)).mono_budget (Budget.base_le _)).fst.comp_left h

lemma Pan.local_eq {g : Hy (ℝ → X → E)} (h : l.Pan θ A f)
    (e : Ev (∀ᶠ x in 𝓝 l.x, ∀ φ, g φ x = f φ x)) :
    l.Pan θ A g := by
  apply h.congr
  filter_upwards [e] with i e
  have t := ((cd_zoom (n := 1) l.s l.r l.x).continuous.comp continuous_fst).tendsto (0:D)
  simp only [Function.comp_apply, Prod.fst_zero, zoom_zero] at t
  exact (t.eventually e).mono fun _ e => e _

lemma Pan.shift (δ : Hy ℝ) (h : l.Pan (θ + δ) A f) :
    l.Pan θ A (fun φ => f (φ + δ)) := by
  apply h.congr
  exact .of_forall (.of_forall fun p => by dsimp only; rw [show l.angle θ p + δ = l.angle (θ+δ) p by
    unfold angle; abel])

lemma OK.r_ne (v : l.OK k) : Ev (l.r ≠ 0) := by ugrow [W.K_pos,v.low,v.k_ge]

lemma OK.s_ne (v : l.OK k) : Ev (l.s ≠ 0) := by ugrow [v.r_ne,v.r_le]

private def back (l : Stage W) : Hy (ℝ → ℝ → X → D) :=
  fun θ φ y => (unzoom l.s l.r l.x y, φ - θ + W.K * (l.μ y - l.μ l.x))

section
variable [UIdx] (l : Stage W)

private lemma origin (θ : ℝ) : l.back θ θ l.x = 0 := by
  simp [back]

private lemma forward (s : l.s ≠ 0) (r : l.r ≠ 0) (θ φ : ℝ) (y : X) :
    l.sight (l.back θ φ y) = y ∧ l.angle θ (l.back θ φ y) = φ := by
  simp only [angle, sight, back, zoom_unzoom s r, true_and]
  abel

private lemma back_sight (s : l.s ≠ 0) (r : l.r ≠ 0) (θ : ℝ) (p : D) :
    l.back θ (l.angle θ p) (l.sight p) = p := by
  simp only [back, angle, sight, unzoom_zoom s r]
  exact Prod.ext rfl (by dsimp only; abel)

private lemma pd_unzoom (s : l.s ≠ 0) (r : l.r ≠ 0) (y : X) (j : Fin 4) :
    pd j (unzoom l.s l.r l.x) y = (factor l.s l.r j)⁻¹ • Pi.single j 1 := by
  have d := pd_comp ((cd_unzoom (n := 1) l.s l.r l.x).differentiable one_ne_zero _)
    ((cd_zoom l.s l.r l.x).differentiable (n := 1) one_ne_zero (unzoom l.s l.r l.x y)) (i := j)
  rw [show unzoom l.s l.r l.x ∘ zoom l.s l.r l.x = id from funext (unzoom_zoom s r _),
    pd_id, zoom_unzoom s r, pd_zoom, map_smul] at d
  rw [d, inv_smul_smul₀ (factor_ne s r _)]
  rfl

private lemma pd_back {y : X} (s : l.s ≠ 0) (r : l.r ≠ 0)
    (d : DifferentiableAt ℝ l.μ y) (θ φ : ℝ) :
    DifferentiableAt ℝ (l.back θ φ) y ∧
    ∀ j, pd j (l.back θ φ) y =
      ((factor l.s l.r j)⁻¹ • Pi.single j 1, W.K * grad l.μ y j) := by
  have a := (cd_unzoom (n := 1) l.s l.r l.x).differentiable one_ne_zero y
  have m := d.fun_sub (differentiableAt_const (l.μ l.x))
  have k := differentiableAt_const W.K (x := y) (𝕜 := ℝ)
  have b := (differentiableAt_const (φ-θ)).fun_add (k.fun_mul m)
  refine ⟨a.prodMk b, fun j => ?_⟩
  unfold back
  rw [pd_prodMk a b, l.pd_unzoom s r, pd_fun_add (differentiableAt_const _) (k.fun_mul m),
    pd_const, zero_add, pd_fun_mul k m, pd_const, zero_mul, zero_add,
    pd_fun_sub d (differentiableAt_const _), pd_const, sub_zero]
  rfl

private lemma pd_pan (f : ℝ → X → E) (s : l.s ≠ 0) (r : l.r ≠ 0)
    (d : ContDiffAt ℝ ∞ l.μ l.x) (θ : ℝ)
    (hf : ContDiffAt ℝ ∞ (fun p => f (l.angle θ p) (l.sight p)) 0) :
    ∀ᶠ p in 𝓝 (0 : D), ∀ j,
      pd j (f (l.angle θ p)) (l.sight p) =
        fderiv ℝ (fun p => f (l.angle θ p) (l.sight p)) p
          ((factor l.s l.r j)⁻¹ • Pi.single j 1, W.K * grad l.μ (l.sight p) j) := by
  have t := ((cd_zoom (n := 1) l.s l.r l.x).continuous.comp continuous_fst).tendsto (0:D)
  simp only [Function.comp_apply, Prod.fst_zero, zoom_zero] at t
  filter_upwards [t.eventually ((d.of_le (m := 1) (by decide)).eventually (by decide)),
    (hf.of_le (m := 1) (by decide)).eventually (by decide)] with p d hf j
  let g := fun p => f (l.angle θ p) (l.sight p)
  have e (φ : ℝ) : f φ = g ∘ l.back θ φ := by
    funext y
    obtain ⟨a,b⟩ := l.forward s r θ φ y
    simp only [Function.comp_apply, g, a, b]
  obtain ⟨db,pb⟩ := l.pd_back (y := l.sight p) s r (d.differentiableAt one_ne_zero) θ (l.angle θ p)
  conv_lhs => rw [e]
  rw [pd_comp _ db, pb, l.back_sight s r]
  · rw [l.back_sight s r]; exact hf.differentiableAt one_ne_zero

end

lemma Pan.cd_both (h : l.Pan θ A f) (v : l.OK k) :
    Ev (ContDiffAt ℝ ∞ (Function.uncurry f) (θ,l.x)) := by
  filter_upwards [h.sm,v.s_ne,v.r_ne,v.cd] with i hf s r d
  have b : ContDiffAt ℝ ∞ (Function.uncurry (l.back θ)) (θ,l.x) :=
    ((cd_unzoom l.s l.r l.x).contDiffAt.fun_comp _ contDiffAt_snd).prodMk
      ((contDiffAt_fst.sub contDiffAt_const).add (contDiffAt_const.mul
        ((d.fun_comp (θ,l.x) contDiffAt_snd).sub contDiffAt_const)))
  rw [← show Function.uncurry (l.back θ) (θ,l.x) = 0 from l.origin θ] at hf
  apply (hf.fun_comp _ b).congr_of_eventuallyEq
  simp only [Function.uncurry, (l.forward s r θ _ _).1, (l.forward s r θ _ _).2]
  exact .rfl

lemma Pan.cd (h : l.Pan θ A f) (v : l.OK k) :
    Ev (ContDiffAt ℝ ∞ (f θ) l.x) :=
  (h.cd_both v).mono fun d => d.fun_comp l.x (contDiffAt_const.prodMk contDiffAt_id)

protected lemma Pan.deriv (h : l.Pan θ A f) (v : l.OK k) (j : Fin 4) :
    l.Pan θ (A*k) (fun φ => pd j (f φ)) := by
  have a : (factor l.s l.r j)⁻¹ ≲[W.sub] k := by
    cases j using Fin.cases
    · simp only [factor, tx_zero]; ugrow [v.r_le,v.low,v.k_ge,W.K_pos]
    · simp only [factor, tx_succ]; ugrow [v.low,v.k_ge,W.K_pos]
  have b := Pan.still θ v.grad
  refine (h.fderiv.clm_apply (show SmoothJetAt W.sub k
    (fun p => ((factor l.s l.r j)⁻¹ • (Pi.single j 1 : X), W.K * grad l.μ (l.sight p) j)) 0
    from by fjgrow [a,b,v.k_ge])).congr ?_
  filter_upwards [h.sm,v.s_ne,v.r_ne,v.cd] with i hf s r d
  exact (l.pd_pan f s r d θ hf).mono fun _ e => e j

protected lemma Pan.grad (h : l.Pan θ A f) (v : l.OK k) :
    l.Pan θ (A * k) (fun φ => grad (f φ)) :=
  .pi fun j => h.deriv v j

protected lemma Pan.jet (h : l.Pan θ A f) (v : l.OK k) :
    l.Pan θ A (fun φ y => scaleJ k⁻¹ (j2 (f φ) y)) := by
  have b : l.Pan θ (A * k * k) (fun φ => hess (f φ)) :=
    .pi fun i => .pi fun j => (h.deriv v j).deriv v i
  unfold scaleJ j2 j1
  fjgrow [h,h.grad v,b]

lemma Pan.rot_bound (h : l.Pan θ A f) (v : l.OK k) (hx : ‖sp l.x‖ ≲[W.sub] l.r) (i j : Fin 3) :
    ‖rot i j (f θ) l.x‖ ≲[W.sub] A := by
  let g : Hy (D → E) := fun p => f (l.angle θ p) (l.sight p)
  have e : Ev (rot i j (f θ) l.x = fderiv ℝ g 0
      (sp l.x i • l.r⁻¹ • Pi.single j.succ 1 - sp l.x j • l.r⁻¹ • Pi.single i.succ 1, 0)) := by
    filter_upwards [h.sm,v.s_ne,v.r_ne,v.cd,v.rot] with k hf s r d hr
    have b := (l.pd_pan f s r d θ hf).self_of_nhds
    simp only [show l.angle θ 0 = θ by simp [angle, sight],
      show l.sight 0 = l.x by simp [sight]] at b
    rw [rot, b, b, ← map_smul, ← map_smul, ← map_sub]
    simp only [factor, tx_succ, Prod.smul_mk, Prod.mk_sub_mk]
    have z : l.x i.succ * (W.K * grad l.μ l.x j.succ) -
        l.x j.succ * (W.K * grad l.μ l.x i.succ) = 0 := by
      rw [mul_left_comm _ W.K, mul_left_comm (l.x j.succ) W.K, ← mul_sub]
      change W.K * rot i j l.μ l.x = 0
      rw [hr,mul_zero]
    rw [smul_eq_mul, smul_eq_mul, z]
    rfl
  have dg : ‖fderiv ℝ g 0‖ ≲[W.sub] A := h.fderiv.val
  fvgrow [dg,hx,e]

lemma Pan.time (v : l.OK k) (h : l.Pan (θ - W.K * l.x 0) A f) {t : Hy ℝ}
    (ht : t ≲[W.sub] l.s) :
    SmoothJetAt W.sub A
      (fun z => f (θ - W.K * (l.x 0 + t*z)) (tx (l.x 0 + t*z) (sp l.x))) 0 := by
  have c : SmoothJetAt W.sub 1 (fun z => ((tx ((t/l.s)*z) 0, 0) : D)) 0 := by
    exact (sj_tx (by jgrow [sj_id_zero ℝ,ht]) JAt.zero).prodMk JAt.zero
  apply (c.comp_left (h.congr_point (.of_forall (by intro; simp; rfl)))).congr
  filter_upwards [v.s_ne,v.line] with i s e
  refine .of_forall fun z => ?_
  have a : l.sight (tx ((t/l.s)*z) 0,0) = tx (l.x 0 + t*z) (sp l.x) := by
    ext j; cases j using Fin.cases
    · simp only [sight, zero_zoom, tx_zero, ← mul_assoc, mul_div_cancel₀ _ s]
    · simp [sight, zoom_apply, sp]
  simp only [angle,a,e,add_zero,add_sub_cancel_left]
  rw [mul_add, sub_add_eq_sub_sub]

lemma OK.tendsto (v : l.OK k) (θ : Hy ℝ) :
    Ev (Tendsto (fun p => (l.angle θ p, l.sight p)) (𝓝 0) (𝓝 (θ,l.x))) := by
  filter_upwards [v.cd] with i d
  have y := ((cd_zoom (n := 1) l.s l.r l.x).continuous.comp continuous_fst).tendsto (0:D)
  simp only [Function.comp_apply, Prod.fst_zero, zoom_zero] at y
  refine Tendsto.prodMk_nhds ?_ y
  simpa only [Prod.snd_zero, add_zero, sub_self, mul_zero, sub_zero] using!
    (tendsto_const_nhds (x := θ) |>.add (continuous_snd.tendsto (0:D))).sub
      (tendsto_const_nhds (x := W.K) |>.mul ((d.continuousAt.tendsto.comp y).sub
        (tendsto_const_nhds (x := l.μ l.x))))

lemma Pan.joint {g : Hy (ℝ → X → E)} (h : l.Pan θ A f) (v : l.OK k)
    (e : Ev (∀ᶠ z in 𝓝 (θ,l.x), g z.1 z.2 = f z.1 z.2)) :
    l.Pan θ A g := h.congr ((e.and (v.tendsto θ)).mono fun p => p.2.eventually p.1)

lemma Pan.diff (h : l.Pan θ A f) (v : l.OK k) :
    Ev (∀ᶠ z in 𝓝 (θ,l.x), DifferentiableAt ℝ (f z.1) z.2) := by
  filter_upwards [h.cd_both v] with i d
  filter_upwards [(d.of_le (m := 1) (by decide)).eventually (by decide)] with z d
  exact (d.differentiableAt one_ne_zero).comp z.2 (f := fun y => (z.1,y))
    ((differentiableAt_const z.1).prodMk differentiableAt_id)

open scoped Real

variable {a : Hy (X → E × E)} {B δ : Hy ℝ}

lemma Pan.wave (θ δ : Hy ℝ) (ha : l.Mag A a) :
    l.Pan θ A (fun φ y => wavelet (a y) (φ + W.K * l.μ y + δ)) := by
  refine sj_wavelet (Pan.still θ ha) ?_
  refine (((sj_id_zero (D)).mono_budget (Budget.base_le _)).snd).congr ?_
  exact .of_forall (.of_forall fun p => by
    simp only [angle,mul_sub,Prod.snd_zero]; abel)

private lemma wave_pd {a : X → E × E} {μ : X → ℝ} (φ δ : ℝ) {y : X}
    (ha : DifferentiableAt ℝ a y) (hm : DifferentiableAt ℝ μ y)
    {K : ℝ} (hK : K ≠ 0) {f : X → E}
    (hd : DifferentiableAt ℝ (fun z => f z - wavelet (a z) (φ+K*μ z+δ)) y) (j : Fin 4) :
    K⁻¹ • pd j f y - wavelet (grad μ y j • a y) (φ+K*μ y+(δ+π/2)) =
      K⁻¹ • pd j (fun z => f z - wavelet (a z) (φ+K*μ z+δ)) y +
      K⁻¹ • wavelet (pd j a y) (φ+K*μ y+δ) := by
  have m := (differentiableAt_const φ).fun_add ((differentiableAt_const K).fun_mul hm)
  have d := m.fun_add (differentiableAt_const δ)
  have dw := (d.cos.fun_smul ha.fst).fun_add (d.sin.fun_smul ha.snd)
  change DifferentiableAt ℝ (fun z => wavelet (a z) (φ + K*μ z + δ)) y at dw
  have df : DifferentiableAt ℝ f y := by simpa using hd.fun_add dw
  rw [pd_fun_sub df dw, pd_wavelet ha d, pd_fun_add m (differentiableAt_const _),
    pd_const, add_zero, pd_fun_add (differentiableAt_const _)
      ((differentiableAt_const _).fun_mul hm),
    pd_const, zero_add, pd_fun_mul (differentiableAt_const _) hm, pd_const, zero_mul, zero_add,
    wavelet_smul, ← add_assoc _ δ, smul_sub, smul_add, mul_smul, inv_smul_smul₀ hK]
  unfold grad
  abel

lemma Pan.wave_deriv (v : l.Valid) (ha : l.Mag A a)
    (hb : A / (W.K * l.r) ≲[W.sub] B)
    (h : l.Pan θ B (fun φ y => f φ y - wavelet (a y) (φ + W.K * l.μ y + δ)))
    (j : Fin 4) :
    l.Pan θ B (fun φ y => W.K⁻¹ • pd j (f φ) y -
      wavelet (grad l.μ y j • a y) (φ + W.K * l.μ y + (δ+π/2))) := by
  let e : Hy (ℝ → X → E) :=
    fun φ y => f φ y - wavelet (a y) (φ + W.K * l.μ y + δ)
  change l.Pan θ B e at h
  refine Pan.joint (f := fun φ y => W.K⁻¹ • pd j (e φ) y +
    W.K⁻¹ • wavelet (pd j a y) (φ + W.K*l.μ y + δ))
    (by fjgrow [h.deriv v j, Pan.wave θ δ (ha.pd_le v.s_ne v.r_ne v.r_le j),hb]) v ?_
  filter_upwards [h.diff v,ha.cd v.s_ne v.r_ne,v.cd,W.K_pos] with i hd a m k
  have t := continuous_snd.tendsto (θ,l.x)
  filter_upwards [hd,t.eventually ((a.of_le (m := 1) (by decide)).eventually (by decide)),
    t.eventually ((m.of_le (m := 1) (by decide)).eventually (by decide))] with z d a m
  exact wave_pd _ _ (a.differentiableAt one_ne_zero) (m.differentiableAt one_ne_zero) k.ne' d j

/-- Remove the leading term in the two-jet of a wave plus error. -/
lemma Pan.carrier_estimate (v : l.Valid) (ha : l.Mag A a)
    (hb : A / (W.K * l.r) ≲[W.sub] B)
    (h : l.Pan θ B (fun φ y => f φ y - wavelet (a y) (φ + W.K * l.μ y))) :
    l.Pan θ B (fun φ y =>
      scaleJ W.K⁻¹ (j2 (f φ) y) - carrier (grad l.μ y) (a y) (φ + W.K * l.μ y)) := by
  have d (j : Fin 4) := Pan.wave_deriv (f := f) (δ := 0) (θ := θ) v ha hb
    (by simpa only [add_zero]) j
  simp only [zero_add] at d
  have dd (i j : Fin 4) := Pan.wave_deriv
    (f := fun φ y => W.K⁻¹ • pd j (f φ) y)
    v (a := fun y => grad l.μ y j • a y) (by fjgrow [ha,v.grad]) hb (d j) i
  simp only [carrier, scaleJ, j2, j1, Prod.mk_sub_mk]
  refine .prodMk (.prodMk h (.pi fun j => ?_)) (.pi fun i => .pi fun j => ?_)
  · simp only [wavelet_smul] at d
    exact d j
  · simp only [pd_fun_const_smul, wavelet_smul, add_halves, wavelet_add_pi, smul_smul, ← smul_neg] at dd
    simp only [pow_two]
    exact dd i j

/-! ### The two choices of panning motion -/

lemma valid_cone {x : Hy X} {r s : Hy ℝ} (hr : r ≲[W.sub] s) (hl : W.K⁻¹ ≲[W.sub] r)
    (hp : Ev (0 < radius x)) (h : r ≲[W.sub] radius x) (i : Bool) :
    Valid (W := W) ⟨x,r,s,cone i⟩ where
  r_le := hr
  low := hl
  k_ge := by ugrow []
  cd := hp.mono fun p => cd_cone p i
  grad := mag_grad_cone s hp h i
  rot := .of_forall (fun _ _ => rot_cone _ _ i)
  line := by
    apply Ev.of_forall
    intro _ t
    simp only [cone, radius, tx_zero, sp_tx]
    abel

lemma valid_time (x : Hy X) {r s : Hy ℝ} (hr : r ≲[W.sub] s) (kk : W.K ≲[W.sub] k) (hl : k⁻¹ ≲[W.sub] r) :
    OK (W := W) ⟨x,r,s,fun y => y 0⟩ k := by
  have e : grad (fun y : X => y 0) = fun _ => tx 1 0 := by
    funext y i
    change pd i (fun y : X => id y 0) y = _
    rw [pd_apply differentiableAt_id, pd_id]
    cases i using Fin.cases <;> simp
  refine ⟨hr,hl,kk,.of_forall (contDiff_apply ..).contDiffAt,?_,?_,.of_forall (by simp)⟩
  · dsimp only
    simp only [e]
    jgrow []
  · apply Ev.of_forall
    intro _ i j
    change _ • grad (fun y : X => y 0) x j.succ - _ • grad (fun y : X => y 0) x i.succ = 0
    simp [e]

end Stage

/-! ### Linearity and shifts -/

open scoped Real

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private def pack (ξ : X) : E × E →ₗ[ℝ] Jet2 E where
  toFun u := ((u.1, modGrad ξ u.2), topHess ξ (-u.1))
  map_add' x y :=
    Prod.ext (Prod.ext rfl (funext fun _ => smul_add ..)) (funext fun i => funext fun j => by
      simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply, topHess, neg_add, smul_add])
  map_smul' t x :=
    Prod.ext (Prod.ext rfl (funext fun _ => smul_comm ..)) (funext fun i => funext fun j => by
      simp only [Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, topHess, RingHom.id_apply,
        ← smul_neg]
      rw [smul_comm])

private lemma carrier_pack (ξ : X) (A : E × E) (θ : ℝ) :
    carrier ξ A θ = pack ξ (wavelet A θ, wavelet A (θ+π/2)) := rfl

lemma carrier_smul (ξ : X) (A : E × E) (θ t : ℝ) :
    carrier ξ (t • A) θ = t • carrier ξ A θ := by
  rw [carrier_pack,carrier_pack,wavelet_smul,wavelet_smul,← Prod.smul_mk,map_smul]

lemma carrier_zero (ξ : X) (θ : ℝ) : carrier (E := E) ξ 0 θ = 0 := by
  rw [carrier_pack,wavelet_zero,wavelet_zero,Prod.mk_zero_zero,map_zero]

lemma carrier_shift (ξ : X) (A : E × E) (θ φ : ℝ) :
    carrier ξ A (θ+φ) = wavelet (carrier ξ A θ, carrier ξ A (θ+π/2)) φ := by
  simp only [carrier_pack]
  rw [add_right_comm θ φ, wavelet_shift A θ φ, wavelet_shift A (θ+π/2) φ]
  simp only [wavelet, ← map_add, ← map_smul, Prod.smul_mk, Prod.mk_add_mk]

lemma carrier_pi (ξ : X) (A : E × E) (θ : ℝ) :
    carrier ξ A (θ+π) = -carrier ξ A θ := by simp [carrier_shift ξ A θ π, wavelet]

section
variable {P I : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] [Fintype I] [DecidableEq I]
variable (F : QForm P I) (b : P × (I → ℝ)) (j : Jet1 X) (ρ : ℝ)

lemma lead_wavelet (v w : Jet2 (I → ℝ)) (φ : ℝ) :
    lead F b j ρ (wavelet (v,w) φ) =
      wavelet (lead F b j ρ v, lead F b j ρ w) φ := by
  simp only [lead,wavelet,← map_smul,← map_add,Prod.smul_mk,Prod.mk_add_mk,smul_zero,add_zero]

lemma lead_zero : lead F b j ρ 0 = 0 := by rw [lead,Prod.mk_zero_zero,map_zero]

end

/-! ## Flat outer amplitudes absorb panning at another speed -/

variable {F G : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]
variable {b : Budget} {f : Hy (E → F)} {g : Hy (F → G)} {x : Hy E} {A p : Hy ℝ}

private lemma compose_fast (hp : Ev (p ≠ 0)) (hl : p ≲[b] 1)
    (hf : SmoothJetAt b p⁻¹ f x)
    (hg : ∀ n : ℕ, SmoothJetAt b (A * p^n) g (f x)) :
    SmoothJetAt b A (fun y => g (f y)) x := by
  constructor
  · intro n
    have h := hf.jet n
    have k := (hg n).jet n
    refine JetAt.of_bound (B := n.factorial * jnorm n g (f x) * max 1 (jnorm n f x) ^ n)
      ?_ ?_
    · have r : max 1 (jnorm n f x) ≲[b] p⁻¹ := .max (by ugrow [hp,hl]) h.bound
      have e : Ev ((p⁻¹)^n = (p^n)⁻¹) := .of_forall (inv_pow ..)
      ugrow [r.pow n,e,k.bound]
    · filter_upwards [h.cd,k.cd] with i h k
      exact ⟨k.fun_comp x h, jnorm_comp k h⟩
  · intro _
    filter_upwards [hf.sm,(hg 0).sm] with i h k
    exact k.fun_comp x h

lemma compose_rapid (hp : Ev (p ≠ 0)) (hl : p ≲[b] 1)
    (hf : SmoothJetAt b p⁻¹ (fun y => f y - f x) x)
    (hg : ∀ n : ℕ, SmoothJetAt b (A * p^n) g (f x)) :
    SmoothJetAt b A (fun y => g (f y)) x := by
  refine (compose_fast hp hl hf (g := fun z => g (f x + z)) (A := A) ?_).congr ?_
  · intro n
    exact JAt.comp_add_left _ ((hg n).congr_point (.of_forall (by intro; simp)))
  · exact .of_forall (.of_forall fun y => by dsimp only; rw [add_sub_cancel])

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Laser.Focus
