module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Solve.Principal
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Root.HalfRootDefs
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Root -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Tay.TaylorAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Tay.TaylorSym -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.TaylorField -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.DSS.FirstLPLinear -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Mat.FirstMatEntry -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.DSS.Core -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.DSS.Regularity -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcHigher -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcParts -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoTensorCore -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoLorentzTopology -- internal
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcFastAdditive

/-!
# Principal and pole

Staff convention on *all* 4×4 matrices. Transfer identities from `Tay`
and the pole factorization of `Root`, both in the real module convention;
convert to complex 16×16 matrix notation as needed by the symbolic calculus.
Includes `first_coeff_core` (formal symmetry) and `L_eq_op` (write reduced
linearization as a sum of three left quantizations).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Solve

set_option autoImplicit false
open scoped Accelerate FastAdditive
noncomputable section

open scoped Est

-- begin internal
-- Operator norm locally for the normed algebra instance.

open scoped Matrix.Norms.Operator in
lemma deriv_mul {f g : ℝ → Staff} {f' g' : Staff}
    (hf : HasDerivAt f f' 0) (hg : HasDerivAt g g' 0) :
    HasDerivAt (fun t => f t * g t) (f' * g 0 + f 0 * g') 0 :=
  hf.mul hg

-- end internal

open scoped Matrix.Norms.Elementwise
open Tay

variable (g h : Mat 4) (ξ η : X 4)

/-- Smooth numerator of the inverse (denominator is the cone quadratic). -/
@[expose]
public def pole (g : Mat 4) (ξ : X 4) : Staff :=
  Matrix.of fun i j =>
    (Root.res g ξ (fun a b => if (a, b) = j then 1 else 0) i.1 i.2 : ℝ)

public theorem principal_homo (t : ℝ) : principal g (t • ξ) = t^2 • principal g ξ := /-impl-/ by
  simp only [principal, Pi.smul_apply, smul_eq_mul, smul_neg, Finset.smul_sum, smul_smul]
  simp only [show ∀ a b, t*a*(t*b) = t^2*(a*b) from by intros; ring]

public theorem pole_homo {t : ℝ} (h : t ≠ 0) : pole g (t • ξ) = pole g ξ := /-impl-/ by
  unfold pole
  rw [Root.res_spec.homo _ _ h]

public theorem principal_real (i j : IX) :
    star (principal g ξ i j) = principal g ξ i j := /-impl-/ by
  simp [principal, row, Matrix.sum_apply]

variable {g h}

-- begin internal

open Filter Topology
open Tay.Component

/-- Staff assembly map. -/
def bundle : (IX → Mat 4) →L[ℝ] Staff :=
  LinearMap.toContinuousLinearMap
   { toFun := fun F => Matrix.of fun i j => F j i.1 i.2
     map_add' := fun F G => by ext; simp
     map_smul' := fun c F => by ext; simp }

lemma bundle_app (F) (i j) : bundle F i j = F j i.1 i.2 := rfl

lemma principal_bundle (hg : (met (base g)).det ≠ 0) :
    principal g ξ = bundle (fun j => lsym g ξ (unit j)) := by
  ext i j
  rw [bundle_app, ← neg_neg (lsym g ξ (unit j)), ← lin_base_acc hg, lin,
    Fintype.sum_prod_type, sum_dr]
  simp [principal, row, acc, unit, Matrix.sum_apply, Finset.sum_apply, cx_real]

lemma pole_bundle (g : Mat 4) : pole g ξ = bundle (fun j => Root.res g ξ (unit j)) := rfl

lemma bundle_mulVec {F : Mat 4 → Mat 4} (hF : Linear ℝ F) (v : Mat 4) (i : IX) :
    (bundle (fun j => F (unit j))).mulVec (fun j => v j.1 j.2) i = F v i.1 i.2 := by
  rw [expand_unit hF v i]
  simp [Matrix.mulVec, dotProduct, bundle_app, mul_comm]

lemma resLinear : Linear ℝ (Root.res g ξ) :=
  ⟨Root.res_spec.add _ _, Root.res_spec.smul _ _⟩

-- end internal

public theorem principal_mulVec_real (hg : Temporal g) (v : Mat 4) (i : IX) :
    (principal g ξ).mulVec (fun j => v j.1 j.2) i = (lsym g ξ v i.1 i.2 : ℝ) := /-impl-/ by
  rw [principal_bundle ξ (det_base hg.lorentz.isMetric)]
  exact bundle_mulVec (lsym_linear _ _) _ _

public theorem pole_mulVec_real (_hg : Temporal g) (_hn : ξ ≠ 0) (v : Mat 4) (i : IX) :
    (pole g ξ).mulVec (fun j => v j.1 j.2) i = (Root.res g ξ v i.1 i.2 : ℝ) := /-impl-/ by
  rw [pole_bundle]
  exact bundle_mulVec (resLinear _) _ _

-- begin internal

def cols (g : Mat 4) (ξ : X 4) (j : IX) := lsym g ξ (unit j)

lemma cols_smooth (hg : Temporal g) :
    CAt ⊤ (Function.uncurry cols) (g, ξ) :=
  contDiffAt_pi.mpr fun j => (lsym_smooth (det_base hg.lorentz.isMetric) ξ (unit j)).chain
    (x := (g, ξ)) (f := fun y => (y.1, y.2, unit j)) (by est)

lemma cols_ev (hg : Temporal g) :
    ∀ᶠ a in 𝓝 g, ∀ ξ, principal a ξ = bundle (cols a ξ) := by
  have hc : ContinuousAt base g :=
    ((base_linear (R := ℝ)).mk' _).toContinuousLinearMap.continuous.continuousAt
  filter_upwards [hc.eventually (det_open (det_base hg.lorentz.isMetric))] with a ha ξ
  exact principal_bundle ξ ha

-- end internal

public theorem principal_smooth (hg : Temporal g) :
    CAt ⊤ (Function.uncurry principal) (g, ξ) := /-impl-/ by
  apply ((cols_smooth ξ hg).clm bundle).congr
  exact (continuous_fst.continuousAt.eventually (cols_ev hg)).mono fun _ h => h _

public theorem pole_smooth (hg : Temporal g) (hn : ξ ≠ 0) :
    CAt ⊤ (Function.uncurry pole) (g, ξ) := /-impl-/ by
  have h : CAt ⊤ (fun x => fun j => Root.res x.1 x.2 (unit j)) (g, ξ) :=
    contDiffAt_pi.mpr fun j => (Root.res_spec.smooth (unit j) hg hn).chain
      (x := (g, ξ)) (f := fun y => (y.1, y.2, unit j)) (by est)
  exact h.clm bundle

public theorem principal_commutes (hg : Temporal g) : Commutes (principal g ξ) := /-impl-/ by
  rw [principal_bundle ξ (det_base hg.lorentz.isMetric)]
  intro i j
  have e : unit j.swap = (2 : ℝ) • sym (unit j) - unit j := by
    funext a b
    have h : unit j.swap a b = unit j b a := by cases j; simp [unit, and_comm]
    rw [h]
    simp only [sym, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    ring
  have s : lsym g ξ (sym (unit j)) = sym (lsym g ξ (unit j)) := by
    rw [lsym, ← symj_expo, lin_symj, lsym, sym_linear.map_neg]
  rw [bundle_app, bundle_app, e, (lsym_linear _ _).map_sub, (lsym_linear _ _).map_smul, s]
  congr 1
  simp only [sym, Prod.fst_swap, Prod.snd_swap, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  ring

public theorem principal_star (hg : Temporal g) :
    star (principal g ξ) = principal g ξ := /-impl-/ by
  ext i j
  rw [Matrix.star_apply, principal_real, principal_bundle ξ (det_base hg.lorentz.isMetric),
      bundle_app, bundle_app, ← dot_unit j (lsym g ξ _), dot_lsym hg.lorentz.isMetric, dot_unit]

-- begin internal

lemma temporal_line (hg : Temporal g) (hh : h.Symm) :
    ∀ᶠ t : ℝ in 𝓝 0, Temporal (g+t • h) := by
  have ht : Tendsto (fun t : ℝ => g+t • h) (𝓝 0) (𝓝 g) := by
    simpa [ContinuousAt] using (show ContinuousAt (fun t : ℝ => g+t • h) 0 from by fun_prop)
  filter_upwards [ht.eventually hg.eventually] with t ht
  exact ht (hg.lorentz.isMetric.symm.add (hh.smul t))

lemma bundle_product {F G : Mat 4 → Mat 4} (hF : Linear ℝ F)
    {r : ℝ} (h : ∀ x, F (G x) = r • x) :
    bundle (fun j => F (unit j)) * bundle (fun j => G (unit j)) = r • 1 := by
  ext i j
  rw [Matrix.mul_apply]
  change (bundle _).mulVec (fun k => (G (unit j) k.1 k.2 : ℝ)) i = _
  rw [bundle_mulVec hF (G _), h]
  simp [Matrix.one_apply, unit, apply_ite Complex.ofReal]

-- end internal

public theorem principal_pole (hg : Temporal g) (hn : ξ ≠ 0) :
    principal g ξ * pole g ξ = Root.q g ξ • 1 ∧
    pole g ξ * principal g ξ = Root.q g ξ • 1 := /-impl-/ by
  rw [principal_bundle ξ (det_base hg.lorentz.isMetric), pole_bundle]
  exact ⟨bundle_product (lsym_linear _ _) (Root.res_spec.right hg hn),
    bundle_product (resLinear _) (Root.res_spec.left hg hn)⟩

public theorem principal_pole_variation (hg : Temporal g) (hn : ξ ≠ 0) (hh : h.Symm) :
    let dl := fderiv ℝ (Function.uncurry principal) (g, ξ) (h, η)
    let dp := fderiv ℝ (Function.uncurry pole) (g, ξ) (h, η)
    let dq := fderiv ℝ (Function.uncurry Root.q) (g, ξ) (h, η)
    dl * pole g ξ + principal g ξ * dp = dq • 1 ∧
    pole g ξ * dl + dp * principal g ξ = dq • 1 := /-impl-/ by
  have s : CAt ⊤ (Function.uncurry Root.q) (g, ξ) := by
    unfold Function.uncurry Root.q; est; exact hg.lorentz.isMetric.det
  have d := der_line ((principal_smooth ξ hg).diff le_top) (h, η)
  have p := der_line ((pole_smooth ξ hg hn).diff le_top) (h, η)
  have q := (der_line (s.diff le_top) (h, η)).smul_const (1 : Staff)
  have n : ∀ᶠ t : ℝ in 𝓝 0, ξ+t • η ≠ 0 :=
    (show ContinuousAt (fun t : ℝ => ξ+t • η) 0 from by fun_prop).eventually_ne (by simpa)
  constructor
  · have e := deriv_mul d p
    rw [zero_smul, add_zero] at e
    refine e.unique (q.congr_of_eventuallyEq ?_)
    filter_upwards [temporal_line hg hh, n] with t ht nt using (principal_pole _ ht nt).1
  · rw [add_comm]
    have e := deriv_mul p d
    rw [zero_smul, add_zero] at e
    refine e.unique (q.congr_of_eventuallyEq ?_)
    filter_upwards [temporal_line hg hh, n] with t ht nt using (principal_pole _ ht nt).2

-- begin internal

/-! ## First order coefficient -/

lemma pd_der (hg : Temporal g) (i : Fin 4) (k : Mat 4) :
    pd i (fun ζ => fderiv ℝ (fun a => principal a ζ) g k) ξ =
    bundle (fun j => pd i (fun ζ => fderiv ℝ (fun a => lsym a ζ (unit j)) g k) ξ) := by
  let C := fun ζ => fderiv ℝ (fun a => cols a ζ) g k
  have d ζ : DifferentiableAt ℝ (fun a => cols a ζ) g :=
    (cols_smooth ζ hg).left.diff le_top
  have e (ζ) : fderiv ℝ (fun a => principal a ζ) g k = bundle (C ζ) := by
    have ev : (fun a => principal a ζ) =ᶠ[𝓝 g] bundle ∘ (fun a => cols a ζ) :=
      (cols_ev hg).mono fun _ h => h ζ
    have h := (bundle.hasFDerivAt.comp g (d ζ).hasFDerivAt).congr_of_eventuallyEq ev
    exact DFunLike.congr_fun h.fderiv k
  have ec (ζ) (j) : fderiv ℝ (fun a => lsym a ζ (unit j)) g k = C ζ j := by
    change fderiv ℝ (fun a => cols a ζ j) g k = _
    rw [fderiv_apply (d ζ)]
    rfl
  have df : DifferentiableAt ℝ C ξ :=
    (((cols_smooth ξ hg).fderiv_fst le_top).right.diff le_rfl).clm_apply (differentiableAt_const _)
  simp only [e, ec, pd_apply _ df]
  exact pd_clm _ bundle df

lemma first_eq (G : Jt ℝ) :
    ∑ i, ξ i • row (d G) (.one i) = bundle (fun j => dE G (vel ξ (unit j))) := by
  ext i j
  rw [bundle_app, dE, Fintype.sum_prod_type, sum_dr]
  simp [row, vel, unit, Matrix.sum_apply, Finset.sum_apply, cx_real]

-- end internal

/-- Formal subprincipal symmetry of the Einstein part, differentiated
version convenient for D11. -/
public theorem first_coeff_core (G : Jt ℝ) (hg : Temporal (mat G .val)) :
    let k := ∑ i, ξ i • row (d G) (.one i)
    k + star k = -∑ i, pd i (fun ζ : X 4 =>
      fderiv ℝ (fun g => principal g ζ) (mat G .val) (mat G (.one i))) ξ := /-impl-/ by
  have e : met G = mat G .val := by rw [met_eq, sym_eq hg.lorentz.isMetric.symm]
  have hd : (met G).det ≠ 0 := by rw [e]; exact hg.lorentz.isMetric.det
  dsimp only
  rw [first_eq]
  simp_rw [pd_der ξ hg, ← map_sum]
  ext i j
  have m := subprincipal hd ξ (unit i) (unit j)
  rw [dot_unit, dot_unit, dot_unit, e] at m
  rw [Matrix.add_apply, Matrix.star_apply, Matrix.neg_apply, bundle_app, bundle_app,
    bundle_app, Finset.sum_apply]
  simpa only [Complex.ofReal_add, Complex.ofReal_neg, Complex.star_def, Complex.conj_ofReal] using
    congrArg Complex.ofReal m

/-- Zeroth-order symbol. -/
@[expose]
public def leftZero (b g : Met) (z : Loc) : Staff :=
  row (l (atx b z.1) (atx g z.1)) .val

-- begin internal

/-! ## Identification as left-quantized symbol -/

def co (b g : Met) (x : X 4) (i : IX) (m : ℕ) (s : Slot) : ℝ :=
  if deg s = m then l (atx b x) (atx g x) s i.1 i.2 else 0

def fullSym (c : Slot → ℝ) (ξ : X 4) (j : IX) : ℂ :=
  ∑ d : Dr, Complex.I ^ d.word.length * ((d.word.map ξ).prod * (c (d, j) : ℂ))

lemma symTwo (b g : Met) (x : X 4) (hg : Temporal (g x)) (i : IX)
    (ξ : X 4) (j : IX) :
    principal (g x) ξ i j = fullSym (co b g x i 2) ξ j := by
  have hm := hg.lorentz.isMetric
  have t : ∀ p q, l (atx b x) (atx g x) (.two p q, j) = l 0 (base (g x)) (.two p q, j) := by
    intro p q; rw [l_top (atx_nondeg hm) _ (by rfl), atx_met hm.symm]
  simp [principal, fullSym, sum_dr, co, deg, Dr.word, row, t, Matrix.sum_apply,
    ← Finset.sum_neg_distrib]

lemma symOne (b g : Met) (x : X 4) (i : IX) (ξ : X 4) (j : IX) :
    leftSub b g (x, ξ) i j = fullSym (co b g x i 1) ξ j := by
  simp [leftSub, fullSym, sum_dr, co, deg, Dr.word, row, Matrix.sum_apply, Finset.mul_sum]

lemma symZero (b g : Met) (x : X 4) (i : IX) (ξ : X 4) (j : IX) :
    leftZero b g (x, ξ) i j = fullSym (co b g x i 0) ξ j := by
  simp [leftZero, fullSym, sum_dr, co, deg, Dr.word, row]

lemma evalOp {k : ℕ} {f : Met} (hf : DSS.Has k 20 f) {x : X 4} (hx : x ≠ 0)
    (p q : Fin 4) (A : Loc → Staff) (c : Slot → ℝ)
    (h : ∀ ξ j, A (x, ξ) (p, q) j = fullSym c ξ j) :
    op A f x p q = ∑ s, c s * atx f x s := by
  have r : CAt 2 f x := hf.cOn (n := 2) (by norm_num) _ hx
  rw [Fintype.sum_prod_type, Finset.sum_comm, op]
  refine Finset.sum_congr rfl fun j _ => ?_
  let pj := Mat.getCLM j
  change DSS.op _ (fun y => pj (f y)) x = _
  rw [DSS.op_diffpoly Dr.word (fun d => c (d, j)) _ (hf.clm pj) hx]
  · refine Finset.sum_congr rfl fun d _ => ?_
    rw [pds_clm pj _ (r.lower (len_word d))]; rfl
  · intro ξ; exact (h ξ j).trans (Finset.sum_congr rfl fun d _ => by ring)
  · intro d; cases d <;> norm_num [DSS.Ready, Dr.word]

-- end internal

public theorem L_eq_op {k : ℕ} {b g f : Met}
    (hg : ∀ x, x ≠ 0 → Temporal (g x)) (hf : Gear.Has k 20 f) :
    Tay.L b g f = op (fun z => principal (g z.1) z.2) f
      + op (leftSub b g) f + op (leftZero b g) f := /-impl-/ by
  funext x p q
  simp only [Pi.add_apply, Tay.L]
  by_cases hx : x = 0
  · subst x
    rw [atx_origin f, hf.1, base_linear.map_zero, (lin_linear _ _).map_zero]
    simp [op, DSS.op_zero]
  · have d : DSS.Has k 20 f := hf.2
    rw [evalOp d hx p q (fun z => principal (g z.1) z.2) _ (symTwo b g x (hg x hx) _),
      evalOp d hx p q (leftSub b g) _ (symOne b g x _),
      evalOp d hx p q (leftZero b g) _ (symZero b g x _),
      ← Finset.sum_add_distrib, ← Finset.sum_add_distrib,
      lin, Finset.sum_apply, Finset.sum_apply]
    refine Finset.sum_congr rfl ?_
    rintro ⟨_|_|_, i⟩ _ <;> simp [co, deg, Dr.word, cx_real, mul_comm]

end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Solve
