module

public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.AP.Bundle.Exterior
public import OAI.MathematicalPhysics.VacuumCollapse.VIPulseAPSystemSmooth
import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.AP.GradeTurnSmooth
import Mathlib.Analysis.SpecialFunctions.Pow.Complex
import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.AP.CR
import all Mathlib.Basic.Complex.Basic

/-!
# Spin matrix algebra, smooth operations

The spin lift, Weyl contraction, gauge action (see
`W.curvature_transform` and `Weight.twist_weyl`). And
`ap_reg` rules for the seam, with statement shorthand `breg`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.AP.Bundle

set_option autoImplicit false

@[expose] public section
noncomputable section

open scoped CR Reg

open Filter
open Complex (I)
open scoped ComplexConjugate ContDiff Topology SmoothBranching.FastInstances SmoothBranching.FastInstances.Normed

/-! ## Two-by-two matrix notation

Concrete 2-by-2 complex matrices for Lorentz/spinor calculations.
We use four coordinates and just supply the needed operations;
this simplifies componentwise polynomial identities throughout.
-/

/-- Two-by-two complex matrices, in coordinates (no summations). -/
def M2 := (ℂ × ℂ) × (ℂ × ℂ)

def mat (a b c d : ℂ) : M2 := ((a, b), (c, d))

namespace M2

instance : NormedAddCommGroup M2 := inferInstanceAs (NormedAddCommGroup ((ℂ × ℂ) × (ℂ × ℂ)))
instance : NormedSpace ℝ M2 := inferInstanceAs (NormedSpace ℝ ((ℂ × ℂ) × (ℂ × ℂ)))
instance : FiniteDimensional ℝ M2 := inferInstanceAs (FiniteDimensional ℝ ((ℂ × ℂ) × (ℂ × ℂ)))
instance : NormedSpace ℂ M2 := inferInstanceAs (NormedSpace ℂ ((ℂ × ℂ) × (ℂ × ℂ)))

variable (x y z : M2)

abbrev a := x.1.1
abbrev b := x.1.2
abbrev c := x.2.1
abbrev d := x.2.2

def tr := x.a + x.d
def det := x.a * x.d - x.b * x.c
def adj := mat x.d (-x.b) (-x.c) x.a
def tp := mat x.a x.c x.b x.d
def cj := mat (conj x.a) (conj x.b) (conj x.c) (conj x.d)
def star := x.cj.tp

instance : One M2 := ⟨mat 1 0 0 1⟩

instance : Mul M2 := ⟨fun x y =>
  mat (x.a * y.a + x.b * y.c) (x.a * y.b + x.b * y.d)
      (x.c * y.a + x.d * y.c) (x.c * y.b + x.d * y.d)⟩

instance : Ring M2 where
  mul_assoc x y z := by apring
  one_mul x := by apring
  mul_one x := by apring
  zero_mul x := by apring
  mul_zero x := by apring
  left_distrib x y z := by apring
  right_distrib x y z := by apring

lemma det_mul : (x * y).det = x.det * y.det := by apring
lemma tr_comm : (x * y).tr = (y * x).tr := by apring
lemma adj_left : x.adj * x = x.det • 1 := by apring
lemma adj_right : x * x.adj = x.det • 1 := by apring

instance : Algebra ℝ M2 := Algebra.ofModule (by intros; apring) (by intros; apring)

lemma tp_mul : (x * y).tp = y.tp * x.tp := by apring
lemma cj_mul : (x * y).cj = x.cj * y.cj := by apring
lemma cj_add : (x + y).cj = x.cj + y.cj := by apring
lemma cj_sub : (x - y).cj = x.cj - y.cj := by apring
lemma cj_cj : x.cj.cj = x := by apring
lemma cj_star : x.star.cj = x.cj.star := rfl
lemma star_mul : (x * y).star = y.star * x.star := by apring
lemma star_add : (x + y).star = x.star + y.star := by apring
lemma star_sub : (x - y).star = x.star - y.star := by apring
lemma star_neg : (-x).star = -x.star := by apring
lemma star_star : x.star.star = x := cj_cj x
lemma star_det : x.star.det = conj x.det := by apring
lemma cj_det : x.cj.det = conj x.det := by apring

variable {x y z}

lemma adj_left_one (h : x.det = 1) : x.adj * x = 1 := by rw [adj_left, h, one_smul]
lemma adj_right_one (h : x.det = 1) : x * x.adj = 1 := by rw [adj_right, h, one_smul]
lemma adj_left_cancel (h : x.det = 1) (y) : x.adj * (x * y) = y := by
  rw [← mul_assoc, adj_left_one h, one_mul]

def mulL : M2 →L[ℝ] M2 →L[ℝ] M2 :=
  LinearMap.toContinuousLinearMap
    (LinearMap.toContinuousLinearMap.toLinearMap.comp (LinearMap.mul ℝ M2))

def adjL : M2 →L[ℝ] M2 := fdCLM adj (by intros; apring) (by intros; apring)
def tpL : M2 →L[ℝ] M2 := fdCLM tp (fun _ _ => rfl) (fun _ _ => rfl)
def cjL : M2 →L[ℝ] M2 := fdCLM cj cj_add (by intros; apring)
def starL : M2 →L[ℝ] M2 := fdCLM star star_add (by intros; apring)

def aL : M2 →L[ℝ] ℂ := fdCLM a (fun _ _ => rfl) (fun _ _ => rfl)
def bL : M2 →L[ℝ] ℂ := fdCLM b (fun _ _ => rfl) (fun _ _ => rfl)
def cL : M2 →L[ℝ] ℂ := fdCLM c (fun _ _ => rfl) (fun _ _ => rfl)
def dL : M2 →L[ℝ] ℂ := fdCLM d (fun _ _ => rfl) (fun _ _ => rfl)

/-- Pack component linear maps into a matrix-valued linear map. -/
def packL {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (a b c d : E →L[ℝ] ℂ) : E →L[ℝ] M2 :=
  (a.prod b).prod (c.prod d)

end M2

/-! ## Weyl spinor algebra

Encode the Weyl spinor as its five complex components in a dyad,
or as a contraction with a matrix in two slots. A frame change
in SL(2,ℂ) acts on the four slots by the inverse; here `W.pull`
takes that inverse directly. `W.curvature` evaluates the
corresponding sl(2,ℂ)-valued 2-form on two solder arguments.
-/

abbrev W := Fin 5 → ℂ

namespace W

/-- Antisymmetric spin matrix. -/
def J := mat 0 (-1) 1 0

variable (f g : W) (x y : M2)

/-- Contract two slots. -/
def contract : M2 :=
  let a := f 0 * x.a + f 1 * (x.b + x.c) + f 2 * x.d
  let b := f 1 * x.a + f 2 * (x.b + x.c) + f 3 * x.d
  let c := f 2 * x.a + f 3 * (x.b + x.c) + f 4 * x.d
  mat a b b c

/-- Curvature bivector argument. -/
def biv : M2 := (1 / 2 : ℝ) • (y * J * x.tp - x * J * y.tp)

def curvature : M2 := J * contract f (biv x y)

/-- Read five components of a contraction map. -/
def read (L : M2 → M2) : W :=
  let x := L (mat 1 0 0 0)
  let y := L (mat 0 0 0 1)
  ![x.a, x.b, x.d, y.b, y.d]

/-- Read five components after acting on each of the four indices.
With different arguments this doesn't encode the full (non-symmetric)
tensor; we use that extension only to separate slot variations. -/
def slots (a b c d : M2) (f : W) : W :=
  read (fun z => a.tp * contract f (c * z * d.tp) * b)

def pull (h : M2) (f : W) : W := slots h h h h f

def bar (f : W) : W := fun j => conj (f j)

lemma read_contract : read (contract f) = f := by apring

lemma contract_pull (h : M2) :
    contract (pull h f) x = h.tp * contract f (h * x * h.tp) * h := by apring

lemma pull_mul : pull (x * y) f = pull y (pull x f) := by
  rw [← read_contract (pull (x * y) f), ← read_contract (pull y (pull x f))]
  apply congrArg read
  funext z
  simp only [contract_pull, M2.tp_mul, mul_assoc]

lemma add_contract : contract (f + g) x = contract f x + contract g x := by apring
lemma smul_contract (r : ℝ) : contract (r • f) x = r • contract f x := by apring

lemma pull_add : pull x (f + g) = pull x f + pull x g := by
  unfold pull slots
  simp only [add_contract, mul_add, add_mul]
  funext i; fin_cases i <;> rfl

lemma pull_smul (r : ℝ) : pull x (r • f) = r • pull x f := by
  unfold pull slots
  simp only [smul_contract, mul_smul_comm, smul_mul_assoc]
  funext i; fin_cases i <;> rfl

lemma curvature_bar : curvature (bar f) x.cj y.cj = (curvature f x y).cj := by apring

lemma biv_transform (h : M2) (hd : h.det = 1) :
    biv (h * x * h.star) (h * y * h.star) = h * biv x y * h.tp := by
  have hJ : h.star * J * h.star.tp = J := by apring [hd]
  unfold biv
  simp only [M2.tp_mul, mul_smul_comm, mul_sub, smul_mul_assoc, sub_mul]
  simp only [mul_assoc]
  simp only [← mul_assoc h.star J, ← mul_assoc (h.star * J), hJ]

lemma biv_neg : biv (-x) (-y) = biv x y := by apring

/-- Curvature transforms by conjugation when the coframe and Weyl
spinor are changed together. -/
lemma curvature_transform (h : M2) (hd : h.det = 1) :
    curvature (pull h.adj f) (-(h * x * h.star)) (-(h * y * h.star)) =
      h * curvature f x y * h.adj := by
  have hJ : J * h.adj.tp = h * J := by apring
  have ht : h.tp * h.adj.tp = 1 := by apring [hd]
  unfold curvature
  rw [biv_neg, biv_transform x y h hd, contract_pull]
  simp only [mul_assoc]
  rw [M2.adj_left_cancel hd, ht, mul_one, ← mul_assoc J, hJ, mul_assoc]

end W

/-! ## Covariance under spin-frame rotations -/

namespace Weight

/-- Matrix weight: conjugation by the diagonal spin lift. Same
formula for Lie algebra and Hermitian representation. The argument
`r` is the rotation phase, e.g. `rot c`. -/
def act (r : ℂ) (x : M2) : M2 :=
  mat x.a (r * x.b) (conj r * x.c) x.d

/-- Twisted action, for gauges following a conjugation. -/
def twist (r : ℂ) (x : M2) : M2 :=
  mat (r * x.a) x.b x.c (conj r * x.d)

/-- Action on Weyl spinors. -/
def weyl (r : ℂ) (f : W) : W :=
  ![conj r ^ 2 * f 0, conj r * f 1, f 2, r * f 3, r ^ 2 * f 4]

/-- Infinitesimal diagonal lift corresponding to a complex
rescaling at the identity. -/
def vert (c : ℂ) : M2 := mat (I * c.im) 0 0 (-(I * c.im))

def actL (r : ℂ) : M2 →L[ℝ] M2 := fdCLM (act r) (by intros; apring) (by intros; apring)
def twistL (r : ℂ) : M2 →L[ℝ] M2 := fdCLM (twist r) (by intros; apring) (by intros; apring)
def weylL (r : ℂ) : W →L[ℝ] W := fdCLM (weyl r) (by intros; apring) (by intros; apring)

variable (r : ℂ) (x y : M2)

lemma twist_adj : (twist r x).adj = twist (conj r) x.adj := by apring
lemma twist_star : (twist r x).star = twist (conj r) x.star := by apring
lemma act_cj : (act r x).cj = act (conj r) x.cj := by apring

variable {r} (hr : r * conj r = 1)
include hr

lemma twist_act :
    twist r x * act (conj r) y = twist r (x * y) := by apring [hr]

lemma twist_twist :
    twist r x * twist (conj r) y = act r (x * y) := by apring [hr]

lemma twist_conj_star :
    twist r x * (act r y).cj * (twist r x).star = act r (x * y.cj * x.star) := by
  rw [act_cj, twist_act _ _ hr, twist_star, twist_twist _ _ hr]

lemma twist_weyl (f : W) :
    W.pull (twist r x).adj (W.bar (weyl r f)) =
      weyl r (W.pull x.adj (W.bar f)) := by
  -- Factor using the diagonal spin lift of r.
  obtain ⟨z, rfl⟩ : ∃ z : ℂ, z ^ 2 = r := ⟨_, Complex.cpow_nat_inv_pow _ (by decide)⟩
  have hu : z * conj z = 1 := by
    rw [map_pow, ← mul_pow, Complex.mul_conj] at hr
    rw [Complex.mul_conj]
    have hs : Complex.normSq z ^ 2 = 1 := by exact_mod_cast hr
    exact_mod_cast (sq_eq_one_iff.mp hs).resolve_right
      (ne_of_gt (lt_of_lt_of_le (by norm_num) (Complex.normSq_nonneg _)))
  have lift (u : ℂ) (h : u * conj u = 1) (f : W) :
      weyl (u ^ 2) f = W.pull (mat (conj u) 0 0 u) f := by apring [h]
  have b : W.bar (weyl (z ^ 2) f) = weyl (conj z ^ 2) (W.bar f) := by apring
  rw [b, lift z hu, lift (conj z) (by apring [hu]), ← W.pull_mul, ← W.pull_mul]
  exact congrArg (fun t => W.pull t _) (by apring [hu])

lemma weyl_apply (f : W) (j : Fin 5) : weyl r f j = r ^ ((j.val : ℤ) - 2) * f j := by
  have hinv : r⁻¹ = conj r := (eq_inv_of_mul_eq_one_right hr).symm
  fin_cases j
  · change conj r ^ 2 * f 0 = r ^ (-(2 : ℤ)) * f 0
    rw [zpow_neg, zpow_ofNat, ← inv_pow, hinv]
  · change conj r * f 1 = r ^ (-(1 : ℤ)) * f 1
    rw [zpow_neg, zpow_one, hinv]
  · change f 2 = r ^ (0 : ℤ) * f 2
    rw [zpow_zero, one_mul]
  · change r * f 3 = r ^ (1 : ℤ) * f 3
    rw [zpow_one]
  · change r ^ 2 * f 4 = r ^ (2 : ℤ) * f 4
    rw [zpow_ofNat]

omit hr

lemma twist_vert (c : ℂ) :
    vert c * x - x * (vert c).cj =
      mat ((c - conj c) * x.a) 0 0 (-(c - conj c) * x.d) := by apring

end Weight

/-! ## Smoothness for spin matrix operations -/

meta section
open Lean

/--
Shorthand for stating an `ap_reg` `ContDiffAt` rule.
The proof can begin by introducing in order:
source space, two instances, order, point, input functions,
regularity hypotheses, and (if present) the condition.
-/
scoped syntax "breg " ident " [" term,+ "] " ": " term (" if " term)? " := " term : command

macro_rules
| `(breg $tag [$types,*] : $op $[if $pred]? := $proof) => do
  let ts := types.getElems
  let fs ← (Array.range ts.size).mapM fun i => do
    let name ← MonadQuotation.addMacroScope (.mkSimple ("f" ++ toString i))
    return mkIdent name
  let bs ← (fs.zip ts).mapM fun (f, t) =>
    `(bracketedBinder| {$f:ident : E → $t})
  let fx ← fs.mapM fun f => `($f x)
  let fy ← fs.mapM fun f => `($f y)
  let conclusion ← `(ContDiffAt ℝ k (fun y => $op $fy*) x)
  let conclusion ← if let some P := pred then `($P $fx* → $conclusion) else pure conclusion
  let body ← fs.foldrM (fun f b => `(ContDiffAt ℝ k $f x → $b)) conclusion
  `(@[ap_reg] lemma $tag :
    ∀ {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
      {k : ℕ∞ω} {x : E} $bs:bracketedBinder*, $body := $proof)

end

namespace M2

breg cd_mat [ℂ, ℂ, ℂ, ℂ] : mat := by
  intro E _ _ k x f g h j hf hg hh hj
  exact (hf.prodMk hg).prodMk (hh.prodMk hj)

breg cd_a [M2] : M2.a := fun h => aL.contDiff.contDiffAt.comp _ h
breg cd_b [M2] : M2.b := fun h => bL.contDiff.contDiffAt.comp _ h
breg cd_c [M2] : M2.c := fun h => cL.contDiff.contDiffAt.comp _ h
breg cd_d [M2] : M2.d := fun h => dL.contDiff.contDiffAt.comp _ h
breg cd_tp [M2] : M2.tp := fun h => tpL.contDiff.contDiffAt.comp _ h
breg cd_cj [M2] : M2.cj := fun h => cjL.contDiff.contDiffAt.comp _ h
breg cd_adj [M2] : M2.adj := fun h => adjL.contDiff.contDiffAt.comp _ h
breg cd_star [M2] : M2.star := fun h => starL.contDiff.contDiffAt.comp _ h

breg cd_mul [M2, M2] : (· * ·) := by
  intro _ _ _ _ _ _ _ h i
  exact (mulL.contDiff.contDiffAt.comp _ h).clm_apply i

end M2

section
variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]

breg cd_packL [F →L[ℝ] ℂ, F →L[ℝ] ℂ, F →L[ℝ] ℂ, F →L[ℝ] ℂ] : M2.packL := by
  intro _ _ _ k x a b c d ha hb hc hd
  refine cd_clm fun v => ?_
  change ContDiffAt ℝ k (fun y => mat (a y v) (b y v) (c y v) (d y v)) x
  ap_reg

end

namespace W

breg cd_contract [W, M2] : contract := by intros; unfold contract; ap_reg

section
variable {n : ℕ}

breg cd_vecCons [ℂ, Fin n → ℂ] : Matrix.vecCons := by
  intro _ _ _ _ _ _ _ hx hy
  refine contDiffAt_pi.mpr <| Fin.cases hx fun i => ?_
  exact contDiffAt_pi.mp hy i

end

breg cd_slots [M2, M2, M2, M2, W] : slots := by intros; unfold slots read; ap_reg
breg cd_pull [M2, W] : W.pull := by intros; unfold W.pull; ap_reg

breg cd_bar [W] : bar := by intros; unfold bar; ap_reg

end W

/-! ## Additional regularity rules for the seam -/

@[ap_reg] alias cd_cc := contDiffAt_cc
@[ap_reg] alias cd_form_bundle := contDiffAt_form

breg cd_omega [Pt] : omega if (fun p : Pt => p.u ≠ 0) := by
  intros; rename_i hp hu
  exact (contDiffAt_omega hu).comp _ hp

breg cd_readRow [Pt, Form] : readRow := by
  intros
  unfold readRow horiz
  ap_reg

end
end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.AP.Bundle
