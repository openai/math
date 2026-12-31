module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Spec.AngularOps
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManCurvatureAssembly
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.KArith

/-!
# Checking the linearized Ricci tensor

PRS, radial spectral reduction; SB Rb.

We verify the formulas in `Equations`, starting from arbitrary 2-jets of
f (log conformal factor variation), v (variation of q), Z (mixed
component), H (TF component), in a stereographic chart at its center.
These are complex fields, after removal of the temporal exponential.

Ricci is computed directly at the level of 2-jets. We first do the
algebraic check over ℂ. There's no inversion in the calculation: we
divide out a scale to make everything polynomial, including the
entries of the inverse background metric.

* `algebra`: evaluation of linearized Ricci on those 2-jets
* `algebra_angular`: specialization to finite angular degree
* `Bridge.dRic_rel`: connection to real `Coord.dRicExpr`
* `Has`, `Curve.leaf`: realizing jets
* `Chart.formula`: result in the chart
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Spec.Curvature

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section

noncomputable section

open scoped VacuumCollapse.Extensions.Matrix

open Sphere Set Filter Matrix
open scoped ContDiff Topology Matrix.Norms.Elementwise FastInstances FastInstances.Elementwise
sb_fix_matrix
open scoped FastInstances.Normed Tempo

open SmoothBranching.Extensions
open scoped KArith

abbrev I := Fin 4
abbrev A := Fin 2

/-- Two-jet of one scalar field. -/
structure Two where
  val : ℂ
  d : I → ℂ
  dd : I → I → ℂ

def C (c : ℂ) : Two := ⟨c, fun _ => 0, fun _ _ => 0⟩

def Two.add (x y : Two) : Two :=
  ⟨x.val + y.val, fun i => x.d i + y.d i, fun i j => x.dd i j + y.dd i j⟩

def Two.mul (x y : Two) : Two :=
  ⟨x.val * y.val, fun i => x.d i * y.val + x.val * y.d i,
    fun i j => x.dd i j * y.val + x.d j * y.d i + (x.d i * y.d j + x.val * y.dd i j)⟩

local infixl:65 " +₂ " => Two.add
local infixl:70 " *₂ " => Two.mul

/-- Spatial jet (no time variation). -/
structure Leaf where
  val : ℂ
  y : ℂ
  yy : ℂ
  D : A → ℂ
  Dy : A → ℂ
  /-- We use only the upper triangle. -/
  hes : A → A → ℂ

def Leaf.DD (x : Leaf) (i j : A) : ℂ := if i ≤ j then x.hes i j else x.hes j i

def Leaf.neg (x : Leaf) : Leaf :=
  ⟨-x.val, -x.y, -x.yy, fun i => -x.D i, fun i => -x.Dy i, fun i j => -x.hes i j⟩

def Leaf.two (x : Leaf) : Two :=
  ⟨x.val, cprepend 0 x.y x.D, cprepend (fun _ => 0)
    (cprepend 0 x.yy x.Dy) (fun i => cprepend 0 (x.Dy i) (x.DD i))⟩

structure Seed where
  f : Leaf
  v : Leaf
  Z : A → Leaf
  plus : Leaf
  cross : Leaf

def Seed.H (b : Seed) (i j : A) : Leaf :=
  if i = j then (if i = 0 then b.plus else b.plus.neg) else b.cross

/-! ## The two metric jets -/

abbrev MetricJet := I → I → Two

def kd {n : ℕ} (i j : Fin n) : ℂ := if i = j then 1 else 0

def along (k : I) (a b c : ℂ) : Two :=
  ⟨a, fun i => if i = k then b else 0, fun i j => if i = k ∧ j = k then c else 0⟩

def expo (lam : ℂ) : Two :=
  along 0 1 (-lam) (lam * lam)

def scaleJet (p : Params) : Two :=
  expo 2 *₂ along 1 1 (2*p.l) (2*p.dl + 4*p.l*p.l)

def qJet (p : Params) : Two := along 1 p.q (-p.k) (-p.dk)

/-- Stereographic length scale. -/
def rhoJet : Two :=
  ⟨1, fun _ => 0, fun i j => if i = j ∧ 2 ≤ i then -(2⁻¹) else 0⟩

def zJet (i : I) : Two := if 2 ≤ i then rhoJet else C 1

def baseJet (p : Params) : MetricJet :=
  cprepend
    (cprepend (C 2 *₂ qJet p) (C (-1)) (fun _ => C 0))
    (cprepend (C (-1)) (C 0) (fun _ => C 0))
    (fun i => cprepend (C 0) (C 0) (fun j => C (kd i j)))

def inverse (p : Params) : CMat 4 4 :=
  of (cprepend
    (cprepend 0 (-1) (fun _ => 0))
    (cprepend (-1) (-2*p.q) (fun _ => 0))
    (fun i => cprepend 0 0 (kd i)))

def bare (p : Params) (b : Seed) : MetricJet :=
  let f := b.f.two
  cprepend
    (cprepend (C 2 *₂ b.v.two +₂ C 4 *₂ qJet p *₂ f) (C (-2) *₂ f) (fun i => (b.Z i).two))
    (cprepend (C (-2) *₂ f) (C 0) (fun _ => C 0))
    (fun i => cprepend (b.Z i).two (C 0) (fun j => (b.H i j).two +₂ C 2 *₂ f *₂ C (kd i j)))

/-- Physical background metric, after constant rescaling by
the conformal radius squared at the point. -/
def metric (p : Params) : MetricJet :=
  fun i j => scaleJet p *₂ (zJet i *₂ zJet j *₂ baseJet p i j)

/-- Variation, after the same rescaling and also dividing out the
mode exponential at the point. -/
def varJet (lam : ℂ) (p : Params) (b : Seed) : MetricJet :=
  fun i j => scaleJet p *₂ (expo lam *₂ (zJet i *₂ zJet j *₂ bare p b i j))

/-! ## Linearized Ricci

As in `Coord.dRicExpr`, with complex coefficients.
-/

def sum2 (f : A → ℂ) := f 0 + f 1

def sum4 (f : I → ℂ) := f 0 + f 1 + f 2 + f 3

namespace Calc

abbrev Rank3 := I → I → I → ℂ
abbrev Rank4 := I → I → I → I → ℂ

def kos (g : MetricJet) (a j k : I) : ℂ :=
  2⁻¹ * ((g k a).d j + (g j a).d k - (g j k).d a)

def gamma (m : CMat 4 4) (g : MetricJet) : Rank3 :=
  fun a j k => sum4 fun i => m a i * kos g i j k

def second (g : MetricJet) : Rank4 :=
  fun i j k l => 2⁻¹ *
    ((g l i).dd k j - (g k i).dd l j - (g l j).dd k i + (g k j).dd l i)

def pair (c : Rank3) (g : MetricJet) : Rank4 :=
  fun i j k l => sum4 fun a =>
    kos g a l i * c a k j - kos g a k i * c a l j

def contract (m : CMat 4 4) (r : Rank4) (j l : I) : ℂ :=
  sum4 fun k => sum4 fun i => m k i * r i j k l

def dInv (m : CMat 4 4) (h : MetricJet) : CMat 4 4 :=
  of fun i j => -(sum4 fun l => (sum4 fun k => m i k * (h k l).val) * m l j)

def dRic (m : CMat 4 4) (g h : MetricJet) : CMat 4 4 :=
  let dm := dInv m h
  let c := gamma m g
  let dc a j k := gamma dm g a j k + gamma m h a j k
  let r i j k l := second g i j k l + pair c g i j k l
  let dr i j k l := second h i j k l + (pair dc g i j k l + pair c h i j k l)
  of fun j l => contract dm r j l + contract m dr j l

end Calc

/-! ## Component version of the formula

Same slots as `Formula.ricci`. In these formulas `D` and `DD` (on
leaves) are spatial first and second derivatives of **frame**
components in the stereographic chart (orthonormal frame at
every point, by scaling both coordinate vectors).
-/

def Leaf.lap (x : Leaf) : ℂ := sum2 fun i => x.DD i i

def tracefree (v : A → A → ℂ) (i j : A) : ℂ :=
  v i j - (sum2 (fun k => v k k) / 2) * kd i j

open Formula (F)

/-- Like `Formula.ricci`, on arbitrary jets. -/
def target (lam : ℂ) (p : Params) (b : Seed) : Slots :=
  let f := b.f
  let v := b.v
  let Z := b.Z
  let H := b.H
  let divZ := sum2 fun i => (Z i).D i
  let divZy := sum2 fun i => (Z i).Dy i
  let divdiv := sum2 fun i => sum2 fun j => (H i j).DD i j
  let sym := tracefree fun i j => 2⁻¹ * ((Z j).D i + (Z i).D j)
  let symy := tracefree fun i j => 2⁻¹ * ((Z j).Dy i + (Z i).Dy j)
  let curl i := (sum2 fun j => (Z j).DD j i - (Z i).DD j j) + 2⁻¹ * (Z i).val
  let P := -lam * f.val
  let J := lam * f.y
  let B := -2 * (-p.k * f.y + p.dl * v.val + p.l * v.y)
     + f.lap + p.l * divZ + (4*(1-2*p.q*p.l)) * f.y - (4*p.l)*P - (4*p.l^2)*v.val
  let D := 2*J + B - 2*(p.q*f.yy)
  let yy := (4*p.l)*f.y + -2*f.yy
  let sy := 2⁻¹ * divZy + 4*J - (2*(1-p.k))*f.y - (2*p.l)*v.y
    + (2*p.l)*P + B + (-v.yy - (2*p.q)*f.yy)
  let yA i := 2⁻¹ * (sum2 fun j => (H j i).Dy j)
    - 2*f.Dy i - p.l*(Z i).y + (2*p.l)*f.D i + -(2⁻¹)*(Z i).yy
  let tr := 2⁻¹ * (divdiv - divZy) - f.lap - p.l*divZ - B + 2*(p.q*f.yy) - 2*J
  let ss := 2*(p.q*v.yy) - (2*p.dk)*v.val - v.lap - (lam-p.k)*divZ
    + (2*(lam-p.k-2))*P - (4*p.q*p.k)*f.y - 2*v.y
    + (2*p.l)*((lam-2*p.k)*v.val + (2*p.q)*v.y)
    - (2*F p)*v.val - (2*p.q)*D
  let sA i := p.q*(Z i).yy - v.Dy i - (lam/2)*(sum2 fun j => (H j i).D j)
    + 2⁻¹ * curl i - (lam/2+1)*(Z i).y - 2*(-lam * f.D i)
    + (2*p.l)*(-(v.D i) + p.q*(Z i).y)
    - 2*f.D i - F p * (Z i).val
  let tf i j :=
    let t := H i j
    (1 - F p - p.q*p.dl - (-p.k-1+p.q*p.l)*p.l)*t.val
      - 2*tracefree f.DD i j - symy i j - (2*p.l)*sym i j
      - alpha lam p * (t.y + p.l*t.val)
      + p.q*(t.yy + (p.dl*t.val + p.l*t.y))
  ((yy, sy, yA), (tr, ss, sA), of tf)

theorem sum4_eq (f : I → ℂ) : sum4 f = ∑ i, f i := (Fin.sum_univ_four _).symm

private theorem check4 {X Y : CMat 4 4}
    (h : ∀ t : I → I → ℂ, (sum4 fun i => sum4 fun j => t i j * (X i j - Y i j)) = 0) :
    X = Y := by
  refine Matrix.ext fun i j => sub_eq_zero.mp ?_
  simpa [sum4_eq, ite_mul] using h (fun k l => if l = j then if k = i then 1 else 0 else 0)

/-!
### Polynomial check

Use one indeterminate linear combination so the check is a single
scalar polynomial identity and we have sharing across slots.
`expandJet` implements the preprocessing for `karith`:
unfold our definitions and the sums over 4 elements using weak-head
reduction up to the arithmetic operations, and eliminate zeros.
-/

namespace Cleaner

variable (x y a b : ℂ)

private theorem refl : x = x := rfl

private theorem one (f : ℂ → ℂ) : x = a → f x = f a := by rintro rfl; rfl

private theorem two (f : ℂ → ℂ → ℂ) : x = a → y = b → f x y = f a b :=
  by rintro rfl rfl; rfl

private theorem pow (n : ℕ) : x = a → x ^ n = a ^ n := by rintro rfl; rfl

private theorem nz : x = 0 → -x = 0 := by rintro rfl; exact neg_zero

private theorem mz : y = 0 → x * y = 0 := by rintro rfl; exact mul_zero _

private theorem zm : x = 0 → x * y = 0 := by rintro rfl; exact zero_mul _

private theorem za : x = 0 → y = b → x + y = b := by rintro rfl rfl; exact zero_add _

private theorem az : x = a → y = 0 → x + y = a := by rintro rfl rfl; exact add_zero _

private theorem sz : x = a → y = 0 → x - y = a := by rintro rfl rfl; exact sub_zero _

private theorem finish : x = a → a = 0 → x = 0 := Eq.trans

open Lean Meta Elab Tactic

private meta inductive Op where
  | num | neg | inv | pow | add | sub | mul | div
  deriving BEq

private meta def op? (e : Expr) : Option Op :=
  if e.isAppOfArity ``OfNat.ofNat 3 then some .num
  else if e.isAppOfArity ``Neg.neg 3 then some .neg
  else if e.isAppOfArity ``Inv.inv 3 then some .inv
  else if e.isAppOfArity ``HPow.hPow 6 then some .pow
  else if e.isAppOfArity ``HAdd.hAdd 6 || e.isAppOfArity ``Add.add 4 then some .add
  else if e.isAppOfArity ``HSub.hSub 6 || e.isAppOfArity ``Sub.sub 4 then some .sub
  else if e.isAppOfArity ``HMul.hMul 6 || e.isAppOfArity ``Mul.mul 4 then some .mul
  else if e.isAppOfArity ``HDiv.hDiv 6 || e.isAppOfArity ``Div.div 4 then some .div
  else none

-- Returns a new expression and the proof of equality. Used only on
-- the goal here; assumes standard instances on ℂ and powers by naturals.
-- Memoizing and short-circuiting the zero-left-factor case.

private meta partial def expand (e : Expr) :
    StateRefT (Std.HashMap Expr (Expr × Expr)) MetaM (Expr × Expr) :=
  withIncRecDepth do
    Lean.Core.checkSystem "Curvature"
    if let some r := (← get)[e]? then return r
    let t ← whnfHeadPred e (fun z => pure (op? z).isNone)
    let r ← step t
    modify (·.insert e r)
    return r
where
  step t := do
    match op? t with
    | none => let a ← Meta.reduce t; return (a, mkApp (mkConst ``refl) a)
    | some .num => return (t, mkApp (mkConst ``refl) t)
    | some op =>
      if op == .neg || op == .inv then
        let f := t.appFn!
        let x := t.appArg!
        let (a,h) ← expand x
        if op == .neg && a.nat? == some 0 then
          return (a, mkApp2 (mkConst ``nz) x h)
        return (mkApp f a, mkApp4 (mkConst ``one) x a f h)
      let f := t.appFn!.appFn!
      let x := t.appFn!.appArg!
      let y := t.appArg!
      let (a,h) ← expand x
      if op == .pow then return (mkApp2 f a y, mkApp4 (mkConst ``Cleaner.pow) x a y h)
      if op == .mul && a.nat? == some 0 then return (a, mkApp3 (mkConst ``zm) x y h)
      let (b,g) ← expand y
      if b.nat? == some 0 then
        if op == .mul then return (b, mkApp3 (mkConst ``mz) x y g)
        if op == .add then return (a, mkApp5 (mkConst ``az) x y a h g)
        if op == .sub then return (a, mkApp5 (mkConst ``sz) x y a h g)
      if op == .add && a.nat? == some 0 then return (b, mkApp5 (mkConst ``za) x y b h g)
      return (mkApp2 f a b, mkApp7 (mkConst ``two) x y a b f h g)

end Cleaner

section
open Lean Meta Elab Tactic

local elab "expandJet" : tactic => liftMetaTactic fun g => g.withContext do
  let t ← instantiateMVars (← g.getType)
  let some (_,x,z) := t.eq? | throwError "expected _ = 0"
  let (a,h) ← (Cleaner.expand x).run' ∅
  let k ← mkFreshExprSyntheticOpaqueMVar (mkApp2 t.appFn!.appFn! a z)
  g.assign (mkApp4 (mkConst ``Cleaner.finish) x a h k)
  return [k.mvarId!]

set_option maxHeartbeats 2000000 in
theorem algebra (lam : ℂ) (p : Params) (b : Seed) :
    Calc.dRic (inverse p) (metric p) (varJet lam p b) =
      join (target lam p b) := by
  apply check4
  intro t
  expandJet
  karith

end

/-! ## Specialization to finite angular degree -/

variable {m : ℕ}

section
variable {b : Fiber} (g : SO) (u v w : Angular b m) (L : b.E →L[ℂ] ℂ)

def leaf : Leaf :=
  ⟨L (u g), L (v g), L (w g),
   fun i => L (Angular.D g i u), fun i => L (Angular.D g i v),
   fun i j => L (Angular.DD g i j u)⟩

theorem leaf_DD (i j) :
    (leaf g u v w L).DD i j = L (Angular.DD g i j u) := by
  rw [Leaf.DD]
  split
  · rfl
  rw [u.DD_comm]
  rfl
end

section
variable (g : SO) (u v w : Polar m)

def seed : Seed where
  f := leaf g u.1.1 v.1.1 w.1.1 (.id ..)
  v := leaf g u.1.2.1 v.1.2.1 w.1.2.1 (.id ..)
  Z i := leaf g u.1.2.2 v.1.2.2 w.1.2.2 (compV i)
  plus := leaf g u.2 v.2 w.2 (compH 0 0)
  cross := leaf g u.2 v.2 w.2 (compH 0 1)

private theorem diag_eq {T : CMat 2 2} (ht : T.trace = 0) : -T 0 0 = T 1 1 :=
  neg_eq_of_add_eq_zero_right (by simpa [Matrix.trace, Fin.sum_univ_two] using ht)

private theorem Leaf.ext {x y : Leaf} : x.val = y.val → x.y = y.y → x.yy = y.yy →
    x.D = y.D → x.Dy = y.Dy → x.hes = y.hes → x = y := by
  cases x; cases y; dsimp; rintro rfl rfl rfl rfl rfl rfl; rfl

theorem seed_H (i j) :
    (seed g u v w).H i j = leaf g u.2 v.2 w.2 (compH i j) := by
  fin_cases i <;> fin_cases j
  · rfl
  · rfl
  · exact Leaf.ext ((u.2.symm g).apply ..) ((v.2.symm g).apply ..)
      ((w.2.symm g).apply ..) (funext fun i => (u.2.D_symm g i).apply ..)
      (funext fun i => (v.2.D_symm g i).apply ..)
      (funext fun i => funext fun j => (u.2.DD_symm g i j).apply ..)
  · exact Leaf.ext (diag_eq (u.2.trace g)) (diag_eq (v.2.trace g))
      (diag_eq (w.2.trace g)) (funext fun i => diag_eq (u.2.D_trace g i))
      (funext fun i => diag_eq (v.2.D_trace g i))
      (funext fun i => funext fun j => diag_eq (u.2.DD_trace g i j))
end

/-- Encode the radial jet for `ric`. -/
def pack (p : Params) (u v w : Polar m) : State m × Data m × TF m :=
  ((u, v.1, v.2 + p.l • u.2), w.1, w.2 + (p.dl • u.2 + p.l • v.2))

theorem sum2_eq (f : A → ℂ) : sum2 f = ∑ i, f i := (Fin.sum_univ_two _).symm

private theorem tracefree_eq (v : A → A → ℂ) :
    tracefree v = tf (of v) := by
  rw [tf_apply]
  funext i j
  rw [tracefree, sum2_eq, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply]
  rfl

private theorem DD_eq {b : Fiber} (g : SO) (u v w : Angular b m) (L : b.E →L[ℂ] ℂ) :
    (leaf g u v w L).DD = fun i j => L (Angular.DD g i j u) :=
  funext fun _ => funext fun _ => leaf_DD ..

open Formula in
theorem algebra_angular (lam : ℂ) (p : Params) (g : SO) (u v w : Polar m) :
    Calc.dRic (inverse p) (metric p) (varJet lam p (seed g u v w)) =
      Source.eval g (ric lam p (pack p u v w)) := by
  rw [algebra, Source.eval_apply, ric_apply]
  apply congrArg join
  simp only [target, Leaf.lap, tracefree_eq, seed_H]
  simp only [seed, DD_eq, sum2_eq, pack, ricci, actualReg, reg, Formula.read, tfRest, atr, B, symb,
    add_sub_cancel_right, Data.eval_apply, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
    Angular.add_apply, Angular.sub_apply, Angular.neg_apply, Angular.smul_apply, map_smul,
    gr_apply, dv_apply, dvt_apply, dvdv_apply, lap_apply, symGr_apply, rotrot_apply, hes_apply]
  rfl

/-! ## Passing between real and complex jets

Pushing scalar relations through the calculation. The two relations
are, with scale `s`, real `x`, complex `z`:

* `base`: `x = s*z` (as complex numbers);
* `part`: `x = s*r(z)` for some real-linear functional r on ℂ,
  used for the variations.

For example if our metric jets are related with scale s and the inverses
with scale s⁻¹, the resulting linearized Ricci tensors are related with
scale 1 (`dRic_rel`).
-/

namespace Bridge

/-- Linear relation. -/
structure Rel where
  r : ℝ → ℂ → Prop
  add {x z y w} : r x z → r y w → r (x+y) (z+w)
  mul {x z} (c : ℝ) : r x z → r (c*x) (c*z)

variable {R S T : Rel} {x y : ℝ} {z w : ℂ}

theorem Rel.neg (h : R.r x z) : R.r (-x) (-z) := by simpa using R.mul (-1) h

theorem Rel.sub (h : R.r x z) (k : R.r y w) : R.r (x-y) (z-w) := R.add h (R.neg k)

theorem Rel.half (h : R.r x z) : R.r (2⁻¹*x) (2⁻¹*z) := by simpa using R.mul 2⁻¹ h

theorem Rel.sum {f : I → ℝ} {g : I → ℂ} (h : ∀ i, R.r (f i) (g i)) :
    R.r (∑ i, f i) (sum4 g) := by
  rw [Fin.sum_univ_four]
  exact R.add (R.add (R.add (h _) (h _)) (h _)) (h _)

def Product (R S T : Rel) : Prop :=
  ∀ ⦃x z y w⦄, R.r x z → S.r y w → T.r (x*y) (z*w)

theorem Product.flip (h : Product R S T) : Product S R T := by
  intro x z y w m n
  rw [mul_comm, mul_comm z]
  exact h n m

def base (s : ℝ) : Rel where
  r x z := (x:ℂ) = s*z
  add := by intro _ _ _ _ h k; rw [Complex.ofReal_add, h, k, mul_add]
  mul := by
    intro x z c h
    rw [Complex.ofReal_mul, h, mul_left_comm]

def part (r : ℂ →L[ℝ] ℝ) (s : ℝ) : Rel where
  r x z := x = s * r z
  add := by rintro _ _ _ _ rfl rfl; rw [map_add, mul_add]
  mul := by
    rintro _ z c rfl
    rw [← Complex.real_smul, map_smul, smul_eq_mul, mul_left_comm]

theorem bb {s t u : ℝ} (e : s*t = u) :
    Product (base s) (base t) (base u) := by
  subst u
  intro x z y w h k
  simp only [base] at *
  rw [Complex.ofReal_mul, h, k, Complex.ofReal_mul, mul_mul_mul_comm]

theorem bp (r : ℂ →L[ℝ] ℝ) {s t u : ℝ} (e : s*t = u) :
    Product (base s) (part r t) (part r u) := by
  subst u
  intro x z y w h k
  simp only [base, part] at *
  rw [k, mul_left_comm, ← smul_eq_mul x, ← map_smul, Complex.real_smul, h, mul_assoc,
    ← Complex.real_smul, map_smul, smul_eq_mul, ← mul_assoc, mul_comm t]

open Coord

def Rel.mat (R : Rel) (x : Mat 4 4) (z : CMat 4 4) : Prop :=
  ∀ i j, R.r (x i j) (z i j)

def Rel.c3 (R : Rel) (x : T3 4) (z : Calc.Rank3) : Prop :=
  ∀ i j k, R.r (x i j k) (z i j k)

def Rel.c4 (R : Rel) (x : T4 4) (z : Calc.Rank4) : Prop :=
  ∀ i j k l, R.r (x i j k l) (z i j k l)

structure Rel.jet (R : Rel) (x : G2 4) (z : MetricJet) : Prop where
  val : ∀ i j, R.r (x.1.1 i j) (z i j).val
  d : ∀ k i j, R.r (x.1.2 k i j) ((z i j).d k)
  dd : ∀ k l i j, R.r (x.2 k l i j) ((z i j).dd k l)

variable {g h : G2 4} {u v : MetricJet} {M : Mat 4 4} {N : CMat 4 4}

theorem kos (hu : R.jet g u) : R.c3 (koszul g.1.2) (Calc.kos u) := by
  intro a j k
  rw [koszul_apply, Calc.kos]
  exact R.half (R.sub (R.add (hu.d ..) (hu.d ..)) (hu.d ..))

theorem gamma (p : Product R S T) (hm : R.mat M N) (hu : S.jet g u) :
    T.c3 (christL M g.1.2) (Calc.gamma N u) := by
  intro a j k
  rw [christL_apply, Calc.gamma]
  exact T.sum (fun i => p (hm ..) (kos hu ..))

theorem second (hu : R.jet g u) : R.c4 (riem2 g.2) (Calc.second u) := by
  intro i j k l
  rw [riem2_apply, Calc.second]
  exact R.half (R.add (R.sub (R.sub (hu.dd ..) (hu.dd ..)) (hu.dd ..)) (hu.dd ..))

theorem pair {c : T3 4} {d : Calc.Rank3}
    (p : Product R S T) (hc : R.c3 c d) (hu : S.jet g u) :
    T.c4 (riemPair c g.1.2) (Calc.pair d u) := by
  intro i j k l
  rw [riemPair_apply, Calc.pair]
  exact T.sum fun _ => T.sub (p.flip (kos hu ..) (hc ..)) (p.flip (kos hu ..) (hc ..))

theorem contract {a : T4 4} {b : Calc.Rank4}
    (p : Product R S T) (hm : R.mat M N) (hr : S.c4 a b) (j l : I) :
    T.r (ricContract M a j l) (Calc.contract N b j l) := by
  rw [ricContract_apply, Calc.contract]
  exact T.sum fun _ => T.sum fun _ => p (hm ..) (hr ..)

theorem add3 {c c' : T3 4} {d d' : Calc.Rank3}
    (hc : R.c3 c d) (hc' : R.c3 c' d') :
    R.c3 (c+c') (fun i j k => d i j k + d' i j k) :=
  fun i j k => R.add (hc i j k) (hc' i j k)

theorem add4 {c c' : T4 4} {d d' : Calc.Rank4}
    (hc : R.c4 c d) (hc' : R.c4 c' d') :
    R.c4 (c+c') (fun i j k l => d i j k l + d' i j k l) :=
  fun i j k l => R.add (hc i j k l) (hc' i j k l)

theorem dRic_rel {s : ℝ} (hs : s ≠ 0) {r : ℂ →L[ℝ] ℝ}
    (hu : (base s).jet g u) (hv : (part r s).jet h v)
    (hi : (base s⁻¹).mat g.1.1⁻¹ N) :
    (part r 1).mat (dRicExpr g h) (Calc.dRic N u v) := by
  have e := inv_mul_cancel₀ hs
  have e' := mul_inv_cancel₀ hs
  have hd : (part r s⁻¹).mat (dInv g h) (Calc.dInv N v) := by
    intro i j
    rw [dInv, Matrix.neg_apply, Matrix.mul_apply, Calc.dInv, of_apply]
    simp only [Matrix.mul_apply]
    apply Rel.neg
    refine Rel.sum fun l => (bp r (mul_one s⁻¹)).flip ?_ (hi ..)
    exact Rel.sum fun _ => bp r e (hi ..) (hv.val ..)
  have c := gamma (bb e) hi hu
  have dc := add3 (gamma (bp r e').flip hd hu) (gamma (bp r e) hi hv)
  have hr := add4 (second hu) (pair (bb (one_mul s)) c hu)
  have hdr := add4 (second hv) (add4
    (pair (bp r (mul_one s)).flip dc hu) (pair (bp r (one_mul s)) c hv))
  intro i j
  rw [dRicExpr, Matrix.add_apply]
  exact (part r 1).add
    (contract (bp r e').flip hd hr i j)
    (contract (bp r e) hi hdr i j)

end Bridge

/-! ## Realizing scalar jets -/

section
variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

private theorem diff_near {f : E → F} {x} (h : ContDiffAt ℝ 2 f x) :
    ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ f y :=
  (h.eventually (by decide)).mono fun _ d => d.differentiableAt (by decide)

variable {ι : Type} [Fintype ι] [DecidableEq ι] {f : (ι → ℝ) → E} {x : ι → ℝ}

theorem diff_pd (h : ContDiffAt ℝ 2 f x) (i) : DifferentiableAt ℝ (pd i f) x :=
  (h.pd (m := 1) i le_rfl).differentiableAt (by decide)

theorem dd_clm (L : E →L[ℝ] F) (h : ContDiffAt ℝ 2 f x) (i j) :
    pd i (pd j (fun z => L (f z))) x = L (pd i (pd j f) x) := by
  have e : pd j (fun z => L (f z)) =ᶠ[𝓝 x] fun z => L (pd j f z) :=
    (diff_near h).mono fun _ hd => pd_clm_comp L hd
  rw [e.pd_eq]
  exact pd_clm_comp L (diff_pd h j)
end

/-- Has the given jet, with scale `c`. -/
structure Has (x : V 4) (f : V 4 → ℂ) (c : ℂ) (t : Two) : Prop where
  cd : ContDiffAt ℝ 2 f x
  val : f x = c*t.val
  d : ∀ i, pd i f x = c*t.d i
  dd : ∀ i j, pd i (pd j f) x = c*t.dd i j

namespace Has

variable {x : V 4} {f g : V 4 → ℂ} {a b : ℂ} {t u : Two}

theorem diff (h : Has x f a t) : DifferentiableAt ℝ f x := h.cd.differentiableAt (by decide)

theorem congr (h : Has x f a t) (e : g =ᶠ[𝓝 x] f) : Has x g a t :=
  ⟨h.cd.congr_of_eventuallyEq e, e.eq_of_nhds.trans h.val,
    fun i => e.pd_eq.trans (h.d i), fun i j => (e.pd _).pd_eq.trans (h.dd i j)⟩

theorem const (v : ℂ) : Has x (fun _ => v) 1 (C v) :=
  ⟨contDiffAt_const, (one_mul _).symm, fun _ => by rw [pd_const, one_mul]; rfl,
   fun i j => by
     rw [show pd j (fun _ => v) = fun _ => 0 from funext fun _ => pd_const _, pd_const, one_mul]
     rfl⟩

theorem add (h : Has x f a t) (k : Has x g a u) :
    Has x (fun z => f z + g z) a (t +₂ u) where
  cd := h.cd.add k.cd
  val := by rw [h.val, k.val, ← mul_add]; rfl
  d i := by rw [pd_fun_add h.diff k.diff, h.d, k.d, ← mul_add]; rfl
  dd i j := by
    have e : pd j (fun z => f z + g z) =ᶠ[𝓝 x] pd j f + pd j g := by
      filter_upwards [diff_near h.cd, diff_near k.cd] with _ m n using pd_fun_add m n
    rw [e.pd_eq, pd_add (diff_pd h.cd _) (diff_pd k.cd _), h.dd, k.dd, ← mul_add]; rfl

theorem product (h : Has x f a t) (k : Has x g b u) :
    Has x (fun z => f z * g z) (a*b) (t *₂ u) where
  cd := h.cd.mul k.cd
  val := by rw [h.val, k.val, mul_mul_mul_comm]; rfl
  d i := by
    rw [pd_fun_mul h.diff k.diff, h.d, k.d, h.val, k.val]
    dsimp only [Two.mul]
    karith
  dd i j := by
    have e : pd j (fun z => f z * g z) =ᶠ[𝓝 x] pd j f * g + f * pd j g := by
      filter_upwards [diff_near h.cd, diff_near k.cd] with _ m n using pd_fun_mul m n
    have p := diff_pd h.cd j
    have q := diff_pd k.cd j
    rw [e.pd_eq, pd_add (p.mul k.diff) (h.diff.mul q), pd_mul p k.diff, pd_mul h.diff q,
      h.dd, k.dd, h.val, k.val, h.d, k.d, h.d, k.d]
    dsimp only [Two.mul]
    karith

theorem mul (h : Has x f a t) (k : Has x g 1 u) :
    Has x (fun z => f z * g z) a (t *₂ u) := mul_one a ▸ h.product k

private theorem pd_one {k : I} {f : ℝ → ℂ} (h : HasDerivAt f b (x k)) (i) :
    pd i (fun z => f (z k)) x = if i = k then b else 0 := by
  rw [pd_fun_comp h.differentiableAt (differentiableAt_apply ..), pd_proj,
    h.hasFDerivAt.fderiv]
  simp only [eq_comm (a := k)]; split <;> simp

theorem axis {f v : ℝ → ℂ} (k : I) {c d : ℂ} (hf : ContDiffAt ℝ 2 f (x k))
    (hv : ∀ᶠ y in 𝓝 (x k), HasDerivAt f (v y) y) (hw : HasDerivAt v (d*c) (x k))
    (e : f (x k) = d*a) (e' : v (x k) = d*b) :
    Has x (fun z => f (z k)) d (along k a b c) where
  cd := hf.comp x (contDiffAt_apply ..)
  val := e
  d i := by rw [pd_one hv.self_of_nhds, e']; simp [along,mul_ite]
  dd i j := by
    have m : pd j (fun z => f (z k)) =ᶠ[𝓝 x] fun z => if j = k then v (z k) else 0 :=
      ((continuous_apply k).continuousAt.eventually hv).mono fun _ h => pd_one h j
    rw [m.pd_eq]
    by_cases h : j = k
    · simp [along,h,pd_one hw, mul_ite]
    · simp [along,h,pd_const]

theorem exp (lam : ℂ) :
    Has x (fun z => Complex.exp (-lam * z 0)) (Complex.exp (-lam * x 0)) (expo lam) := by
  let f (s : ℝ) := Complex.exp (-lam * s)
  have h (s : ℝ) : HasDerivAt f (f s * -lam) s := by
    simpa only [Complex.ofReal_one, mul_one] using
      ((hasDerivAt_id' s).ofReal_comp.const_mul (-lam)).cexp
  have hf : ContDiffAt ℝ 2 f (x 0) :=
    (contDiffAt_const.mul Complex.ofRealCLM.contDiff.contDiffAt).cexp
  refine axis 0 hf (.of_forall h) ?_ (mul_one _).symm rfl
  rw [← neg_mul_neg lam lam, ← mul_assoc]
  exact (h _).mul_const _

end Has

section Slices
open Sphere.Extensions

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : V 4 → E}
  {s y : ℝ} {ξ : V 2}

private theorem along_s (hf : DifferentiableAt ℝ f (pack4 s y ξ)) :
    HasDerivAt (fun t => f (pack4 t y ξ)) (pd 0 f (pack4 s y ξ)) s := by
  rw [pd, single_pack4_zero]
  exact hf.hasFDerivAt.comp_hasDerivAt s
    ((hasDerivAt_id' s).pack4 (hasDerivAt_const _ _) (hasDerivAt_const _ _))

theorem along_y (hf : DifferentiableAt ℝ f (pack4 s y ξ)) :
    HasDerivAt (fun t => f (pack4 s t ξ)) (pd 1 f (pack4 s y ξ)) y := by
  rw [pd, single_pack4_one]
  exact hf.hasFDerivAt.comp_hasDerivAt y
    ((hasDerivAt_const _ _).pack4 (hasDerivAt_id' y) (hasDerivAt_const _ _))

private theorem along_a (hf : DifferentiableAt ℝ f (pack4 s y ξ)) (i : A) :
    pd i.succ.succ f (pack4 s y ξ) = pd i (fun v => f (pack4 s y v)) ξ := by
  let hd := hasFDerivAt_const (𝕜 := ℝ) (s,y) ξ
  have hd' : HasFDerivAt (pack4 s y) _ ξ :=
    packCLE.hasFDerivAt.comp ξ (hd.prodMk (hasFDerivAt_id ξ))
  rw [pd_fun_comp hf hd'.differentiableAt, pd, single_pack4_succ_succ, pd, hd'.fderiv]
  rfl

private theorem dd_a (hf : ContDiffAt ℝ 2 f (pack4 s y ξ)) (i j : A) :
    pd i.succ.succ (pd j.succ.succ f) (pack4 s y ξ) =
      pd i (pd j (fun v => f (pack4 s y v))) ξ := by
  rw [along_a (diff_pd hf _)]
  apply Filter.EventuallyEq.pd_eq
  have h : ContDiffAt ℝ 1 (pack4 s y) ξ :=
    contDiffAt_const.pack4 contDiffAt_const contDiffAt_id
  exact (h.continuousAt.eventually (diff_near hf)).mono fun _ d => along_a d _

end Slices

section

def chart (f : ℝ → V 2 → ℂ) (z : V 4) := f (z 1) (tail2 z)

@[simp] theorem chart_pack (f : ℝ → V 2 → ℂ) (s y : ℝ) (ξ : V 2) :
    chart f (pack4 s y ξ) = f y ξ := by simp only [chart, pack4_one, tail2_pack4]

private theorem chart0 {f : ℝ → V 2 → ℂ} {z : V 4}
    (h : DifferentiableAt ℝ (chart f) z) : pd 0 (chart f) z = 0 := by
  induction z using pack4_cases
  have d := along_s h
  simp only [chart_pack] at d
  exact d.unique (hasDerivAt_const _ _)

private theorem has_chart {s y : ℝ} {f g : ℝ → V 2 → ℂ} {t : Leaf}
    (cd : ContDiffAt ℝ 2 (chart f) (pack4 s y 0))
    (h : ∀ᶠ b in 𝓝 y, ∀ v, HasDerivAt (fun r => f r v) (g b v) b)
    (hyy : HasDerivAt (fun r => g r 0) t.yy y)
    (hv : f y 0 = t.val) (hy : g y 0 = t.y)
    (hd : ∀ i, pd i (f y) 0 = t.D i)
    (hdy : ∀ i, pd i (g y) 0 = t.Dy i)
    (hdd : ∀ i j, pd i (pd j (f y)) 0 = t.DD i j) :
    Has (pack4 s y 0) (chart f) 1 t.two := by
  have d := cd.differentiableAt (by decide)
  let x := pack4 s y (0 : V 2)
  have h1 : pd 1 (chart f) =ᶠ[𝓝 x] chart g := by
    have hc : Tendsto (fun z => z 1) (𝓝 x) (𝓝 y) := (continuous_apply 1).continuousAt
    filter_upwards [diff_near cd, hc.eventually h] with z hz h
    induction z using pack4_cases
    have e := along_y hz
    simp only [chart_pack] at e ⊢
    exact e.unique (h _)
  have dg : DifferentiableAt ℝ (chart g) x :=
    (diff_pd cd 1).congr_of_eventuallyEq h1.symm
  have hs (i) : pd i (pd 0 (chart f)) x = 0 := by
    have e : pd 0 (chart f) =ᶠ[𝓝 x] fun _ => 0 :=
      (diff_near cd).mono fun _ h => chart0 h
    rw [e.pd_eq, pd_const]
  have ha (i : A) : pd i.succ.succ (pd 1 (chart f)) (pack4 s y 0) = t.Dy i := by
    rw [h1.pd_eq, along_a dg]; simpa only [chart_pack] using hdy i
  refine ⟨cd, by rw [chart_pack,hv,one_mul]; rfl, fun i => ?_, fun i j => ?_⟩
  · rw [one_mul]
    induction i using ef_cases
    · exact chart0 d
    · rw [h1.eq_of_nhds,chart_pack,hy]; rfl
    · rw [along_a d]; simp only [chart_pack,hd]; rfl
  · rw [one_mul]
    induction i using ef_cases
    · rw [pd_comm cd]
      exact hs j
    · induction j using ef_cases
      · exact hs _
      · rw [h1.pd_eq]
        have e := along_y dg
        simp only [chart_pack] at e
        exact e.unique hyy
      · rw [pd_comm cd]; exact ha _
    · induction j using ef_cases
      · exact hs _
      · exact ha _
      · rw [dd_a cd]; simp only [chart_pack,hdd]; rfl

end

/-- Two-jet of a curve. -/
structure Curve {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : ℝ → E) (y : ℝ) (v w : E) : Prop where
  cd : ContDiffAt ℝ 2 f y
  jets : ∃ g, (∀ᶠ t in 𝓝 y, HasDerivAt f (g t) t) ∧ g y = v ∧ HasDerivAt g w y

theorem Curve.map {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {f : ℝ → E} {y v w} (L : E →L[ℝ] F)
    (h : Curve f y v w) : Curve (fun t => L (f t)) y (L v) (L w) := by
  obtain ⟨g,k,e,d⟩ := h.jets
  exact ⟨L.contDiff.contDiffAt.comp y h.cd, _, k.mono fun _ ht =>
    L.hasFDerivAt.comp_hasDerivAt _ ht, congrArg L e, L.hasFDerivAt.comp_hasDerivAt _ d⟩

theorem Curve.leaf {b : Fiber} {s y : ℝ} {f : ℝ → Angular b m} {v w : Angular b m}
    (g : SO) (L : b.E →L[ℂ] ℂ) (h : Curve f y v w) :
    Has (pack4 s y 0) (fun z => L (f (z 1) (g * SO.r (tail2 z)))) 1
      (leaf g (f y) v w L).two := by
  let P (ξ) := (L.comp (Angular.eval (m := m) (g * SO.r ξ))).restrictScalars ℝ
  let L' := L.restrictScalars ℝ
  obtain ⟨a,ha,rfl,hw⟩ := h.jets
  refine has_chart (f := fun t ξ => L (Angular.read (f t) g ξ))
    (g := fun t ξ => L (Angular.read (a t) g ξ)) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · apply L'.contDiff.contDiffAt.comp
    exact Angular.contDiffAt_val (h.cd.comp _ (contDiffAt_apply ..))
      (contDiffAt_const.matrix_mul ((SO.contDiff_r.comp contDiff_tail2).contDiffAt))
  · exact ha.mono fun _ ht ξ => (P ξ).hasFDerivAt.comp_hasDerivAt _ ht
  · simp only [Angular.read_zero]
    exact ((L.comp (Angular.eval g)).restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt _ hw
  · rw [Angular.read_zero]; rfl
  · rw [Angular.read_zero]; rfl
  · exact fun _ => pd_clm_comp L' (Angular.d_read ..)
  · exact fun _ => pd_clm_comp L' (Angular.d_read ..)
  · intro i j
    rw [leaf_DD]
    exact dd_clm L' (Angular.contDiff_read _ _).contDiffAt ..

private theorem pd_c (i : A) :
    pd i SO.c = fun ξ => -(SO.c ξ ^ 2 / 2) * ξ i := by
  funext ξ
  rw [pd, SO.fderiv_c, dotProduct_single, mul_one]

private theorem dd_c (i j : A) : pd i (pd j SO.c) 0 = if i = j then -(2⁻¹) else 0 := by
  have h : DifferentiableAt ℝ SO.c 0 :=
    SO.contDiff_c.contDiffAt.differentiableAt one_ne_zero
  have k : DifferentiableAt ℝ (fun ξ => -(SO.c ξ ^ 2 / 2)) 0 := by
    simp only [div_eq_mul_inv]
    exact ((h.pow 2).mul_const _).neg
  rw [pd_c, pd_fun_mul k (differentiableAt_apply ..), pd_proj]
  simp [eq_comm]

private def cLeaf : Leaf :=
  ⟨1,0,0, fun _ => 0, fun _ => 0, fun i j => if i = j then -(2⁻¹) else 0⟩

private theorem cLeaf_DD (i j) : cLeaf.DD i j = if i = j then -(2⁻¹) else 0 := by
  simp [Leaf.DD,cLeaf,eq_comm]

private theorem cLeaf_two : cLeaf.two = rhoJet := by
  unfold Leaf.two rhoJet
  congr 1
  · funext i; fin_cases i <;> rfl
  · funext i j; fin_cases i <;> fin_cases j <;> rfl

theorem has_rho {s y : ℝ} :
    Has (pack4 s y 0) (fun z => (SO.c (tail2 z) : ℂ)) 1 rhoJet := by
  rw [← cLeaf_two]
  refine has_chart (f := fun _ ξ => Complex.ofRealCLM (SO.c ξ)) (g := fun _ _ => 0)
    ?_ (.of_forall fun _ _ => hasDerivAt_const _ _) (hasDerivAt_const _ _) ?_ rfl ?_ ?_ ?_
  · exact (Complex.ofRealCLM.contDiff.comp (SO.contDiff_c.comp contDiff_tail2)).contDiffAt
  · simp [cLeaf]
  · intro i
    rw [pd_clm_comp _ (SO.contDiff_c.differentiable one_ne_zero _), pd_c]
    simp [cLeaf]
  · intro; rw [pd_const]; rfl
  · intro i j
    rw [dd_clm _ SO.contDiff_c.contDiffAt, dd_c, cLeaf_DD]
    split <;> simp

/-! ## Whole-chart formula -/

def weight (ξ : V 2) (i : I) : ℝ := if 2 ≤ i then SO.c ξ else 1

theorem has_weight {s y : ℝ} (i : I) :
    Has (pack4 s y 0) (fun z => (weight (tail2 z) i : ℂ)) 1 (zJet i) := by
  unfold weight zJet
  split
  · exact has_rho
  simp only [Complex.ofReal_one]
  exact Has.const _

theorem blocks_pack (a b c d : ℝ) (M : Mat 2 2) :
    blocks a b c d M = of (cprepend (cprepend a b (fun _ => 0))
      (cprepend c d (fun _ => 0)) (fun i => cprepend 0 0 (M i))) := by
  ext i j
  fin_cases i <;> fin_cases j <;> rfl

theorem weight_a (ξ : V 2) (i : A) :
    weight ξ i.succ.succ = SO.c ξ := by fin_cases i <;> rfl

private theorem zoom_diag (ξ : V 2) : SO.zoom ξ = diagonal (weight ξ) := by
  ext i j
  rw [SO.zoom, angBlock, blocks_pack, of_apply]
  induction i using ef_cases <;> induction j using ef_cases <;> try rfl
  simp [cprepend_a, diagonal_apply, one_apply, weight_a]

theorem pull_zoom (M : Mat 4 4) (ξ : V 2) (i j) :
    pull M (SO.zoom ξ) i j = weight ξ i * weight ξ j * M i j := by
  rw [zoom_diag, pull, diagonal_transpose, mul_diagonal, diagonal_mul, mul_right_comm]

open Coord

private theorem has_base {x : V 4} {q : V 4 → ℝ} {p : Params}
    (hq : Has x (fun z => (q z : ℂ)) 1 (qJet p)) (i j) :
    Has x (fun z => (baseMat (q z) i j : ℂ)) 1 (baseJet p i j) := by
  induction i using ef_cases <;> induction j using ef_cases
  all_goals simp only [baseMat, blocks_pack, baseJet, of_apply, cprepend_a,
    cprepend_s, cprepend_y, Complex.ofReal_mul, Complex.ofReal_ofNat, Complex.ofReal_neg,
    Complex.ofReal_one, Complex.ofReal_zero]
  · exact (Has.const _).mul hq
  case ang.ang =>
    simp only [one_apply, apply_ite Complex.ofReal, Complex.ofReal_one, Complex.ofReal_zero]
    exact Has.const _
  all_goals exact Has.const _

section
variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] {f : ℝ → E × F} {y v w}

theorem Curve.fst (h : Curve f y v w) : Curve (fun t => (f t).1) y v.1 w.1 :=
  h.map (.fst ℝ E F)

theorem Curve.snd (h : Curve f y v w) : Curve (fun t => (f t).2) y v.2 w.2 :=
  h.map (.snd ℝ E F)
end

section
variable {s y : ℝ} {a q : V 4 → ℝ} {p : Params}
  {u : ℝ → Polar m} {v w : Polar m}

private theorem has_bare (g : SO)
    (hq : Has (pack4 s y 0) (fun z => (q z : ℂ)) 1 (qJet p)) (hu : Curve u y v w) (i j) :
    Has (pack4 s y 0)
      (fun z => Polar.eval (q z) (g * SO.r (tail2 z)) (u (z 1)) i j) 1
      (bare p (seed g (u y) v w) i j) := by
  have hf := hu.fst.fst.leaf (s := s) g (.id ..)
  have hv := hu.fst.snd.fst.leaf (s := s) g (.id ..)
  have hz (i) := hu.fst.snd.snd.leaf (s := s) g (compV i)
  simp only [Polar.eval_apply, Polar.asSource_apply, Source.eval_apply, Data.eval_apply,
    Angular.add_apply, Angular.smul_apply, Angular.zero_apply]
  induction i using ef_cases <;> induction j using ef_cases
  · exact ((Has.const 2).mul hv).add (((Has.const 4).mul hq).mul hf)
  · exact (Has.const (-2)).mul hf
  · exact hz _
  · exact (Has.const (-2)).mul hf
  · exact Has.const 0
  · exact Has.const 0
  · exact hz _
  · exact Has.const 0
  · rename_i i j
    simp only [bare, cprepend_a, seed_H]
    exact (hu.snd.leaf g (compH i j)).add (((Has.const 2).mul hf).mul (Has.const (kd i j)))

variable {G H : V 4 → Mat 4 4}

/-- Physical metric read and scalar background jets known. -/
structure Chart (s y : ℝ) (a q : V 4 → ℝ) (p : Params) (G : V 4 → Mat 4 4) : Prop where
  pos : 0 < a (pack4 s y 0)
  ha : Has (pack4 s y 0) (fun z => (a z : ℂ)) (a (pack4 s y 0)) (scaleJet p)
  hq : Has (pack4 s y 0) (fun z => (q z : ℂ)) 1 (qJet p)
  reads : ∀ᶠ z in 𝓝 (pack4 s y 0), G z = pull (a z • baseMat (q z)) (SO.zoom (tail2 z))

theorem Chart.metric_has (h : Chart s y a q p G) (i j) :
    Has (pack4 s y 0) (fun z => (G z i j : ℂ)) (a (pack4 s y 0)) (metric p i j) := by
  refine (h.ha.mul (((has_weight i).mul (has_weight j)).mul (has_base h.hq i j))).congr ?_
  filter_upwards [h.reads] with z hz
  rw [hz, pull_zoom, Matrix.smul_apply, smul_eq_mul, mul_left_comm]
  simp only [Complex.ofReal_mul]

theorem Chart.center (h : Chart s y a q p G) :
    G (pack4 s y 0) = a (pack4 s y 0) • baseMat (q (pack4 s y 0)) := by
  rw [h.reads.self_of_nhds, tail2_pack4, SO.zoom_zero]
  simp [pull]

theorem inv_scaled {c : ℝ} (hc : c ≠ 0) (q : ℝ) :
    (c • baseMat q)⁻¹ = c⁻¹ • (baseMat q)⁻¹ := by
  apply Matrix.inv_eq_left_inv
  rw [Matrix.smul_mul, Matrix.mul_smul, inv_smul_smul₀ hc]
  exact Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr (det_baseMat_ne _))

theorem Chart.val_q (h : Chart s y a q p G) :
    (q (pack4 s y 0) : ℂ) = p.q :=
  h.hq.val.trans (one_mul _)

theorem Chart.inverse_rel (h : Chart s y a q p G) :
    (Bridge.base (a (pack4 s y 0))⁻¹).mat (G (pack4 s y 0))⁻¹ (inverse p) := by
  rw [h.center, inv_scaled h.pos.ne', inv_baseMat]
  intro i j
  simp only [Bridge.base, Matrix.smul_apply, smul_eq_mul, Complex.ofReal_mul]
  congr 1
  rw [blocks_pack, inverse, of_apply, of_apply]
  induction i using ef_cases <;> induction j using ef_cases <;>
    simp [cprepend_a, cprepend_s, cprepend_y, h.val_q, apply_ite Complex.ofReal, one_apply, kd]

def entry (i j : I) : Mat 4 4 →L[ℝ] ℝ := (entryLinearMap ℝ ℝ i j).toContinuousLinearMap

theorem Chart.metric_rel (h : Chart s y a q p G)
    (hg : ContDiffAt ℝ 2 G (pack4 s y 0)) :
    (Bridge.base (a (pack4 s y 0))).jet (jet2 G (pack4 s y 0)) (metric p) := by
  let L i j := Complex.ofRealCLM.comp (entry i j)
  exact {
    val := fun i j => (h.metric_has i j).val
    d := fun k i j => (pd_clm_comp (L i j) (hg.differentiableAt (by decide))).symm.trans
      ((h.metric_has i j).d k)
    dd := fun k l i j => (dd_clm (L i j) hg k l).symm.trans ((h.metric_has i j).dd k l) }

variable (a q u) (lam : ℂ) (g : SO)

private def pert (i j : I) (z : V 4) : ℂ :=
  a z * (Complex.exp (-lam * z 0) * (weight (tail2 z) i * (weight (tail2 z) j : ℂ) *
    Polar.eval (q z) (g * SO.r (tail2 z)) (u (z 1)) i j))

/-- The physical-real variation determined by a mode, at a point of
the stereographic chart. -/
def model (b : A) (z : V 4) : Mat 4 4 :=
  pull (a z • realMat b (Complex.exp (-lam * z 0) •
    Polar.eval (q z) (g * SO.r (tail2 z)) (u (z 1)))) (SO.zoom (tail2 z))

variable {a q u lam g}

private theorem model_eq (b : A) (z : V 4) (i j) :
    model a q u lam g b z i j = part b (pert a q u lam g i j z) := by
  rw [model, pull_zoom, Matrix.smul_apply, realMat_apply, Matrix.smul_apply, smul_eq_mul,
    smul_eq_mul, pert, ← Complex.ofReal_mul, mul_left_comm (Complex.exp _),
    ← Complex.real_smul, map_smul, smul_eq_mul, ← Complex.real_smul, map_smul, smul_eq_mul,
    mul_left_comm]

private theorem var_has (h : Chart s y a q p G) (hu : Curve u y v w) (i j) :
    Has (pack4 s y 0) (pert a q u lam g i j)
      (a (pack4 s y 0) * Complex.exp (-lam * s))
      (varJet lam p (seed g (u y) v w) i j) :=
  h.ha.product ((Has.exp lam).mul
    (((has_weight i).mul (has_weight j)).mul (has_bare g h.hq hu i j)))

private def real (c : ℂ) (b : A) := (part b).comp (ContinuousLinearMap.mul ℝ ℂ c)

private theorem take {s : ℝ} {c : ℂ} {b : A} {x : ℝ} {y z : ℂ} (hx : x = part b y)
    (hy : y = s * c * z) : (Bridge.part (real c b) s).r x z := by
  rw [hy, mul_assoc, ← Complex.real_smul, map_smul] at hx
  exact hx

private theorem var_rel (h : Chart s y a q p G) (hu : Curve u y v w) {b : A}
    (hh : ContDiffAt ℝ 2 H (pack4 s y 0))
    (he : H =ᶠ[𝓝 (pack4 s y 0)] model a q u lam g b) :
    (Bridge.part (real (Complex.exp (-lam*s)) b) (a (pack4 s y 0))).jet
      (jet2 H (pack4 s y 0)) (varJet lam p (seed g (u y) v w)) := by
  have e i j : (fun z => entry i j (H z)) =ᶠ[𝓝 (pack4 s y 0)]
      fun z => part b (pert a q u lam g i j z) :=
    he.mono fun _ eq => (congrArg (entry i j) eq).trans (model_eq ..)
  have d := var_has (lam := lam) (g := g) h hu
  constructor
  · exact fun i j => take (e i j).eq_of_nhds (d i j).val
  · intro k i j
    have e' := (e i j).pd_eq (i := k)
    rw [pd_clm_comp _ (hh.differentiableAt (by decide)), pd_clm_comp _ (d i j).diff] at e'
    exact take e' ((d i j).d k)
  · intro k l i j
    have e' := ((e i j).pd l).pd_eq (i := k)
    rw [dd_clm _ hh, dd_clm _ (d i j).cd] at e'
    exact take e' ((d i j).dd k l)

/-- Evaluate the jet expression for the real linearized Ricci tensor.
Needs the background jets of scale and q and the radial jet of u. -/
theorem Chart.formula (h : Chart s y a q p G) (hu : Curve u y v w) {b : A}
    (hg : ContDiffAt ℝ 2 G (pack4 s y 0))
    (hh : ContDiffAt ℝ 2 H (pack4 s y 0))
    (he : H =ᶠ[𝓝 (pack4 s y 0)] model a q u lam g b) :
    dRicExpr (jet2 G (pack4 s y 0)) (jet2 H (pack4 s y 0)) =
      realMat b (Complex.exp (-lam * s) • Source.eval g (ric lam p (pack p (u y) v w))) := by
  have r := Bridge.dRic_rel h.pos.ne' (h.metric_rel hg) (var_rel h hu hh he) h.inverse_rel
  rw [algebra_angular] at r
  ext i j
  rw [realMat_apply, Matrix.smul_apply]
  exact (r i j).trans (one_mul _)

end

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Spec.Curvature
