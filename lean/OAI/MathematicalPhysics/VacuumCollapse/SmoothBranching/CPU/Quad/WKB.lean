module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.Quad.MixClosure
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.Quad.DriverAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.Tagged.Basic
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.UPar

/-!
# Gate expansion: WKB algebra

Here we define the expansion used to make a driver, for both logic gates
and writing gates (see Cn, Cs). We also give the abstract
control of the expansion (shared between shape, costs, reader
polynomiality and feasibility) and leading comparison to the quartic
kernel.

The first part here is purely local algebra. In particular,
this is internal: for any settings supplied.

* Scaled coordinate variables are those of the canvas. Work in the
  ring `P` of functions of variables and tags. The intended polynomial
  shape and tag multilinearity are imposed separately.
* On a slot set S, `cov` is the derivative rule, incorporating wavelength
  scaling h, tag shift, and an external prefactor
  `T^tPower(S) * ∏ carrier exponential`.
  `F` is the resulting wave operator (h² scaling, prefactor removed).
* Invert at pairs/triples by dividing by a principal denominator
  (`den`) with a geometric sum of corrections (`G`).
* Quadratic and higher sources are formed directly by scaled jet mixing.
  See also `mix_transform`.
* This defines the proper-slot solutions `waves`. Driver output is just
  `emit`, the final mixed source still in exponential-amplitude and
  scaled convention (`Cell.source` for decoding).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.Quad.WKB

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section

noncomputable section
open scoped Ultra.UPar
section

open Cc WJ EAlg Ultra
open scoped Matrix.Norms.Elementwise FastInstances FastInstances.Elementwise

abbrev Args := Vars → ℝ
abbrev JetIx4 := JetIx SymIx
abbrev Table4 (K : Type) := Table JetIx4 SymIx K

def R (f : Args → ℝ) : P := fun a _ => f a
def imag : P := fun _ _ => Complex.I

/-- A linear variant of partial differentiation. This small technicality
makes the recursion especially simple: linearity even without threading
any shape assumptions through the iterates. -/
theorem exists_D (i : Vars) :
    ∃ L : P →ₗ[ℝ] P, ∀ (p : P), (∀ t, Differentiable ℝ (p · t)) → L p = Tagged.diff i p := by
  let S : Submodule ℝ P := {
    carrier := {p | ∀ t, Differentiable ℝ (p · t)}
    add_mem' := fun h g t => (h t).add (g t)
    zero_mem' := fun _ => differentiable_const _
    smul_mem' := fun c _ h t => (h t).const_smul c }
  let L : S →ₗ[ℝ] P := {
    toFun p := Tagged.diff i p
    map_add' p q := funext fun x => funext fun t => pd_add (p.2 t x) (q.2 t x)
    map_smul' c p := funext fun x => funext fun t => pd_const_smul c }
  obtain ⟨M, e⟩ := L.exists_extend
  exact ⟨M, fun p h => LinearMap.congr_fun e ⟨p, h⟩⟩

def diff (i : Vars) : P →ₗ[ℝ] P := (exists_D i).choose

theorem diff_eq (i : Vars) {d S} {p : P} (hp : Tagged.Shape d S p) :
    diff i p = Tagged.diff i p :=
  (exists_D i).choose_spec _ fun t => (hp.poly t).differentiable

/-- Local data. We'll use polynomials as LC and Taylor tables; in
relative coordinates (not rescaled). -/
structure Setup where
  w : Canvas
  h : ℝ
  s : V 2
  lin : V 4 → LC SymIx ℝ
  tab : V 4 → Table4 ℝ
  den : Slots → ℝ
  /-- Extra multiple of the V-phase in the write-triple divisor. -/
  b : Slots → ℝ

@[upar_def] def depth : Hy ℕ := giant 1201

def angles (a : Args) : V 2 := fun i => a (.angle i)

namespace Setup

variable [UIdx] (s : Setup)

/-! ## Covariant derivatives -/

/-- Relative point read from the variables. -/
def x (a : Args) : V 4 :=
  fun i => s.h ^ s.w.spread * a (.x i)

/-- Reciprocal stand-in. -/
def ti (a : Args) : ℝ :=
  if s.w.write then a .recip / s.h ^ (1.1 * Param.δ) else 1

def T (a : Args) : ℝ :=
  s.w.T (s.x a)

/-- h times the phase multiplier used in `Canvas.carrier`. -/
def freqAmp (ℓ : V 2) (j : Fin 4) : ℝ :=
  Hb.sign j * (1 + s.s ⬝ᵥ ℓ) + s.h * (harm ℓ j / s.h ^ (3 * Param.α))

def k (S : Slots) (a : Args) : V 4 :=
  ∑ j ∈ S, s.freqAmp (angles a) j • grad (s.w.U j) (s.x a)

/-- h times physical derivative of a variable. In particular
the reciprocal derivative uses the reciprocal. -/
def flow (i : Fin 4) : Vars → Args → ℝ
  | .x j => fun _ => if i = j then s.h / s.h ^ s.w.spread else 0
  | .v => fun a => (s.h / s.h ^ (0.06 : ℝ)) * pd i s.w.V (s.x a)
  | .recip => fun a => -(a .recip) * s.ti a * (s.h * pd i s.w.T (s.x a))
  | .angle _ => fun _ => 0

/-- Cost of shifting the tag in slot j. -/
def shiftRate (i j : Fin 4) (a : Args) : ℝ :=
  (s.h / s.h ^ s.w.tagPower j) * pd i (s.w.arg j) (s.x a)

def chain (S : Slots) (i : Fin 4) (p : P) : P :=
  (∑ j, R (s.flow i j) * diff j p) +
  ∑ j ∈ S, R (s.shiftRate i j) * Tagged.shift j p

/-- Logarithmic contribution from the T power. -/
def logT (S : Slots) (i : Fin 4) (a : Args) : ℝ :=
  tPower S * s.ti a * (s.h * pd i s.w.T (s.x a))

def slow (S : Slots) (i : Fin 4) (p : P) : P :=
  R (s.logT S i) * p + s.chain S i p

def ik (S : Slots) (i : Fin 4) : P :=
  imag * R (fun a => s.k S a i)

def cov (S : Slots) (i : Fin 4) (p : P) : P :=
  s.ik S i * p + s.slow S i p

def slower (S : Slots) (i j : Fin 4) (p : P) : P :=
  s.ik S i * s.slow S j p + s.slow S i (s.cov S j p)

theorem cov_cov (S : Slots) (i j : Fin 4) (p : P) :
    s.cov S i (s.cov S j p) =
      -(R (fun a => s.k S a i) * R (fun a => s.k S a j)) * p + s.slower S i j p := by
  have ii : imag * imag = (-1 : P) := funext fun _ => funext fun _ => Complex.I_mul_I
  have ikik : s.ik S i * s.ik S j =
      -(R (fun a => s.k S a i) * R (fun a => s.k S a j)) := by
    rw [ik, ik, mul_mul_mul_comm, ii, neg_one_mul]
  rw [slower, cov, cov, mul_add, ← mul_assoc, ikik, add_assoc]

theorem cov_add (S : Slots) (i : Fin 4) (p q : P) :
    s.cov S i (p + q) = s.cov S i p + s.cov S i q := by
  have e (j : Fin 4) : Tagged.shift j (p + q) = Tagged.shift j p + Tagged.shift j q := rfl
  simp only [cov, slow, chain, e, map_add, mul_add, Finset.sum_add_distrib]
  abel

/-- Slot jet coordinate as a polynomial. -/
def column (S : Slots) (v : Cell) : JetIx4 → P
  | (.val, k) => v k
  | (.d i, k) => s.cov S i (v k)
  | (.dd i j, k) => s.cov S i (s.cov S j (v k))

/-- Evaluated slot jet. -/
def jet (S : Slots) (v : Cell) (a : Args) (t : Tagged.Tags) : Jet2 (Ten ℂ) :=
  uncoords fun i => s.column S v i a t

theorem coords_jet (S : Slots) (v : Cell) (a : Args) (t : Tagged.Tags) :
    coords (s.jet S v a t) = fun i => s.column S v i a t := coords_uncoords _

theorem jet_add (S : Slots) (u v : Cell) (a : Args) (t : Tagged.Tags) :
    s.jet S (u + v) a t = s.jet S u a t + s.jet S v a t := by
  simp only [jet, uncoords, column, Pi.add_apply, cov_add]
  rfl

/-! ## Regularized wave operator -/

def L (a : Args) : LC SymIx ℂ :=
  hLC s.h (s.lin (s.x a))

def F (S : Slots) (v : Cell) : Cell :=
  fun i a t => (s.L a).resid (s.jet S v a t) i

/-- Regularizing scalar. At physical points this is exactly den times
the pole factor (T at write triples, 1 elsewhere). In general, it
allows for the extra contribution of the V-phase. -/
def model (S : Slots) (a : Args) : ℝ :=
  s.den S * pole S (s.T a) +
    s.b S * (s.w.V (s.x a) - s.h ^ (0.06 : ℝ) * a .v)

/-- On physical arguments, F divided by the pole factor, minus den times
the input. This extension in the polynomial variables has good gain,
including when V and its stand-in disagree. -/
def G (S : Slots) (v : Cell) : Cell :=
  fun k => R (fun a => pole S (s.ti a)) * (s.F S v k - R (s.model S) * v k)

theorem F_add (S : Slots) (u v : Cell) :
    s.F S (u + v) = s.F S u + s.F S v := by
  funext i a t
  simp only [F, jet_add, LC.resid_add, Pi.add_apply]

theorem G_add (S : Slots) (u v : Cell) :
    s.G S (u + v) = s.G S u + s.G S v := by
  funext k
  simp only [G, F_add, Pi.add_apply, mul_add, mul_sub]
  abel

/-! Splitting off the symbol to see the gain. -/

def symbol (S : Slots) (a : Args) : ℝ :=
  bil (s.lin (s.x a)).a (s.k S a) (s.k S a)

def gap (S : Slots) (a : Args) : ℝ :=
  s.symbol S a - s.model S a

def rest (S : Slots) (v : Cell) : Cell :=
  fun k =>
    (∑ i, ∑ j, R (fun a => (s.lin (s.x a)).a i j) * s.slower S i j (v k)) + (
      (∑ i, ∑ l, (R fun a => s.h * (s.lin (s.x a)).b i k l) * s.cov S i (v l)) +
      ∑ l, (R fun a => s.h ^ 2 * (s.lin (s.x a)).c k l) * v l)

private theorem principal (S : Slots) (v : Cell) (a : Args) (t : Tagged.Tags) (k : SymIx) :
    boxJet (s.L a).a (s.jet S v a t).2 k =
      -((s.symbol S a : ℂ) * v k a t) +
        ∑ i, ∑ j, ((s.lin (s.x a)).a i j : ℂ) * s.slower S i j (v k) a t := by
  change (∑ i, ∑ j, (s.lin (s.x a)).a i j •
    (fun l => s.cov S i (s.cov S j (v l)) a t)) k = _
  simp only [symbol, bil, Matrix.mulVec, dotProduct, Finset.mul_sum,
    Complex.ofReal_sum, Complex.ofReal_mul, Finset.sum_mul, ← Finset.sum_neg_distrib,
    ← Finset.sum_add_distrib, Finset.sum_apply]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  simp only [Pi.smul_apply, Complex.real_smul, cov_cov, Pi.add_apply, Pi.mul_apply,
    Pi.neg_apply, R]
  ring

theorem F_eq (S : Slots) (v : Cell) (k : SymIx) :
    s.F S v k = R (s.symbol S) * v k - s.rest S v k := by
  funext a t
  rw [F, LC.resid, Pi.neg_apply, Pi.add_apply, principal, add_assoc, neg_add', neg_neg]
  simp only [Pi.sub_apply, Pi.mul_apply, rest, Pi.add_apply, Finset.sum_apply, R]
  simp only [LC.lower, Matrix.mulVec, dotProduct, Pi.add_apply, Finset.sum_apply,
    L, hLC, LC.b, LC.c, LC.toComplex, Pi.smul_apply, Matrix.smul_apply, Matrix.map_apply,
    Complex.real_smul, Complex.ofReal_mul]
  rfl

theorem G_eq (S : Slots) (v : Cell) (k : SymIx) :
    s.G S v k = R (fun a => pole S (s.ti a)) * (R (s.gap S) * v k - s.rest S v k) := by
  have e : R (s.gap S) = R (s.symbol S) - R (s.model S) :=
    funext fun _ => funext fun _ => Complex.ofReal_sub ..
  rw [G, F_eq, e, sub_mul, sub_right_comm]

/-! ## Iterating and mixing -/

/-- Residual updates when solving (`den + G`) v = f. -/
def err (S : Slots) (f : Cell) : ℕ → Cell
  | 0 => f
  | n + 1 => -s.G S ((s.den S)⁻¹ • err S f n)

/-- Accumulated solution. -/
def solve (S : Slots) (f : Cell) : ℕ → Cell
  | 0 => 0
  | n + 1 => solve S f n + (s.den S)⁻¹ • s.err S f n

theorem solve_err {S : Slots} (hne : s.den S ≠ 0) (f : Cell) (n : ℕ) :
    s.den S • s.solve S f n + s.G S (s.solve S f n) = f - s.err S f n := by
  induction n with
  | zero =>
    rw [solve, err, smul_zero, zero_add, sub_self]
    simpa using (s.G_add S 0 0).symm
  | succ n ih =>
    rw [solve, err, G_add, smul_add, smul_inv_smul₀ hne, add_add_add_comm, ih,
      sub_neg_eq_add, ← add_assoc, sub_add_cancel]

def bookAt (a : Args) : Table4 ℂ :=
  hTable s.h (s.tab (s.x a))

def book : Table4 P :=
  fun n i j a _ => s.bookAt a n i j

def source (v : Slots → Cell) (S : Slots) : Cell :=
  mix s.book (fun A => s.column A (v A)) S (weight S (R s.T))

def waves (z : Fin 4 → Cell) : Slots → Cell :=
  slotRoll z (fun v S => s.solve S (s.source v S) depth)

/-- Right hand side in scaled normalization. -/
def rhs (z : Fin 4 → Cell) (S : Slots) : Cell :=
  s.source (s.waves z) S

/-- Driver value. -/
def emit (z : Fin 4 → Cell) : Cell :=
  s.rhs z Finset.univ

theorem waves_singleton (z : Fin 4 → Cell) (i : Fin 4) :
    s.waves z {i} = z i :=
  slotRoll_singleton _ _ _

theorem waves_step (z : Fin 4 → Cell) {S : Slots} (hS : 2 ≤ S.card) :
    s.waves z S = s.solve S (s.rhs z S) depth :=
  slotRoll_step z _ hS fun _ _ h => congrArg (s.solve S · depth)
    (mix_congr_input fun _ ha ha' => congrArg _ (h _ ha ha'))

def tail (z : Fin 4 → Cell) (S : Slots) : Cell :=
  s.err S (s.rhs z S) depth

theorem waves_eq (z : Fin 4 → Cell) {S : Slots} (hS : 2 ≤ S.card) (hne : s.den S ≠ 0) :
    s.den S • s.waves z S + s.G S (s.waves z S) = s.rhs z S - s.tail z S := by
  rw [s.waves_step z hS]
  exact s.solve_err hne _ _

theorem rhs_eval (z : Fin 4 → Cell) (S : Slots) (a : Args) (t : Tagged.Tags) :
    (s.rhs z S).eval a t =
      mix (s.bookAt a) (fun A => coords (s.jet A (s.waves z A) a t)) S
        (weight S (s.T a : ℂ)) := by
  let ev : P →+* ℂ :=
    (Pi.evalRingHom (fun _ => ℂ) t).comp (Pi.evalRingHom (fun _ => Tagged.Tags → ℂ) a)
  have hw : (fun n p => ev (weight S (R s.T) n p)) = weight S (s.T a : ℂ) := by
    funext n p
    unfold weight
    split
    · rfl
    · exact map_one _
  funext j
  simp only [coords_jet]
  change ev (s.rhs z S j) = _
  rw [rhs, source, map_mix, hw]
  rfl

/-! ## Physical interpretation

Still in relative coordinates (before translating by the mark).
We separate the ordinary derivative calculation from tag handling:
we show that if the tags really implement `chain` on a neighborhood,
the actual physical jet at a point agrees.
-/

open Filter Topology
open scoped ContDiff

abbrev args (ℓ : V 2) : V 4 → Args := s.w.vars s.h ℓ

def phase (ℓ : V 2) (S : Slots) (X : V 4) : ℝ :=
  ∑ j ∈ S, s.freqAmp ℓ j * s.w.U j X

def phasor (ℓ : V 2) (X : V 4) (j : Fin 4) : ℂ :=
  Micro.cis (s.w.carrier s.h s.s ℓ j X)

def pre (ℓ : V 2) (S : Slots) (X : V 4) : ℂ :=
  factor S (s.w.T X) (s.phasor ℓ X)

/-- Physical field reconstructed from a Cell on S. -/
def field (ℓ : V 2) (t : V 4 → Tagged.Tags) (S : Slots) (v : Cell) : CFld :=
  fun X => s.pre ℓ S X • v.eval (s.args ℓ X) (t X)

theorem field_singleton (ℓ : V 2) (t : V 4 → Tagged.Tags) (i : Fin 4)
    (v : Cell) (X : V 4) :
    s.field ℓ t {i} v X = v.leaf s.w s.h s.s ℓ X (t X) i := by
  simp only [field, pre, factor, tPower_singleton, Finset.prod_singleton, smul_assoc, Cell.leaf,
    phasor]
  split
  · rw [zpow_ofNat]
  · rw [zpow_zero]

theorem prod_phasor (ℓ : V 2) (S : Slots) (X : V 4) :
    ∏ i ∈ S, s.phasor ℓ X i = Micro.cis (∑ i ∈ S, s.w.carrier s.h s.s ℓ i X) := by
  simp only [phasor, Micro.cis, Complex.ofReal_sum, Finset.mul_sum, Complex.exp_sum]

theorem decode (ℓ : V 2) (t : Tagged.Tags) (v : Cell) (X : V 4) :
    v.source s.w s.h s.s ℓ X t =
      (s.h ^ 2)⁻¹ • s.pre ℓ Finset.univ X • v.eval (s.args ℓ X) t := by
  rw [Cell.source, pre, factor, tPower_univ, zpow_one, prod_phasor, smul_assoc, smul_smul,
    div_eq_inv_mul]

theorem pre_eq {s : Setup} (hh : 0 < s.h) (ℓ : V 2) (S : Slots) :
    s.pre ℓ S = fun X => (s.w.T X ^ tPower S) • Micro.cis (s.phase ℓ S X / s.h) := by
  funext X
  have e : s.phase ℓ S X / s.h = ∑ i ∈ S, s.w.carrier s.h s.s ℓ i X := by
    rw [phase, Finset.sum_div]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [freqAmp, Canvas.carrier, mul_comm _ (s.w.U i X), mul_div_assoc, add_div,
      mul_div_cancel_left₀ _ hh.ne', mul_comm]
  rw [pre, factor, prod_phasor, e]

structure Here (X : V 4) : Prop where
  h : 0 < s.h
  shape : s.w.Shape
  nz : s.w.T X ≠ 0

namespace Here

variable {s} {X : V 4} (hx : s.Here X)

include hx

theorem near : ∀ᶠ Y in 𝓝 X, s.Here Y :=
  ((hx.shape.T.differentiable X).continuousAt.eventually_ne hx.nz).mono fun _ hy =>
    ⟨hx.h, hx.shape, hy⟩

theorem x_args (ℓ : V 2) : s.x (s.args ℓ X) = X := by
  funext i
  exact mul_div_cancel₀ _ (Real.rpow_pos_of_pos hx.h _).ne'

theorem T_args (ℓ : V 2) : s.T (s.args ℓ X) = s.w.T X := by
  rw [T, hx.x_args]

theorem ti_args (ℓ : V 2) : s.ti (s.args ℓ X) = (s.w.T X)⁻¹ := by
  by_cases hw : s.w.write
  · simp only [ti, args, Canvas.vars, ite_eq_left hw]
    rw [div_right_comm, div_self (Real.rpow_pos_of_pos hx.h _).ne', one_div]
  · simp only [ti, Canvas.T, ite_eq_right hw, inv_one]

theorem model_args (ℓ : V 2) (S : Slots) :
    s.model S (s.args ℓ X) = s.den S * pole S (s.w.T X) := by
  have hv : s.h ^ (0.06 : ℝ) * s.args ℓ X .v = s.w.V X :=
    mul_div_cancel₀ _ (Real.rpow_pos_of_pos hx.h _).ne'
  rw [model, hx.x_args, hx.T_args, hv, sub_self, mul_zero, add_zero]

theorem F_eval (ℓ : V 2) (S : Slots) (v : Cell) (t : Tagged.Tags) :
    (s.F S v).eval (s.args ℓ X) t =
      pole S (s.w.T X) • (s.den S • v + s.G S v).eval (s.args ℓ X) t := by
  have ep : pole S (s.w.T X) * pole S (s.w.T X)⁻¹ = 1 := by
    unfold pole
    split
    · exact mul_inv_cancel₀ hx.nz
    · exact one_mul _
  funext k
  simp only [Cell.eval, G, Pi.add_apply, Pi.mul_apply, Pi.smul_apply, Pi.sub_apply,
    Complex.real_smul, R, hx.ti_args, hx.model_args]
  rw [mul_add, ← mul_assoc, ← Complex.ofReal_mul,
    ← mul_assoc _ _ (_ - _), ← Complex.ofReal_mul, ep,
    Complex.ofReal_one, one_mul, mul_comm _ (s.den S), add_sub_cancel]

theorem solved (ℓ : V 2) (z : Fin 4 → Cell) {S : Slots} (hS : 2 ≤ S.card)
    (hne : s.den S ≠ 0) (t : Tagged.Tags) :
    (hLC s.h (s.lin X)).resid (s.jet S (s.waves z S) (s.args ℓ X) t) =
      pole S (s.w.T X) •
        ((s.rhs z S).eval (s.args ℓ X) t - (s.tail z S).eval (s.args ℓ X) t) := by
  have e := hx.F_eval ℓ S (s.waves z S) t
  rw [s.waves_eq z hS hne] at e
  have el : hLC s.h (s.lin X) = s.L (s.args ℓ X) := by rw [L, hx.x_args]
  rw [el]
  exact e

theorem pow_cd (m : ℤ) : ContDiffAt ℝ ∞ (fun Y => s.w.T Y ^ m) X := by
  have ht := hx.shape.T.contDiff (k := ∞) |>.contDiffAt (x := X)
  cases m with
  | ofNat n => exact ht.pow n
  | negSucc n => exact (ht.pow (n + 1)).inv (pow_ne_zero _ hx.nz)

theorem pow_pd (i : Fin 4) (m : ℤ) :
    pd i (fun Y => s.w.T Y ^ m) X =
      m * (s.w.T X ^ m * (s.w.T X)⁻¹) * pd i s.w.T X := by
  have e := (hasDerivAt_zpow m _ (.inl hx.nz)).comp_hasFDerivAt X
    (hx.shape.T.differentiable X).hasFDerivAt
  rw [zpow_sub_one₀ hx.nz] at e
  exact DFunLike.congr_fun e.fderiv _

theorem args_cd (ℓ : V 2) : ContDiffAt ℝ ∞ (s.args ℓ) X := by
  apply contDiffAt_pi.mpr
  intro j
  cases j with
  | x j => exact ((contDiff_apply ℝ ℝ j).div_const _).contDiffAt
  | v => exact (hx.shape.V.contDiff.div_const _).contDiffAt
  | recip =>
    by_cases hw : s.w.write
    · simp only [args, Canvas.vars, ite_eq_left hw]
      exact contDiffAt_const.div hx.shape.T.contDiff.contDiffAt hx.nz
    · simp only [args, Canvas.vars, ite_eq_right hw]
      exact contDiffAt_const
  | angle => exact contDiffAt_const

theorem args_pd (ℓ : V 2) (i : Fin 4) (j : Vars) :
    s.h * pd i (fun Y => s.args ℓ Y j) X = s.flow i j (s.args ℓ X) := by
  cases j with
  | x j =>
    simp only [args, Canvas.vars, div_eq_inv_mul, pd_const_mul, pd_proj, flow]
    by_cases h : i = j
    · rw [ite_eq_left h.symm, ite_eq_left h, mul_one, mul_comm]
    · rw [ite_eq_right (Ne.symm h), ite_eq_right h, mul_zero, mul_zero]
  | v =>
    simp only [flow, hx.x_args]
    simp only [args, Canvas.vars, div_eq_inv_mul, pd_const_mul]
    ring
  | recip =>
    simp only [flow, hx.ti_args, hx.x_args]
    by_cases hw : s.w.write
    · simp only [args, Canvas.vars, ite_eq_left hw, div_eq_mul_inv, ← zpow_neg_one]
      rw [pd_const_mul, hx.pow_pd, zpow_neg_one]
      push_cast
      ring
    · simp only [args, Canvas.vars, ite_eq_right hw, pd_const, mul_zero, neg_zero, zero_mul]
  | angle =>
    simp only [args, Canvas.vars, pd_const, mul_zero, flow]

theorem phase_cd (ℓ : V 2) (S : Slots) :
    ContDiffAt ℝ ∞ (s.phase ℓ S) X :=
  ContDiffAt.sum fun j _ => contDiffAt_const.mul (hx.shape.U j).contDiff.contDiffAt

theorem grad_phase (ℓ : V 2) (S : Slots) :
    grad (s.phase ℓ S) X = s.k S (s.args ℓ X) := by
  funext i
  rw [grad]
  unfold phase
  simp only [k, hx.x_args, Finset.sum_apply, Pi.smul_apply]
  rw [pd_fun_sum (fun j _ => ((hx.shape.U j).differentiable X).const_mul _)]
  simp only [pd_const_mul]
  rfl

theorem carrier_cd (ℓ : V 2) (S : Slots) :
    ContDiffAt ℝ ∞ (fun Y => Micro.cis (s.phase ℓ S Y / s.h)) X :=
  (contDiffAt_const.mul (Complex.ofRealCLM.contDiff.comp_contDiffAt X
    ((hx.phase_cd _ _).div_const _))).cexp

theorem pre_cd (ℓ : V 2) (S : Slots) : ContDiffAt ℝ ∞ (s.pre ℓ S) X := by
  rw [pre_eq hx.h]
  exact (hx.pow_cd _).smul (hx.carrier_cd ℓ S)

theorem carrier_pd (ℓ : V 2) (S : Slots) (i : Fin 4) :
    (s.h : ℂ) * pd i (fun Y => Micro.cis (s.phase ℓ S Y / s.h)) X =
      Micro.cis (s.phase ℓ S X / s.h) * (Complex.I * s.k S (s.args ℓ X) i) := by
  let f := s.phase ℓ S
  let g (t : ℝ) := Micro.cis (t / s.h)
  have hg : HasDerivAt g (g (f X) * (Complex.I * ((1 / s.h : ℝ) : ℂ))) (f X) :=
    (((hasDerivAt_id' (f X)).div_const s.h).ofReal_comp.const_mul _).cexp
  have e : pd i (g ∘ f) X =
      pd i f X • (g (f X) * (Complex.I * ((1 / s.h : ℝ) : ℂ))) :=
    DFunLike.congr_fun (hg.hasFDerivAt.comp X
      ((hx.phase_cd ℓ S).differentiableAt (by simp)).hasFDerivAt).fderiv _
  rw [← hx.grad_phase]
  change (s.h : ℂ) * pd i (g ∘ f) X = g (f X) * (Complex.I * pd i f X)
  rw [e, Complex.real_smul, one_div, Complex.ofReal_inv]
  have hz : (s.h : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hx.h.ne'
  field_simp

theorem pre_pd (ℓ : V 2) (S : Slots) (i : Fin 4) :
    (s.h : ℂ) * pd i (s.pre ℓ S) X =
      s.pre ℓ S X *
        (Complex.I * s.k S (s.args ℓ X) i + s.logT S i (s.args ℓ X)) := by
  rw [pre_eq hx.h, pd_fun_smul ((hx.pow_cd _).differentiableAt (by simp))
    ((hx.carrier_cd ℓ S).differentiableAt (by simp))]
  simp only [Complex.real_smul]
  rw [mul_add, mul_left_comm _ _ (pd _ _ _), hx.carrier_pd, mul_add, logT,
    hx.ti_args, hx.x_args, hx.pow_pd]
  simp only [Complex.ofReal_mul]
  ring

end Here

/-- The variable and tag derivative rule is valid here. -/
structure Tracks (ℓ : V 2) (t : V 4 → Tagged.Tags) (X : V 4) (S : Slots) (p : P) : Prop where
  cd : ContDiffAt ℝ ∞ (fun Y => p (s.args ℓ Y) (t Y)) X
  rule (i : Fin 4) :
    ∀ᶠ Y in 𝓝 X, (s.h : ℂ) * pd i (fun Z => p (s.args ℓ Z) (t Z)) Y =
      s.chain S i p (s.args ℓ Y) (t Y)

omit [UIdx] in
theorem diff_near {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {X : V 4} {f : V 4 → E}
    (hf : ContDiffAt ℝ ∞ f X) : ∀ᶠ Y in 𝓝 X, DifferentiableAt ℝ f Y :=
  ((hf.of_le (show 1 ≤ (∞ : ℕ∞ω) by simp)).eventually (by simp)).mono fun _ hy =>
    hy.differentiableAt one_ne_zero

namespace Here
open SmoothBranching.Extensions

variable {s} {X : V 4} (hx : s.Here X)
  {ℓ : V 2} {t : V 4 → Tagged.Tags} {S : Slots} {v : Cell}
  (hv : ∀ k, s.Tracks ℓ t X S (v k))

include hx hv

theorem field_cd : ContDiffAt ℝ ∞ (s.field ℓ t S v) X :=
  contDiffAt_pi.mpr fun k => (hx.pre_cd ℓ S).mul (hv k).cd

theorem field_pd (i : Fin 4) :
    s.h • pd i (s.field ℓ t S v) =ᶠ[𝓝 X] s.field ℓ t S (fun k => s.cov S i (v k)) := by
  unfold EventuallyEq
  simp only [funext_iff]
  refine eventually_all.mpr fun k => ?_
  filter_upwards [hx.near, diff_near (hx.field_cd hv), diff_near (hv k).cd, (hv k).rule i]
    with Y hy hf hd he
  rw [Pi.smul_apply, Pi.smul_apply, ← pd_apply hf]
  simp only [field, Pi.smul_apply, smul_eq_mul, Cell.eval]
  rw [pd_fun_mul ((hy.pre_cd ℓ S).differentiableAt (by simp)) hd, Complex.real_smul,
    mul_add, ← mul_assoc, hy.pre_pd]
  rw [mul_left_comm _ (s.pre ℓ S Y) (pd _ _ _), he]
  simp only [cov, ik, slow, Pi.mul_apply, Pi.add_apply, imag, R]
  ring

/-- The column really yields the physical two-jet. -/
theorem field_jet (hv' : ∀ j k, s.Tracks ℓ t X S (s.cov S j (v k))) :
    hJet s.h (j2 (s.field ℓ t S v) X) = s.pre ℓ S X • s.jet S v (s.args ℓ X) (t X) := by
  refine Prod.ext (Prod.ext rfl (funext fun i => (hx.field_pd hv i).eq_of_nhds))
    (funext fun i => funext fun j => ?_)
  change s.h ^ 2 • pd i (pd j (s.field ℓ t S v)) X = _
  rw [sq, mul_smul, ← pd_const_smul, (hx.field_pd hv j).pd_eq]
  exact (hx.field_pd (hv' j) i).eq_of_nhds

end Here

end Setup
end

/-!
# Control of the gate expansion

Shared proof of polynomial form, valuation estimates, polynomiality
on reader arcs and feasibility. We work over an abstract graded ring test
(`Tagged.Test`, `Tagged.Good`), including the hyperfinite induction
over WKB order.

This file proves sufficiency of a test on the settings:

* `Base`: control of inputs (all "slow" polynomials, scalars).
* `Valid`: additionally principal cancellation to some accuracy,
  relevant for the valuation estimate.

The corrections then gain at least 100ι each time (even at a writing
triple, where we also pay for the pole). The file also gives the estimates
for all intermediate waves and the final driver result, as well as a
strong bound on the residual.
-/

section
open scoped Ultra.LocalTactic

open Cc WJ EAlg Ultra Tagged
open Param (α δ σ0 ι e)
open scoped Matrix.Norms.Elementwise FastInstances FastInstances.Elementwise

def Plays (S : Slots) : Prop := 2 ≤ S.card ∧ S.card < 4

/-- The basic gain we'll use. -/
@[upar_def] def fee : Hy ℝ := 100 * ι

/-- Cost of using the reciprocal. -/
def toll (w : Bool) : Hy ℝ := if w then 1.1 * δ else 0

/-- Cost of paying for a pole. -/
def rent (w : Bool) (S : Slots) : Hy ℝ := if S.card = 3 then toll w else 0

/-- Minimum gain of slow derivatives. -/
@[upar_def] def gain (w : Bool) : Hy ℝ := fee + toll w

/-- Small list of exponents used in the expansion. -/
inductive Power
  | recip | v | spread | tag (j : Fin 4) | harmonic

def exponent (w : Bool) [UIdx] : Power → ℝ
  | .recip => toll w
  | .v => 0.06
  | .spread => if w then 0.86 * δ else 1.5 * σ0
  | .tag j => if w then (if j = 0 then 3 * α else 0.9 * δ) else 1 - e / 4
  | .harmonic => 3 * α

section
variable (w : Bool)

theorem toll_bounds : Ev (0 ≤ toll w ∧ gain w + toll w ≤ 1) := by
  cases w <;> simp only [gain, toll, Bool.false_eq_true, ↓reduceIte] <;> upar

theorem toll_nn : Ev (0 ≤ toll w) := (toll_bounds w).mono fun h => h.1

theorem gain_bounds : Ev (fee ≤ gain w ∧ gain w ≤ 1) := by
  upar [toll_bounds w]

theorem rent_le (S : Slots) : Ev (rent w S ≤ toll w) := by
  by_cases h : S.card = 3
  · simp only [rent, ite_eq_left h]
    upar
  · simp only [rent, ite_eq_right h]
    exact toll_nn _

theorem exponent_bounds (p : Power) :
    Ev (0 ≤ exponent w p ∧ exponent w p ≤ 1 - gain w) := by
  cases p with
  | tag j =>
    cases w <;> simp only [gain, toll, exponent, Bool.false_eq_true, ↓reduceIte]
    · upar
    · by_cases h : j = 0
      · simp only [ite_eq_left h]; upar
      · simp only [ite_eq_right h]; upar
  | _ =>
    cases w <;> simp only [gain, toll, exponent, Bool.false_eq_true, ↓reduceIte] <;> upar

end

structure Base (T : Test driverLvl) (w : Bool) (s : TV Setup) : Prop where
  write : T.On (s.w.write = w)
  h : T.ok 1 s.h
  pow (p : Power) : T.ok (exponent w p) (Complex.ofReal (s.h ^ exponent w p))
  pow_inv (p : Power) : T.ok (-exponent w p) (Complex.ofReal (s.h ^ exponent w p)⁻¹)
  tilt (i : Fin 2) : T.ok 0 (s.s i)
  den {S} : Plays S → T.ok 0 (s.den S)
  den_inv {S} : Plays S → T.ok 0 (Complex.ofReal (s.den S)⁻¹)
  b {S} : Plays S → T.ok 0 (s.b S)
  U (i : Fin 4) : GoodReal T 0 (s.w.U i)
  V : GoodReal T 0 s.w.V
  time : GoodReal T 0 s.w.T
  linA (i j : Fin 4) : GoodReal T 0 (fun x => (s.lin x).a i j)
  linB (i : Fin 4) (k l : SymIx) : GoodReal T 0 (fun x => (s.lin x).b i k l)
  linC (k l : SymIx) : GoodReal T 0 (fun x => (s.lin x).c k l)
  tab (n : ℕ) (i : Fin n → JetIx4) (k : SymIx) : GoodReal T 0 (fun x => s.tab x n i k)

/-- Additional gain in the principal cancellation only. -/
structure Valid (T : Test driverLvl) (w : Bool) (s : TV Setup) : Prop extends Base T w s where
  gap_gain {S} : Plays S → GoodReal T (fee + rent w S) (s.gap S)

variable {T : Test driverLvl} {w : Bool} {s : TV Setup} {S : Slots} {r : Hy ℝ}

section
variable {I : Type} {u : Finset I}

theorem good_sum {f : TV (I → P)}
    (h : ∀ i, Good T S r (f i)) : Good T S r (∑ i ∈ u, f i) := by
  classical
  induction u using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact Good.zero
  | @insert i u hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h i).add ih

theorem good_sum_real {f : TV (I → Args → ℝ)}
    (h : ∀ i, GoodReal T r (f i)) : GoodReal T r (fun a => ∑ i ∈ u, f i a) := by
  classical
  induction u using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact GoodReal.zero
  | @insert i u hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h i).add ih

theorem good_diff {p : TV P} (hp : Good T S r p) (i : Vars) :
    Good T S r (diff i p) := by
  obtain ⟨_, _, h⟩ := hp.1
  exact (hp.diff i).cong (h.mono fun h => (diff_eq i h).symm)

end

namespace Base

variable (b : Base T w s)

include b

theorem arg (i : Fin 4) : GoodReal T 0 (s.w.arg i) := by
  by_cases h : w ∧ i = 0
  · exact b.time.cong (b.write.mono fun e => by simp only [Canvas.arg, e, ite_eq_left h])
  · exact (b.U i).cong (b.write.mono fun e => by simp only [Canvas.arg, e, ite_eq_right h])

theorem ratio (p : Power) : T.ok (gain w) (Complex.ofReal (s.h / s.h ^ exponent w p)) := by
  simp only [div_eq_mul_inv]
  exact (b.h.mul_real (b.pow_inv p)).lower (by upar [exponent_bounds w p])

theorem x_gain (i : Hy (Fin 4)) :
    GoodReal T (exponent w .spread) (fun a => s.x a i) :=
  ((GoodReal.const (b.pow .spread)).mul_unit (GoodReal.proj (Vars.x i))).cong
    (b.write.mono fun e => by simp only [exponent, Setup.x, Canvas.spread, e])

theorem x (i : Hy (Fin 4)) : GoodReal T 0 (fun a => s.x a i) :=
  (b.x_gain i).lower ((exponent_bounds w _).mono fun h => h.1)

theorem T_good : GoodReal T 0 s.T := b.time.comp b.x

theorem ti : GoodReal T (-toll w) s.ti := by
  cases w with
  | false =>
    exact (GoodReal.one.lower (by upar [toll_nn false])).cong (b.write.mono fun e => by
      funext
      simp only [Setup.ti, e, Bool.false_eq_true, ↓reduceIte])
  | true =>
    exact ((GoodReal.proj Vars.recip).unit_mul (GoodReal.const (b.pow_inv .recip))).cong
      (b.write.mono fun e => by
        funext
        simp only [Setup.ti, e, ↓reduceIte, exponent, toll, div_eq_mul_inv])

theorem flow (i : Fin 4) (j : Vars) : GoodReal T (gain w) (s.flow i j) := by
  cases j with
  | x j =>
    by_cases h : i = j
    · exact (GoodReal.const (b.ratio .spread)).cong (b.write.mono fun e => by
        simp only [Setup.flow, ite_eq_left h, Canvas.spread, e, exponent])
    · simp only [Setup.flow, ite_eq_right h]
      exact GoodReal.zero
  | v => exact (GoodReal.const (b.ratio .v)).mul_unit ((b.V.pd i).comp b.x)
  | recip =>
    exact (((GoodReal.proj Vars.recip).neg.unit_mul b.ti).mul
      ((GoodReal.const b.h).mul_unit ((b.time.pd i).comp b.x))).lower
        (by upar [toll_bounds w])
  | angle => exact GoodReal.zero

theorem shiftRate (i j : Fin 4) : GoodReal T (gain w) (s.shiftRate i j) := by
  refine ((GoodReal.const (b.ratio (.tag j))).mul_unit (((b.arg j).pd i).comp b.x)).cong ?_
  exact b.write.mono fun e => by
    funext
    simp only [exponent, Setup.shiftRate, Canvas.tagPower, e]

theorem logT (S : Slots) (i : Fin 4) : GoodReal T (gain w) (s.logT S i) :=
  (((GoodReal.const (.intCast_real (.const (tPower S)))).unit_mul b.ti).mul
    ((GoodReal.const b.h).mul_unit ((b.time.pd i).comp b.x))).lower
      (by upar [toll_bounds w])

omit b in
theorem harm_good (j : Fin 4) : GoodReal T 0 (fun a => harm (angles a) j) := by
  fin_cases j
  · exact GoodReal.zero
  · exact GoodReal.proj (Vars.angle 0)
  · exact GoodReal.proj (Vars.angle 1)
  · exact GoodReal.zero

theorem harmonic (j : Fin 4) :
    GoodReal T (gain w) (fun a => s.h * (harm (angles a) j / s.h ^ (3 * α))) := by
  refine ((GoodReal.const (b.ratio .harmonic)).mul_unit (harm_good j)).cong (.of_forall ?_)
  intro _ _
  funext a
  rw [div_mul_eq_mul_div, mul_div_assoc]
  rfl

theorem freqAmp (j : Fin 4) : GoodReal T 0 (fun a => s.freqAmp (angles a) j) := by
  have hsg : GoodReal (ι := Vars) T 0 (fun _ => Hb.sign j) := by
    unfold Hb.sign
    split
    · exact GoodReal.one
    · exact GoodReal.one.neg
  refine (hsg.mul_unit (GoodReal.one.add ?_)).add
    ((b.harmonic j).lower (by upar [gain_bounds w]))
  exact good_sum_real fun i => (GoodReal.const (b.tilt i)).mul_unit (GoodReal.proj (Vars.angle i))

theorem k (S : Slots) (i : Fin 4) : GoodReal T 0 (fun a => s.k S a i) := by
  simp only [Setup.k, Finset.sum_apply]
  exact good_sum_real fun j => (b.freqAmp j).mul_unit (((b.U j).pd i).comp b.x)

theorem ik (S : Slots) (i : Fin 4) : Good T ∅ 0 (s.ik S i) :=
  (Good.const .I).mul_unit (b.k S i).good

theorem pole_T (S : Slots) : GoodReal T 0 (fun a => pole S (s.T a)) := by
  unfold pole
  by_cases h : S.card = 3
  · simp only [ite_eq_left h]
    exact b.T_good
  · simp only [ite_eq_right h]
    exact GoodReal.one

theorem pole_inv (S : Slots) : GoodReal T (-rent w S) (fun a => pole S (s.ti a)) := by
  unfold pole rent
  by_cases h : S.card = 3
  · simp only [ite_eq_left h]
    exact b.ti
  · simp only [ite_eq_right h, neg_zero]
    exact GoodReal.one

theorem model (hS : Plays S) : GoodReal T 0 (s.model S) :=
  ((GoodReal.const (b.den hS)).mul_unit (b.pole_T S)).add
    ((GoodReal.const (b.b hS)).mul_unit
      ((b.V.comp b.x).sub
        (((GoodReal.const (b.pow .v)).mul_unit (GoodReal.proj Vars.v)).lower
          ((exponent_bounds w _).mono fun h => h.1))))

theorem symbol (S : Slots) : GoodReal T 0 (s.symbol S) := by
  unfold Setup.symbol bil Matrix.mulVec dotProduct
  exact good_sum_real fun i => (b.k S i).mul_unit (good_sum_real fun j =>
    ((b.linA i j).comp b.x).mul_unit (b.k S j))

theorem gap (hS : Plays S) : GoodReal T 0 (s.gap S) :=
  (b.symbol S).sub (b.model hS)

/-- For tests which ignore cost, the additional gain assumption is automatic. -/
theorem valid (h : ∀ {r : Hy ℝ} {x : TV ℂ}, T.ok 0 x → T.ok r x) :
    Valid T w s :=
  ⟨b, fun hS => ⟨(b.gap hS).1, fun hx ht => h ((b.gap hS).2 hx ht)⟩⟩

theorem book (n : ℕ) (i : Fin n → JetIx4) (k : SymIx) :
    Good T ∅ 0 (s.book n i k) := by
  unfold Setup.book Setup.bookAt hTable
  by_cases hi : jetDegree i ≤ 2
  · simp only [ite_eq_left hi]
    exact (Good.const ((b.h.lower (by upar)).pow_unit (.const _))).mul_unit
      ((b.tab n i k).comp b.x).good
  · simp only [ite_eq_right hi]
    exact Good.zero

theorem weight_good (S : Slots) (n p) : Good T ∅ 0 (weight S (R s.T) n p) := by
  unfold weight
  by_cases h : S.card = 4 ∧ ¬hasTriple p
  · simp only [ite_eq_left h]
    exact b.T_good.good
  · simp only [ite_eq_right h]
    exact Good.one

/-! ### Derivative propagation -/

variable {p : TV P} (hp : Good T S r p)

include hp

theorem chain (i : Fin 4) : Good T S (gain w + r) (s.chain S i p) := by
  unfold Setup.chain
  exact Good.add
    (good_sum fun j => (b.flow i j).good.empty_mul (good_diff hp j))
    (good_sum fun j => (b.shiftRate i j).good.empty_mul (hp.shift j))

theorem slow (i : Fin 4) : Good T S (gain w + r) (s.slow S i p) :=
  ((b.logT S i).good.empty_mul hp).add (b.chain hp i)

theorem cov (i : Fin 4) : Good T S r (s.cov S i p) :=
  ((b.ik S i).unit_mul hp).add ((b.slow hp i).lower (by upar [gain_bounds w]))

theorem slower (i j : Fin 4) : Good T S (gain w + r) (s.slower S i j p) :=
  ((b.ik S i).unit_mul (b.slow hp j)).add (b.slow (b.cov hp j) i)

end Base

/-! ### Equations -/

def GoodCell (T : Test driverLvl) (S : Slots) (r : Hy ℝ) (v : TV Cell) : Prop :=
  ∀ k : SymIx, Good T S r (v k)

theorem goodCell_local (T : Test driverLvl) (S : Slots) :
    Local₂ driverLvl (GoodCell T S) := by
  let P (z : Family (fun [i : UIdx] => ℝ × ([Row i] → Cell))) :=
    ∀ k : Hy SymIx, Good T S z.1 (z.2 k)
  refine Local.of_iff (P := P) ?_ (fun z => ⟨fun h k => h k, fun h k => ?_⟩)
  · show_local [T.loc]
  · obtain ⟨i, hi⟩ := finite_eq k
    exact (h i).cong ((Test.On.of_ev hi).mono fun e => congrArg _ e.symm)

variable {v : TV Cell}

theorem GoodCell.lower (hv : GoodCell T S r v) {r' : Hy ℝ} (h : Ev (r' ≤ r)) :
    GoodCell T S r' v :=
  fun k => (hv k).lower h

theorem Base.column (b : Base T w s) (hv : GoodCell T S r v) (i : JetIx4) :
    Good T S r (s.column S v i) := by
  rcases i with ⟨_ | _ | _, k⟩
  · exact hv k
  · exact b.cov (hv k) _
  · exact b.cov (b.cov (hv k) _) _

theorem Base.rest (b : Base T w s) (hv : GoodCell T S r v) :
    GoodCell T S (gain w + r) (s.rest S v) := by
  have hh : T.ok (gain w) s.h := b.h.lower (by upar [gain_bounds w])
  have hh2 : T.ok (gain w) (Complex.ofReal (s.h ^ 2)) :=
    (b.h.pow_real (.const 2)).lower (by upar [gain_bounds w])
  intro k
  unfold Setup.rest
  exact Good.add
    (good_sum fun i => good_sum fun j =>
      ((b.linA i j).comp b.x).good.unit_mul (b.slower (hv k) i j))
    (Good.add
      (good_sum fun i => good_sum fun l =>
        ((GoodReal.const hh).mul_unit ((b.linB i k l).comp b.x)).good.empty_mul
          (b.cov (hv l) i))
      (good_sum fun l =>
        ((GoodReal.const hh2).mul_unit ((b.linC k l).comp b.x)).good.empty_mul (hv l)))

namespace Valid

variable (b : Valid T w s) (hS : Plays S)

include b hS

theorem G (hv : GoodCell T S r v) : GoodCell T S (fee + r) (s.G S v) := by
  intro k
  simp only [Setup.G_eq]
  exact ((b.pole_inv S).good.empty_mul
    (((b.gap_gain hS).good.empty_mul (hv k)).sub
      ((b.rest hv k).lower (by upar [rent_le w S])))).cast (by upar)

theorem div (hv : GoodCell T S r v) : GoodCell T S r ((s.den S)⁻¹ • v) :=
  fun k => (Good.const (b.den_inv hS)).unit_mul (hv k)

theorem err (hv : GoodCell T S r v) :
    ∀ n : Hy ℕ, Std driverLvl n → GoodCell T S (fee * n + r) (s.err S v n) := by
  refine Local.induction (P := fun n => GoodCell T S (fee * n + r) (s.err S v n))
    ?_ ?_ (fun n _ ih => ?_)
  · show_local [goodCell_local T S]
  · simpa only [Nat.cast_zero, mul_zero, zero_add, Setup.err] using hv
  · simp only [Setup.err]
    exact fun k => (b.G hS (b.div hS ih) k).neg.cast (by upar)

theorem solve (hv : GoodCell T S r v) :
    ∀ n : Hy ℕ, Std driverLvl n → GoodCell T S r (s.solve S v n) := by
  refine Local.induction (P := fun n => GoodCell T S r (s.solve S v n))
    ?_ ?_ (fun n hn ih => ?_)
  · show_local [goodCell_local T S]
  · simp only [Setup.solve]
    exact fun _ => Good.zero
  · simp only [Setup.solve]
    exact fun k => (ih k).add ((b.div hS (b.err hS hv n hn) k).lower (by upar))

end Valid

/-! ### Mixing -/

def charge (S : Slots) (d : V 4) : ℝ := ∑ i ∈ S, d i

theorem charge_empty (d : V 4) : charge ∅ d = 0 := Finset.sum_empty

theorem charge_singleton (d : V 4) (i : Fin 4) : charge {i} d = d i := Finset.sum_singleton ..

theorem charge_union {S U : Slots} (d : V 4) (h : Disjoint S U) :
    charge (S ∪ U) d = charge S d + charge U d :=
  Finset.sum_union h

theorem Base.source (b : Base T w s) {d : Hy (SmoothBranching.V 4)} {v : TV (Slots → Cell)}
    (hv : ∀ A, A.Nonempty → A ⊂ S → GoodCell T A (charge A d) (v A)) :
    GoodCell T S (charge S d) (s.source v S) := by
  let pack {α : Type} (f : TV α) (i : Sigma Row) := @f i.1 i.2
  let r (A : Slots) (x _ : Sigma Row → P) :=
    Good T A (charge A d) (fun [i : UIdx] [j : Row i] => x ⟨i, j⟩)
  have hr : MixClosure r := by
    refine ⟨Good.zero, ?_, fun hx hy => Good.add hx hy, fun h hx hy =>
      (Good.mul hx hy h).cast (.of_forall (charge_union _ h).symm)⟩
    simp only [r, charge_empty]
    exact Good.one
  let t := pack s.book
  let u := pack (fun A => s.column A (v A))
  let y := pack (weight S (R s.T))
  intro j
  refine hr.mix (S := S) (j := j) (T := t) (T' := t) (u := u) (v := u) (w := y) (w' := y)
    (fun n i => ?_) (fun A ha ha' i => b.column (hv A ha ha') i) (fun n p => ?_)
  · simp only [r, charge_empty]
    exact b.book n i j
  · simp only [r, charge_empty]
    exact b.weight_good S n p

theorem card_le (S : Slots) : S.card ≤ 4 :=
  S.card_le_univ.trans (Fintype.card_fin _).le

theorem depth_std : Std driverLvl depth := by upar

namespace Valid

variable {d : Hy (V 4)} {z : TV (Fin 4 → Cell)}
  (b : Valid T w s) (hz : ∀ i, GoodCell T {i} (d i) (z i))

include b hz

theorem waves (hne : S.Nonempty) (hlt : S.card < 4) :
    GoodCell T S (charge S d) (s.waves z S) := by
  induction S, hne using slotInduction with
  | leaf i =>
    simp only [charge_singleton, Setup.waves_singleton]
    exact hz i
  | step S hS ih =>
    simp only [Setup.waves_step, hS]
    exact b.solve ⟨hS, hlt⟩ (b.source fun A ha ha' =>
      ih A ha ha' ((Finset.card_lt_card ha').trans hlt)) _ depth_std

theorem rhs (S : Slots) : GoodCell T S (charge S d) (s.rhs z S) :=
  b.source fun _ ha ha' => b.waves hz ha ((Finset.card_lt_card ha').trans_le (card_le S))

theorem emit : GoodCell T Finset.univ (∑ i, d i) (s.emit z) :=
  b.rhs hz _

theorem tail (hS : Plays S) : GoodCell T S (fee * depth + charge S d) (s.tail z S) :=
  b.err hS (b.rhs hz S) _ depth_std

end Valid
end

/-!
# Leading driver output

Leading comparison at arbitrary unit variables and tags. The expansion's
settings must be valid for costs, and frequencies, degree-two book entries
and T must be close to prescribed leading values. Then the full gate
expansion agrees through 100ι with the clean quartic kernel (`leading`).
See Cn, Cs.
-/

open Cc WJ EAlg Ultra Tagged
open scoped Matrix.Norms.Elementwise FastInstances FastInstances.Elementwise

variable [Scale]

def disc : Hy ℝ := hh ^ fee

local notation "Paired" => PairBound sub disc

def rate (d : Hy (V 4)) : Hy (Slots → ℝ) := fun S => hh ^ charge S d

/-- Comparison conditions on frequencies, bookkeeping scalar T and
degree-two coefficients. -/
structure Target (w : Bool) (s : Hy Setup) (t : Hy (Table4 ℝ))
    (k : Hy (Fin 4 → V 4)) (x : Hy Args) : Prop where
  freq (S : Slots) : ‖s.k S x - freq k S‖ ≲[sub] disc
  time : ‖s.T x - (if w then 0 else 1)‖ ≲[sub] disc
  tab (n : ℕ) (i : Fin n → JetIx4) (j : SymIx) : jetDegree i = 2 →
    ‖s.tab (s.x x) n i j - t n i j‖ ≲[sub] disc

variable [Fact Scale.Ok]

abbrev costs : Test driverLvl := costTest Fact.out (by decide)

theorem disc_unit : disc ≲[sub] 1 := by
  simpa only [disc, Real.rpow_zero] using
    (Fact.out : Scale.Ok).rpow_le (show Ev (0 ≤ fee) by upar)

theorem disc_product (r : Hy ℝ) : Ev (disc * hh ^ r = hh ^ (r + fee)) :=
  (Fact.out : Scale.Ok).pos.mono fun h => by rw [Real.rpow_add h]; exact mul_comm ..

theorem disc_bound {a r : Hy ℝ} (h : Ev (r + fee ≤ a)) :
    hh ^ a ≲[sub] disc * hh ^ r :=
  ((Fact.out : Scale.Ok).rpow_le h).trans (.of_ev_eq ((disc_product r).mono Eq.symm))

theorem rate_law (d : Hy (V 4)) : PairBound.Law (rate d) :=
  ⟨.of_forall (by intro; simp [rate, charge_empty]),
    fun h => (Fact.out : Scale.Ok).pos.mono fun p => by
      simp only [rate, charge_union _ h, Real.rpow_add p]⟩

theorem cell_cost {S : Slots} {r : Hy ℝ} {v : Hy Cell} :
    GoodCell costs S r v ↔ Cell.Quality S r v :=
  ⟨fun h i => (h i).quality, fun h i => (h i).good _ _⟩

theorem real_cost {x : Hy ℝ} {r : Hy ℝ} :
    costs.ok r x ↔ ‖x‖ ≲[sub] hh ^ r := by
  rw [cost_ok (z := x)]
  simp only [Complex.norm_real]

theorem real_unit {x : Hy ℝ} :
    costs.ok 0 x ↔ ‖x‖ ≲[sub] 1 := by
  rw [real_cost (x := x)]
  simp only [Real.rpow_zero]

variable {S : Slots}

section
variable {I : Type} [DecidableEq I] [Fintype I] {f : Hy ((I → ℝ) → ℝ)} {x : Hy (I → ℝ)}

theorem good_real_eval {r : Hy ℝ} (hf : GoodReal costs r f) (hx : ‖x‖ ≲[sub] 1) :
    ‖f x‖ ≲[sub] hh ^ r :=
  real_cost.mp (hf.eval (cost_vars.mpr hx))

theorem good_real_unit (hf : GoodReal costs 0 f) (hx : ‖x‖ ≲[sub] 1) :
    ‖f x‖ ≲[sub] 1 := by
  simpa only [Real.rpow_zero] using good_real_eval hf hx

end

structure Compare (w : Bool) (s : Hy Setup) (t : Hy (Table4 ℝ)) (k : Hy (Fin 4 → V 4))
    (x : Hy Args) (τ : Hy Tags) : Prop where
  valid : Valid costs w s
  nz {S : Slots} : Plays S → Ev (s.den S ≠ 0)
  xunit : ‖x‖ ≲[sub] 1
  tags : UnitTags τ
  target : Target w s t k x

variable {w : Bool} {s : Hy Setup} {t : Hy (Table4 ℝ)} {k : Hy (Fin 4 → V 4)}
  {x : Hy Args} {τ : Hy Tags} (c : Compare w s t k x τ)

namespace Compare

include c

theorem freq (S : Slots) (i : Fin 4) : Paired 1 (s.k S x i) (Cc.freq k S i) :=
  .from_left_unit disc_unit (good_real_unit (c.valid.k S i) c.xunit) (b_apply (c.target.freq S) i)

theorem time : Paired 1 (s.T x) (if w then 0 else 1) :=
  .from_left_unit disc_unit (good_real_unit c.valid.T_good c.xunit) c.target.time

theorem tab_unit (n : ℕ) (i : Fin n → JetIx4) (j : SymIx) :
    ‖s.tab (s.x x) n i j‖ ≲[sub] 1 :=
  good_real_unit (f := fun a => s.tab (s.x a) n i j)
    ((c.valid.tab n i j).comp c.valid.x) c.xunit

theorem wave_power {m : ℕ} (hm : 0 < m) : ‖(s.h : ℂ) ^ m‖ ≲[sub] disc := by
  simp only [norm_pow, Complex.norm_real]
  have h : ‖s.h‖ ≲[sub] disc :=
    (real_cost.mp c.valid.h).trans ((Fact.out : Scale.Ok).rpow_le (by upar))
  obtain _ | n := m
  · omega
  simp only [pow_succ]
  refine .mul_left ?_ h
  simpa only [one_pow] using (h.trans disc_unit).pow n

theorem book (n : ℕ) (i : Fin n → JetIx4) (j : SymIx) :
    Paired 1 (s.bookAt x n i j) (tick t n i j) := by
  unfold Setup.bookAt hTable tick
  rcases lt_trichotomy (jetDegree i) 2 with h | h | h
  · simp only [ite_eq_left h.le, ite_eq_right h.ne]
    refine .small disc_unit (b_mul (c.wave_power (Nat.sub_pos_of_lt h)) ?_)
    simpa only [Complex.norm_real] using c.tab_unit n i j
  · simp only [h, le_refl, ↓reduceIte, Nat.sub_self, pow_zero, one_mul]
    exact (PairBound.from_left_unit disc_unit (c.tab_unit n i j) (c.target.tab n i j h)).complex
  · simp only [ite_eq_right (not_le.mpr h), ite_eq_right h.ne']
    exact .zero

theorem final_weight (n p) :
    Paired 1 (weight Finset.univ (s.T x : ℂ) n p) (Cc.cut w n p) := by
  classical
  have h : Paired 1 (Complex.ofReal (s.T x)) (if w then 0 else 1) := by
    cases w <;> simpa using c.time.complex
  by_cases hp : hasTriple p
  · cases w <;> simp [weight, hp, Cc.cut] <;> exact .const _
  · cases w <;> simpa [weight, hp, Cc.cut] using h

theorem cov {p : Hy P} {q : Hy ℂ} {r : Hy ℝ} (hp : Good costs S r p)
    (h : Paired (hh ^ r) (p x τ) q) (i : Fin 4) :
    Paired (hh ^ r) (s.cov S i p x τ) (Complex.I * Cc.freq k S i * q) := by
  have hu := (c.valid.slow hp i).quality (p := s.slow S i p)
  exact (((PairBound.const Complex.I).unit_mul (c.freq S i).complex).unit_mul h).add_small disc_unit
    ((hu.2 c.xunit c.tags).trans (disc_bound (by upar [gain_bounds w])))

theorem column {u : Hy Cell} {v : Hy (Ten ℂ)} {r : Hy ℝ}
    (hu : GoodCell costs S r u) (hc : Paired (hh ^ r) (u.eval x τ) v)
    (i : JetIx4) :
    Paired (hh ^ r) (coords (s.jet S u x τ) i) (fourier (Cc.freq k S) v i) := by
  simp only [Setup.coords_jet]
  rcases i with ⟨i, l⟩
  have h : Paired (hh ^ r) (u l x τ) (v l) := hc.apply l
  cases i with
  | val =>
    simpa only [Setup.column, fourier, fourierFactor, one_mul] using h
  | d i => exact c.cov (hu l) h i
  | dd i j =>
    refine (c.cov (p := s.cov S j (u l)) (c.valid.cov (hu l) j) (c.cov (hu l) h j) i).congr
      (.of_forall rfl) (.of_forall ?_)
    intro
    simp only [fourier, fourierFactor]
    rw [← mul_assoc, mul_mul_mul_comm, Complex.I_mul_I, neg_one_mul, ← neg_mul]

variable {z : Hy (Fin 4 → Cell)} {d : Hy (V 4)}
  (hz : ∀ i : Fin 4, GoodCell costs {i} (d i) (z i))

include hz

theorem rhs {u : Hy (Slots → Ten ℂ)} {m : Hy (Weight (Fin 4) ℂ)}
    (hu : ∀ A, A.Nonempty → A ⊂ S → Paired (rate d A) ((s.waves z A).eval x τ) (u A))
    (hm : ∀ n p, Paired 1 (weight S (s.T x : ℂ) n p) (m n p)) :
    Paired (rate d S) ((s.rhs z S).eval x τ) (src t k u S m) := by
  simp only [Setup.rhs_eval, src]
  refine .pi fun j => PairBound.mix (rate_law d) c.book (fun A ha ha' => ?_) hm j
  exact c.column (c.valid.waves (z := z) (d := d) hz ha
    ((Finset.card_lt_card ha').trans_le (card_le S))) (hu A ha ha')

theorem solve {v : Hy (Ten ℂ)} (hS : Plays S)
    (h : Paired (rate d S) ((s.rhs z S).eval x τ) v) :
    Paired (rate d S) ((s.waves z S).eval x τ) ((s.den S)⁻¹ • v) := by
  have hne : S.Nonempty := Finset.card_pos.mp (lt_of_lt_of_le (by decide) hS.1)
  have hG := cell_cost (v := s.G S (s.waves z S)) |>.mp
    (c.valid.G hS (c.valid.waves (d := d) (z := z) hz hne hS.2))
  have ht := cell_cost (v := s.tail z S) |>.mp (c.valid.tail (d := d) (z := z) hz hS)
  refine .pi fun i => ?_
  have hr : Paired (rate d S) (Complex.ofReal (s.den S) * s.waves z S i x τ) (v i) := by
    have hg' : ‖s.G S (s.waves z S) i x τ‖ ≲[sub] disc * rate d S :=
      ((hG i).2 c.xunit c.tags).trans (disc_bound (by upar))
    have ht' : ‖s.tail z S i x τ‖ ≲[sub] disc * rate d S :=
      ((ht i).2 c.xunit c.tags).trans (disc_bound (by upar))
    refine (((h.apply i).add_small disc_unit (b_neg ht')).add_small disc_unit (b_neg hg')).congr
      ((c.nz hS).mono fun e => ?_) (.of_forall rfl)
    rw [← sub_eq_add_neg, ← sub_eq_add_neg, sub_eq_iff_eq_add]
    exact congrArg (fun a : Cell => a i x τ) (s.waves_eq z hS.1 e).symm
  refine ((PairBound.self (real_unit.mp (c.valid.den_inv hS))).complex.unit_mul hr).congr
    ((c.nz hS).mono fun e => ?_) (.of_forall rfl)
  rw [← mul_assoc, ← Complex.ofReal_mul, inv_mul_cancel₀ e, Complex.ofReal_one, one_mul]
  rfl

theorem waves (hne : S.Nonempty) (hlt : S.card < 4) :
    Paired (rate d S) ((s.waves z S).eval x τ)
      (amp t k s.den (fun i => (z i).eval x τ) S) := by
  induction S, hne using slotInduction with
  | leaf i =>
    simp only [rate, charge_singleton, Setup.waves_singleton, amp_singleton]
    exact .self (b_pi fun j => ((cell_cost (v := z i)).mp (hz i) j).2 c.xunit c.tags)
  | step S hS ih =>
    simp only [amp_step, hS]
    refine c.solve hz ⟨hS, hlt⟩ (c.rhs hz (fun A ha ha' =>
      ih A ha ha' ((Finset.card_lt_card ha').trans hlt)) ?_)
    simp only [weight_sub hlt, Pi.one_apply]
    exact fun _ _ => .const _

theorem emit :
    Paired (rate d Finset.univ) ((s.emit z).eval x τ)
      (kernel t k s.den w (fun i => (z i).eval x τ)) :=
  c.rhs hz (fun _ ha ha' =>
    c.waves hz ha ((Finset.card_lt_card ha').trans_le (card_le _))) c.final_weight

end Compare

theorem leading {z : Hy (Fin 4 → Cell)} {d : Hy (V 4)} (b : Valid costs w s)
    (hz : ∀ i : Fin 4, Cell.Quality {i} (d i) (z i))
    (hd : ∀ {S}, Plays S → Ev (s.den S ≠ 0))
    (hx : ‖x‖ ≲[sub] 1) (hτ : UnitTags τ) (ht : Target w s t k x) :
    ‖(s.emit z).eval x τ - kernel t k s.den w (fun i => (z i).eval x τ)‖ ≲[sub]
      hh ^ ((∑ i, d i) + fee) := by
  have c : Compare w s t k x τ := ⟨b, hd, hx, hτ, ht⟩
  exact (c.emit (d := d) (z := z) (fun i => cell_cost.mpr (hz i))).diff.trans
    (.of_ev_eq (disc_product (∑ i, d i)))

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.Quad.WKB
