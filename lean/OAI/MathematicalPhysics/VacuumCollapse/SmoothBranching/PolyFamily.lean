module

public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.Topology.Algebra.Module.FiniteDimension

/-!
# Polynomial-family tactic

`poly_fam` proves regularity or linearity of formulas, e.g.
operations on the tensor spaces in the CEFE.

See tactic docstring for usage.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PolyFamily

set_option autoImplicit false

@[expose] public section

noncomputable section

/-! ## Grading principle

To handle linearity and smoothness uniformly, we grade expressions
as follows. We can "compile" an operation once and for all by
proving a grading rule for it with schematic input grades.
-/

/-- Scalar test on parameter families. `coeff` is a coefficient
algebra, `high` is a `coeff`-module.

For convenience we also handle rational operations: inversion preserves
coefficients given a side condition `allows`. -/
structure Test (X : Type) where
  coeff : Submodule ℝ (X → ℝ)
  high : Submodule ℝ (X → ℝ)
  allows : (X → ℝ) → Prop
  const (c : ℝ) : (fun _ => c) ∈ coeff
  mul {a b} : a ∈ coeff → b ∈ coeff → a * b ∈ coeff
  act {a b} : a ∈ coeff → b ∈ high → a * b ∈ high
  allows_const (c : ℝ) : allows (fun _ => c)
  inv {a} : a ∈ coeff → allows a → a⁻¹ ∈ coeff

/-- Grades: zero, coefficient, high, or unrestricted. -/
inductive Grade | z | k | v | u

open Grade

section
variable {X : Type} {T : Test X}

def Test.space (T : Test X) : Grade → Submodule ℝ (X → ℝ)
  | z => ⊥
  | k => T.coeff
  | v => T.high
  | u => ⊤

def Grade.plus : Grade → Grade → Grade
  | z, d => d
  | d, z => d
  | k, k => k
  | v, v => v
  | _, _ => u

def Grade.times : Grade → Grade → Grade
  | z, _ => z
  | _, z => z
  | k, d => d
  | d, k => d
  | _, _ => u

/-- Generic (inhomogeneous) polynomial of an argument. -/
def Grade.poly : Grade → Grade
  | z | k => k
  | v | u => u

private theorem plus_ok (T : Test X) (d e : Grade) :
    T.space d ≤ T.space (d.plus e) ∧ T.space e ≤ T.space (d.plus e) := by
  cases d <;> cases e <;> constructor <;>
    simp [Grade.plus, Test.space]

private theorem times_ok {d e : Grade} {a b : X → ℝ}
    (ha : a ∈ T.space d) (hb : b ∈ T.space e) :
    a * b ∈ T.space (d.times e) := by
  by_cases dz : d = z
  · subst d
    rw [show a = 0 from ha, zero_mul]
    exact Submodule.zero_mem _
  by_cases ez : e = z
  · subst e
    rw [show b = 0 from hb, mul_zero]
    exact Submodule.zero_mem _
  cases d <;> cases e <;> try contradiction
  · exact T.mul ha hb
  · exact T.act ha hb
  · trivial
  · rw [mul_comm]
    exact T.act hb ha
  all_goals trivial

variable {A : Type} [AddCommGroup A] [Module ℝ A] {B : Type} [AddCommGroup B] [Module ℝ B]
variable {d e : Grade}

/-- All components of a vector family pass a scalar test. -/
def Good (T : Test X) (d : Grade) (a : X → A) : Prop :=
  ∀ l : A →ₗ[ℝ] ℝ, (fun x => l (a x)) ∈ T.space d

theorem scalar {a : X → ℝ} : Good T d a ↔ a ∈ T.space d := by
  refine ⟨fun h => h LinearMap.id, fun h l => ?_⟩
  have : (fun x => l (a x)) = l 1 • a := by
    ext x
    simpa [mul_comm] using l.map_smul (a x) 1
  exact this.symm ▸ (T.space d).smul_mem (l 1) h

namespace Good

theorem widen {a : X → A} (ha : Good T d a)
    (h : T.space d ≤ T.space e) : Good T e a :=
  fun l => h (ha l)

theorem any (a : X → A) : Good T u a := fun _ => trivial

theorem of_z {a : X → A} (ha : Good T z a) : Good T d a :=
  ha.widen bot_le

theorem zero : Good T z (fun _ => (0 : A)) :=
  fun l => show _ = 0 from funext fun _ => map_zero l

theorem const (a : A) : Good T k (fun _ => a) :=
  fun l => T.const (l a)

theorem map {a : X → A} (ha : Good T d a) (l : A →ₗ[ℝ] B) :
    Good T d (fun x => l (a x)) :=
  fun f => ha (f.comp l)

private theorem plusPair {a : X → A} {b : X → B}
    (ha : Good T d a) (hb : Good T e b) :
    Good T (d.plus e) a ∧ Good T (d.plus e) b :=
  ⟨ha.widen (plus_ok ..).1, hb.widen (plus_ok ..).2⟩

theorem neg {a : X → A} (ha : Good T d a) :
    Good T d (fun x => -a x) :=
  ha.map (-LinearMap.id)

theorem add_self_grade {a b : X → A} (ha : Good T d a) (hb : Good T d b) :
    Good T d (fun x => a x + b x) := by
  intro l
  simp only [map_add]
  exact (T.space d).add_mem (ha l) (hb l)

theorem add {a b : X → A} (ha : Good T d a) (hb : Good T e b) :
    Good T (d.plus e) (fun x => a x + b x) := by
  obtain ⟨ha, hb⟩ := plusPair ha hb
  exact ha.add_self_grade hb

theorem sub {a b : X → A} (ha : Good T d a) (hb : Good T e b) :
    Good T (d.plus e) (fun x => a x - b x) := by
  simp only [sub_eq_add_neg]
  exact ha.add hb.neg

theorem smul {a : X → ℝ} {b : X → A} (ha : Good T d a) (hb : Good T e b) :
    Good T (d.times e) (fun x => a x • b x) := by
  intro l
  simp only [map_smul]
  exact times_ok (scalar.mp ha) (hb l)

theorem pair {a : X → A} {b : X → B} (ha : Good T d a) (hb : Good T e b) :
    Good T (d.plus e) (fun x => (a x, b x)) := by
  have := (ha.map (LinearMap.inl ℝ A B)).add (hb.map (LinearMap.inr ℝ A B))
  simpa using this

theorem fst {a : X → A × B} (ha : Good T d a) :
    Good T d (fun x => (a x).1) :=
  ha.map (LinearMap.fst ..)

theorem snd {a : X → A × B} (ha : Good T d a) :
    Good T d (fun x => (a x).2) :=
  ha.map (LinearMap.snd ..)

theorem cond {a b : X → A} (ha : Good T d a) (hb : Good T e b)
    (p : Prop) [Decidable p] :
    Good T (d.plus e) (fun x => if p then a x else b x) := by
  obtain ⟨ha, hb⟩ := plusPair ha hb
  by_cases h : p
  · simpa [h] using ha
  · simpa [h] using hb

theorem sum {I : Type} (a : X → I → A) (ha : ∀ i, Good T d (fun x => a x i))
    (s : Finset I) : Good T d (fun x => ∑ i ∈ s, a x i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (zero (A := A) (T := T)).of_z (d := d)
  | insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (ha i).add_self_grade ih

theorem eval {I : Type} {a : X → I → A} (ha : Good T d a) (i : I) :
    Good T d (fun x => a x i) :=
  ha.map (LinearMap.proj i)

theorem pi {I : Type} [Finite I] (a : X → I → A)
    (ha : ∀ i, Good T d (fun x => a x i)) :
    Good T d a := by
  classical
  cases nonempty_fintype I
  let piece (x : X) (i : I) := LinearMap.single ℝ (fun _ => A) i (a x i)
  have eq : (fun x => ∑ i, piece x i) = a := by
    ext x i
    simp [piece, Pi.single_apply]
  exact eq ▸ sum piece (fun i => (ha i).map _) Finset.univ

theorem cons {n : ℕ} {a : X → A} {b : X → Fin n → A}
    (ha : Good T d a) (hb : Good T e b) :
    Good T (d.plus e) (fun x => (Fin.cons (a x) (b x) : Fin (n+1) → A)) := by
  obtain ⟨ha, hb⟩ := plusPair ha hb
  apply pi
  intro i
  cases i using Fin.cases with
  | zero => exact ha
  | succ i => simpa using hb.eval i

private theorem via_poly {a : X → A} {b : X → B}
    (ha : Good T d a) (h : Good T k a → Good T k b) :
    Good T d.poly b := by
  cases d
  · exact h ha.of_z
  · exact h ha
  · exact any b
  · exact any b

theorem pow {a : X → ℝ} (ha : Good T d a) (n : ℕ) :
    Good T d.poly (fun x => (a x)^n) := by
  refine via_poly ha fun h => ?_
  induction n with
  | zero => simpa using const (T := T) (1 : ℝ)
  | succ n ih =>
    simp only [pow_succ]
    exact ih.smul h

theorem inv {a : X → ℝ} (ha : Good T d a) (p : T.allows a) :
    Good T d.poly (fun x => (a x)⁻¹) :=
  via_poly ha fun h => scalar.mpr (T.inv (scalar.mp h) p)

theorem div {a b : X → ℝ} (ha : Good T d a) (hb : Good T e b) (p : T.allows b) :
    Good T (d.times e.poly) (fun x => a x / b x) := by
  simp only [div_eq_mul_inv]
  exact ha.smul (hb.inv p)

section

private def ring (T : Test X) : Subring (X → ℝ) where
  __ := T.coeff.toAddSubgroup
  one_mem' := T.const _
  mul_mem' := T.mul

variable {I : Type} [Fintype I] [DecidableEq I]

private theorem matrix_poly {a : X → Matrix I I ℝ}
    (ha : Good T k a) :
    Good T k (fun x => (a x).det) ∧ Good T k (fun x => (a x).adjugate) := by
  let m : Matrix I I (ring T) := Matrix.of fun i j =>
    ⟨_, scalar.mp ((ha.eval i).eval j)⟩
  let ev (x : X) := (Pi.evalRingHom _ x).comp (ring T).subtype
  constructor
  · have : m.det.val = fun x => (a x).det := funext fun x => (ev x).map_det m
    rw [← this]
    exact scalar.mpr m.det.property
  · apply pi
    intro i
    apply pi
    intro j
    have : (m.adjugate i j).val = fun x => (a x).adjugate i j :=
      funext fun x => congrArg (· i j) ((ev x).map_adjugate m)
    rw [← this]
    exact scalar.mpr (m.adjugate i j).property

theorem det {a : X → Matrix I I ℝ} (ha : Good T d a) :
    Good T d.poly (fun x => (a x).det) :=
  via_poly ha fun h => (matrix_poly h).1

theorem adjugate {a : X → Matrix I I ℝ} (ha : Good T d a) :
    Good T d.poly (fun x => (a x).adjugate) :=
  via_poly ha fun h => (matrix_poly h).2

theorem inv_matrix {a : X → Matrix I I ℝ} (ha : Good T d a) (p : T.allows (fun x => (a x).det)) :
    Good T d.poly (fun x => (a x)⁻¹) := by
  refine via_poly ha fun h => ?_
  simp only [Matrix.inv_def, Ring.inverse_eq_inv]
  exact (h.det.inv p).smul h.adjugate

end

end Good

end

/-! ## Special tests -/

namespace Linearity

variable {X : Type} [AddCommGroup X] [Module ℝ X]

def test : Test X where
  coeff := {
    carrier := {a | ∃ c, a = fun _ => c}
    zero_mem' := ⟨0, rfl⟩
    add_mem' := by rintro _ _ ⟨c, rfl⟩ ⟨d, rfl⟩; exact ⟨c+d, rfl⟩
    smul_mem' := by rintro c _ ⟨d, rfl⟩; exact ⟨c*d, rfl⟩ }
  high := {
    carrier := {a | IsLinearMap ℝ a}
    zero_mem' := (0 : X →ₗ[ℝ] ℝ).isLinear
    add_mem' := fun ha hb => (IsLinearMap.mk' _ ha + IsLinearMap.mk' _ hb).isLinear
    smul_mem' := fun c _ ha => (c • IsLinearMap.mk' _ ha).isLinear }
  allows _ := True
  allows_const _ := trivial
  const _ := ⟨_, rfl⟩
  mul := by rintro _ _ ⟨c, rfl⟩ ⟨d, rfl⟩; exact ⟨c*d, rfl⟩
  act := by rintro _ b ⟨c, rfl⟩ hb; exact (c • IsLinearMap.mk' _ hb).isLinear
  inv := by rintro _ ⟨c, rfl⟩ _; exact ⟨c⁻¹, rfl⟩

variable {A : Type} [AddCommGroup A] [Module ℝ A]

theorem input {a : X → A} (ha : IsLinearMap ℝ a) :
    Good test v a :=
  fun l => (l.comp (ha.mk' a)).isLinear

theorem identity : Good test v (fun x : X => x) :=
  input LinearMap.id.isLinear

theorem finish {a : X → A} (ha : Good test v a) : IsLinearMap ℝ a := by
  have h (l : A →ₗ[ℝ] ℝ) : IsLinearMap ℝ (fun x => l (a x)) := ha l
  constructor
  · intro x y
    rw [← sub_eq_zero, ← Module.forall_dual_apply_eq_zero_iff ℝ]
    intro l
    rw [map_sub, sub_eq_zero, map_add]
    exact (h l).map_add x y
  · intro c x
    rw [← sub_eq_zero, ← Module.forall_dual_apply_eq_zero_iff ℝ]
    intro l
    rw [map_sub, sub_eq_zero, map_smul]
    exact (h l).map_smul c x

end Linearity

open scoped ContDiff

namespace Regularity

inductive Mode | cont | diff | smooth (n : ℕ∞ω)

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
variable {m : Mode} {z : X}
variable {A : Type} [NormedAddCommGroup A] [NormedSpace ℝ A]

def Holds (m : Mode) (a : X → A) (z : X) : Prop :=
  match m with
  | .cont => ContinuousAt a z
  | .diff => DifferentiableAt ℝ a z
  | .smooth n => ContDiffAt ℝ n a z

theorem const (c : ℝ) : Holds m (fun _ => c) z := by
  cases m
  · exact continuousAt_const
  · exact differentiableAt_const _
  · exact contDiffAt_const

theorem add {a b : X → ℝ} (ha : Holds m a z) (hb : Holds m b z) :
    Holds m (a+b) z := by
  cases m
  · exact ContinuousAt.add ha hb
  · exact DifferentiableAt.add ha hb
  · exact ContDiffAt.add ha hb

theorem mul {a b : X → ℝ} (ha : Holds m a z) (hb : Holds m b z) :
    Holds m (a*b) z := by
  cases m
  · exact ContinuousAt.mul ha hb
  · exact DifferentiableAt.mul ha hb
  · exact ContDiffAt.mul ha hb

theorem inv {a : X → ℝ} (ha : Holds m a z) (ne : a z ≠ 0) :
    Holds m a⁻¹ z := by
  cases m
  · exact ContinuousAt.inv₀ ha ne
  · exact DifferentiableAt.inv ha ne
  · exact ContDiffAt.inv ha ne

def space (m : Mode) (z : X) : Submodule ℝ (X → ℝ) where
  carrier := {a | Holds m a z}
  zero_mem' := const _
  add_mem' := add
  smul_mem' := fun c _ ha => mul (const c) ha

def test (m : Mode) (z : X) : Test X where
  coeff := space m z
  high := space m z
  allows a := a z ≠ 0 ∨ ∃ c, a = fun _ => c
  allows_const _ := Or.inr ⟨_, rfl⟩
  const := const
  mul := mul
  act := mul
  inv := by
    rintro a h (ne|⟨c, rfl⟩)
    · exact inv h ne
    · exact const c⁻¹

theorem allows {a : X → ℝ} (h : a z ≠ 0) : (test m z).allows a := Or.inl h

private theorem pi {I : Type} [Fintype I] {a : X → I → ℝ}
    (ha : ∀ i, Holds m (fun x => a x i) z) :
    Holds m a z := by
  cases m
  · exact continuousAt_pi.mpr ha
  · exact differentiableAt_pi.mpr ha
  · exact contDiffAt_pi.mpr ha

variable [FiniteDimensional ℝ A]

private theorem map {B : Type} [NormedAddCommGroup B] [NormedSpace ℝ B]
    {a : X → A} (ha : Holds m a z) (l : A →ₗ[ℝ] B) :
    Holds m (l ∘ a) z := by
  let L := l.toContinuousLinearMap
  cases m
  · exact L.continuous.continuousAt.comp ha
  · exact L.differentiableAt.comp z ha
  · exact L.contDiff.comp_contDiffAt z ha

theorem input {a : X → A} (ha : Holds m a z) :
    Good (test m z) k a :=
  fun l => map ha l

theorem identity [FiniteDimensional ℝ X] :
    Good (test m z) k (fun x => x) := by
  apply input
  cases m
  · exact continuousAt_id
  · exact differentiableAt_id
  · exact contDiffAt_id

theorem finish {a : X → A} (ha : Good (test m z) k a) :
    Holds m a z := by
  let e := (Module.finBasis ℝ A).equivFun
  have h : Holds m (e ∘ a) z :=
    pi fun i => ha ((LinearMap.proj i).comp e.toLinearMap)
  have h' : Holds m (e.symm ∘ e ∘ a) z := map h e.symm.toLinearMap
  rwa [show e.symm ∘ e ∘ a = a from funext fun _ => e.symm_apply_apply _] at h'

end Regularity

end

abbrev ModArg (A : Type) [AddCommGroup A] := Module ℝ A
abbrev NormArg (A : Type) [NormedAddCommGroup A] := NormedSpace ℝ A
abbrev DimArg (A : Type) [AddCommGroup A] [Module ℝ A] := FiniteDimensional ℝ A

theorem bilinear {A B C : Type} [AddCommMonoid A] [AddCommMonoid B] [AddCommMonoid C]
    [Module ℝ A] [Module ℝ B] [Module ℝ C] {f : A → B → C}
    (left : ∀ y, IsLinearMap ℝ (fun x => f x y))
    (right : ∀ x, IsLinearMap ℝ (f x)) :
    IsBilinearMap ℝ f where
  add_left _ _ y := (left y).map_add _ _
  smul_left _ _ y := (left y).map_smul _ _
  add_right x _ _ := (right x).map_add _ _
  smul_right _ x _ := (right x).map_smul _ _

/-- For quick construction of algebraic instance arguments. -/
structure Space where
  carrier : Type
  [add : AddCommGroup carrier]
  [vec : Module ℝ carrier]

namespace Space

attribute [local instance] add vec

noncomputable def reals : Space := { carrier := ℝ }
noncomputable def prod (a b : Space) : Space := { carrier := a.carrier × b.carrier }
noncomputable def arr (n : ℕ) (a : Space) : Space := { carrier := Fin n → a.carrier }

theorem dimR : DimArg ℝ := by unfold DimArg; infer_instance

theorem dimProd (a b : Space) [FiniteDimensional ℝ a.carrier] [FiniteDimensional ℝ b.carrier] :
    DimArg (prod a b).carrier :=
  inferInstanceAs (FiniteDimensional ℝ (a.carrier × b.carrier))

theorem dimArr (n : ℕ) (a : Space) [FiniteDimensional ℝ a.carrier] :
    DimArg (arr n a).carrier :=
  inferInstanceAs (FiniteDimensional ℝ (Fin n → a.carrier))

end Space

namespace Grade

theorem plus_self (d : Grade) : plus d d = d := by cases d <;> rfl
theorem plus_z (d : Grade) : plus d z = d := by cases d <;> rfl
theorem z_plus (d : Grade) : plus z d = d := by cases d <;> rfl
theorem times_k (d : Grade) : times d k = d := by cases d <;> rfl
theorem k_times (d : Grade) : times k d = d := by cases d <;> rfl
theorem times_z (d : Grade) : times d z = z := by cases d <;> rfl
theorem z_times (d : Grade) : times z d = z := by cases d <;> rfl
theorem times_comm (d e : Grade) : times d e = times e d := by cases d <;> cases e <;> rfl

end Grade

theorem Good.regrade {X A : Type} [AddCommGroup A] [Module ℝ A]
    {T : Test X} {d e : Grade} {a : X → A}
    (p : d = e) (ha : Good T d a) : Good T e a := p ▸ ha

end

/-! ## Metaprogram -/

meta section
open Lean Meta

def app (n : Name) (args : Array Expr) := mkAppN (mkConst n) args

def small (A : Expr) : MetaM Unit := do
  unless (← getLevel A).normalize == .one do
    throwError "expected Type: {A}"

/-- Canonical algebraic instances, and when requested FD proof (else
second return value unused). -/
partial def space (fd : Bool) (A : Expr) :
    MonadCacheT Expr (Expr × Expr) MetaM (Expr × Expr) := checkCache A fun _ => withIncRecDepth do
  small A
  let t ← whnf A
  if t.isConstOf ``Real then return (mkConst ``Space.reals, mkConst ``Space.dimR)
  if t.isAppOfArity ``Prod 2 then
    let (a, da) ← space fd t.appFn!.appArg!
    let (b, db) ← space fd t.appArg!
    return (app ``Space.prod #[a, b], if fd then app ``Space.dimProd #[a, b, da, db] else default)
  if let .forallE _ i B _ := t then
    let i ← whnf i
    if !B.hasLooseBVars && i.isAppOf ``Fin then
      let (a, da) ← space fd B
      let n := i.appArg!
      return (app ``Space.arr #[n, a], if fd then app ``Space.dimArr #[n, a, da] else default)
  let add ← synthInstance (mkApp (mkConst ``AddCommGroup [.zero]) A)
  let args := #[A, add, ← synthInstance (app ``ModArg #[A, add])]
  let d ← if fd then synthInstance (app ``DimArg args) else pure default
  return (app ``Space.mk args, d)

def argsModule (A : Expr) : MetaM (Array Expr) := do
  let (s, _) ← (space false A).run
  return #[A, app ``Space.add #[s], app ``Space.vec #[s]]

def argsNorm (A : Expr) : MetaM (Array Expr) := do
  small A
  let add ← synthInstance (mkApp (mkConst ``NormedAddCommGroup [.zero]) A)
  return #[A, add, ← synthInstance (app ``NormArg #[A, add])]

def finArg (argsNorm : Array Expr) : MetaM Expr :=
  return (← (space true argsNorm[0]!).run).2

def argsNormFin (A : Expr) : MetaM (Array Expr) := do
  let args ← argsNorm A
  return args.push (← finArg args)

/-- We walk in context of a distinguished argument x. The recursive
proof is of `Good T grade (fun x => subexpression)`. -/
structure Hit where
  grade : Expr
  proof : Expr
  deriving Inhabited

inductive Mode
  | linear (xs : Array Expr)   -- X and module instances
  | regular (xs : Array Expr)  -- X and normed instances, mode, point
  | good
  | compiling

structure Setup where
  X : Expr
  T : Expr
  mode : Mode
  stops : Array Name := #[]

structure Config extends Setup where
  x : Expr
  base : LocalContext
  baseInsts : LocalInstances
  indices : Array Expr := #[]

structure State where
  memo : Std.HashMap Expr Hit := {}
  seen : Std.HashMap Expr Expr := {}
  goals : Array Expr := #[]

abbrev M := ReaderT Config (StateRefT State MetaM)

def Config.family (cfg : Config) (e : Expr) : Expr :=
  (mkLambda `x .default cfg.X (e.abstract #[cfg.x])).eta

def Config.dep (cfg : Config) (e : Expr) : Bool :=
  e.containsFVar cfg.x.fvarId!

def checkFixed (e : Expr) : M Unit := do
  if (← read).dep e then throwError "expected constant: {e}"

/-- A fresh index binder. -/
def withIdx {α : Type} (n : Name) (type : Expr) (k : Expr → M α) : M α := do
  checkFixed type
  let cfg ← read
  withLocalDeclD n type fun i => do
    withLCtx (← getLCtx) cfg.baseInsts do
      withReader (fun _ => {cfg with indices := cfg.indices.push i}) (k i)

/-- Generate a subgoal. Hoist to base context, quantifying over
any relevant indices. -/
def ask (goal : Expr) : M Expr := do
  let cfg ← read
  let mut vars := #[]
  let mut ty ← instantiateMVars goal
  if ty.hasExprMVar then throwError "subgoal contains metavariables"
  for i in cfg.indices.reverse do
    if ty.containsFVar i.fvarId! then
      vars := vars.push i
      ty ← mkForallFVars #[i] ty
      ty ← instantiateMVars ty
  if ty.hasExprMVar then throwError "subgoal contains metavariables"
  checkFixed ty
  let m ← if let some m := (← get).seen[ty]? then pure m else do
    let m ← withLCtx cfg.base cfg.baseInsts (mkFreshExprSyntheticOpaqueMVar ty)
    modify fun s => {s with seen := s.seen.insert ty m, goals := s.goals.push m}
    pure m
  return mkAppN m vars.reverse

/-- Discharge a side condition of an inverse rule (possibly within
a compiled operation). For regularity goals expose just the
nonvanishing subgoal. -/
partial def allow (type : Expr) : M Expr := withIncRecDepth do
  if let .forallE n dom body _ := type then
    return ← withIdx n dom fun i => do
      let pf ← allow (body.instantiate1 i)
      mkLambdaFVars #[i] pf
  let_expr Test.allows _ _ a := type | throwError "unexpected premise: {type}"
  let cfg ← read
  if let .linear _ := cfg.mode then return mkConst ``True.intro
  let body ← Core.betaReduce (mkApp a cfg.x)
  if !cfg.dep body then
    return app ``Test.allows_const #[cfg.X, cfg.T, body]
  let f := cfg.family body
  if let .regular xs := cfg.mode then
    let pf := app ``Regularity.allows (xs.push f)
    let .forallE _ goal _ _ ← inferType pf | throwError "expected premise"
    return mkApp pf (← ask (← Core.betaReduce goal))
  ask (app ``Test.allows #[cfg.X, cfg.T, f])

/-- Apply a grading rule with `args`. -/
def rule (name : Name) (args : Array Expr) : M Hit := do
  let cfg ← read
  let mut pf := app name (#[cfg.X, cfg.T] ++ args)
  let mut type ← inferType pf
  while type.isForall do
    let h ← allow type.bindingDomain!
    type := type.bindingBody!.instantiate1 h
    pf := mkApp pf h
  let_expr Good _ _ _ _ _ d _ := type | throwError "not grading rule: {name}"
  return ⟨d, pf⟩

def typeOf (e : Expr) : M Expr := do
  let ty ← instantiateMVars (← inferType e)
  checkFixed ty
  return ty

def goodType (X T : Expr) (args : Array Expr) (d f : Expr) : Expr :=
  app ``Good (#[X] ++ args ++ #[T, d, f])

def terminal (e : Expr) : M Hit := do
  let cfg ← read
  let a := cfg.family e
  let K := mkConst ``Grade.k
  let V := mkConst ``Grade.v
  match cfg.mode with
  | .linear xs =>
    if e == cfg.x then return ⟨V, app ``Linearity.identity xs⟩
    let pf := app ``Linearity.input (xs ++ (← argsModule (← typeOf e)) ++ #[a])
    return ⟨V, mkApp pf (← ask (← inferType pf).bindingDomain!)⟩
  | .regular xs =>
    if e == cfg.x then
      return ⟨K, app ``Regularity.identity (xs.push (← finArg (xs.take 3)))⟩
    let pf := app ``Regularity.input (xs ++ (← argsNormFin (← typeOf e)) ++ #[a])
    let m := xs[3]!
    let name := if m.isConstOf ``Regularity.Mode.cont then ``ContinuousAt
      else if m.isConstOf ``Regularity.Mode.diff then ``DifferentiableAt else ``ContDiffAt
    let some goal ← whnfUntil (← inferType pf).bindingDomain! name
      | throwError "failed exposing terminal goal"
    return ⟨K, mkApp pf (← ask goal)⟩
  | .good =>
    let args ← argsModule (← typeOf e)
    return ⟨K, ← ask (goodType cfg.X cfg.T args K a)⟩
  | .compiling => throwError "unexpected terminal: {e}"

partial def zeroForm (e : Expr) : M Bool := withIncRecDepth do
  checkSystem "poly_fam"
  let e := e.consumeMData.headBeta
  if e.isLambda then return ← zeroForm e.bindingBody!
  if e.isAppOfArity ``Zero.zero 2 then return true
  if e.isAppOfArity ``OfNat.ofNat 3 then return (e.getArg! 1).rawNatLit? == some 0
  if e.isAppOfArity ``Prod.mk 4 then zeroForm (e.getArg! 2) <&&> zeroForm (e.getArg! 3)
  else return false

def isReal (A : Expr) : MetaM Bool :=
  return (← whnf A).isConstOf ``Real

def isFin (A : Expr) : MetaM Bool :=
  return (← whnf A).isAppOf ``Fin

def expectReal (e : Expr) : M Unit := do
  unless ← isReal (← inferType e) do throwError "expected real: {e}"

/-- Recognize the optional module parameter prefix of a compiled
function by its type: `(A : Type)` followed by instance arguments. -/
def polymorphic (type : Expr) : Nat := Id.run do
  if !type.isForall || !type.bindingDomain!.isSort then return 0
  let mut t := type.bindingBody!
  let mut n := 1
  while t.isForall && t.binderInfo.isInstImplicit do
    t := t.bindingBody!
    n := n + 1
  return n

private def polyAuxName (fn : Name) (label : String) : Name :=
  if (`OAI.MathematicalPhysics.VacuumCollapse).isPrefixOf fn then
    fn.str label
  else
    let cert := `OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PolyFamily.Cert
    (cert ++ fn).str ("_" ++ label)

def certName (fn : Name) := polyAuxName fn "polyCert"

/-- One step of the recursive grading algorithm. -/
def step (recur : Expr → M Hit) (e : Expr) : M Hit := do
  let cfg ← read
  let fam := cfg.family
  let args (a : Expr) : M (Array Expr) := do argsModule (← typeOf a)
  -- Head beta or metadata
  let e' := e.consumeMData.headBeta
  if e != e' then return ← recur e'
  let fn := e.getAppFn
  match fn with
  | .mdata _ f => return ← recur (mkAppN f e.getAppArgs)
  | .letE _ _ v body _ => return ← recur (mkAppN (body.instantiate1 v) e.getAppArgs)
  | _ => pure ()
  -- Constants
  if !cfg.dep e then
    if ← zeroForm e then return ← rule ``Good.zero (← args e)
    return ← rule ``Good.const ((← args e).push e)
  -- Indexing
  if let .app f i := e then
    let I ← inferType i
    if ← isFin I then
      checkFixed i
      let h ← recur f
      return ← rule ``Good.eval ((← args e) ++ #[h.grade, I, fam f, h.proof, i])

  -- Abstraction. Same binder logic for a finite sum.
  let under (n : Name) (I a : Expr) (body : Expr → Expr) (sum? : Option Expr) : M Hit := do
    let A ← resultType a
    let as ← argsModule A
    small I
    let h ← withIdx n I fun i => do
      let h ← recur (body i)
      return {h with proof := ← mkLambdaFVars #[i] h.proof}
    match sum? with
    | some s =>
      checkFixed s
      rule ``Good.sum (as ++ #[h.grade, I, fam a, h.proof, s])
    | none =>
      let fin ← synthInstance (mkApp (mkConst ``Finite [.one]) I)
      rule ``Good.pi (as ++ #[h.grade, I, fin, fam a, h.proof])
  if let .lam n I body _ := e then
    return ← under n I e body.instantiate1 none

  -- Atoms
  if fn.isFVar then return ← terminal e
  if let some name := fn.constName? then
    if cfg.stops.contains name then return ← terminal e
    -- Shortcut through a compiled rule, if available
    let cert := certName name
    if (← getEnv).contains cert then
      let as := e.getAppArgs
      let drop := polymorphic (← getConstInfo name).type
      unless as.size ≥ drop do throwError "unsupported partial application"
      for a in as.take drop do checkFixed a
      let initArgs ← if drop == 0 then pure #[] else argsModule as[0]!
      let mut params := initArgs
      for a in as.extract drop do
        let h ← recur a
        params := params ++ #[h.grade, fam a, h.proof]
      return ← rule cert params

  -- Primitive grading rules
  let unary (name : Name) (a : Expr) (params extra : Array Expr) : M Hit := do
    let h ← recur a
    rule name (params ++ #[h.grade, fam a, h.proof] ++ extra)
  let binary (name : Name) (a b : Expr) (params extra : Array Expr) : M Hit := do
    let h ← recur a
    let k ← recur b
    rule name (params ++ #[h.grade, k.grade, fam a, fam b, h.proof, k.proof] ++ extra)
  let proj (a : Expr) (first : Bool) : M Hit := do
    let ty ← whnf (← typeOf a)
    let_expr Prod A B := ty | throwError "expected product"
    unary (if first then ``Good.fst else ``Good.snd) a
      ((← argsModule A) ++ (← argsModule B)) #[]
  let matrix (name : Name) (i dec fin A m : Expr) : M Hit := do
    small i
    checkFixed i; checkFixed dec; checkFixed fin
    unless ← isReal A do throwError "expected real matrix: {m}"
    let h ← recur m
    rule name #[h.grade, i, fin, dec, fam m, h.proof]

  if let .proj ``Prod i a := e then return ← proj a (i == 0)
  match_expr e with
  | Prod.fst _ _ a => return ← proj a true
  | Prod.snd _ _ a => return ← proj a false
  | Prod.mk _ _ a b => return ← binary ``Good.pair a b ((← args a) ++ (← args b)) #[]
  | HAdd.hAdd _ _ _ _ a b => return ← binary ``Good.add a b (← args a) #[]
  | Add.add _ _ a b => return ← binary ``Good.add a b (← args a) #[]
  | HSub.hSub _ _ _ _ a b => return ← binary ``Good.sub a b (← args a) #[]
  | Sub.sub _ _ a b => return ← binary ``Good.sub a b (← args a) #[]
  | Neg.neg _ _ a => return ← unary ``Good.neg a (← args a) #[]
  | HSMul.hSMul _ _ _ _ a b =>
    expectReal a
    return ← binary ``Good.smul a b (← args b) #[]
  | SMul.smul _ _ _ a b =>
    expectReal a
    return ← binary ``Good.smul a b (← args b) #[]
  | HMul.hMul A _ _ _ a b =>
    if ← isReal A then return ← binary ``Good.smul a b (← args b) #[]
  | Mul.mul A _ a b =>
    if ← isReal A then return ← binary ``Good.smul a b (← args b) #[]
  | HDiv.hDiv _ _ _ _ a b =>
    expectReal a; expectReal b
    return ← binary ``Good.div a b #[] #[]
  | Div.div _ _ a b =>
    expectReal a
    return ← binary ``Good.div a b #[] #[]
  | HPow.hPow _ B _ _ a b =>
    checkFixed b; expectReal a
    unless ← isDefEq B (mkConst ``Nat) do throwError "expected natural exponent"
    return ← unary ``Good.pow a #[] #[b]
  | Inv.inv A inst a =>
    if ← isReal A then return ← unary ``Good.inv a #[] #[]
    let_expr Matrix.inv i B f d _ := inst | throwError "unsupported inverse: {e}"
    return ← matrix ``Good.inv_matrix i d f B a
  | ite _ p dec a b =>
    checkFixed p; checkFixed dec
    return ← binary ``Good.cond a b (← args a) #[p, dec]
  | Fin.cons n _ a b =>
    checkFixed n
    let h ← recur a
    let k ← recur b
    return ← rule ``Good.cons ((← args a) ++
      #[h.grade, k.grade, n, fam a, fam b, h.proof, k.proof])
  | Finset.sum I _ _ s a =>
    return ← under `i I a (mkApp a) (some s)
  | Matrix.det i d f A _ a => return ← matrix ``Good.det i d f A a
  | Matrix.adjugate i A d f _ a => return ← matrix ``Good.adjugate i d f A a
  | _ => pure ()

  if let some e' ← unfoldDefinition? e then return ← recur e'
  if let some f ← reduceProj? fn then return ← recur (mkAppN f e.getAppArgs)
  throwError "poly_fam: unsupported expression: {e}"
where
  resultType a := do
    let .forallE _ _ A _ ← whnf (← typeOf a) | throwError "expected function"
    if A.hasLooseBVars then throwError "dependent codomain"
    return A

partial def walk (e : Expr) : M Hit := withIncRecDepth do
  checkSystem "poly_fam"
  if let some h := (← get).memo[e]? then return h
  let h ← step walk e
  modify fun s => {s with memo := s.memo.insert e h}
  return h

/-- Grade a family. For compilation seed the input assumptions. -/
def runWalk (setup : Setup) (f : Expr) (inputs : Array (Expr × Hit) := #[]) :
    MetaM (Hit × Array Expr) := do
  let base ← getLCtx
  let baseInsts ← getLocalInstances
  withLocalDeclD `x setup.X fun x => do
    let initState : State := {
      memo := inputs.foldl (fun m (a, h) => m.insert (mkApp a x) h) {} }
    let cfg : Config := {setup with x, base, baseInsts}
    let (h, s) ← withLCtx (← getLCtx) baseInsts (walk (mkApp f x) cfg |>.run initState)
    return (h, s.goals)

/-! ### Tactic front-end -/

def gradeTo (setup : Setup) (f A target : Expr) (h : Hit) : MetaM Expr := do
  if ← isDefEq h.grade target then return h.proof
  let d ← whnf h.grade
  if d.isConstOf ``Grade.z then
    return app ``Good.of_z
      (#[setup.X, setup.T] ++ (← argsModule A) ++ #[target, f, h.proof])
  throwError "poly_fam: got grade {d}, need {target}"

def solve (goal : Expr) (stops : Array Name) : MetaM (Expr × Array Expr) := do
  if goal.hasExprMVar then throwError "poly_fam: goal contains metavariables"
  let reals (R : Expr) : MetaM Unit := do
    unless ← isReal R do throwError "expected ℝ"
  let regular (X A m f z : Expr) : MetaM (Expr × Array Expr) := do
    let xs := (← argsNorm X) ++ #[m, z]
    let setup : Setup := ⟨X, app ``Regularity.test xs, .regular xs, stops⟩
    let (h, goals) ← runWalk setup f
    let pf ← gradeTo setup f A (mkConst ``Grade.k) h
    return (app ``Regularity.finish (xs ++ (← argsNormFin A) ++ #[f, pf]), goals)
  match_expr goal with
  | ContinuousAt X A _ _ f z => regular X A (mkConst ``Regularity.Mode.cont) f z
  | DifferentiableAt R _ X _ _ _ A _ _ _ f z =>
    reals R
    regular X A (mkConst ``Regularity.Mode.diff) f z
  | ContDiffAt R _ X _ _ A _ _ n f z =>
    reals R
    regular X A (app ``Regularity.Mode.smooth #[n]) f z
  | IsLinearMap R X A _ _ _ _ _ f =>
    reals R
    let xs ← argsModule X
    let setup : Setup := ⟨X, app ``Linearity.test xs, .linear xs, stops⟩
    let (h, goals) ← runWalk setup f
    let pf ← gradeTo setup f A (mkConst ``Grade.v) h
    return (app ``Linearity.finish (xs ++ (← argsModule A) ++ #[f, pf]), goals)
  | Good X A _ _ T d f =>
    let setup : Setup := ⟨X, T, .good, stops⟩
    let (h, goals) ← runWalk setup f
    return (← gradeTo setup f A d h, goals)
  | _ => throwError "poly_fam: unsupported goal"

open Elab Tactic

/-- Prove regularity or linearity by grading the expression as a
polynomial family.

* Handles `Continuous`, `ContinuousAt`, `Differentiable ℝ`,
  `DifferentiableAt ℝ`, `ContDiff ℝ n`, `ContDiffAt ℝ n`;
  `IsLinearMap ℝ`, `IsBilinearMap ℝ`.
  Use on elaborated goals (no metavariables), exactly of those forms.
  There is also term notation `plin% f` for proving `IsLinearMap ℝ f`.
* For the regularity goals we assume real normed spaces, and finite
  dimensionality of result and input-atom types (the latter including
  the source type if the identity family is used). Need instances also
  for `Continuous`, `ContinuousAt`, so e.g. with matrix spaces make
  sure a norm is in scope.
* Types `Type`; real vector spaces with additive group/module
  structure. Throughout, as in a reflection tactic, assume canonical
  syntax and instances. E.g. products and `Fin n → V` and reals have
  their canonical algebraic structure even through definitionally equal
  types; notation like `+`, `-`, `•`, `^`, `/` has its usual meaning,
  instances on types where they're needed can be synthesized and
  agree with the given ones by definitional equality. Outside the
  supported fragment may result in errors at kernel check.
* The expression (a family `fun x => ...`) should be built from
  constants, atoms, additive operations, real scalar multiplication,
  pairs, projections, abstraction and indexing on `Fin n`, `if`
  (test independent of variable), `Fin.cons`, finite sums, natural
  powers (on reals). Nondependent types. The indexing limitation
  applies throughout: e.g. presently use `Fin` indices also for
  matrices. Unfolds definitions.
* Also handles determinant, adjugate, scalar inverse and division,
  matrix inverse (with `Matrix.inv` instance). For regularity,
  inverses of non-constant families generate nonvanishing subgoals.
* May leave subgoals of the same kind (at a point for regularity),
  on input atoms. These include free-variable applications, e.g.
  `u x` if `u` is a free variable, also if defined in local context.
  Optionally `poly_fam [op, ...]` can mark additional constants as
  giving atoms (e.g. derivative operations to stop at instead of
  unfolding). Index applications on atoms are peeled off.
* Linearity detection is simple and syntactic. Addition (`-`, pairing,
  etc.) of linear families is linear; literal zeros are OK too.
  A scalar multiplication must have one factor constant. Does not
  track separate components (projection from nonlinear remains
  nonlinear). Does not look for cancellations.
* Can also use on `Good T Grade.k f` goals with other tests `T`;
  ensures all components of `f` belong to the specified coefficient
  algebra. Here atoms include the identity family if used; `allows`
  subgoals instead of nonvanishing.
* For speed, operations can be "compiled" once by `poly_compile`:
  this adds theorems with grading rules to short-circuit unfolding,
  also abstracting over kinds of goals. See that command.
  As this change can affect success/failure and subgoals in general,
  keep the set of compiled rules available to a file stable.
-/
scoped syntax "poly_fam" (" [" ident,* "]")? : tactic

elab_rules : tactic
| `(tactic| poly_fam $[[$ids,*]]?) => do
  let goal ← getMainTarget
  if goal.isAppOf ``IsBilinearMap then
    return ← evalTactic (← `(tactic| refine bilinear (fun _ => ?_) (fun _ => ?_) <;>
      poly_fam $[[$ids,*]]?))
  if goal.isAppOf ``ContDiff then
    evalTactic (← `(tactic| refine contDiff_iff_contDiffAt.mpr fun _ => ?_))
  else if goal.isAppOf ``Continuous then
    evalTactic (← `(tactic| refine continuous_iff_continuousAt.mpr fun _ => ?_))
  else if goal.isAppOf ``Differentiable then
    evalTactic (← `(tactic| intro))
  let ids := (ids.map (·.getElems)).getD #[]
  let stops ← ids.mapM fun id => realizeGlobalConstNoOverloadWithInfo id
  liftMetaTactic fun g => g.withContext do
    let ty ← instantiateMVars (← g.getType)
    let (pf, goals) ← withTransparency .default (solve ty stops)
    -- As in a normalization tactic, we built kernel-facing terms
    -- for the supported syntax under a canonical-instances assumption.
    -- In an exporting scope check also at public transparency.
    if (← getEnv).isExporting then
      withNewMCtxDepth do
        check pf
        for m in goals do check (← inferType m)
        unless ← withTransparency .all (isDefEq (← inferType pf) ty) do
          throwError "poly_fam: type mismatch"
    unless ← g.checkedAssign pf do throwError "poly_fam: assignment failed"
    return goals.toList.map (·.mvarId!)

/-- `plin% f` is a proof of `IsLinearMap ℝ f` using `poly_fam`. -/
scoped macro:max "plin% " f:term:max : term =>
  `(show IsLinearMap ℝ $f from by poly_fam)

/-! ### Compile a grading rule for a definition

Public command; all dependencies including the compiled definition
must be public, exposed. In the current module's public context,
add a theorem abstracted over:

* X, T
* optionally a module parameter
* for each vector (or scalar) argument: grade, family, assumption
* side conditions for inverses (`T.allows`, possibly under ∀)

The proof applies the very same walker to the definition unfolding.
-/

def treeFuel (e : Expr) (n : Nat) : Nat :=
  match e with
  | .app f a => if n == 0 then 0 else treeFuel a (treeFuel f (n-1))
  | _ => n

/-- Simplifying the output grade keeps compiled rules small.
For larger grade expressions also give them a name. -/
def shrink (fn : Name) (X T : Expr) (as : Array Expr) (f : Expr) (h : Hit) : MetaM Hit := do
  let rules := #[``Grade.plus_self, ``Grade.plus_z, ``Grade.z_plus, ``Grade.times_k,
    ``Grade.k_times, ``Grade.times_z, ``Grade.z_times, ``Grade.times_comm]
  let thms ← rules.foldlM (fun s n => SimpTheorems.addConst s n) {}
  let ctx ← Simp.mkContext (simpTheorems := #[thms])
  let (r, _) ← simp h.grade ctx
  let pf := match r.proof? with
    | none => h.proof
    | some p => app ``Good.regrade (#[X] ++ as ++ #[T, h.grade, r.expr, f, p, h.proof])
  let g ← if treeFuel r.expr 64 == 0 then
    mkAuxDefinitionFor (polyAuxName fn "polyGrade") r.expr
  else pure r.expr
  return ⟨g, pf⟩

partial def certBody (op X T : Expr) (ty : Expr) (params : Array Expr)
    (inputs : Array (Expr × Hit) := #[]) : MetaM (Expr × Expr) := withIncRecDepth do
  checkSystem "poly_compile"
  if let .forallE n A b _ ← whnf ty then
    unless ← isFin A do
      if b.hasLooseBVars then throwError "dependent codomain"
      return ← withLocalDeclD `d (mkConst ``Grade) fun d => do
        withLocalDeclD n (← mkArrow X A) fun a => do
          let t := goodType X T (← argsModule A) d a
          withLocalDeclD `h t fun h =>
            certBody op X T b (params ++ #[d, a, h]) (inputs.push (a, ⟨d, h⟩))
  -- Assemble family and derive rule
  let f ← withLocalDeclD `x X fun x =>
    mkLambdaFVars #[x] (mkAppN op (inputs.map fun i => mkApp i.1 x))
  let (h, goals) ← runWalk {X, T, mode := .compiling} f inputs
  let some fn := op.getAppFn.constName? | throwError "expected declaration"
  let as ← argsModule ty
  let h ← shrink fn X T as f h
  let conclusion := goodType X T as h.grade f
  let vars := params ++ goals
  return (← mkForallFVars vars conclusion, ← mkLambdaFVars vars h.proof)

def certTerm (fn : Name) : MetaM (Expr × Expr) := do
  let info ← getConstInfo fn
  unless info.levelParams.isEmpty do throwError "unsupported universes"
  let op := mkConst fn
  let n := polymorphic info.type
  withLocalDeclD `X (mkSort .one) fun X =>
    withLocalDeclD `T (app ``Test #[X]) fun T => do
      if n == 0 then return ← certBody op X T info.type #[X, T]
      unless ← isDefEq info.type.bindingDomain! (mkSort .one) do
        throwError "expected type argument of type Type"
      withLocalDeclD `A (mkSort .one) fun A => do
        let cls := mkApp (mkConst ``AddCommGroup [.zero]) A
        withLocalDecl `add .instImplicit cls fun add =>
          withLocalDecl `mod .instImplicit (app ``ModArg #[A, add]) fun mdl => do
            let mut a := mkApp op A
            for _ in [1:n] do
              a := mkApp a (← synthInstance (← inferType a).bindingDomain!)
            certBody a X T (← inferType a) #[X, T, A, add, mdl]

def addCert (fn : Name) : MetaM Unit := do
  let (ty, pf) ← certTerm fn
  let ty ← instantiateMVars ty
  -- theorem type is exported
  check ty
  addDecl (.thmDecl {
    name := certName fn
    levelParams := []
    type := ty
    value := ← instantiateMVars pf })

scoped elab "poly_compile_one " fn:ident : command => withExporting do
  Command.liftCoreM do
    let name ← realizeGlobalConstNoOverloadWithInfo fn
    MetaM.run' (addCert name)

/-- `poly_compile [op, ...]` compiles grading rules, using each definition's
expression in simpler operations. For an operation `op` under
`OAI.MathematicalPhysics.VacuumCollapse`, this adds a public theorem
`op.polyCert` and, if its grade expression is large, a definition
`op.polyGrade`. For operations outside this namespace, the names are
`Cert.op._polyCert` and `Cert.op._polyGrade`, relative to `PolyFamily`,
using the fully qualified `op`. Import the tactic and the operations
publicly.

Use **just once** per definition, typically by the owner of that definition.
Use on public, exposed operations with one or more vector arguments,
vector result (scalars count as vectors), and in topological order.
No universe parameters. May have a prefix of binders for one type
argument with instance arguments inferable from a real module structure
(e.g. additive operations). As in `poly_fam`, use `Fin` indices for
function types.

Example:

```lean
@[expose] public noncomputable def op (a : Fin 3 → ℝ) (b : ℝ) :=
  (b • a, b * (a 0 + a 1))
poly_compile [op]
```
-/
scoped macro "poly_compile " "[" fns:ident,* "]" : command => do
  let cmds ← fns.getElems.mapM fun fn => `(poly_compile_one $fn)
  return ⟨mkNullNode (cmds.map (·.raw))⟩

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PolyFamily
