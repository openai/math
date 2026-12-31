module

import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Algebra.Algebra.TransferInstance
public import OAI.Analysis.AsymptoticField.Integral
public import OAI.Analysis.AsymptoticField.Derivative


open OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace PressureFeedback.Principal

open Analysis.AsymptoticField Set
open scoped Matrix FastCol

set_option autoImplicit false

abbrev Vec (A : Type) := Fin 3 → A
abbrev Mat (A : Type) := Matrix (Fin 3) (Fin 3) A

variable [Scale]

section
variable {A B : Type} [AddCommMonoid A] [AddCommMonoid B] [Module 𝓒 A] [Module 𝓒 B]

/-- Componentwise action on vectors. -/
def vec (f : A →ₗ[𝓒] B) : Vec A →ₗ[𝓒] Vec B :=
  LinearMap.piMap fun _ => f

@[simp] theorem vec_apply (f : A →ₗ[𝓒] B) (a : Vec A) (i) : vec f a i = f (a i) := rfl

end

/-- A parameter path with speed and discount kernel (the latter used for RR). -/
structure Tube (X : Type) where
  I : Set 𝓡
  o : 𝓡
  path : 𝓡 → X
  start : o ∈ I
  interval : ∀ t ∈ I, o ≤ t ∧ Icc o t ⊆ I
  length : ∀ t ∈ I, ‖t - o‖ ≤ 1
  speed : 𝓡 → 𝓒
  speed_ni : NearlyInternalOn speed I
  speed_le : ∀ t ∈ I, ‖speed t‖ ≤ 1
  δ : 𝓡 → 𝓡 → 𝓒
  δ_ni : ∀ t ∈ I, NearlyInternalOn (δ t) (Icc o t)
  δ_le : ∀ t ∈ I, ∀ s ∈ Icc o t, ‖δ t s‖ ≤ 1
  chain : ∀ t ∈ I, ∀ s ∈ Icc o t, ∀ r ∈ Icc o s, δ t s * δ s r = δ t r

abbrev Θ (ι : Type) := ι → 𝓡

variable {X ι : Type}

/-- A weight on an individual tube. -/
structure Tube.Weight (T : Tube X) where
  w : 𝓡 → ℝ
  pos : ∀ t ∈ T.I, 0 < w t
  mono : MonotoneOn w T.I

theorem Tube.le {T : Tube X} {t} (ht : t ∈ T.I) : T.o ≤ t := (T.interval t ht).1

theorem Tube.sub {T : Tube X} {t} (ht : t ∈ T.I) : uIcc T.o t ⊆ T.I := by
  rw [uIcc_of_le (Tube.le ht)]
  exact (T.interval t ht).2

theorem Tube.kernel_ni {T : Tube X} {t} (ht : t ∈ T.I) :
    NearlyInternalOn (fun s => T.δ t s * T.speed s) (Icc T.o t) :=
  (T.δ_ni _ ht).mul (T.speed_ni.mono (T.interval t ht).2)

def Tube.prim (T : Tube X) (f : 𝓡 → 𝓒) (t : 𝓡) :=
  intervalIntegral T.o t fun s => T.δ t s * T.speed s * f s

def axis [DecidableEq ι] (i : ι) : Θ ι := Pi.single i 1

def dirs (lev : ι → ℕ) (rate : ℕ → ℝ) : Set (Θ ι) :=
  {v | ∀ i, ‖v i‖ ≤ (rate (lev i))⁻¹}

/-- Raw version of `Realm.free`. -/
def Skips (lev : ι → ℕ) (q : ℕ) (f : X → Θ ι → 𝓒) : Prop :=
  ∀ x a b, (∀ i, lev i < q → a i = b i) → f x a = f x b

/-- Chart pulling all symbols back to jointly near-internal. -/
def Tests (A : Subalgebra 𝓒 (X → Θ ι → 𝓒))
    {Y : Type} {Y₀ : ℕ → Type} [Model Y Y₀] (p : Y → X) (S : Set Y) : Prop :=
  ∀ g ∈ A, NearlyInternalOn (fun q : Y × Θ ι => g (p q.1) q.2) (S ×ˢ univ)

/-- Test joint near-internality of a family at all symbol algebra charts. -/
def Joint (A : Subalgebra 𝓒 (X → Θ ι → 𝓒))
    {Z : Type} {Z₀ : ℕ → Type} [Model Z Z₀]
    (f : Z → X → Θ ι → 𝓒) (B : Set Z) : Prop :=
  ∀ {Y : Type} {Y₀ : ℕ → Type} [Model Y Y₀] {p : Y → X} {S},
    Tests A p S →
    NearlyInternalOn (fun q : Z × Y × Θ ι => f q.1 (p q.2.1) q.2.2) (B ×ˢ S ×ˢ univ)

/-- Algebra of angular symbols, with bandwidths and closure axioms.
Carries a time primitive, specified along tubes. -/
structure Realm (X ι : Type) [Fintype ι] [DecidableEq ι] where
  /-- Slot levels are `[0,n)`. -/
  n : ℕ
  lev : ι → ℕ
  lt : ∀ i, lev i < n
  rate : ℕ → ℝ
  one_le_rate : ∀ q, 1 ≤ rate q
  alg : Subalgebra 𝓒 (X → Θ ι → 𝓒)
  reg : ∀ f ∈ alg, ∀ x, Regular (f x)
  periodic : ∀ f ∈ alg, ∀ x i, Function.Periodic (f x) (axis i)
  jet : ∀ f ∈ alg, ∃ B, ∀ x θ, JetBound (dirs lev rate) (f x) θ B
  closed_dirDerivWithin : ∀ f ∈ alg, ∀ i, (fun x => dirDerivWithin univ (axis i) (f x)) ∈ alg
  closed_shift : ∀ f ∈ alg, ∀ i, Skips lev (lev i + 1) f → ∀ t : 𝓡,
    (fun x θ => f x (θ + t • axis i)) ∈ alg
  closed_intervalIntegral : ∀ f : 𝓡 → X → Θ ι → 𝓒,
    (∀ t ∈ Icc 0 1, f t ∈ alg) → (∃ B, ∀ t ∈ Icc 0 1, ∀ x θ, ‖f t x θ‖ ≤ B) →
    Joint alg f (Icc 0 1) → (fun x θ => intervalIntegral 0 1 (f · x θ)) ∈ alg
  tubes : Set (Tube X)
  tests : ∀ T ∈ tubes, Tests alg T.path T.I
  cover : ∀ x, ∃ T ∈ tubes, x ∈ T.path '' T.I
  primitive : ∀ f ∈ alg, ∃ g ∈ alg, ∀ T ∈ tubes, ∀ t ∈ T.I, ∀ θ,
    g (T.path t) θ = T.prim (fun s => f (T.path s) θ) t

namespace Realm
variable [Fintype ι] [DecidableEq ι]
variable (R : Realm X ι)

/-- Symbol algebra of a realm, with sup norm. -/
structure A where val : R.alg

def equiv : R.A ≃ R.alg := ⟨A.val, A.mk, fun _ => rfl, fun _ => rfl⟩

-- Keep the transferred operations opaque to avoid expensive reduction,
-- even with private definitions available.
private structure Ops where
  [ring : CommRing R.A]
  [algebra : Algebra 𝓒 R.A]
  ev : X → Θ ι → R.A →ₐ[𝓒] 𝓒
  val (x θ a) : ev x θ a = a.val.val x θ

private opaque ops : Ops R :=
  letI := R.equiv.commRing
  letI := R.equiv.algebra 𝓒
  { ev := fun x θ => AlgHom.comp (Pi.evalAlgHom 𝓒 _ θ) <|
      AlgHom.comp (Pi.evalAlgHom 𝓒 _ x) (R.alg.val.comp (R.equiv.algEquiv 𝓒).toAlgHom)
    val := fun _ _ _ => rfl }

@[no_expose] instance : CommRing R.A := R.ops.ring
@[no_expose] instance : Algebra 𝓒 R.A := R.ops.algebra

/-- Scalar evaluation. -/
@[no_expose] def eval (x : X) (θ : Θ ι) : R.A →ₐ[𝓒] 𝓒 := R.ops.ev x θ

theorem eval_val (x θ a) : R.eval x θ a = a.val.val x θ :=
  R.ops.val x θ a

variable {R}

/-- Make a symbol; `eval_pack` for its value. -/
def pack (f : X → Θ ι → 𝓒) (h : f ∈ R.alg) : R.A := ⟨⟨f, h⟩⟩

@[simp] theorem eval_pack {f : X → Θ ι → 𝓒} (h : f ∈ R.alg) (x θ) :
    R.eval x θ (pack f h) = f x θ := R.eval_val x θ _

theorem eval_mem (a : R.A) : (fun x θ => R.eval x θ a) ∈ R.alg := by
  simp only [eval_val]
  exact a.val.property

@[ext] theorem A.ext {a b : R.A}
    (h : ∀ x θ, R.eval x θ a = R.eval x θ b) : a = b := by
  simp only [eval_val] at h
  exact R.equiv.injective (Subtype.ext (funext fun x => funext (h x)))

instance : Norm R.A := ⟨fun a => ⨆ p : X × Θ ι, ‖R.eval p.1 p.2 a‖⟩

theorem eval_norm_le (a : R.A) (x θ) : ‖R.eval x θ a‖ ≤ ‖a‖ := by
  apply le_ciSup (f := fun p : X × Θ ι => ‖R.eval p.1 p.2 a‖) _ (x, θ)
  obtain ⟨B, h⟩ := R.jet _ (eval_mem a)
  refine ⟨B, ?_⟩
  rintro _ ⟨p, rfl⟩
  exact (h p.1 p.2).bound [] (by simp)

theorem norm_le {a : R.A} {r : ℝ} (hr : 0 ≤ r) (h : ∀ x θ, ‖R.eval x θ a‖ ≤ r) :
    ‖a‖ ≤ r :=
  Real.iSup_le (fun _ => h _ _) hr

def A.gn : AddGroupNorm R.A :=
  have nn (a : R.A) : 0 ≤ ‖a‖ := Real.iSup_nonneg fun _ => norm_nonneg _
  {
    toFun := norm
    map_zero' := le_antisymm (norm_le le_rfl (by simp)) (nn 0)
    add_le' x y := by
      refine norm_le (add_nonneg (nn x) (nn y)) fun _ _ => ?_
      rw [map_add]
      exact (norm_add_le ..).trans (add_le_add (eval_norm_le ..) (eval_norm_le ..))
    neg' a := iSup_congr fun _ => by rw [map_neg, norm_neg]
    eq_zero_of_map_eq_zero' a h := by
      ext x y
      rw [map_zero]
      exact norm_le_zero_iff.mp ((eval_norm_le ..).trans h.le)
  }

instance : NormedAddCommGroup R.A := A.gn.toNormedAddCommGroup

instance : NormedCommRing R.A where
  dist_eq := NormedAddCommGroup.dist_eq
  norm_mul_le a b := by
    refine norm_le (by positivity) fun _ _ => ?_
    rw [map_mul]
    exact norm_mul_le_of_le (eval_norm_le ..) (eval_norm_le ..)

instance : NormedAlgebra 𝓒 R.A where
  norm_smul_le z a := by
    refine norm_le (by positivity) fun _ _ => ?_
    rw [map_smul]
    exact norm_smul_le_of_le le_rfl (eval_norm_le ..)

instance : IsUltrametricDist R.A where
  dist_triangle_max a b c := by
    simp only [dist_eq_norm]
    refine norm_le (by positivity) fun x y => ?_
    rw [← sub_add_sub_cancel a b c, map_add]
    exact um_add' (eval_norm_le ..) (eval_norm_le ..)

end Realm

namespace Fast

variable [Fintype ι] [DecidableEq ι] {R : Realm X ι}

-- Help synthesis with this particular additive superclass path.
@[reducible] local instance :
    @NormedSpace 𝓒 R.A _ NormedAddCommGroup.toSeminormedAddCommGroup :=
  (inferInstance : NormedSpace 𝓒 R.A)

fast_space 𝓒 R.A
fast_instances R.A [One, Mul, Semiring, CommSemiring, Ring]
fast_space 𝓒 (Vec R.A)
fast_space 𝓒 (Vec 𝓒)

end Fast

namespace Realm

open scoped Fast

variable [Fintype ι] [DecidableEq ι] (R : Realm X ι)

/-- Vector evaluation. -/
def ve (x : X) (θ : Θ ι) : Vec R.A →ₗ[𝓒] Vec 𝓒 :=
  vec (R.eval x θ).toLinearMap

/-- Matrix evaluation. -/
def me (x : X) (θ : Θ ι) : Mat R.A →ₐ[𝓒] Mat 𝓒 :=
  (R.eval x θ).mapMatrix

@[simp] theorem ve_apply (x θ a i) : R.ve x θ a i = R.eval x θ (a i) := rfl

@[simp] theorem me_apply (x θ M i j) : R.me x θ M i j = R.eval x θ (M i j) := rfl

/-- Symbol depends only on angles in slots `< q`. -/
def free (q : ℕ) (a : R.A) : Prop :=
  ∀ x θ η, (∀ i, R.lev i < q → θ i = η i) → R.eval x θ a = R.eval x η a

theorem free_n (a) : R.free R.n a := fun _ _ _ h => by rw [funext (fun i => h i (R.lt i))]

theorem free.mono {R : Realm X ι} {p q a} (ha : R.free p a) (h : p ≤ q) : R.free q a :=
  fun _ _ _ h' => ha _ _ _ fun i hi => h' i (hi.trans_le h)

abbrev freeV (q : ℕ) (a : Vec R.A) := ∀ i, R.free q (a i)
abbrev freeM (q : ℕ) (a : Mat R.A) := ∀ i j, R.free q (a i j)

end Realm

/-!
## Basic angular operators
-/

open scoped Fast

variable [Fintype ι] [DecidableEq ι]

namespace Realm

variable (R : Realm X ι)

abbrev Op := Module.End 𝓒 R.A

theorem cdr (a : R.A) (x θ) : CDR (fun y => R.eval x y a) univ θ :=
  (R.reg _ (eval_mem a) x).cdr uniqueDiffOn_univ (mem_univ _)

/-- Angular derivative. -/
def d (i : ι) : R.Op where
  toFun a := pack _ (R.closed_dirDerivWithin _ (eval_mem a) i)
  map_add' a b := by
    ext x θ
    simp only [map_add, eval_pack]
    exact (R.cdr ..).dirDerivWithin_add (R.cdr ..) _
  map_smul' z a := by
    ext x θ
    simp only [RingHom.id_apply, map_smul, eval_pack]
    exact (R.cdr ..).dirDerivWithin_const_mul z _

theorem eval_d (i : ι) (a : R.A) (x θ) :
    R.eval x θ (R.d i a) = dirDerivWithin univ (axis i) (fun y => R.eval x y a) θ :=
  eval_pack _ _ _

theorem d_mul (i : ι) (a b : R.A) :
    R.d i (a * b) = (R.d i a) * b + a * R.d i b := by
  ext x θ
  simp only [eval_d, map_mul, map_add]
  exact (R.cdr ..).dirDerivWithin_mul (R.cdr ..) _

theorem regular_eval (x a) : Regular (fun θ => R.eval x θ a) :=
  R.reg _ (eval_mem a) x

theorem regular_axis (i x θ a) :
    Regular (fun t : 𝓡 => R.eval x (θ + t • axis i) a) :=
  (R.regular_eval x a).comp ((RegularOn.const _).add (RegularOn.id.smul (.const _))) (mapsTo_univ ..)

theorem periodic_axis (i x θ a) :
    Function.Periodic (fun t : 𝓡 => R.eval x (θ + t • axis i) a) 1 := by
  intro t
  simp only [add_smul, one_smul, ← add_assoc]
  exact R.periodic _ (eval_mem a) x i _

theorem deriv_axis (i x θ a t) :
    HasDerivAt (fun r : 𝓡 => R.eval x (θ + r • axis i) a)
      (R.eval x (θ + t • axis i) (R.d i a)) t := by
  rw [R.eval_d, dirDerivWithin_univ]
  exact (differentiableOn_univ.mp (R.regular_eval x a).diff _).hasFDerivAt.comp_hasDerivAt
    _ (dc_affine ..)

theorem via {a b : R.A}
    (h : ∀ T ∈ R.tubes, ∀ t ∈ T.I, ∀ θ, R.eval (T.path t) θ a = R.eval (T.path t) θ b) :
    a = b := by
  ext x θ
  obtain ⟨T, hT, t, ht, rfl⟩ := R.cover x
  exact h T hT t ht θ

theorem along (a : R.A) {T} (h : T ∈ R.tubes) (θ : Θ ι) :
    NearlyInternalOn (fun s => R.eval (T.path s) θ a) T.I :=
  (R.tests T h _ (eval_mem a)).comp (NearlyInternalOn.id.prod (.const θ)) (fun _ h => ⟨h, trivial⟩)

theorem alongMul (a : R.A) {T} (h : T ∈ R.tubes) {t} (ht : t ∈ T.I) (θ : Θ ι) :
    NearlyInternalOn (fun s => T.δ t s * T.speed s * R.eval (T.path s) θ a) (uIcc T.o t) := by
  obtain ⟨le, sub⟩ := T.interval t ht
  rw [uIcc_of_le le]
  exact (Tube.kernel_ni ht).mul ((R.along a h θ).mono sub)

def Runs (a b : R.A) : Prop :=
  ∀ T ∈ R.tubes, ∀ t ∈ T.I, ∀ θ,
    R.eval (T.path t) θ b = T.prim (fun s => R.eval (T.path s) θ a) t

theorem runs_exists : ∃ L : R.Op, ∀ a, R.Runs a (L a) := by
  have ex a : ∃ b, R.Runs a b := by
    obtain ⟨g, hg, h⟩ := R.primitive _ (eval_mem a)
    exact ⟨pack g hg, fun T hT t ht θ => (eval_pack ..).trans (h T hT t ht θ)⟩
  choose L h using ex
  refine ⟨⟨⟨L, ?_⟩, ?_⟩, h⟩
  · intro a b
    apply R.via
    intro T hT t ht θ
    simp only [h _ T hT t ht, map_add, Tube.prim, mul_add]
    exact intervalIntegral_add (R.alongMul a hT ht _) (R.alongMul b hT ht _)
  · intro z a
    change L (z • a) = z • L a
    apply R.via
    intro T hT t ht θ
    simp only [h _ T hT t ht, map_smul, Tube.prim, mul_smul_comm]
    exact intervalIntegral_const_mul (R.alongMul a hT ht _) z

/-- Time primitive, including the tube's discount kernel. -/
def P : R.Op := R.runs_exists.choose

theorem eval_P (a : R.A) {T} (h : T ∈ R.tubes) {t} (ht : t ∈ T.I) (θ) :
    R.eval (T.path t) θ (R.P a) = T.prim (fun s => R.eval (T.path s) θ a) t :=
  R.runs_exists.choose_spec a T h t ht θ

/-- One angular integration. -/
def Average (i : ι) (a b : R.A) : Prop :=
  ∀ x θ, R.eval x θ b = intervalIntegral 0 1 fun s => R.eval x (θ + s • axis i) a

/-- `L` is obtained by successive coordinate averages in slots `≥ q`, starting from the
identity and applying an average only to symbols depending through its slot. Given by
its induction principle: any property that follows such steps holds of `L`. -/
def Reached (q : ℕ) (L : R.Op) : Prop :=
  ∀ Good : R.Op → Prop, Good 1 →
    (∀ i, q ≤ R.lev i → ∀ M N : R.Op, Good M →
      (∀ a, R.free (R.lev i + 1) (M a)) →
      (∀ a, R.Average i (M a) (N a)) → Good N) →
    Good L

structure IsCut (q : ℕ) (L : R.Op) : Prop where
  free : ∀ a, R.free q (L a)
  walk : R.Reached q L

/-- Keep angle slots strictly below `q` (conditional expectation).
Specification: `isCut` in `AngularCalculusInRealm.lean`. -/
def cut (q : ℕ) : R.Op := Classical.epsilon (R.IsCut q)

/-- Projection to one detail level, for an initial slot `b`.
At `q = b` keeps all slower dependence; at `q > b` keeps
the oscillation of slot `q`. Used only for `q ≥ b`. -/
def part (b q : ℕ) : R.Op :=
  if q = b then R.cut (q + 1) else R.cut (q + 1) - R.cut q

/-- Sup bound at one parameter point. -/
def At (x : X) (a : R.A) (B : ℝ) := ∀ θ, ‖R.eval x θ a‖ ≤ B

end Realm

variable {R : Realm X ι}

/-- Longitude balance (zero longitude average). -/
def Still (i : ι) (a : R.A) : Prop :=
  ∀ x θ, intervalIntegral 0 1 (fun y => R.eval x (θ + y • axis i) a) = 0

end PressureFeedback.Principal

end

end OAI.MathematicalPhysics.NavierStokes
