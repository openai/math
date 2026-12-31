module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Micro.FourierArray
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Micro.FourierUltraDefs

/-!
# Infinite complex matrices

Interface for operator algebra, building on `Micro.Op`.
We work over index types `I`, `J`, etc., often frequency indices.

* `MatOp I J`: input indexed by `I`, output indexed by `J`. Coefficient `T.get j i`.
* `T†`: conjugate transpose.
* `T x`: application to an array, via `T.run : Op I J`. As with `Micro.liftK`,
  throughout matrix algebra we sum using a fixed linear extension (so we have
  the intended meaning provided the series is absolutely convergent).
* `MatOp.pack`: operator → matrix, in particular a left inverse of `run`.
* `T ⊚ S`: composition, right-to-left.
* `1`: identity matrix.
* `MBd`, `OMB`: like `Micro.Bd`, `OBd`.

Composition is bilinear, unital, and respects dagger.
**Warning**: associativity (likewise compatibility with application) requires hypotheses!
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.RM

set_option autoImplicit false

@[expose] public section
noncomputable section

open Micro Ultra
open scoped ComplexConjugate

/-- Matrices (infinite allowed), `I` for the input, `J` for the output. -/
structure MatOp (I J : Type) where
  get : J → I → ℂ

namespace MatOp

section
variable {I J K : Type}

instance : Add (MatOp I J) := ⟨fun T S => ⟨T.get + S.get⟩⟩
instance : Sub (MatOp I J) := ⟨fun T S => ⟨T.get - S.get⟩⟩
instance : Neg (MatOp I J) := ⟨fun T => ⟨-T.get⟩⟩
instance : Zero (MatOp I J) := ⟨⟨0⟩⟩
instance {R : Type*} [SMul R ℂ] : SMul R (MatOp I J) := ⟨fun r T => ⟨r • T.get⟩⟩

theorem get_inj : Function.Injective (get : MatOp I J → _) := by rintro ⟨⟩ ⟨⟩ rfl; rfl

instance : AddCommGroup (MatOp I J) :=
  get_inj.addCommGroup get rfl (fun _ _ => rfl) (fun _ => rfl)
    (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)

instance {R : Type*} [Semiring R] [Module R ℂ] : Module R (MatOp I J) :=
  get_inj.module R { toFun := get, map_zero' := rfl, map_add' := fun _ _ => rfl }
    (fun _ _ => rfl)

def run (T : MatOp I J) : Op I J := liftK T.get

instance : CoeFun (MatOp I J) (fun _ => Arr I → Arr J) := ⟨fun T => T.run⟩

def col (T : MatOp I J) (i : I) : Arr J := fun j => T.get j i

instance : One (MatOp I I) := ⟨⟨fun j i => unit i j⟩⟩

def mul (T : MatOp J K) (S : MatOp I J) : MatOp I K :=
  ⟨fun k i => T (S.col i) k⟩

def dag (T : MatOp I J) : MatOp J I := ⟨fun i j => conj (T.get j i)⟩

end
end MatOp

scoped infixr:70 " ⊚ " => MatOp.mul
scoped postfix:max "†" => MatOp.dag

section
variable {I J K : Type}

namespace MatOp

def pack : Op I J →ₗ[ℂ] MatOp I J where
  toFun T := ⟨mat T⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def diag : (I → ℂ) →ₗ[ℂ] MatOp I I := pack ∘ₗ diagOp

def proj (s : Set I) : MatOp I I := pack (projOp s)

def weight (w : Wt I) : MatOp I I := pack (weightOp w)

def reindex (f : J → I) : MatOp I J := pack (reindexOp f)

def pr (i : I) : MatOp (K × I) K := pack (Micro.pr i)

def inj (i : I) : MatOp K (K × I) := pack (Micro.inj i)

variable {L : Type}

def entry (T : MatOp (K × I) (L × J)) (j : J) (i : I) : MatOp K L :=
  ⟨fun l k => T.get (l,j) (k,i)⟩

def block : (J → I → MatOp K L) →ₗ[ℂ] MatOp (K × I) (L × J) where
  toFun T := ⟨fun lj ki => (T lj.2 ki.2).get lj.1 ki.1⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def mmul : (K → Matrix J I ℂ) →ₗ[ℂ] MatOp (K × I) (K × J) :=
  block ∘ₗ LinearMap.pi fun j => LinearMap.pi fun i => diag ∘ₗ {
    toFun M k := M k j i
    map_add' _ _ := rfl
    map_smul' _ _ := rfl
  }

end MatOp

abbrev MBd (w : Wt I) (z : Wt J) (T : MatOp I J) : ℝ → Prop := Bd w z T.run

abbrev MMaps (w : Wt I) (z : Wt J) (T : MatOp I J) : Prop := Maps w z T.run

end

section
variable {I J : Hy Type}

abbrev RMB (R : Hy ℝ → Hy ℝ → Prop) (w : [UIdx] → Wt I) (z : [UIdx] → Wt J)
    (T : [UIdx] → MatOp I J) : Hy ℝ → Prop :=
  RBd R w z T.run

abbrev OMB (b : Budget) := RMB (I := I) (J := J) b.Bound

end

/-! ## Basic identities -/

namespace MatOp

variable {I J K : Type}

@[ext]
theorem ext {T S : MatOp I J} (h : ∀ j i, T.get j i = S.get j i) : T = S :=
  get_inj (funext fun j => funext (h j))

theorem run_eq (T : MatOp I J) : T.run = liftK T.get := rfl

theorem pack_get (T : Op I J) : (pack T).get = mat T := rfl

theorem col_apply (T : MatOp I J) (i j) : T.col i j = T.get j i := rfl

theorem dag_get (T : MatOp I J) (i j) : T†.get i j = conj (T.get j i) := rfl

theorem mul_col (T : MatOp J K) (S : MatOp I J) (i) :
    (T ⊚ S).col i = T (S.col i) := rfl

theorem mul_get (T : MatOp J K) (S : MatOp I J) (k i) :
    (T ⊚ S).get k i = T (S.col i) k := rfl

theorem one_col (i : I) : (1 : MatOp I I).col i = unit i := rfl

theorem one_get (j i : I) : (1 : MatOp I I).get j i = unit i j := rfl

-- Protect large terms involving composition from unfolding unnecessarily.

attribute [irreducible] mul run

@[simp] theorem dag_dag (T : MatOp I J) : T†† = T :=
  ext fun _ _ => starRingEnd_self_apply _

theorem produces (T : MatOp I J) : Produces T.run T.get :=
  T.run_eq ▸ produces_liftK _

theorem mat_run (T : MatOp I J) : mat T.run = T.get :=
  funext fun j => funext (T.produces.mat_eq j)

@[simp] theorem pack_run (T : MatOp I J) : pack T.run = T := get_inj T.mat_run

theorem run_inj : Function.Injective (run : MatOp I J → _) :=
  (show Function.LeftInverse pack run from pack_run).injective

@[simp] theorem ap_unit (T : MatOp I J) (i) : T (unit i) = T.col i :=
  funext fun j => T.produces.mat_eq j i

theorem mul_eq (T : MatOp J K) (S : MatOp I J) : T ⊚ S = pack (T.run ∘ₗ S.run) := by
  ext k i
  rw [mul_get, pack_get, mat, LinearMap.comp_apply, ap_unit]

theorem pack_adj (T : Op I J) : pack (adj T) = (pack T)† :=
  ext fun i j => mat_adj T i j

theorem run_pack (T : Op I J) : (pack T).run = adj (adj T) := by
  rw [adj_adj, run_eq, pack_get]

theorem run_dag_pack (T : Op I J) : (pack T)†.run = adj T := by
  rw [run_eq, adj]; rfl

theorem run_dag (T : MatOp I J) : T†.run = adj T.run := by
  rw [adj, mat_run, run_eq]; rfl

theorem dag_ap (T : MatOp I J) (x : Arr J) (i) : T† x i = pair (T.col i) x := by
  rw [run_dag, adj_apply, ap_unit]

theorem ap_eq (T : MatOp I J) (x : Arr I) (j) : T x j = pair (T†.col j) x := by
  rw [← dag_ap, dag_dag]

theorem dag_mul (T : MatOp J K) (S : MatOp I J) : (T ⊚ S)† = S† ⊚ T† := by
  ext i k
  rw [dag_get, mul_get, mul_get, dag_ap, ap_eq, conj_pair]

@[simp] theorem dag_one : (1 : MatOp I I)† = 1 := by
  classical
  ext i j
  rw [dag_get, one_get, one_get, unit_comm]
  simp only [unit_apply, apply_ite (conj : ℂ → ℂ), map_one, map_zero]

@[simp] theorem one_ap (x : Arr I) : (1 : MatOp I I) x = x :=
  funext fun i => by rw [ap_eq, dag_one, one_col, pair_unit_left]

theorem run_one : (1 : MatOp I I).run = LinearMap.id :=
  LinearMap.ext one_ap

@[simp] theorem one_mul (T : MatOp I J) : 1 ⊚ T = T := by
  ext j i
  rw [mul_get, one_ap, col_apply]

@[simp] theorem mul_one (T : MatOp I J) : T ⊚ 1 = T := by
  ext j i
  rw [mul_get, one_col, ap_unit, col_apply]

end MatOp

/-! ## Regularity on test domains

Sufficient for algebraic manipulations of matrices (composition, associativity,
dagger, pairing). The domains are external.
-/

section
variable {I J : Hy Type}

structure TestDom (D : ([UIdx] → Arr I) → Prop) : Prop where
  fin {x : [UIdx] → Arr I} : Ev (FinSupp x) → D x
  congr {x y : [UIdx] → Arr I} : D x → Ev (x = y) → D y
  add {x y : [UIdx] → Arr I} : D x → D y → D (x + y)
  smul {x : [UIdx] → Arr I} (c : Hy ℂ) : D x → D (c • x)

structure Ready (D : ([UIdx] → Arr I) → Prop) (E : ([UIdx] → Arr J) → Prop)
    (T : [UIdx] → MatOp I J) : Prop where
  left : TestDom D
  right : TestDom E
  ap {x : [UIdx] → Arr I} : D x → E (T x)
  adj {y : [UIdx] → Arr J} : E y → D (T† y)
  law {x : [UIdx] → Arr I} {y : [UIdx] → Arr J} : D x → E y →
    Ev (pair (T x) y = pair x (T† y))

end

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.RM
