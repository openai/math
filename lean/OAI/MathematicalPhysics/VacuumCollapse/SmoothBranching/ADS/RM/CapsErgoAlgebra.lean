module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.RM.Matrix

/-!
# Algebra of infinite matrices

Basic matrix and diagonal multiplier identities (exact, despite the
linear extension used for summation). Associativity of composition and
application under finite support hypotheses. The weighted norm approach
comes later.

Also: `Ready`, i.e. operators between test domains, in the nonstandard
setting. These compose in a genuine category (working up to eventual
equality), and satisfy all the expected algebraic identities.

## Usage

In the classical part we open `ADS.RM`, `Micro` (usually not opening
`MatOp`, to avoid name collisions like `mul_one`). The algebra is in the
`MatOp` namespace; e.g. `MatOp.add_ap` says `(T + S) x = T x + S x`. We
write `T.run` to refer to the linear map (so `map_add` etc. apply). Dagger
is `T†`, product is `T ⊚ S`, right-to-left. `pair` linear in second argument.

Indispensable caveat: last-index block operations don't necessarily commute
with application (linear extension of summation not assumed coherent across
reindexings). See below the `RowFin` (every row finitely supported) and
`ColFin` criteria for algebraic identities.

In the nonstandard part we also open `Ultra`. At the core is `Ready D E T`,
a good operator between external test domains `D`, `E`. Thus
`h : Ready D E T`, `hx : D x` give `h.ap hx : E (T x)`. Think spaces
of test functions stable under operators of interest and their adjoints.
In particular these domains contain the internal finitely supported vectors;
this implies exact extensionality (`TestDom.mat_ext`). Now all algebraic
identities hold, eventually — e.g. if `k : Ready E F S`,

`k.mul h : Ready D F (S ⊚ T)`

`k.mul_ap h hx : Ev ((S ⊚ T) x = S (T x))`

provided the domains line up. See `Ready.law` (adjoint identity),
`.dag`, `.mul_assoc`, `.entry_mul`, etc.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.RM

set_option autoImplicit false

@[expose] public section

noncomputable section

open scoped FilterAll
open Micro Ultra
open scoped ComplexConjugate

/-! ## Matrices -/

namespace MatOp

variable {I J K L : Type} {R : Type*} {α : Type*}

section
variable (T S : MatOp I J) (j : J) (i : I)

theorem ext_col {T S : MatOp I J} (h : ∀ i, T.col i = S.col i) : T = S :=
  ext fun j i => congrFun (h i) j

def getLin : MatOp I J →ₗ[ℂ] (J → I → ℂ) where
  toFun := get
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def colLin (i : I) : MatOp I J →ₗ[ℂ] Arr J where
  toFun X := X.col i
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem zero_get : (0 : MatOp I J).get j i = 0 := rfl

theorem add_get : (T + S).get j i = T.get j i + S.get j i := rfl

theorem neg_get : (-T).get j i = -T.get j i := rfl

theorem sub_get : (T - S).get j i = T.get j i - S.get j i := rfl

theorem smul_get [SMul R ℂ] (r : R) : (r • T).get j i = r • T.get j i := rfl

theorem sum_get (s : Finset α) (f : α → MatOp I J) :
    (∑ a ∈ s, f a).get j i = ∑ a ∈ s, (f a).get j i := by
  change getLin _ j i = _
  rw [map_sum, Finset.sum_apply, Finset.sum_apply]; rfl

theorem zero_col : (0 : MatOp I J).col i = 0 := rfl

theorem add_col : (T + S).col i = T.col i + S.col i := rfl

theorem neg_col : (-T).col i = -T.col i := rfl

theorem sub_col : (T - S).col i = T.col i - S.col i := rfl

theorem smul_col [SMul R ℂ] (r : R) : (r • T).col i = r • T.col i := rfl

theorem sum_col (s : Finset α) (f : α → MatOp I J) :
    (∑ a ∈ s, f a).col i = ∑ a ∈ s, (f a).col i :=
  map_sum (colLin i) f s

instance {S : Type*} [SMul R S] [SMul S ℂ] [SMul R ℂ] [IsScalarTower R S ℂ] :
    IsScalarTower R S (MatOp I J) :=
  ⟨fun r s X => ext fun j i => smul_assoc r s (X.get j i)⟩

/-- The application map, as a linear map into linear maps. -/
def runLin : MatOp I J →ₗ[ℂ] Op I J where
  toFun := run
  map_add' X Y := by rw [run_eq, run_eq, run_eq]; exact map_add liftK X.get Y.get
  map_smul' c X := by rw [run_eq, run_eq]; exact map_smul liftK c X.get

theorem run_zero : (0 : MatOp I J).run = 0 := map_zero runLin

theorem run_add : (T + S).run = T.run + S.run := map_add runLin T S

theorem run_sub : (T - S).run = T.run - S.run := map_sub runLin T S

theorem run_neg : (-T).run = -T.run := map_neg runLin T

theorem run_sum (s : Finset α) (f : α → MatOp I J) :
    (∑ a ∈ s, f a).run = ∑ a ∈ s, (f a).run :=
  map_sum runLin f s

theorem run_smul (r : ℂ) : (r • T).run = r • T.run :=
  map_smul runLin r T

variable (x y : Arr I)

@[simp] theorem zero_ap : (0 : MatOp I J) x = 0 := by rw [run_zero]; rfl

theorem add_ap : (T + S) x = T x + S x := by rw [run_add]; rfl

theorem neg_ap : (-T) x = -T x := by rw [run_neg]; rfl

theorem sub_ap : (T - S) x = T x - S x := by rw [run_sub]; rfl

theorem smul_ap [SMul R ℂ] [IsScalarTower R ℂ ℂ] (r : R) : (r • T) x = r • T x := by
  rw [← smul_one_smul ℂ r T, run_smul, LinearMap.smul_apply, smul_one_smul]

theorem sum_ap (s : Finset α) (f : α → MatOp I J) :
    (∑ a ∈ s, f a) x = ∑ a ∈ s, f a x := by
  rw [run_sum, LinearMap.sum_apply]

theorem ap_zero : T 0 = 0 := map_zero _

theorem ap_add : T (x + y) = T x + T y := map_add _ _ _

theorem ap_neg : T (-x) = -T x := map_neg _ _

theorem ap_sub : T (x - y) = T x - T y := map_sub _ _ _

theorem ap_smul [SMul R ℂ] [IsScalarTower R ℂ ℂ] (r : R) :
    T (r • x) = r • T x :=
  T.run.map_smul_of_tower _ _

theorem ap_sum (s : Finset α) (f : α → Arr I) :
    T (∑ a ∈ s, f a) = ∑ a ∈ s, T (f a) := map_sum _ f s

def dagLin : MatOp I J →ₗ⋆[ℂ] MatOp J I where
  toFun := dag
  map_add' X Y := ext fun i j => map_add conj (X.get j i) (Y.get j i)
  map_smul' c X := ext fun i j => map_mul conj c (X.get j i)

theorem dag_injective : Function.Injective (dag : MatOp I J → _) :=
  fun {X Y} h => (dag_dag X).symm.trans ((congrArg dag h).trans (dag_dag Y))

@[simp] theorem dag_zero : (0 : MatOp I J)† = 0 := map_zero dagLin

theorem dag_add : (T + S)† = T† + S† := map_add dagLin T S

theorem dag_neg : (-T)† = -T† := map_neg dagLin T

theorem dag_sub : (T - S)† = T† - S† := map_sub dagLin T S

theorem dag_sum (s : Finset α) (f : α → MatOp I J) :
    (∑ a ∈ s, f a)† = ∑ a ∈ s, (f a)† :=
  map_sum dagLin f s

theorem dag_smul (r : ℂ) : (r • T)† = conj r • T† := dagLin.map_smulₛₗ r T

theorem dag_rsmul (r : ℝ) : (r • T)† = r • T† :=
  ext fun i j => by
    rw [dag_get, smul_get, smul_get, dag_get, Complex.real_smul, Complex.real_smul, map_mul,
      Complex.conj_ofReal]

end

section
variable (T T' : MatOp J K) (S S' : MatOp I J)

theorem mul_add : T ⊚ (S + S') = T ⊚ S + T ⊚ S' :=
  ext_col fun i => by rw [add_col, mul_col, add_col, ap_add, mul_col, mul_col]

theorem add_mul : (T + T') ⊚ S = T ⊚ S + T' ⊚ S :=
  ext_col fun i => by rw [add_col, mul_col, add_ap, mul_col, mul_col]

variable [SMul R ℂ] [IsScalarTower R ℂ ℂ]

theorem mul_smul (r : R) : T ⊚ r • S = r • (T ⊚ S) :=
  ext_col fun i => by rw [mul_col, smul_col, smul_col, ap_smul, mul_col]

theorem smul_mul (r : R) : r • T ⊚ S = r • (T ⊚ S) :=
  ext_col fun i => by rw [mul_col, smul_ap, smul_col, mul_col]

/-- Matrix multiplication as a bilinear map. -/
def mulLin : MatOp J K →ₗ[ℂ] MatOp I J →ₗ[ℂ] MatOp I K where
  toFun X :=
    { toFun := mul X
      map_add' := mul_add X
      map_smul' r Y := mul_smul X Y r }
  map_add' X Y := LinearMap.ext (add_mul X Y)
  map_smul' r X := LinearMap.ext fun Y => smul_mul X Y r

@[simp] theorem mul_zero : T ⊚ (0 : MatOp I J) = 0 := map_zero (mulLin T)

@[simp] theorem zero_mul : (0 : MatOp J K) ⊚ S = 0 := map_zero (mulLin.flip S)

theorem mul_neg : T ⊚ -S = -(T ⊚ S) := map_neg (mulLin T) S

theorem neg_mul : -T ⊚ S = -(T ⊚ S) := map_neg (mulLin.flip S) T

theorem mul_sub : T ⊚ (S - S') = T ⊚ S - T ⊚ S' := map_sub (mulLin T) S S'

theorem sub_mul : (T - T') ⊚ S = T ⊚ S - T' ⊚ S := map_sub (mulLin.flip S) T T'

theorem mul_sum (s : Finset α) (f : α → MatOp I J) :
    T ⊚ (∑ a ∈ s, f a) = ∑ a ∈ s, T ⊚ f a :=
  map_sum (mulLin T) f s

theorem sum_mul (s : Finset α) (f : α → MatOp J K) :
    (∑ a ∈ s, f a) ⊚ S = ∑ a ∈ s, f a ⊚ S :=
  map_sum (mulLin.flip S) f s

end

/-! ## Finite support, associativity -/

section

theorem pair_finSupp {x : Arr I} (hx : FinSupp x) (T : MatOp I J) (y : Arr J) :
    pair (T x) y = pair x (T† y) := by
  rw [run_dag, hx.pair_adj]

theorem pair_finSupp' {y : Arr J} (hy : FinSupp y) (T : MatOp I J) (x : Arr I) :
    pair (T x) y = pair x (T† y) := by
  rw [← conj_pair (T† y) x, pair_finSupp hy, dag_dag, conj_pair]

theorem pack_col (T : Op I J) (i) : (pack T).col i = T (unit i) := rfl

theorem pack_ap_finSupp {x : Arr I} (hx : FinSupp x) (T : Op I J) :
    pack T x = T x :=
  hx.apply_eq fun j i => by rw [mat_run, pack_get]

/-- In applying a double product, it suffices to know the pair movement
identity through the inner operator. -/
theorem mul_ap_of_pair {S : MatOp I J} {T : MatOp J K} {x : Arr I}
    (h : ∀ k, pair (S† (T†.col k)) x = pair (T†.col k) (S x)) :
    (T ⊚ S) x = T (S x) :=
  funext fun k => by rw [ap_eq, ap_eq T, dag_mul, mul_col, h]

theorem mul_ap_finSupp {x : Arr I} (hx : FinSupp x) (T : MatOp J K) (S : MatOp I J) :
    (T ⊚ S) x = T (S x) := by
  rw [mul_eq, pack_ap_finSupp hx, LinearMap.comp_apply]

/-- Each column of the matrix has finite support. -/
def ColFin (T : MatOp I J) : Prop := ∀ i, FinSupp (T.col i)

/-- Each row of the matrix has finite support. -/
def RowFin (T : MatOp I J) : Prop := ColFin T†

variable {T S : MatOp I J}

theorem ColFin.dag (h : T.ColFin) : T†.RowFin := by rw [RowFin, dag_dag]; exact h

theorem RowFin.dag (h : T.RowFin) : T†.ColFin := h

namespace ColFin

theorem mono (h : T.ColFin) (h' : ∀ j i, T.get j i = 0 → S.get j i = 0) :
    S.ColFin :=
  fun i => (h i).mono fun j => h' j i

theorem zero : (0 : MatOp I J).ColFin := fun _ => FinSupp.zero

theorem add (h : T.ColFin) (h' : S.ColFin) : (T + S).ColFin :=
  fun i => (h i).add (h' i)

theorem neg (h : T.ColFin) : (-T).ColFin := fun i => (h i).neg

theorem sub (h : T.ColFin) (h' : S.ColFin) : (T - S).ColFin :=
  fun i => (h i).sub (h' i)

theorem smul (h : T.ColFin) (c : ℂ) : (c • T).ColFin := fun i => (h i).smul _

theorem sum {s : Finset α} {f : α → MatOp I J} (h : ∀ a ∈ s, (f a).ColFin) :
    (∑ a ∈ s, f a).ColFin :=
  Finset.sum_induction _ _ (fun _ _ => add) zero h

theorem one : (1 : MatOp I I).ColFin := fun i => .unit i

theorem ap {x : Arr I} (h : T.ColFin) (hx : FinSupp x) : FinSupp (T x) :=
  hx.map fun i => by rw [ap_unit]; exact h i

theorem mul {V : MatOp J K} (h : V.ColFin) (h' : T.ColFin) : (V ⊚ T).ColFin :=
  fun i => by rw [mul_col]; exact h.ap (h' i)

theorem mul_assoc (h : T.ColFin) (U : MatOp K L) (V : MatOp J K) :
    (U ⊚ V) ⊚ T = U ⊚ V ⊚ T :=
  ext_col fun i => by rw [mul_col, mul_col, mul_col, mul_ap_finSupp (h i)]

theorem mul_pack {F : Op I J} (h : (pack F).ColFin) (G : Op J K) :
    pack G ⊚ pack F = pack (G ∘ₗ F) :=
  ext_col fun i => by rw [mul_col, pack_ap_finSupp (h i)]; rfl

end ColFin

namespace RowFin

theorem row (h : T.RowFin) (j) : FinSupp (T.get j) :=
  (h j).mono fun _ hi => (map_eq_zero conj).mp hi

theorem of_row (h : ∀ j, FinSupp (T.get j)) : T.RowFin := fun j => (h j).star

theorem mono (h : T.RowFin) (h' : ∀ j i, T.get j i = 0 → S.get j i = 0) :
    S.RowFin :=
  of_row fun j => (h.row j).mono (h' j)

theorem zero : (0 : MatOp I J).RowFin := of_row fun _ => .zero

theorem add (h : T.RowFin) (h' : S.RowFin) : (T + S).RowFin :=
  of_row fun j => (h.row j).add (h'.row j)

theorem neg (h : T.RowFin) : (-T).RowFin := of_row fun j => (h.row j).neg

theorem sub (h : T.RowFin) (h' : S.RowFin) : (T - S).RowFin :=
  of_row fun j => (h.row j).sub (h'.row j)

theorem smul (h : T.RowFin) (c : ℂ) : (c • T).RowFin :=
  of_row fun j => (h.row j).smul _

theorem sum {s : Finset α} {f : α → MatOp I J} (h : ∀ a ∈ s, (f a).RowFin) :
    (∑ a ∈ s, f a).RowFin :=
  Finset.sum_induction _ _ (fun _ _ => add) zero h

theorem one : (1 : MatOp I I).RowFin := by rw [RowFin, dag_one]; exact .one

theorem mul {V : MatOp J K} (h : V.RowFin) (h' : T.RowFin) : (V ⊚ T).RowFin := by
  rw [RowFin, dag_mul]; exact h'.dag.mul h.dag

theorem mul_assoc {U : MatOp K L} (h : U.RowFin) (V : MatOp J K) (W : MatOp I J) :
    (U ⊚ V) ⊚ W = U ⊚ V ⊚ W := by
  apply dag_injective
  simp only [dag_mul, h.dag.mul_assoc]

theorem mul_ap (h : T.RowFin) (V : MatOp K I) (x : Arr K) :
    (T ⊚ V) x = T (V x) :=
  mul_ap_of_pair fun i => by rw [pair_finSupp (h i), dag_dag]

theorem run_mul (h : T.RowFin) (V : MatOp K I) :
    (T ⊚ V).run = T.run ∘ₗ V.run :=
  LinearMap.ext (h.mul_ap V)

theorem hasSum (h : T.RowFin) (x : Arr I) (j) :
    HasSum (fun i => T.get j i * x i) (T x j) := by
  have hh := ((h.row j).mul_right x).summable.hasSum
  rw [T.produces _ _ _ hh]; exact hh

theorem run_pack {F : Op I J} (h : (pack F).RowFin) (hp : Produces F (mat F)) :
    (pack F).run = F :=
  LinearMap.ext fun x => funext fun j => (hp j x _ (h.hasSum x j)).symm

end RowFin

theorem mul_pack_right (T : MatOp I J) (G : Op K I) :
    T ⊚ pack G = pack (T.run ∘ₗ G) :=
  ext_col fun i => by rw [mul_col]; rfl

end

/-! ## Diagonal multipliers -/

section

theorem diag_get (d : Arr I) (j i) : (diag d).get j i = d j * unit i j := rfl

theorem diag_col (d : Arr I) (i) : (diag d).col i = d i • unit i := diagOp_unit d i

theorem dag_diag (d : Arr I) : (diag d)† = diag (star d) :=
  (pack_adj _).symm.trans (congrArg pack (adj_diagOp d))

theorem ColFin.diag (d : Arr I) : (diag d).ColFin :=
  fun i => (FinSupp.unit i).diagOp d

theorem RowFin.diag (d : Arr I) : (diag d).RowFin := by
  rw [RowFin, dag_diag]; exact .diag _

theorem run_diag (d : Arr I) : (diag d).run = diagOp d :=
  (RowFin.diag d).run_pack (produces_diagOp d)

theorem diag_ap (d x : Arr I) (i) : diag d x i = d i * x i := by rw [run_diag]; rfl

theorem pair_diag (d x y : Arr I) : pair (diag d x) y = pair x ((diag d)† y) := by
  rw [dag_diag, run_diag, run_diag, pair_diagOp]

theorem diag_mul_get (d : Arr J) (T : MatOp I J) (j i) :
    (diag d ⊚ T).get j i = d j * T.get j i := by rw [mul_get, diag_ap]; rfl

theorem mul_diag_get (T : MatOp I J) (d : Arr I) (j i) :
    (T ⊚ diag d).get j i = T.get j i * d i := by
  rw [mul_get, diag_col, map_smul, ap_unit, Pi.smul_apply, smul_eq_mul, mul_comm]; rfl

theorem diag_mul_ap (d : Arr J) (T : MatOp I J) (x) :
    (diag d ⊚ T) x = diag d (T x) :=
  (RowFin.diag d).mul_ap _ _

theorem mul_diag_ap (T : MatOp I J) (d : Arr I) (x) :
    (T ⊚ diag d) x = T (diag d x) :=
  mul_ap_of_pair fun _ => by rw [dag_diag, pair_diag, ← dag_diag, dag_dag]

theorem diag_mul_assoc (d : Arr K) (T : MatOp J K) (S : MatOp I J) :
    (diag d ⊚ T) ⊚ S = diag d ⊚ T ⊚ S :=
  (RowFin.diag d).mul_assoc _ _

theorem mul_assoc_diag (T : MatOp J K) (S : MatOp I J) (d : Arr I) :
    (T ⊚ S) ⊚ diag d = T ⊚ S ⊚ diag d :=
  (ColFin.diag d).mul_assoc _ _

theorem mul_diag_assoc (T : MatOp J K) (d : Arr J) (S : MatOp I J) :
    (T ⊚ diag d) ⊚ S = T ⊚ diag d ⊚ S :=
  ext_col fun _ => by rw [mul_col, mul_diag_ap, mul_col, mul_col]

theorem diag_one : diag (1 : Arr I) = 1 :=
  ext fun _ _ => _root_.one_mul _

theorem diag_mul_diag (a b : Arr I) : diag a ⊚ diag b = diag (a * b) :=
  ext fun _ _ => by rw [diag_mul_get, diag_get, diag_get, ← mul_assoc]; rfl

theorem proj_eq (s : Set I) : proj s = diag (s.indicator 1) := rfl

theorem run_proj (s : Set I) : (proj s).run = projOp s := run_diag _

theorem proj_ap (s : Set I) (x : Arr I) (i) [Decidable (i ∈ s)] :
    proj s x i = if i ∈ s then x i else 0 := by rw [run_proj, projOp_apply]

theorem proj_mul_get (s : Set J) (T : MatOp I J) (j i) [Decidable (j ∈ s)] :
    (proj s ⊚ T).get j i = if j ∈ s then T.get j i else 0 := by
  rw [mul_get, proj_ap]; rfl

theorem mul_proj_get (T : MatOp I J) (s : Set I) (j i) [Decidable (i ∈ s)] :
    (T ⊚ proj s).get j i = if i ∈ s then T.get j i else 0 := by
  rw [proj_eq, mul_diag_get, Set.indicator_apply, Pi.one_apply, mul_ite,
    _root_.mul_one, MulZeroClass.mul_zero]

@[simp] theorem dag_proj (s : Set I) : (proj s)† = proj s := by
  classical
  rw [proj_eq, dag_diag]
  exact congrArg diag (funext fun i => by
    change star (s.indicator (1 : Arr I) i) = _
    rw [Set.indicator_apply, Pi.one_apply]
    split
    · exact star_one _
    · exact star_zero _)

theorem proj_mul_proj (s t : Set I) : proj s ⊚ proj t = proj (s ∩ t) := by
  classical
  rw [proj_eq, proj_eq, proj_eq, diag_mul_diag]
  refine congrArg diag (funext fun i => ?_)
  simp only [Pi.mul_apply, Set.indicator_apply, Pi.one_apply, Set.mem_inter_iff, ite_and,
    ite_mul, _root_.one_mul, MulZeroClass.zero_mul]

theorem proj_add_compl (s : Set I) : proj s + proj sᶜ = 1 := by
  apply run_inj
  rw [run_add, run_proj, run_proj, run_one]
  exact LinearMap.ext (projOp_add_compl s)

theorem weight_eq (w : Wt I) : weight w = diag (fun i => w i) := rfl

theorem run_weight (w : Wt I) : (weight w).run = weightOp w := run_diag _

theorem weight_ap (w : Wt I) (x : Arr I) (i) : weight w x i = w i * x i :=
  diag_ap (fun i => w i) x i

@[simp] theorem dag_weight (w : Wt I) : (weight w)† = weight w := by
  rw [weight_eq, dag_diag]
  exact congrArg diag (funext fun i => Complex.conj_ofReal (w i))

@[simp] theorem weight_one : weight (1 : Wt I) = 1 := by
  rw [weight_eq, ← diag_one]; exact congrArg diag (funext fun _ => Complex.ofReal_one)

theorem weight_mul_weight (w z : Wt I) : weight w ⊚ weight z = weight (w * z) := by
  rw [weight_eq, weight_eq, weight_eq, diag_mul_diag]
  exact congrArg diag (funext fun i => (Complex.ofReal_mul (w i) (z i)).symm)

end

/-! ## Reindexing -/

section

theorem reindex_get (f : J → I) (j i) :
    (reindex f).get j i = unit i (f j) := rfl

theorem dag_reindex_col (f : J → I) (j) :
    (reindex f)†.col j = unit (f j) :=
  funext fun i => by rw [col_apply, dag_get, reindex_get, conj_unit, unit_comm]

theorem RowFin.reindex (f : J → I) : (reindex f).RowFin :=
  fun _ => by rw [dag_reindex_col]; exact .unit _

theorem ColFin.reindex {f : J → I} (hf : Function.Injective f) : (reindex f).ColFin :=
  fun i => (FinSupp.unit i).reindex hf

theorem reindex_ap (f : J → I) (x : Arr I) (j) : reindex f x j = x (f j) := by
  rw [ap_eq, dag_reindex_col, pair_unit_left]

theorem run_reindex (f : J → I) : (reindex f).run = reindexOp f :=
  LinearMap.ext fun x => funext (reindex_ap f x)

theorem reindex_mul_get (f : K → J) (T : MatOp I J) (k i) :
    (reindex f ⊚ T).get k i = T.get (f k) i := by rw [mul_get, reindex_ap, col_apply]

theorem mul_dag_reindex_get (T : MatOp I J) (f : K → I) (j k) :
    (T ⊚ (reindex f)†).get j k = T.get j (f k) := by
  rw [mul_get, dag_reindex_col, ap_unit, col_apply]

theorem reindex_id : reindex (id : I → I) = 1 := rfl

theorem reindex_mul_reindex (f : K → J) (g : J → I) :
    reindex f ⊚ reindex g = reindex (g ∘ f) :=
  ext fun k i => reindex_mul_get f (reindex g) k i

theorem dag_reindex_ap_mem {f : J → I} (hf : Function.Injective f) (x : Arr J) (j) :
    (reindex f)† x (f j) = x j := by
  have h : (reindex f).col (f j) = unit j := funext fun k => by
    classical
    rw [col_apply, reindex_get, unit_apply, unit_apply, hf.eq_iff]
  rw [dag_ap, h, pair_unit_left]

theorem dag_reindex_ap_notMem {f : J → I} {i} (hi : i ∉ Set.range f) (x : Arr J) :
    (reindex f)† x i = 0 := by
  have h : (reindex f).col i = 0 := funext fun j => by
    rw [col_apply, reindex_get, unit_of_ne (fun h => hi ⟨j, h⟩)]; rfl
  rw [dag_ap, h, pair_zero_left]

theorem dag_reindex_equiv (e : J ≃ I) : (reindex e)† = reindex e.symm :=
  run_inj <| LinearMap.ext fun x => funext fun i => by
    obtain ⟨j, rfl⟩ := e.surjective i
    rw [dag_reindex_ap_mem e.injective, reindex_ap, e.symm_apply_apply]

theorem reindex_mul_dag {f : J → I} (hf : Function.Injective f) :
    reindex f ⊚ (reindex f)† = 1 :=
  run_inj <| LinearMap.ext fun _ => funext fun _ => by
    rw [(RowFin.reindex f).mul_ap, reindex_ap, dag_reindex_ap_mem hf, one_ap]

theorem dag_mul_reindex {f : J → I} (hf : Function.Injective f) :
    (reindex f)† ⊚ reindex f = proj (Set.range f) :=
  run_inj <| LinearMap.ext fun _ => funext fun i => by
    classical
    rw [(ColFin.reindex hf).dag.mul_ap, proj_ap]
    split
    · obtain ⟨j, rfl⟩ := ‹i ∈ Set.range f›
      rw [dag_reindex_ap_mem hf, reindex_ap]
    · exact dag_reindex_ap_notMem ‹_› _

theorem reindex_mul_diag (f : J → I) (d : Arr I) :
    reindex f ⊚ diag d = diag (d ∘ f) ⊚ reindex f :=
  ext fun _ _ => by rw [reindex_mul_get, diag_mul_get]; rfl

end

/-! ## Blocks in the trailing index

Important subtlety: block identities like "entry of product is sum of
products" need hypotheses: the linear extension used for infinite sums
is not expected to commute with reindexing!
-/

section
variable (T S : MatOp (K × I) (L × J)) (j : J) (i : I)

theorem pr_eq : (pr i : MatOp (K × I) K) = reindex (fun k => (k, i)) := rfl

theorem run_pr : (pr i).run = (Micro.pr i : Op (K × I) K) := run_reindex _

theorem pr_ap (x : Arr (K × I)) (k) : pr i x k = x (k, i) := reindex_ap _ _ _

theorem ColFin.pr : (pr i : MatOp (K × I) K).ColFin :=
  reindex fun _ _ h => congrArg Prod.fst h

theorem RowFin.pr : (pr i : MatOp (K × I) K).RowFin := reindex _

theorem inj_col (k : K) : (inj i).col k = unit (k, i) := inj_unit i k

@[simp] theorem dag_pr : (pr i : MatOp (K × I) K)† = inj i :=
  ext_col fun k => by rw [inj_col, pr_eq, dag_reindex_col]

@[simp] theorem dag_inj : (inj i : MatOp K (K × I))† = pr i := by
  rw [← dag_pr, dag_dag]

theorem ColFin.inj : (inj i : MatOp K (K × I)).ColFin := by
  rw [← dag_pr]; exact (RowFin.pr i).dag

theorem RowFin.inj : (inj i : MatOp K (K × I)).RowFin := by
  rw [← dag_pr]; exact (ColFin.pr i).dag

theorem inj_ap (x : Arr K) (p) : inj i x p = unit i p.2 * x p.1 := by
  rw [← dag_pr, dag_ap, pr, pack_col]
  obtain ⟨k, v⟩ := p
  rw [pr_unit, pair_smul_left, conj_unit, pair_unit_left, unit_comm]

theorem run_inj_mat : (inj i).run = (Micro.inj i : Op K (K × I)) :=
  LinearMap.ext fun x => funext (inj_ap i x)

theorem pr_mul_inj (i' : I) :
    (pr i : MatOp (K × I) K) ⊚ inj i' = unit i' i • 1 :=
  run_inj <| LinearMap.ext fun _ => by
    rw [(RowFin.pr i).mul_ap, run_pr, run_inj_mat, pr_inj, smul_ap, one_ap]

theorem sum_inj_mul_pr [Fintype I] :
    ∑ i, (inj i : MatOp K (K × I)) ⊚ pr i = 1 :=
  run_inj <| LinearMap.ext fun _ => by
    rw [sum_ap, one_ap]
    simp only [(RowFin.inj _).mul_ap, run_inj_mat, run_pr, sum_inj_pr]

theorem entry_get (l k) : (T.entry j i).get l k = T.get (l, j) (k, i) := rfl

theorem ext_entry {T S : MatOp (K × I) (L × J)}
    (h : ∀ j i, T.entry j i = S.entry j i) : T = S := by
  apply ext; rintro ⟨l, j⟩ ⟨k, i⟩
  rw [← entry_get, h, entry_get]

theorem pr_mul_get (X : MatOp K (L × J)) (l k) :
    (pr j ⊚ X).get l k = X.get (l, j) k := reindex_mul_get _ _ _ _

theorem mul_inj_get (X : MatOp (K × I) L) (l k) :
    (X ⊚ inj i).get l k = X.get l (k, i) := by rw [mul_get, inj_col, ap_unit, col_apply]

theorem inj_mul_get (X : MatOp K L) (p k) :
    (inj j ⊚ X).get p k = unit j p.2 * X.get p.1 k := by rw [mul_get, inj_ap, col_apply]

theorem mul_pr_get (X : MatOp K L) (l p) :
    (X ⊚ pr i).get l p = unit i p.2 * X.get l p.1 := by
  rw [mul_get, pr, pack_col]
  obtain ⟨k, v⟩ := p
  rw [pr_unit, map_smul, ap_unit, Pi.smul_apply, col_apply, unit_comm]; rfl

theorem entry_eq : T.entry j i = pr j ⊚ T ⊚ inj i :=
  ext fun _ _ => by rw [pr_mul_get, mul_inj_get, entry_get]

theorem entry_one (i' : I) :
    (1 : MatOp (K × I) (K × I)).entry i i' = unit i' i • 1 := by
  rw [entry_eq, one_mul, pr_mul_inj]

theorem entry_dag : T†.entry i j = (T.entry j i)† := rfl

def entryLin (j : J) (i : I) : MatOp (K × I) (L × J) →ₗ[ℂ] MatOp K L where
  toFun X := X.entry j i
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem entry_zero : (0 : MatOp (K × I) (L × J)).entry j i = 0 := rfl

theorem entry_add : (T + S).entry j i = T.entry j i + S.entry j i := rfl

theorem entry_neg : (-T).entry j i = -T.entry j i := rfl

theorem entry_sub : (T - S).entry j i = T.entry j i - S.entry j i := rfl

theorem entry_smul [SMul R ℂ] (r : R) : (r • T).entry j i = r • T.entry j i := rfl

theorem entry_sum (s : Finset α) (f : α → MatOp (K × I) (L × J)) :
    (∑ a ∈ s, f a).entry j i = ∑ a ∈ s, (f a).entry j i :=
  map_sum (entryLin j i) f s

@[simp] theorem block_entry : block T.entry = T := rfl

@[simp] theorem entry_block (X : J → I → MatOp K L) : (block X).entry = X := rfl

theorem block_get (X : J → I → MatOp K L) (p q) :
    (block X).get p q = (X p.2 q.2).get p.1 q.1 := rfl

theorem entry_pack (X : Op (K × I) (L × J)) :
    (pack X).entry j i = pack (Micro.entry X j i) :=
  ext fun l k => (mat_entry X j i l k).symm

theorem pack_block [Fintype I] (X : J → I → Op K L) :
    pack (Micro.block X) = block (fun j i => pack (X j i)) :=
  ext_entry fun _ _ => by rw [entry_pack, Micro.entry_block, entry_block]

theorem entry_diag (d : Arr (K × I)) (i' : I) :
    (diag d).entry i i' = unit i' i • diag (Micro.pr i d) := by
  change (pack _).entry _ _ = _
  rw [entry_pack, entry_diagOp, map_smul]
  rfl

theorem entry_diag_mul (d : Arr (L × J)) :
    (diag d ⊚ T).entry j i = diag (Micro.pr j d) ⊚ T.entry j i :=
  ext fun _ _ => by rw [entry_get, diag_mul_get, diag_mul_get]; rfl

theorem entry_mul_diag (d : Arr (K × I)) :
    (T ⊚ diag d).entry j i = T.entry j i ⊚ diag (Micro.pr i d) :=
  ext fun _ _ => by rw [entry_get, mul_diag_get, mul_diag_get]; rfl

/-- Decomposition as sum of columns. -/
theorem sum_col_pr [Fintype I] (X : MatOp (K × I) L) :
    ∑ i, (X ⊚ inj i) ⊚ pr i = X := by
  simp only [(ColFin.pr _).mul_assoc, ← mul_sum, sum_inj_mul_pr, mul_one]

/-- Decomposition as sum of rows. -/
theorem sum_inj_row [Fintype J] (X : MatOp K (L × J)) :
    ∑ j, inj j ⊚ pr j ⊚ X = X := by
  simp only [← (RowFin.inj _).mul_assoc, ← sum_mul, sum_inj_mul_pr, one_mul]

theorem sum_inj_entry_pr [Fintype I] [Fintype J] :
    ∑ j, ∑ i, inj j ⊚ T.entry j i ⊚ pr i = T := by
  simp only [entry_eq, ← (RowFin.pr _).mul_assoc, ← mul_sum, sum_col_pr]
  exact sum_inj_row T

variable {T S}

theorem ColFin.entry (h : T.ColFin) : (T.entry j i).ColFin := by
  rw [entry_eq]
  exact (ColFin.pr j).mul (h.mul (.inj i))

theorem RowFin.entry (h : T.RowFin) : (T.entry j i).RowFin := by
  rw [entry_eq]
  exact (RowFin.pr j).mul (h.mul (.inj i))

theorem ColFin.of_entry [Fintype J] (h : ∀ j i, (T.entry j i).ColFin) : T.ColFin :=
  fun (k, i) => .of_pr fun j => h j i k

theorem RowFin.of_entry [Fintype I] (h : ∀ j i, (T.entry j i).RowFin) : T.RowFin :=
  ColFin.of_entry fun i j => (h j i).dag

theorem RowFin.run_entry (h : T.RowFin) :
    (T.entry j i).run = Micro.entry T.run j i := by
  rw [entry_eq, (RowFin.pr j).run_mul, run_pr, h.run_mul, run_inj_mat]
  rfl

theorem RowFin.pr_ap [Fintype I] (h : T.RowFin) (x) :
    Micro.pr j (T x) = ∑ i, T.entry j i (Micro.pr i x) := by
  simp only [h.run_entry]
  exact pr_eq_sum_entry _ _ _

theorem entry_ap_finSupp {x : Arr K} (hx : FinSupp x) :
    T.entry j i x = Micro.entry T.run j i x := by
  rw [entry_eq, (RowFin.pr j).mul_ap, run_pr, mul_ap_finSupp hx, run_inj_mat]
  rfl

theorem pr_ap_finSupp [Fintype I] {x} (hx : FinSupp x) :
    Micro.pr j (T x) = ∑ i, T.entry j i (Micro.pr i x) := by
  simp only [entry_ap_finSupp _ _ (hx.pr _)]
  exact pr_eq_sum_entry _ _ _

end

section

variable {M N : Type} [Fintype J]
variable {T : MatOp (L × J) (M × N)} {S : MatOp (K × I) (L × J)}

/-- Block product formula if the left factor's application respects the block
structure (on each column of the right factor). -/
theorem entry_mul_of_pr (n i)
    (h : ∀ k, Micro.pr n (T (S.col (k, i))) =
      ∑ j, T.entry n j (Micro.pr j (S.col (k, i)))) :
    (T ⊚ S).entry n i = ∑ j, T.entry n j ⊚ S.entry j i :=
  ext_col fun k => by
    change Micro.pr n ((T ⊚ S).col (k, i)) = _
    simp only [mul_col, sum_col]
    exact h k

theorem RowFin.entry_mul (h : T.RowFin) (Y : MatOp (K × I) (L × J)) (n i) :
    (T ⊚ Y).entry n i = ∑ j, T.entry n j ⊚ Y.entry j i :=
  entry_mul_of_pr n i fun _ => h.pr_ap _ _

theorem ColFin.entry_mul (h : S.ColFin) (X : MatOp (L × J) (M × N)) (n i) :
    (X ⊚ S).entry n i = ∑ j, X.entry n j ⊚ S.entry j i :=
  entry_mul_of_pr n i fun _ => pr_ap_finSupp n (h _)

end

/-! ## Fiberwise matrix multiplier -/

section

variable (M : K → Matrix J I ℂ)

theorem entry_mmul (j i) :
    (mmul M).entry j i = diag (fun k => M k j i) := rfl

theorem mmul_get (k j l i) :
    (mmul M).get (k, j) (l, i) = M k j i * unit l k := rfl

theorem dag_mmul :
    (mmul M)† = mmul (fun k => (M k).conjTranspose) :=
  ext_entry fun _ _ => by rw [entry_dag, entry_mmul, entry_mmul, dag_diag]; rfl

theorem ColFin.mmul [Fintype J] : (mmul M).ColFin :=
  .of_entry fun j i => .diag (fun k => M k j i)

variable [Fintype I]

theorem pack_mmul : pack (mmulOp M) = mmul M :=
  ext_entry fun _ _ => by rw [entry_pack, entry_mmulOp]; rfl

theorem RowFin.mmul : (mmul M).RowFin :=
  .of_entry fun j i => .diag (fun k => M k j i)

theorem run_mmul : (mmul M).run = mmulOp M := by
  rw [← pack_mmul]
  have hr : (pack (mmulOp M)).RowFin := by rw [pack_mmul]; exact .mmul _
  exact hr.run_pack (produces_mmulOp M)

theorem vecAt_mmul (x : Arr (K × I)) (k) :
    vecAt k (mmul M x) = (M k).mulVec (vecAt k x) := by
  rw [run_mmul, vecAt_mmulOp]

theorem mmul_ap (x : Arr (K × I)) (k j) :
    mmul M x (k, j) = ∑ i, M k j i * x (k, i) :=
  congrFun (vecAt_mmul M x k) j

theorem mmul_mul_get (X : MatOp L (K × I)) (k j l) :
    (mmul M ⊚ X).get (k, j) l = ∑ i, M k j i * X.get (k, i) l := by
  rw [mul_get, mmul_ap]; rfl

theorem mul_mmul_get (X : MatOp (K × I) L) (P : K → Matrix I J ℂ) (l k j) :
    (X ⊚ mmul P).get l (k, j) = ∑ i, X.get l (k, i) * P k i j := by
  rw [← dag_dag (X ⊚ mmul P), dag_get, dag_mul, dag_mmul, mmul_mul_get, map_sum]
  exact Finset.sum_congr rfl fun _ _ => by
    rw [dag_get, Matrix.conjTranspose_apply, Complex.star_def, map_mul,
      starRingEnd_self_apply, starRingEnd_self_apply, mul_comm]

theorem mmul_mul_mmul (N : K → Matrix I L ℂ) :
    mmul M ⊚ mmul N = mmul (fun k => M k * N k) := by
  apply ext
  rintro ⟨k, j⟩ ⟨l, i⟩
  simp only [mmul_mul_get, mmul_get, Matrix.mul_apply, Finset.sum_mul, mul_assoc]

theorem mmul_one [DecidableEq I] : mmul (1 : K → Matrix I I ℂ) = 1 := by
  apply run_inj
  rw [run_mmul, run_one, mmulOp_one]

end

/-! ## Powers -/

/-- Natural powers (right-associated). -/
def npow (T : MatOp I I) : ℕ → MatOp I I
| 0 => 1
| n+1 => T ⊚ npow T n

instance : Pow (MatOp I I) ℕ := ⟨npow⟩

@[simp] theorem pow_zero (T : MatOp I I) : T ^ 0 = 1 := rfl

theorem pow_succ (T : MatOp I I) (n : ℕ) : T ^ (n+1) = T ⊚ T ^ n := rfl

attribute [irreducible] npow

@[simp] theorem pow_one (T : MatOp I I) : T ^ 1 = T := by rw [pow_succ, pow_zero, mul_one]

theorem pow_two (T : MatOp I I) : T ^ 2 = T ⊚ T := by rw [pow_succ, pow_one]

theorem ColFin.pow {T : MatOp I I} (h : T.ColFin) (n : ℕ) : (T ^ n).ColFin := by
  induction n with
  | zero => rw [pow_zero]; exact .one
  | succ n ih => rw [pow_succ]; exact h.mul ih

theorem RowFin.pow {T : MatOp I I} (h : T.RowFin) (n : ℕ) : (T ^ n).RowFin := by
  induction n with
  | zero => rw [pow_zero]; exact .one
  | succ n ih => rw [pow_succ]; exact h.mul ih

/-- Geometric sum identity, valid without associativity in this orientation. -/
theorem sub_mul_sum_pow (T : MatOp I I) (n : ℕ) :
    (1 - T) ⊚ (∑ k ∈ Finset.range n, T ^ k) = 1 - T ^ n := by
  rw [mul_sum]
  simp only [sub_mul, one_mul, ← pow_succ]
  rw [Finset.sum_range_sub', pow_zero]

/-- Candidate geometric sum `1+T+T²+...`. Inverse to `1-T`
when `T` is a contraction (proved later). -/
def neumann (T : MatOp I I) : MatOp I I :=
  ⟨fun j i => ∑' n : ℕ, (T ^ n).get j i⟩

theorem neumann_get (T : MatOp I I) (j i) :
    T.neumann.get j i = ∑' n : ℕ, (T ^ n).get j i := rfl

attribute [irreducible] neumann

end MatOp

/-! ## Test domains -/

variable {I J K L : Hy Type}
variable {D : ([UIdx] → Arr I) → Prop} {E : ([UIdx] → Arr J) → Prop}
variable {F : ([UIdx] → Arr K) → Prop} {G : ([UIdx] → Arr L) → Prop}
variable {α : Type*}

def finDom (x : [UIdx] → Arr I) : Prop := Ev (FinSupp x)

namespace TestDom

variable {x y : [UIdx] → Arr I}

theorem all : TestDom (fun _ : [UIdx] → Arr I => True) :=
  ⟨fun _ => trivial, fun _ _ => trivial, fun _ _ => trivial, fun _ _ => trivial⟩

theorem finDom : TestDom (finDom (I := I)) where
  fin h := h
  congr hx h := filter_all _ => (congrArg FinSupp ¡h).mp ¡hx
  add hx hy := filter_all _ => (¡hx).add ¡hy
  smul c hx := filter_all _ => (¡hx).smul c

theorem inter {D' : ([UIdx] → Arr I) → Prop} (h : TestDom D) (h' : TestDom D') :
    TestDom (fun x => D x ∧ D' x) where
  fin hx := ⟨h.fin hx, h'.fin hx⟩
  congr hx he := ⟨h.congr hx.1 he, h'.congr hx.2 he⟩
  add hx hy := ⟨h.add hx.1 hy.1, h'.add hx.2 hy.2⟩
  smul c hx := ⟨h.smul c hx.1, h'.smul c hx.2⟩

theorem iInter {d : α → ([UIdx] → Arr I) → Prop} (h : ∀ a, TestDom (d a)) :
    TestDom (fun x => ∀ a, d a x) where
  fin hx a := (h a).fin hx
  congr hx he a := (h a).congr (hx a) he
  add hx hy a := (h a).add (hx a) (hy a)
  smul c hx a := (h a).smul c (hx a)

variable (h : TestDom D)
include h

theorem unit (i : [UIdx] → I) : D (unit i) := h.fin (.of_forall (.unit i))

theorem zero : D 0 := h.fin (.of_forall .zero)

theorem neg (hx : D x) : D (-x) :=
  h.congr (h.smul (-1) hx) (.of_forall (neg_one_smul ℂ x))

theorem sub (hx : D x) (hy : D y) : D (x - y) :=
  h.congr (h.add hx (h.neg hy)) (.of_forall (sub_eq_add_neg x y).symm)

theorem rsmul (c : Hy ℝ) (hx : D x) : D (c • x) :=
  h.congr (h.smul (c • 1) hx) (.of_forall (smul_one_smul ℂ c x))

theorem sum {s : Finset α} {f : [UIdx] → α → Arr I} (hf : ∀ a ∈ s, D (f a)) :
    D (∑ a ∈ s, f a) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact h.zero
  | @insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact h.add (hf a (Finset.mem_insert_self ..))
      (ih fun _ hm => hf _ (Finset.mem_insert_of_mem hm))

/-- Equality tested against vectors in any test domain. -/
theorem pair_ext
    (hp : ∀ z : [UIdx] → Arr I, D z → Ev (pair z x = pair z y)) : Ev (x = y) := by
  have ht : Ev (∀ z, FinSupp z → pair z x = pair z y) :=
    ev_forall'.mpr fun z => ev_imp.mpr fun hz => hp z (h.fin hz)
  filter_upwards [ht] with _ ht
  exact funext fun i => by simpa only [pair_unit_left] using ht _ (.unit i)

theorem pair_ext'
    (hp : ∀ z : [UIdx] → Arr I, D z → Ev (pair x z = pair y z)) : Ev (x = y) := by
  apply h.pair_ext
  intro z hz
  filter_upwards [hp z hz] with _ ht
  rw [← conj_pair x z, ht, conj_pair]

/-- Matrix equality tested by application on any test domain. -/
theorem mat_ext {T S : [UIdx] → MatOp I J}
    (hp : ∀ z : [UIdx] → Arr I, D z → Ev (T z = S z)) : Ev (T = S) := by
  have ht : Ev (∀ z, FinSupp z → T z = S z) :=
    ev_forall'.mpr fun z => ev_imp.mpr fun hz => hp z (h.fin hz)
  filter_upwards [ht] with _ ht
  exact MatOp.ext_col fun i => by simpa only [MatOp.ap_unit] using ht _ (.unit i)

theorem mat_ext_pair {T S : [UIdx] → MatOp I J} (e : TestDom E)
    (hp : ∀ (x : [UIdx] → Arr I) (y : [UIdx] → Arr J),
      D x → E y → Ev (pair y (T x) = pair y (S x))) : Ev (T = S) :=
  h.mat_ext fun _ hx => e.pair_ext fun _ hy => hp _ _ hx hy

end TestDom

/-! ## Operators between test domains -/

namespace Ready

open MatOp

section
variable {T S : [UIdx] → MatOp I J}

theorem congr (h : Ready D E T) (he : Ev (T = S)) : Ready D E S where
  left := h.left
  right := h.right
  ap hx := h.right.congr (h.ap hx) (by filter_upwards [he] with _ he; rw [he])
  adj hy := h.left.congr (h.adj hy) (by filter_upwards [he] with _ he; rw [he])
  law hx hy := by
    filter_upwards [he, h.law hx hy] with _ he heq
    rw [← he, heq]

theorem col (h : Ready D E T) (i : [UIdx] → I) : E (T.col i) :=
  h.right.congr (h.ap (h.left.unit i)) (.of_forall (ap_unit _ _))

theorem inter {D' : ([UIdx] → Arr I) → Prop} {E' : ([UIdx] → Arr J) → Prop}
    (h : Ready D E T) (h' : Ready D' E' T) :
    Ready (fun x => D x ∧ D' x) (fun y => E y ∧ E' y) T where
  left := h.left.inter h'.left
  right := h.right.inter h'.right
  ap hx := ⟨h.ap hx.1, h'.ap hx.2⟩
  adj hy := ⟨h.adj hy.1, h'.adj hy.2⟩
  law hx hy := h.law hx.1 hy.1

theorem dag (h : Ready D E T) : Ready E D (T†) where
  left := h.right
  right := h.left
  ap hy := h.adj hy
  adj hx := by simp only [dag_dag]; exact h.ap hx
  law {y x} hy hx := by
    filter_upwards [h.law hx hy] with _ heq
    rw [dag_dag, ← conj_pair x _, ← heq, conj_pair]

theorem law' (h : Ready D E T) {x : [UIdx] → Arr I} {y : [UIdx] → Arr J}
    (hx : D x) (hy : E y) : Ev (pair y (T x) = pair (T† y) x) := by
  filter_upwards [h.law hx hy] with _ ht
  rw [← conj_pair (T x) y, ht, conj_pair]

theorem of_fin (h : Ev (T.ColFin)) (h' : Ev (T.RowFin)) :
    Ready finDom finDom T where
  left := .finDom
  right := .finDom
  ap hx := filter_all _ => (¡h).ap ¡hx
  adj hy := filter_all _ => (¡h').dag.ap ¡hy
  law hx _ := filter_all _ => pair_finSupp ¡hx _ _

theorem zero (d : TestDom D) (e : TestDom E) : Ready D E 0 where
  left := d
  right := e
  ap _ := by simp only [zero_ap]; exact e.zero
  adj _ := by simp only [dag_zero, zero_ap]; exact d.zero
  law _ _ := .of_forall (by intro; rw [dag_zero, zero_ap, zero_ap, pair_zero_left, pair_zero_right])

theorem one (d : TestDom D) : Ready D D 1 where
  left := d
  right := d
  ap hx := by simp only [one_ap]; exact hx
  adj hy := by simp only [dag_one, one_ap]; exact hy
  law _ _ := .of_forall (by intro; rw [dag_one, one_ap, one_ap])

theorem add (h : Ready D E T) (k : Ready D E S) : Ready D E (T + S) where
  left := h.left
  right := h.right
  ap hx := by simp only [add_ap]; exact h.right.add (h.ap hx) (k.ap hx)
  adj hy := by simp only [dag_add, add_ap]; exact h.left.add (h.adj hy) (k.adj hy)
  law hx hy := by
    filter_upwards [h.law hx hy, k.law hx hy] with _ h1 h2
    rw [dag_add, add_ap, add_ap, pair_add_left, pair_add_right, h1, h2]

theorem smul (h : Ready D E T) (c : Hy ℂ) : Ready D E (c • T) where
  left := h.left
  right := h.right
  ap hx := by simp only [smul_ap]; exact h.right.smul _ (h.ap hx)
  adj hy := by simp only [dag_smul, smul_ap]; exact h.left.smul _ (h.adj hy)
  law hx hy := by
    filter_upwards [h.law hx hy] with _ heq
    rw [dag_smul, smul_ap, smul_ap, pair_smul_left, pair_smul_right, heq]

theorem rsmul (h : Ready D E T) (c : Hy ℝ) : Ready D E (c • T) :=
  (h.smul (c • 1)).congr (.of_forall (smul_one_smul ℂ _ _))

theorem neg (h : Ready D E T) : Ready D E (-T) :=
  (h.smul (-1)).congr (.of_forall (neg_one_smul ℂ _))

theorem sub (h : Ready D E T) (k : Ready D E S) : Ready D E (T - S) :=
  (h.add k.neg).congr (.of_forall (sub_eq_add_neg _ _).symm)

theorem sum (d : TestDom D) (e : TestDom E)
    {s : Finset α} {f : [UIdx] → α → MatOp I J}
    (hf : ∀ a ∈ s, Ready D E (f a)) : Ready D E (∑ a ∈ s, f a) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact .zero d e
  | @insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self ..)).add
      (ih fun _ hm => hf _ (Finset.mem_insert_of_mem hm))

end

section
variable {T : [UIdx] → MatOp J K} {S : [UIdx] → MatOp I J}

/-- Product acts by composition on test vectors. -/
theorem mul_ap (h : Ready E F T) (k : Ready D E S)
    {x : [UIdx] → Arr I} (hx : D x) :
    Ev ((T ⊚ S) x = T (S x)) := by
  apply TestDom.finDom.pair_ext'
  intro y hy
  filter_upwards [show Ev (FinSupp y) from hy, k.law hx (h.adj (h.right.fin hy))]
    with _ hy heq
  rw [pair_finSupp' hy, pair_finSupp' hy, dag_mul, mul_ap_finSupp hy, heq]

theorem dag_mul_ap (h : Ready E F T) (k : Ready D E S)
    {y : [UIdx] → Arr K} (hy : F y) :
    Ev ((T ⊚ S)† y = S† (T† y)) := by
  simp only [dag_mul]; exact k.dag.mul_ap h.dag hy

theorem mul (h : Ready E F T) (k : Ready D E S) : Ready D F (T ⊚ S) where
  left := k.left
  right := h.right
  ap hx := h.right.congr (h.ap (k.ap hx)) ((h.mul_ap k hx).mono fun heq => heq.symm)
  adj hy := k.left.congr (k.adj (h.adj hy)) ((h.dag_mul_ap k hy).mono fun heq => heq.symm)
  law hx hy := by
    filter_upwards [h.mul_ap k hx, h.dag_mul_ap k hy, h.law (k.ap hx) hy, k.law hx (h.adj hy)]
      with _ h1 h2 h3 h4
    rw [h1, h2, h3, h4]

theorem mul_assoc {U : [UIdx] → MatOp K L}
    (g : Ready F G U) (h : Ready E F T) (k : Ready D E S) :
    Ev ((U ⊚ T) ⊚ S = U ⊚ T ⊚ S) := by
  apply TestDom.finDom.mat_ext
  intro x hx
  filter_upwards [show Ev (FinSupp x) from hx, g.mul_ap h (k.ap (k.left.fin hx))]
    with _ hx heq
  rw [mul_ap_finSupp hx, heq, mul_ap_finSupp hx, mul_ap_finSupp hx]

end

section
variable {T : [UIdx] → MatOp I I}

theorem pow (h : Ready D D T) (n : ℕ) : Ready D D (T ^ n) := by
  induction n with
  | zero => simp only [MatOp.pow_zero]; exact .one h.left
  | succ n ih => simp only [MatOp.pow_succ]; exact h.mul ih

theorem pow_add (h : Ready D D T) (m n : ℕ) :
    Ev (T ^ (m + n) = T ^ m ⊚ T ^ n) := by
  induction m with
  | zero => exact .of_forall (by intro; rw [zero_add, MatOp.pow_zero, MatOp.one_mul])
  | succ m ih =>
    rw [Nat.succ_add]
    filter_upwards [ih, h.mul_assoc (h.pow m) (h.pow n)] with _ ih hassoc
    rw [MatOp.pow_succ, MatOp.pow_succ, ih, hassoc]

theorem pow_succ' (h : Ready D D T) (n : ℕ) :
    Ev (T ^ (n+1) = T ^ n ⊚ T) := by
  simpa only [MatOp.pow_one] using h.pow_add n 1

theorem dag_pow (h : Ready D D T) (n : ℕ) : Ev ((T ^ n)† = T† ^ n) := by
  induction n with
  | zero => exact .of_forall (by intro; rw [MatOp.pow_zero, MatOp.pow_zero, dag_one])
  | succ n ih =>
    filter_upwards [ih, h.pow_succ' n] with _ ih ht
    rw [ht, dag_mul, ih, MatOp.pow_succ]

end

/-! ### Recognizing an action on test vectors -/

section
variable {T : [UIdx] → MatOp I J}
variable {x : [UIdx] → Arr I} {y : [UIdx] → Arr J}

/-- Identify application by the weak formulation; finite-support tests suffice. -/
theorem ap_of_pair (e : TestDom E)
    (h : ∀ z : [UIdx] → Arr J, E z → Ev (pair y z = pair x (T† z))) :
    Ev (T x = y) := by
  apply TestDom.finDom.pair_ext'
  intro z hz
  filter_upwards [show Ev (FinSupp z) from hz, h z (e.fin hz)] with _ hz h
  rw [pair_finSupp' hz, h]

theorem adj_of_pair (d : TestDom D)
    (h : ∀ z : [UIdx] → Arr I, D z → Ev (pair (T z) y = pair z x)) :
    Ev (T† y = x) := by
  apply TestDom.finDom.pair_ext
  intro z hz
  filter_upwards [show Ev (FinSupp z) from hz, h z (d.fin hz)] with _ hz h
  rw [← pair_finSupp hz, h]

end

section
variable {T : [UIdx] → Op I J} {S : [UIdx] → Op J I}
variable (d : TestDom D) (e : TestDom E)
variable (hp : ∀ (x : [UIdx] → Arr I) (y : [UIdx] → Arr J), D x → E y →
  Ev (pair (T x) y = pair x (S y)))
include d hp

theorem pack_adj {y : [UIdx] → Arr J} (hy : E y) :
    Ev ((pack T)† y = S y) := by
  apply adj_of_pair TestDom.finDom
  intro x hx
  filter_upwards [show Ev (FinSupp x) from hx, hp x y (d.fin hx) hy] with _ hx h
  rw [pack_ap_finSupp hx, h]

include e

/-- An operator with adjoint on the test domains is correctly represented there
by its matrix. -/
theorem pack_ap {x : [UIdx] → Arr I} (hx : D x) :
    Ev (pack T x = T x) := by
  apply ap_of_pair e
  intro y hy
  filter_upwards [hp x y hx hy, pack_adj d hp hy] with _ h k
  rw [k, h]

theorem dag_pack :
    Ev ((pack T)† = pack S) := by
  apply TestDom.finDom.mat_ext
  intro y hy
  filter_upwards [show Ev (FinSupp y) from hy, pack_adj d hp (e.fin hy)] with _ hy h
  rw [pack_ap_finSupp hy, h]

theorem of_pack
    (hT : ∀ x : [UIdx] → Arr I, D x → E (T x))
    (hS : ∀ y : [UIdx] → Arr J, E y → D (S y)) :
    Ready D E (pack T) where
  left := d
  right := e
  ap hx := e.congr (hT _ hx) ((pack_ap d e hp hx).mono fun h => h.symm)
  adj hy := d.congr (hS _ hy) ((pack_adj d hp hy).mono fun h => h.symm)
  law hx hy := by
    filter_upwards [pack_ap d e hp hx, pack_adj d hp hy, hp _ _ hx hy] with _ h k heq
    rw [h, k, heq]

end

/-! ### Blocks

For finite systems, if projections are Ready between the systems
and the components, then entrywise algebra is legitimate on Ready.
-/

section

theorem inj {D' : ([UIdx] → Arr (I × J)) → Prop} {j : [UIdx] → J}
    (h : Ready D' D (MatOp.pr j)) : Ready D D' (MatOp.inj j) :=
  h.dag.congr (.of_forall (dag_pr _))

variable {DI : ([UIdx] → Arr (I × K)) → Prop} {EJ : ([UIdx] → Arr (J × L)) → Prop}
variable {T : [UIdx] → MatOp (I × K) (J × L)}
variable {i : [UIdx] → K} {j : [UIdx] → L}

theorem entry (h : Ready DI EJ T)
    (hj : Ready EJ E (MatOp.pr j)) (hi : Ready DI D (MatOp.pr i)) :
    Ready D E (T.entry j i) := by
  simp only [entry_eq]; exact hj.mul (h.mul hi.inj)

theorem entry_ap (h : Ready DI EJ T) (hi : Ready DI D (MatOp.pr i))
    {x : [UIdx] → Arr I} (hx : D x) :
    Ev (∀ j, T.entry j i x = Micro.entry T.run j i x) := by
  filter_upwards [h.mul_ap hi.inj hx] with _ h
  intro j
  rw [entry_eq, (RowFin.pr j).mul_ap, h, run_pr, run_inj_mat]
  rfl

end

section

variable {A : Type} [Fintype A] {B C : Hy Type}
variable {DA : ([UIdx] → Arr (I × A)) → Prop} {EB : ([UIdx] → Arr (J × B)) → Prop}
variable {FC : ([UIdx] → Arr (K × C)) → Prop}
variable {T : [UIdx] → MatOp (I × A) (J × B)} {S : [UIdx] → MatOp (K × C) (I × A)}

theorem pr_ap (h : Ready DA EB T) (hp : ∀ i : A, Ready DA D (MatOp.pr i))
    {x : [UIdx] → Arr (I × A)} (hx : DA x) :
    Ev (∀ j, Micro.pr j (T x) = ∑ i, T.entry j i (Micro.pr i x)) := by
  have ha : Ev (∀ (i : A) j, T.entry j i (Micro.pr i x) = Micro.entry T.run j i (Micro.pr i x)) :=
    Filter.eventually_all.mpr fun i => h.entry_ap (hp i) (by
      simp only [← run_pr]; exact (hp i).ap hx)
  filter_upwards [ha] with _ ha
  intro j
  simp only [ha]
  exact pr_eq_sum_entry _ _ _

theorem entry_mul (h : Ready DA EB T) (k : Ready FC DA S)
    (hp : ∀ i : A, Ready DA D (MatOp.pr i)) :
    Ev (∀ j l, (T ⊚ S).entry j l = ∑ i, T.entry j i ⊚ S.entry i l) := by
  have ht : Ev (∀ x, FinSupp x → ∀ j,
      Micro.pr j (T (S x)) = ∑ i, T.entry j i (Micro.pr i (S x))) :=
    ev_forall'.mpr fun _ => ev_imp.mpr fun hx => h.pr_ap hp (k.ap (k.left.fin hx))
  filter_upwards [ht] with _ ht
  intro j l
  exact entry_mul_of_pr j l (fun m => by simpa only [ap_unit] using ht _ (.unit (m,l)) j)

end

section

variable {A B : Type} [Fintype A] [Fintype B]
variable {DA : ([UIdx] → Arr (I × A)) → Prop} {EB : ([UIdx] → Arr (J × B)) → Prop}

/-- Entrywise readiness. -/
theorem of_entry (d : TestDom DA) (e : TestDom EB)
    (hd : ∀ i : A, Ready DA D (MatOp.pr i)) (he : ∀ j : B, Ready EB E (MatOp.pr j))
    {T : [UIdx] → MatOp (I × A) (J × B)} (h : ∀ (j : B) (i : A), Ready D E (T.entry j i)) :
    Ready DA EB T :=
  (show Ready DA EB (∑ j, ∑ i, MatOp.inj j ⊚ T.entry j i ⊚ MatOp.pr i) from
    .sum d e fun j _ => .sum d e fun i _ => (he j).inj.mul ((h j i).mul (hd i))).congr
    (.of_forall (sum_inj_entry_pr _))

end

end Ready

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.RM
