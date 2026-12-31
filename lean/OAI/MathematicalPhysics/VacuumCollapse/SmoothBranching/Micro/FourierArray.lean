module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Micro.FourierDefs

/-!
# Algebra of arrays and operators

These are *exact* identities of total operators: no convergence
or domain conditions. Normed results come later.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Micro

set_option autoImplicit false

@[expose] public section

noncomputable section

open Filter
open scoped Topology ComplexConjugate

variable {I J K L : Type} {n : ℕ}

/-! ## Finite support -/

section
variable {x y : Arr I}

theorem FinSupp.finite (hx : FinSupp x) : (Function.support x).Finite := hx

theorem FinSupp.of_support {s : Set I} (hs : s.Finite)
    (h : ∀ i, i ∉ s → x i = 0) : FinSupp x :=
  hs.subset (fun i hi => not_imp_comm.mp (h i) hi)

theorem FinSupp.mono (hx : FinSupp x) (h : ∀ i, x i = 0 → y i = 0) : FinSupp y :=
  .of_support hx fun i hi => h i (not_not.mp hi)

theorem FinSupp.zero : FinSupp (0 : Arr I) := by simp [FinSupp]

theorem FinSupp.add (hx : FinSupp x) (hy : FinSupp y) : FinSupp (x + y) :=
  (hx.finite.union hy).subset (Function.support_add _ _)

theorem FinSupp.neg (hx : FinSupp x) : FinSupp (-x) := by
  rw [FinSupp, Function.support_neg]
  exact hx

theorem FinSupp.sub (hx : FinSupp x) (hy : FinSupp y) : FinSupp (x - y) := by
  rw [sub_eq_add_neg]
  exact hx.add hy.neg

theorem FinSupp.smul (hx : FinSupp x) (c : ℂ) : FinSupp (c • x) :=
  hx.mono fun i hi => by simp [hi]

theorem FinSupp.mul_left (hx : FinSupp x) (y : Arr I) : FinSupp (y * x) :=
  hx.finite.subset (Function.support_mul_subset_right _ _)

theorem FinSupp.mul_right (hx : FinSupp x) (y : Arr I) : FinSupp (x * y) :=
  hx.finite.subset (Function.support_mul_subset_left _ _)

theorem FinSupp.star (hx : FinSupp x) : FinSupp (star x) :=
  hx.mono fun i hi => by simp [hi]

theorem FinSupp.sum {z : J → Arr I} {s : Finset J} (hz : ∀ j ∈ s, FinSupp (z j)) :
    FinSupp (∑ j ∈ s, z j) :=
  Finset.sum_induction z _ (fun _ _ => FinSupp.add) .zero hz

def FinSupp.finset (hx : FinSupp x) : Finset I := hx.finite.toFinset

theorem FinSupp.zero_off (hx : FinSupp x) (i) (hi : i ∉ hx.finset) : x i = 0 :=
  not_not.mp fun h => hi (hx.finite.mem_toFinset.mpr h)

theorem FinSupp.summable (hx : FinSupp x) : Summable x :=
  summable_of_hasFiniteSupport hx

theorem hsum_eq_of_hasSum {a : ℂ} (hx : HasSum x a) : hsum x = a :=
  (hsum_eq hx.summable).trans hx.tsum_eq

theorem hsum_eq_sum (s : Finset I) (hx : ∀ i ∉ s, x i = 0) :
    hsum x = ∑ i ∈ s, x i :=
  hsum_eq_of_hasSum <| hasSum_sum_of_ne_finset_zero hx

/-! ## Units and coordinate projections -/

@[simp] theorem unit_self (i : I) : unit i i = 1 := by
  simp [unit]

@[simp] theorem unit_of_ne {i j : I} (h : j ≠ i) : unit i j = 0 := by
  simp [unit, h]

theorem unit_apply [DecidableEq I] (i j : I) :
    unit i j = if j = i then 1 else 0 := by
  split
  · subst j; exact unit_self i
  · exact unit_of_ne ‹_›

theorem FinSupp.unit (i : I) : FinSupp (Micro.unit i) :=
  .of_support (Set.finite_singleton i) fun _ => unit_of_ne

theorem unit_comm (i j : I) : unit i j = unit j i := by
  classical
  simp only [unit_apply, eq_comm]

@[simp] theorem conj_unit (i j : I) : conj (unit i j) = unit i j := by
  classical
  rw [unit_apply]; split <;> simp

theorem unit_prod (i : I) (j : J) (k : I) (l : J) :
    unit (i, j) (k, l) = unit i k * unit j l := by
  classical
  simp only [unit_apply, Prod.mk.injEq, ite_mul, one_mul, zero_mul, ite_and]

theorem diagOp_apply (d x : Arr I) (i : I) : diagOp d x i = d i * x i := rfl

theorem FinSupp.diagOp (hx : FinSupp x) (d : Arr I) : FinSupp (diagOp d x) :=
  hx.mul_left _

theorem diagOp_unit (d : Arr I) (i) : diagOp d (unit i) = d i • unit i := by
  funext j
  rw [diagOp_apply, Pi.smul_apply, smul_eq_mul]
  by_cases h : j = i
  · rw [h]
  · rw [unit_of_ne h, mul_zero, mul_zero]

theorem diagOp_comp (a b : Arr I) :
    diagOp a ∘ₗ diagOp b = diagOp (a * b) :=
  LinearMap.ext fun _ => (mul_assoc ..).symm

theorem projOp_apply (s : Set I) (x : Arr I) (i) [Decidable (i ∈ s)] :
    projOp s x i = if i ∈ s then x i else 0 := by
  rw [projOp, diagOp_apply, Set.indicator_apply, ite_mul, one_mul, zero_mul]

theorem projOp_mem (x : Arr I) {s : Set I} {i} (hi : i ∈ s) :
    projOp s x i = x i := by
  classical
  rw [projOp_apply, ite_eq_left hi]

theorem projOp_notMem (x : Arr I) {s : Set I} {i} (hi : i ∉ s) :
    projOp s x i = 0 := by
  classical
  rw [projOp_apply, ite_eq_right hi]

theorem projOp_eq (s : Set I) (hx : ∀ i ∉ s, x i = 0) :
    projOp s x = x := by
  classical
  funext i
  rw [projOp_apply]; split
  · rfl
  · exact (hx _ ‹_›).symm

theorem projOp_add_compl (s : Set I) (x : Arr I) :
    projOp s x + projOp sᶜ x = x := by
  classical
  funext i
  simp only [Pi.add_apply, projOp_apply, Set.mem_compl_iff, ite_not]
  split <;> simp

theorem sub_projOp (s : Set I) (x : Arr I) :
    x - projOp s x = projOp sᶜ x :=
  sub_eq_iff_eq_add'.mpr (projOp_add_compl s x).symm

theorem FinSupp.proj (hx : FinSupp x) (s : Set I) : FinSupp (projOp s x) :=
  hx.diagOp _

theorem FinSupp.proj_of_finite {s : Set I} (hs : s.Finite) (x : Arr I) :
    FinSupp (projOp s x) :=
  .of_support hs fun _ => projOp_notMem x

theorem FinSupp.proj_finset (s : Finset I) (x : Arr I) : FinSupp (projOp s x) :=
  .proj_of_finite s.finite_toSet x

theorem sum_unit (s : Finset I) (x : Arr I) :
    ∑ i ∈ s, x i • unit i = projOp s x := by
  classical
  funext j
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, unit_apply, mul_ite,
    mul_one, mul_zero, Finset.sum_ite_eq, projOp_apply, Finset.mem_coe]

theorem FinSupp.sum_unit (hx : FinSupp x) :
    ∑ i ∈ hx.finset, x i • Micro.unit i = x :=
  (Micro.sum_unit _ x).trans (projOp_eq _ hx.zero_off)

theorem FinSupp.induction (p : Arr I → Prop)
    (zero : p 0) (unit : ∀ i, p (Micro.unit i))
    (smul : ∀ (c : ℂ) x, p x → p (c • x))
    (add : ∀ x y, p x → p y → p (x + y))
    (hx : FinSupp x) : p x := by
  rw [← hx.sum_unit]
  exact Finset.sum_induction _ p add zero (fun i _ => smul _ _ (unit i))

end

/-! ## Pairing -/

section
variable (x y z : Arr I)

@[simp] theorem pair_zero_right : pair x 0 = 0 := by
  rw [pair_def]
  simp only [Pi.zero_apply, mul_zero]
  exact map_zero hsum

theorem pair_add_right : pair x (y + z) = pair x y + pair x z := by
  simp only [pair_def, Pi.add_apply, mul_add]
  exact map_add hsum _ _

theorem pair_smul_right (c : ℂ) : pair x (c • y) = c * pair x y := by
  simp only [pair_def, Pi.smul_apply, smul_eq_mul]
  rw [← smul_eq_mul, ← map_smul]
  exact congrArg hsum (funext fun _ => mul_left_comm ..)

@[simp] theorem conj_pair : conj (pair x y) = pair y x := by
  rw [pair_def, pair_def, ← Complex.star_def, ← hsum_star]
  exact congrArg hsum <| funext fun i => by simp [mul_comm]

@[simp] theorem pair_zero_left : pair 0 x = 0 := by
  rw [← conj_pair, pair_zero_right, map_zero]

theorem pair_add_left : pair (x + y) z = pair x z + pair y z := by
  rw [← conj_pair, pair_add_right, map_add, conj_pair, conj_pair]

theorem pair_smul_left (c : ℂ) : pair (c • x) y = conj c * pair x y := by
  rw [← conj_pair, pair_smul_right, map_mul, conj_pair]

def pairForm : Arr I →ₗ⋆[ℂ] Arr I →ₗ[ℂ] ℂ where
  toFun x := {
    toFun := pair x
    map_add' := pair_add_right x
    map_smul' c y := pair_smul_right x y c
  }
  map_add' x y := LinearMap.ext fun z => pair_add_left x y z
  map_smul' c x := LinearMap.ext fun y => pair_smul_left x y c

theorem pair_sub_right : pair x (y - z) = pair x y - pair x z :=
  map_sub (pairForm x) y z

theorem pair_sub_left : pair (x - y) z = pair x z - pair y z :=
  DFunLike.congr_fun (map_sub pairForm x y) z

theorem pair_neg_right : pair x (-y) = -pair x y :=
  map_neg (pairForm x) y

theorem pair_neg_left : pair (-x) y = -pair x y :=
  DFunLike.congr_fun (map_neg pairForm x) y

theorem pair_sum_right (s : Finset J) (f : J → Arr I) :
    pair x (∑ i ∈ s, f i) = ∑ i ∈ s, pair x (f i) :=
  map_sum (pairForm x) f s

theorem pair_sum_left (s : Finset J) (f : J → Arr I) :
    pair (∑ i ∈ s, f i) x = ∑ i ∈ s, pair (f i) x := by
  rw [← conj_pair, pair_sum_right, map_sum]
  simp only [conj_pair]

theorem pair_diagOp (d : Arr I) :
    pair (diagOp d x) y = pair x (diagOp (star d) y) := by
  rw [pair_def, pair_def]
  apply congrArg hsum; funext i
  rw [diagOp_apply, diagOp_apply, map_mul, mul_comm (conj (d i)), mul_assoc]
  rfl

theorem pair_projOp (s : Set I) :
    pair (projOp s x) y = pair x (projOp s y) := by
  classical
  rw [pair_def, pair_def]
  apply congrArg hsum; funext i
  rw [projOp_apply, projOp_apply]; split
  · rfl
  · rw [map_zero, zero_mul, mul_zero]

theorem pair_projOp_sum (s : Finset I) :
    pair x (projOp s y) = ∑ i ∈ s, conj (x i) * y i := by
  rw [pair_def, hsum_eq_sum s]
  · exact Finset.sum_congr rfl fun i hi => by rw [projOp_mem y (Finset.mem_coe.mpr hi)]
  · intro i hi
    rw [projOp_notMem y (show i ∉ (s : Set I) from hi), mul_zero]

theorem FinSupp.pair_eq_sum_right {y : Arr I} (hy : FinSupp y) :
    pair x y = ∑ i ∈ hy.finset, conj (x i) * y i := by
  simpa only [projOp_eq (hy.finset : Set I) hy.zero_off] using pair_projOp_sum x y hy.finset

theorem FinSupp.pair_eq_sum_left {x : Arr I} (hx : FinSupp x) :
    pair x y = ∑ i ∈ hx.finset, conj (x i) * y i := by
  simpa only [← pair_projOp, projOp_eq (hx.finset : Set I) hx.zero_off] using
    pair_projOp_sum x y hx.finset

theorem hasSum_pair {x y : Arr I} (h : Summable (fun i => conj (x i) * y i)) :
    HasSum (fun i => conj (x i) * y i) (pair x y) := by
  rw [pair_def, hsum_eq h]
  exact h.hasSum

theorem FinSupp.hasSum_pair_left {x : Arr I} (hx : FinSupp x) :
    HasSum (fun i => conj (x i) * y i) (pair x y) :=
  hasSum_pair (hx.star.mul_right y).summable

theorem FinSupp.hasSum_pair_right {y : Arr I} (hy : FinSupp y) :
    HasSum (fun i => conj (x i) * y i) (pair x y) :=
  hasSum_pair (hy.mul_left (Star.star x)).summable

@[simp] theorem pair_unit_right (i : I) : pair x (unit i) = conj (x i) := by
  rw [pair_def, hsum_eq_sum {i}]
  · simp
  · intro j hj
    rw [unit_of_ne (mt Finset.mem_singleton.mpr hj), mul_zero]

@[simp] theorem pair_unit_left (i : I) : pair (unit i) x = x i := by
  rw [← conj_pair, pair_unit_right, starRingEnd_self_apply]

end

/-! ## Matrix coefficients -/

def matLin : Op I J →ₗ[ℂ] (J → I → ℂ) where
  toFun := mat
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem mat_zero (j : J) (i : I) : mat 0 j i = 0 := rfl

theorem mat_add (T S : Op I J) (j i) : mat (T + S) j i = mat T j i + mat S j i := rfl

theorem mat_sub (T S : Op I J) (j i) : mat (T - S) j i = mat T j i - mat S j i := rfl

theorem mat_smul (c : ℂ) (T : Op I J) (j i) : mat (c • T) j i = c * mat T j i := rfl

theorem mat_sum (T : K → Op I J) (s : Finset K) (j i) :
    mat (∑ k ∈ s, T k) j i = ∑ k ∈ s, mat (T k) j i := by
  simp only [mat, LinearMap.sum_apply, Finset.sum_apply]

theorem mat_id (j i : I) : mat LinearMap.id j i = unit i j := rfl

theorem mat_diagOp (d : Arr I) (j i) : mat (diagOp d) j i = d j * unit i j := rfl

theorem mat_diagOp_comp (d : Arr J) (T : Op I J) (j i) :
    mat (diagOp d ∘ₗ T) j i = d j * mat T j i := rfl

theorem mat_comp_diagOp (d : Arr I) (T : Op I J) (j i) :
    mat (T ∘ₗ diagOp d) j i = mat T j i * d i := by
  rw [mat, LinearMap.comp_apply, diagOp_unit, map_smul, Pi.smul_apply, smul_eq_mul, mul_comm]
  rfl

theorem apply_proj_sum (T : Op I J) (s : Finset I) (x : Arr I) (j) :
    T (projOp s x) j = ∑ i ∈ s, mat T j i * x i := by
  simp only [← sum_unit, map_sum, map_smul, Finset.sum_apply, Pi.smul_apply,
    smul_eq_mul, mat, mul_comm]

theorem FinSupp.apply_eq_sum {x : Arr I} (hx : FinSupp x) (T : Op I J) (j) :
    T x j = ∑ i ∈ hx.finset, mat T j i * x i := by
  rw [← apply_proj_sum, projOp_eq _ hx.zero_off]

theorem FinSupp.apply_eq {x : Arr I} (hx : FinSupp x)
    {T S : Op I J} (h : ∀ j i, mat T j i = mat S j i) : T x = S x := by
  funext j
  simp only [hx.apply_eq_sum, h]

theorem Produces.mat_eq {T : Op I J} {M : J → I → ℂ} (h : Produces T M) (j i) :
    mat T j i = M j i := by
  classical
  apply h
  refine (hasSum_ite_eq i _).congr_fun fun k => ?_
  rw [unit_apply]; split
  · subst k; rw [mul_one]
  · rw [mul_zero]

theorem Produces.self {T : Op I J} {M : J → I → ℂ} (h : Produces T M) :
    Produces T (mat T) :=
  (show mat T = M from funext fun j => funext (h.mat_eq j)) ▸ h

theorem produces_diagOp (d : Arr I) : Produces (diagOp d) (mat (diagOp d)) := by
  classical
  intro j x a ha
  refine HasSum.unique ?_ ha
  refine (hasSum_ite_eq' j _).congr_fun fun i => ?_
  rw [mat_diagOp, unit_apply]; split
  · subst i; rw [mul_one]; rfl
  · rw [mul_zero, zero_mul]

theorem produces_liftK (M : J → I → ℂ) : Produces (liftK M) M := by
  intro j x a ha
  rw [liftK, liftWith_apply]
  exact hsum_eq_of_hasSum ha

@[simp] theorem mat_liftK (M : J → I → ℂ) (j i) : mat (liftK M) j i = M j i :=
  (produces_liftK _).mat_eq j i

/-! ## Adjoint -/

@[simp] theorem mat_adj (T : Op I J) (i j) :
    mat (adj T) i j = conj (mat T j i) :=
  mat_liftK _ i j

theorem adj_apply (T : Op I J) (y : Arr J) (i) :
    adj T y i = pair (T (unit i)) y := by
  rw [pair_def, adj, liftK, liftWith_apply]
  rfl

def adjLin : Op I J →ₗ⋆[ℂ] Op J I where
  toFun := adj
  map_add' T S := LinearMap.ext fun y => funext fun i => by
    simp only [LinearMap.add_apply, Pi.add_apply, adj_apply, pair_add_left]
  map_smul' c T := LinearMap.ext fun y => funext fun i => by
    simp only [LinearMap.smul_apply, Pi.smul_apply, adj_apply, pair_smul_left, smul_eq_mul]

theorem adj_add (T S : Op I J) : adj (T + S) = adj T + adj S :=
  map_add adjLin T S

theorem adj_sub (T S : Op I J) : adj (T - S) = adj T - adj S :=
  map_sub adjLin T S

theorem adj_smul (c : ℂ) (T : Op I J) : adj (c • T) = conj c • adj T :=
  adjLin.map_smulₛₗ c T

theorem adj_adj (T : Op I J) : adj (adj T) = liftK (mat T) := by
  rw [adj]
  simp only [mat_adj, starRingEnd_self_apply]

theorem FinSupp.pair_adj {x : Arr I} (hx : FinSupp x) (T : Op I J) (y : Arr J) :
    pair x (adj T y) = pair (T x) y := by
  rw [← hx.sum_unit]
  simp only [map_sum, pair_sum_left, map_smul, pair_smul_left, pair_unit_left,
    adj_apply]

/-- Right composition passes through `adj` if the first operator is
column-finite. -/
theorem adj_comp_of_finSupp {T : Op I J} (h : ∀ i, FinSupp (T (unit i))) (S : Op J K) :
    adj (S ∘ₗ T) = adj T ∘ₗ adj S :=
  LinearMap.ext fun y => funext fun i => by
    rw [LinearMap.comp_apply, adj_apply, adj_apply, LinearMap.comp_apply, (h i).pair_adj]

theorem adj_diagOp (d : Arr I) : adj (diagOp d) = diagOp (star d) :=
  LinearMap.ext fun y => funext fun i => by
    rw [adj_apply, pair_diagOp, pair_unit_left]

theorem adj_diagOp_comp (d : Arr J) (T : Op I J) :
    adj (diagOp d ∘ₗ T) = adj T ∘ₗ diagOp (star d) :=
  LinearMap.ext fun y => funext fun i => by
    rw [LinearMap.comp_apply, adj_apply, adj_apply, LinearMap.comp_apply, pair_diagOp]

/-! ## Block operators -/

theorem reindexOp_apply (f : J → I) (x : Arr I) (j) : reindexOp f x j = x (f j) := rfl

theorem FinSupp.reindex {x : Arr I} (hx : FinSupp x)
    {f : J → I} (hf : Function.Injective f) : FinSupp (reindexOp f x) :=
  hx.finite.preimage hf.injOn

section
variable {R S : Type}

theorem pr_apply (i : I) (x : Arr (K × I)) (k) : pr i x k = x (k, i) := rfl

theorem pr_ext {x y : Arr (K × I)} (h : ∀ i, pr i x = pr i y) : x = y :=
  funext fun _ => congrFun (h _) _

theorem inj_apply (i : I) (x : Arr K) (p) :
    inj i x p = unit i p.2 * x p.1 := rfl

theorem pr_inj (i j : I) (x : Arr K) : pr j (inj i x) = unit i j • x := rfl

@[simp] theorem pr_inj_self (i : I) (x : Arr K) : pr i (inj i x) = x := by
  rw [pr_inj, unit_self, one_smul]

@[simp] theorem pr_inj_ne {i j : I} (h : j ≠ i) (x : Arr K) :
    pr j (inj i x) = 0 := by
  rw [pr_inj, unit_of_ne h, zero_smul]

theorem sum_inj_pr [Fintype I] (x : Arr (K × I)) :
    ∑ i, inj i (pr i x) = x := by
  apply pr_ext
  intro i
  rw [map_sum, Fintype.sum_eq_single i, pr_inj_self]
  exact fun _ h => pr_inj_ne h.symm _

@[simp] theorem inj_unit (i : I) (k : K) : inj i (unit k) = unit (k, i) :=
  funext fun _ => (mul_comm ..).trans (unit_prod ..).symm

@[simp] theorem pr_unit (j : I) (k : K) (i : I) :
    pr j (unit (k, i)) = unit i j • unit k := by
  rw [← inj_unit, pr_inj]

theorem FinSupp.pr {x : Arr (K × I)} (hx : FinSupp x) (i : I) : FinSupp (pr i x) :=
  hx.reindex (fun _ _ h => (Prod.mk.inj h).1)

theorem FinSupp.map {x : Arr I} (hx : FinSupp x) {T : Op I J}
    (h : ∀ i, FinSupp (T (Micro.unit i))) : FinSupp (T x) := by
  rw [← hx.sum_unit, map_sum]
  simp only [map_smul]
  exact .sum fun i _ => (h i).smul _

theorem FinSupp.inj {x : Arr K} (hx : FinSupp x) (i : I) : FinSupp (inj i x) :=
  hx.map fun k => by rw [inj_unit]; exact .unit _

theorem FinSupp.of_pr [Fintype I] {x : Arr (K × I)}
    (h : ∀ i, FinSupp (Micro.pr i x)) : FinSupp x := by
  rw [← sum_inj_pr x]
  exact .sum fun i _ => (h i).inj _

theorem mat_entry (T : Op (K × I) (L × J)) (j i l k) :
    mat (entry T j i) l k = mat T (l, j) (k, i) := by
  simp only [mat, entry, LinearMap.comp_apply, inj_unit, pr_apply]

def entryLin : Op (K × I) (L × J) →ₗ[ℂ] (J → I → Op K L) where
  toFun := entry
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem entry_id (j i : I) :
    entry (LinearMap.id : Op (K × I) (K × I)) j i = unit i j • LinearMap.id := rfl

theorem entry_add (T U : Op (K × I) (L × J)) (j i) :
    entry (T + U) j i = entry T j i + entry U j i := rfl

theorem entry_sub (T U : Op (K × I) (L × J)) (j i) :
    entry (T - U) j i = entry T j i - entry U j i := rfl

theorem entry_smul (c : ℂ) (T : Op (K × I) (L × J)) (j i) :
    entry (c • T) j i = c • entry T j i := rfl

theorem entry_sum {D : Type} (T : D → Op (K × I) (L × J)) (s : Finset D) (j i) :
    entry (∑ d ∈ s, T d) j i = ∑ d ∈ s, entry (T d) j i := by
  change entryLin _ j i = _
  rw [map_sum, Finset.sum_apply, Finset.sum_apply]
  rfl

theorem pr_block [Fintype I] (T : J → I → Op K L) (x : Arr (K × I)) (j) :
    pr j (block T x) = ∑ i, T j i (pr i x) :=
  funext fun l => by rw [pr_apply, block_apply, Finset.sum_apply]

@[simp] theorem entry_block [Fintype I] (T : J → I → Op K L) : entry (block T) = T := by
  funext j i; apply LinearMap.ext
  intro x
  change pr j (block T (inj i x)) = _
  rw [pr_block, Fintype.sum_eq_single i, pr_inj_self]
  intro l hl
  rw [pr_inj_ne hl, map_zero]

@[simp] theorem mat_block [Fintype I] (T : J → I → Op K L) (l j k i) :
    mat (block T) (l, j) (k, i) = mat (T j i) l k := by
  rw [← mat_entry, entry_block]

theorem pr_eq_sum_entry [Fintype I] (T : Op (K × I) (L × J)) (x) (j) :
    pr j (T x) = ∑ i, entry T j i (pr i x) := by
  conv => lhs; rw [← sum_inj_pr x, map_sum, map_sum]
  rfl

@[simp] theorem block_entry [Fintype I] (T : Op (K × I) (L × J)) : block (entry T) = T :=
  LinearMap.ext fun x => pr_ext fun j => by rw [pr_block, ← pr_eq_sum_entry]

theorem entry_ext [Fintype I] {T U : Op (K × I) (L × J)}
    (h : ∀ j i, entry T j i = entry U j i) : T = U := by
  have h' : entry T = entry U := funext fun j => funext (h j)
  rw [← block_entry T, ← block_entry U, h']

theorem entry_comp [Fintype J] (U : Op (L × J) (R × S))
    (T : Op (K × I) (L × J)) (j i) :
    entry (U ∘ₗ T) j i = ∑ l, entry U j l ∘ₗ entry T l i :=
  LinearMap.ext fun x => by
    rw [LinearMap.sum_apply]
    exact pr_eq_sum_entry U _ j

/-- Sum over a product, grouped by (finite) second component. -/
theorem tsum_prod_fin [Fintype I] {E : Type*} [NormedAddCommGroup E] [CompleteSpace E]
    {f : K × I → E} (h : Summable f) :
    ∑' p, f p = ∑ i, ∑' k, f (k, i) := by
  rw [h.tsum_prod, ← Summable.tsum_comm (f := fun k i => f (k, i)) h, tsum_fintype]

theorem produces_block [Fintype I] {T : J → I → Op K L}
    {M : J → I → L → K → ℂ}
    (h : ∀ j i, Produces (T j i) (M j i)) :
    Produces (block T) (fun p q => M p.2 q.2 p.1 q.1) := by
  intro p x a ha
  rw [block_apply, ← ha.tsum_eq, tsum_prod_fin ha.summable]
  exact Finset.sum_congr rfl fun i _ =>
    h _ _ _ _ _ (ha.summable.prod_symm.prod_factor i).hasSum

/-! ### Diagonal and matrix multipliers -/

theorem pr_diagOp (d : Arr (K × I)) (x) (i) :
    pr i (diagOp d x) = diagOp (pr i d) (pr i x) := rfl

theorem diagOp_inj (d : Arr (K × I)) (i : I) (x) :
    diagOp d (inj i x) = inj i (diagOp (pr i d) x) :=
  pr_ext fun j => by
    rw [pr_diagOp]
    by_cases h : j = i
    · subst j; rw [pr_inj_self, pr_inj_self]
    · rw [pr_inj_ne h, pr_inj_ne h, map_zero]

theorem entry_diagOp_comp (d : Arr (L × J)) (T : Op (K × I) (L × J)) (j i) :
    entry (diagOp d ∘ₗ T) j i = diagOp (pr j d) ∘ₗ entry T j i := rfl

theorem entry_comp_diagOp (T : Op (K × I) (L × J)) (d : Arr (K × I)) (j i) :
    entry (T ∘ₗ diagOp d) j i = entry T j i ∘ₗ diagOp (pr i d) :=
  LinearMap.ext fun _ => by simp only [entry, LinearMap.comp_apply, diagOp_inj]

theorem entry_diagOp (d : Arr (K × I)) (j i) :
    entry (diagOp d) j i = unit i j • diagOp (pr j d) :=
  LinearMap.ext fun x => by
    change pr j (diagOp d (inj i x)) = _
    rw [pr_diagOp, pr_inj, map_smul]
    rfl

/-- Fiber at one frequency. -/
def vecAt (k : K) : Op (K × I) I := reindexOp (Prod.mk k)

theorem vecAt_apply (k : K) (x : Arr (K × I)) (i) :
    vecAt k x i = x (k, i) := rfl

theorem vecAt_ext {x y : Arr (K × I)} (h : ∀ k, vecAt k x = vecAt k y) : x = y :=
  funext fun _ => congrFun (h _) _

variable [Fintype I]

theorem mmulOp_eq (M : K → Matrix J I ℂ) :
    mmulOp M = block (fun j i => diagOp (fun k => M k j i)) := rfl

theorem entry_mmulOp (M : K → Matrix J I ℂ) (j i) :
    entry (mmulOp M) j i = diagOp (fun k => M k j i) := by
  rw [mmulOp_eq, entry_block]

@[simp] theorem mat_mmulOp (M : K → Matrix J I ℂ) (k j l i) :
    mat (mmulOp M) (k, j) (l, i) = M k j i * unit l k := by
  rw [mmulOp_eq, mat_block, mat_diagOp]

theorem vecAt_mmulOp (M : K → Matrix J I ℂ) (x) (k) :
    vecAt k (mmulOp M x) = (M k).mulVec (vecAt k x) :=
  funext fun _ => block_apply _ _ _

theorem mmulOp_comp [Fintype J] (M : K → Matrix S J ℂ) (N : K → Matrix J I ℂ) :
    mmulOp M ∘ₗ mmulOp N = mmulOp (fun k => M k * N k) :=
  LinearMap.ext fun _ => vecAt_ext fun _ => by
    rw [LinearMap.comp_apply, vecAt_mmulOp, vecAt_mmulOp, vecAt_mmulOp,
      Matrix.mulVec_mulVec]

theorem mmulOp_one [DecidableEq I] :
    mmulOp (1 : K → Matrix I I ℂ) = LinearMap.id :=
  LinearMap.ext fun _ => vecAt_ext fun _ => by
    rw [vecAt_mmulOp, Pi.one_apply, Matrix.one_mulVec, LinearMap.id_apply]

theorem produces_mmulOp (M : K → Matrix J I ℂ) :
    Produces (mmulOp M) (mat (mmulOp M)) :=
  (produces_block (fun j i => produces_diagOp (fun k => M k j i))).self

theorem FinSupp.block [Fintype J] {x : Arr (K × I)} (hx : FinSupp x)
    {T : J → I → Op K L} (h : ∀ j i y, FinSupp y → FinSupp (T j i y)) :
    FinSupp (block T x) :=
  .of_pr fun j => by
    rw [pr_block]
    exact .sum fun i _ => h j i _ (hx.pr i)

theorem FinSupp.mmulOp [Fintype J] {x : Arr (K × I)}
    (hx : FinSupp x) (M : K → Matrix J I ℂ) : FinSupp (mmulOp M x) :=
  hx.block (fun _ _ _ hy => hy.diagOp _)

theorem adj_mmulOp [Fintype J] (M : K → Matrix J I ℂ) :
    adj (mmulOp M) = mmulOp (fun k => (M k).conjTranspose) := by
  apply LinearMap.ext; intro y; funext p
  rw [adj_apply, eq_comm]
  apply produces_mmulOp
  apply ((FinSupp.unit p).mmulOp M).hasSum_pair_left y |>.congr_fun
  obtain ⟨l, i⟩ := p
  rintro ⟨k, j⟩
  rw [← mat, mat_mmulOp, mat_mmulOp, Matrix.conjTranspose_apply, Complex.star_def,
    map_mul, conj_unit]
  by_cases h : k = l
  · rw [h]
  · rw [unit_of_ne (Ne.symm h), unit_of_ne h, mul_zero, mul_zero]

end

/-! ## Frequency kernels -/

section
variable {x : Arr (Λ n)}

theorem freqSum_def (x : Arr (Λ n)) :
    freqSum x = (2 : ℂ)⁻¹ * (hsum x + hsum (fun k => x (-k))) := rfl

theorem freqSum_eq_of_hasSum {a : ℂ} (hx : HasSum x a) : freqSum x = a := by
  have h : HasSum (fun k => x (-k)) a := (Equiv.neg _).hasSum_iff.mpr hx
  rw [freqSum_def, hsum_eq_of_hasSum hx, hsum_eq_of_hasSum h]
  ring

theorem freqSum_eq (hx : Summable x) : freqSum x = ∑' k, x k :=
  freqSum_eq_of_hasSum hx.hasSum

theorem freqSum_neg (x : Arr (Λ n)) : freqSum (fun k => x (-k)) = freqSum x := by
  simp only [freqSum_def, neg_neg, add_comm]

theorem conj_hsum (x : Arr I) :
    conj (hsum x) = hsum (fun i => conj (x i)) :=
  (hsum_star _).symm

theorem conj_freqSum (x : Arr (Λ n)) :
    conj (freqSum x) = freqSum (fun k => conj (x k)) := by
  simp [freqSum_def, conj_hsum, map_ofNat]

theorem flipConj_apply (x : Arr (Λ n)) (k) :
    flipConj x k = conj (x (-k)) := rfl

theorem vflipConj_apply (x : FSeq n I) (p) :
    vflipConj x p = conj (x (-p.1, p.2)) := rfl

@[simp] theorem flipConj_flipConj (x : Arr (Λ n)) : flipConj (flipConj x) = x :=
  funext fun _ => by simp [flipConj_apply]

@[simp] theorem vflipConj_vflipConj (x : FSeq n I) : vflipConj (vflipConj x) = x :=
  funext fun _ => by simp [vflipConj_apply]

theorem pr_vflipConj (x : FSeq n I) (i) :
    pr i (vflipConj x) = flipConj (pr i x) := rfl

theorem scalarK_apply (M : Λ n → Λ n → ℂ) (x : Arr (Λ n)) (k) :
    scalarK M x k = freqSum (fun l => M k l * x l) :=
  liftWith_apply _ _ _ _

theorem produces_scalarK (M : Λ n → Λ n → ℂ) : Produces (scalarK M) M := by
  intro k x a ha
  rw [scalarK_apply]
  exact freqSum_eq_of_hasSum ha

@[simp] theorem mat_scalarK (M : Λ n → Λ n → ℂ) (k l) :
    mat (scalarK M) k l = M k l :=
  (produces_scalarK _).mat_eq k l

theorem flipConj_scalarK (M : Λ n → Λ n → ℂ) (x) :
    flipConj (scalarK M x) =
      scalarK (fun k l => conj (M (-k) (-l))) (flipConj x) := by
  funext k
  rw [flipConj_apply, scalarK_apply, scalarK_apply, conj_freqSum, ← freqSum_neg]
  exact congrArg freqSum (funext fun _ => map_mul ..)

theorem diagOp_comp_scalarK (a : Arr (Λ n)) (M : Λ n → Λ n → ℂ) :
    diagOp a ∘ₗ scalarK M = scalarK (fun k l => a k * M k l) :=
  LinearMap.ext fun _ => funext fun _ => by
    rw [LinearMap.comp_apply, diagOp_apply, scalarK_apply, scalarK_apply,
      ← smul_eq_mul, ← map_smul]
    exact congrArg freqSum (funext fun _ => (mul_assoc ..).symm)

theorem scalarK_comp_diagOp (M : Λ n → Λ n → ℂ) (a : Arr (Λ n)) :
    scalarK M ∘ₗ diagOp a = scalarK (fun k l => M k l * a l) :=
  LinearMap.ext fun _ => funext fun _ => by
    simp only [LinearMap.comp_apply, scalarK_apply, diagOp_apply, mul_assoc]

theorem scalarK_diag (a : Arr (Λ n)) :
    scalarK (fun k l => a k * unit l k) = diagOp a := by
  classical
  refine LinearMap.ext fun x => funext fun k => produces_scalarK _ _ _ _ ?_
  refine (hasSum_ite_eq' k _).congr_fun fun l => ?_
  rw [unit_apply]; split
  · subst l; rw [mul_one]; rfl
  · rw [mul_zero, zero_mul]

theorem convOp_eq (a : Arr (Λ n)) : convOp a = scalarK (fun k l => a (k - l)) := rfl

theorem produces_convOp (a : Arr (Λ n)) :
    Produces (convOp a) (fun k l => a (k - l)) :=
  produces_scalarK _

@[simp] theorem mat_convOp (a : Arr (Λ n)) (k l) : mat (convOp a) k l = a (k - l) :=
  mat_scalarK _ k l

theorem flipConj_convOp (a x : Arr (Λ n)) :
    flipConj (convOp a x) = convOp (flipConj a) (flipConj x) := by
  rw [convOp_eq, flipConj_scalarK, convOp_eq]
  simp [flipConj_apply, sub_eq_add_neg, add_comm]

theorem mulOp_eq (f : V n → ℂ) : mulOp f = convOp (analyze f) := rfl

theorem produces_mulOp (f : V n → ℂ) :
    Produces (mulOp f) (fun k l => analyze f (k - l)) :=
  produces_convOp _

@[simp] theorem mat_mulOp (f : V n → ℂ) (k l) :
    mat (mulOp f) k l = analyze f (k - l) :=
  mat_convOp _ k l

variable [Fintype I]

theorem matK_eq (M : Λ n → Λ n → Matrix J I ℂ) :
    matK M = block (fun j i => scalarK fun k l => M k l j i) := rfl

theorem entry_matK (M : Λ n → Λ n → Matrix J I ℂ) (j i) :
    entry (matK M) j i = scalarK (fun k l => M k l j i) := by
  rw [matK_eq, entry_block]

theorem produces_matK (M : Λ n → Λ n → Matrix J I ℂ) :
    Produces (matK M) (fun p q => M p.1 q.1 p.2 q.2) := by
  rw [matK_eq]
  exact produces_block (M := fun j i k l => M k l j i) (fun _ _ => produces_scalarK _)

@[simp] theorem mat_matK (M : Λ n → Λ n → Matrix J I ℂ) (k j l i) :
    mat (matK M) (k, j) (l, i) = M k l j i :=
  (produces_matK M).mat_eq _ _

theorem vflipConj_matK (M : Λ n → Λ n → Matrix J I ℂ) (x) :
    vflipConj (matK M x) = matK (fun k l => (M (-k) (-l)).map conj) (vflipConj x) := by
  apply pr_ext
  intro j
  simp only [pr_vflipConj, matK_eq, pr_block, map_sum, flipConj_scalarK,
    Matrix.map_apply]

theorem mmulOp_comp_matK [Fintype J] (A : Λ n → Matrix K J ℂ)
    (M : Λ n → Λ n → Matrix J I ℂ) :
    mmulOp A ∘ₗ matK M = matK (fun k l => A k * M k l) := by
  apply entry_ext
  intro j i
  simp only [entry_comp, entry_mmulOp, entry_matK, diagOp_comp_scalarK, ← map_sum]
  apply congrArg scalarK
  funext k l
  simp only [Finset.sum_apply, Matrix.mul_apply]

theorem matK_comp_mmulOp [Fintype J] (M : Λ n → Λ n → Matrix K J ℂ)
    (A : Λ n → Matrix J I ℂ) :
    matK M ∘ₗ mmulOp A = matK (fun k l => M k l * A l) := by
  apply entry_ext
  intro j i
  simp only [entry_comp, entry_mmulOp, entry_matK, scalarK_comp_diagOp, ← map_sum]
  apply congrArg scalarK
  funext k l
  simp only [Finset.sum_apply, Matrix.mul_apply]

theorem matK_diag (A : Λ n → Matrix J I ℂ) :
    matK (fun k l => unit l k • A k) = mmulOp A := by
  apply entry_ext
  intro j i
  rw [entry_matK, entry_mmulOp, ← scalarK_diag]
  exact congrArg scalarK (funext fun k => funext fun l => mul_comm (unit l k) _)

theorem diagOp_comp_matK (a : Arr (Λ n)) (M : Λ n → Λ n → Matrix J I ℂ) :
    diagOp (fun p => a p.1) ∘ₗ matK M = matK (fun k l => a k • M k l) :=
  entry_ext fun _ _ => by
    rw [entry_diagOp_comp, entry_matK, entry_matK, diagOp_comp_scalarK]
    rfl

theorem matK_comp_diagOp (M : Λ n → Λ n → Matrix J I ℂ) (a : Arr (Λ n)) :
    matK M ∘ₗ diagOp (fun p => a p.1) = matK (fun k l => a l • M k l) :=
  entry_ext fun _ _ => by
    simp [entry_comp_diagOp, entry_matK, scalarK_comp_diagOp, pr_apply, mul_comm]

theorem vmulOp_eq (f : V n → Matrix J I ℂ) :
    vmulOp f = matK (fun k l => manalyze f (k - l)) := rfl

theorem entry_vmulOp (f : V n → Matrix J I ℂ) (j i) :
    entry (vmulOp f) j i = mulOp (fun x => f x j i) := by
  rw [vmulOp_eq, entry_matK]
  rfl

theorem produces_vmulOp (f : V n → Matrix J I ℂ) :
    Produces (vmulOp f) (fun p q => manalyze f (p.1 - q.1) p.2 q.2) :=
  produces_matK _

@[simp] theorem mat_vmulOp (f : V n → Matrix J I ℂ) (k j l i) :
    mat (vmulOp f) (k, j) (l, i) = manalyze f (k - l) j i :=
  mat_matK _ k j l i

end

/-! ## A second block structure

We often have systems of systems: indices `K × (I × A)`, with `K`
frequency, `I` block and `A` inner fiber. For blockwise arguments
permute to `(K × A) × I`.
-/

section
variable {A B C : Type}

def bperm : (K × I × A) ≃ (K × A) × I where
  toFun p := ((p.1, p.2.2), p.2.1)
  invFun p := (p.1.1, p.2, p.1.2)
  left_inv _ := rfl
  right_inv _ := rfl

def bpack : Op (K × I × A) ((K × A) × I) := reindexOp bperm.symm

def bunpack : Op ((K × A) × I) (K × I × A) := reindexOp bperm

def bpr (i : I) : Op (K × I × A) (K × A) := pr i ∘ₗ bpack

def binj (i : I) : Op (K × A) (K × I × A) := bunpack ∘ₗ inj i

def bentry (T : Op (K × I × A) (L × J × B)) (j : J) (i : I) :
    Op (K × A) (L × B) :=
  bpr j ∘ₗ T ∘ₗ binj i

def bblock [Fintype I] :
    (J → I → Op (K × A) (L × B)) →ₗ[ℂ] Op (K × I × A) (L × J × B) where
  toFun T := bunpack ∘ₗ block T ∘ₗ bpack
  map_add' T U := by rw [map_add]; rfl
  map_smul' c T := by rw [map_smul]; rfl

@[simp] theorem bpack_bunpack (x : Arr ((K × A) × I)) :
    bpack (bunpack x) = x := rfl

@[simp] theorem bunpack_bpack (x : Arr (K × I × A)) :
    bunpack (bpack x) = x := rfl

theorem bpr_apply (i : I) (x : Arr (K × I × A)) (p) :
    bpr i x p = x (p.1, i, p.2) := rfl

theorem binj_apply (i : I) (x : Arr (K × A)) (p) :
    binj i x p = unit i p.2.1 * x (p.1, p.2.2) := rfl

theorem bpr_ext {x y : Arr (K × I × A)} (h : ∀ i, bpr i x = bpr i y) : x = y :=
  funext fun p => congrFun (h p.2.1) (p.1, p.2.2)

theorem bpr_binj (i j : I) (x : Arr (K × A)) : bpr j (binj i x) = unit i j • x := rfl

@[simp] theorem bpr_binj_self (i : I) (x : Arr (K × A)) : bpr i (binj i x) = x :=
  pr_inj_self i x

@[simp] theorem bpr_binj_ne {i j : I} (h : j ≠ i) (x : Arr (K × A)) :
    bpr j (binj i x) = 0 :=
  pr_inj_ne h x

theorem sum_binj_bpr [Fintype I] (x : Arr (K × I × A)) :
    ∑ i, binj i (bpr i x) = x := by
  simp only [binj, bpr, LinearMap.comp_apply, ← map_sum, sum_inj_pr, bunpack_bpack]

theorem pr_bpr (a : A) (i : I) (x : Arr (K × I × A)) :
    pr a (bpr i x) = pr (i, a) x := rfl

theorem binj_inj (i : I) (a : A) (x : Arr K) :
    binj i (inj a x) = inj (i, a) x :=
  funext fun (_, _, _) => by rw [binj_apply, inj_apply, inj_apply, unit_prod, mul_assoc]

@[simp] theorem binj_unit (i : I) (k : K) (a : A) :
    binj i (unit (k, a)) = unit (k, i, a) := by
  rw [← inj_unit, binj_inj, inj_unit]

@[simp] theorem bpr_unit (j : I) (k : K) (i : I) (a : A) :
    bpr j (unit (k, i, a)) = unit i j • unit (k, a) := by
  rw [← binj_unit, bpr_binj]

theorem FinSupp.bpack {x : Arr (K × I × A)} (hx : FinSupp x) : FinSupp (bpack x) :=
  hx.reindex bperm.symm.injective

theorem FinSupp.bunpack {x : Arr ((K × A) × I)} (hx : FinSupp x) : FinSupp (bunpack x) :=
  hx.reindex bperm.injective

theorem FinSupp.bpr {x : Arr (K × I × A)} (hx : FinSupp x) (i : I) :
    FinSupp (bpr i x) :=
  hx.bpack.pr i

theorem FinSupp.binj {x : Arr (K × A)} (hx : FinSupp x) (i : I) :
    FinSupp (binj i x) :=
  (hx.inj i).bunpack

theorem entry_bentry (T : Op (K × I × A) (L × J × B)) (j i b a) :
    entry (bentry T j i) b a = entry T (j, b) (i, a) :=
  LinearMap.ext fun _ => by
    simp only [entry, bentry, LinearMap.comp_apply, binj_inj, pr_bpr]

theorem mat_bentry (T : Op (K × I × A) (L × J × B)) (j i l b k a) :
    mat (bentry T j i) (l, b) (k, a) = mat T (l, j, b) (k, i, a) := by
  rw [← mat_entry, entry_bentry, mat_entry]

def bentryLin : Op (K × I × A) (L × J × B) →ₗ[ℂ] (J → I → Op (K × A) (L × B)) where
  toFun := bentry
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem bentry_id (j i : I) :
    bentry (LinearMap.id : Op (K × I × A) (K × I × A)) j i = unit i j • LinearMap.id := rfl

theorem bentry_add (T U : Op (K × I × A) (L × J × B)) (j i) :
    bentry (T + U) j i = bentry T j i + bentry U j i := rfl

theorem bentry_sub (T U : Op (K × I × A) (L × J × B)) (j i) :
    bentry (T - U) j i = bentry T j i - bentry U j i := rfl

theorem bentry_smul (c : ℂ) (T : Op (K × I × A) (L × J × B)) (j i) :
    bentry (c • T) j i = c • bentry T j i := rfl

theorem bentry_sum {D : Type} (T : D → Op (K × I × A) (L × J × B)) (s : Finset D) (j i) :
    bentry (∑ d ∈ s, T d) j i = ∑ d ∈ s, bentry (T d) j i := by
  change bentryLin _ j i = _
  rw [map_sum, Finset.sum_apply, Finset.sum_apply]
  rfl

theorem bentry_comp {R S : Type} [Fintype J]
    (U : Op (L × J × B) (R × S × C)) (T : Op (K × I × A) (L × J × B)) (j i) :
    bentry (U ∘ₗ T) j i = ∑ l, bentry U j l ∘ₗ bentry T l i :=
  entry_comp (bpack ∘ₗ U ∘ₗ bunpack) (bpack ∘ₗ T ∘ₗ bunpack) j i

variable [Fintype I]

theorem bblock_eq (T : J → I → Op (K × A) (L × B)) :
    bblock T = bunpack ∘ₗ block T ∘ₗ bpack := rfl

theorem bpr_bblock (T : J → I → Op (K × A) (L × B)) (x) (j) :
    bpr j (bblock T x) = ∑ i, T j i (bpr i x) :=
  pr_block T (bpack x) j

theorem bpr_eq_sum_bentry (T : Op (K × I × A) (L × J × B)) (x) (j) :
    bpr j (T x) = ∑ i, bentry T j i (bpr i x) :=
  pr_eq_sum_entry (bpack ∘ₗ T ∘ₗ bunpack) (bpack x) j

@[simp] theorem bentry_bblock (T : J → I → Op (K × A) (L × B)) :
    bentry (bblock T) = T :=
  entry_block T

@[simp] theorem bblock_bentry (T : Op (K × I × A) (L × J × B)) :
    bblock (bentry T) = T :=
  LinearMap.ext fun _ => bpr_ext fun _ => by rw [bpr_bblock, ← bpr_eq_sum_bentry]

theorem bentry_ext {T U : Op (K × I × A) (L × J × B)}
    (h : ∀ j i, bentry T j i = bentry U j i) : T = U := by
  have h' : bentry T = bentry U := funext fun j => funext (h j)
  rw [← bblock_bentry T, ← bblock_bentry U, h']

theorem entry_bblock (T : J → I → Op (K × A) (L × B)) (j b i a) :
    entry (bblock T) (j, b) (i, a) = entry (T j i) b a := by
  rw [← entry_bentry, bentry_bblock]

@[simp] theorem mat_bblock (T : J → I → Op (K × A) (L × B)) (l j b k i a) :
    mat (bblock T) (l, j, b) (k, i, a) = mat (T j i) (l, b) (k, a) := by
  rw [← mat_bentry, bentry_bblock]

variable [Fintype A]

theorem bentry_mmulOp (M : K → Matrix (J × B) (I × A) ℂ) (j i) :
    bentry (mmulOp M) j i =
      mmulOp (fun k => (M k).submatrix (Prod.mk j) (Prod.mk i)) :=
  entry_ext fun _ _ => by
    rw [entry_bentry, entry_mmulOp, entry_mmulOp]
    rfl

theorem bentry_matK (M : Λ n → Λ n → Matrix (J × B) (I × A) ℂ) (j i) :
    bentry (matK M) j i =
      matK (fun k l => (M k l).submatrix (Prod.mk j) (Prod.mk i)) :=
  entry_ext fun _ _ => by
    rw [entry_bentry, entry_matK, entry_matK]
    rfl

theorem bentry_vmulOp (f : V n → Matrix (J × B) (I × A) ℂ) (j i) :
    bentry (vmulOp f) j i =
      vmulOp (fun x => (f x).submatrix (Prod.mk j) (Prod.mk i)) :=
  entry_ext fun _ _ => by
    rw [entry_bentry, entry_vmulOp, entry_vmulOp]
    rfl

end

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Micro
