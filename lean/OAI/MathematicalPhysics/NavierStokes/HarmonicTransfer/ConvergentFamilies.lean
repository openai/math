module

public import Mathlib.Analysis.CStarAlgebra.Basic
public import Mathlib.Analysis.Normed.Group.Ultra
public import Mathlib.Analysis.Normed.Operator.Basic
public import Mathlib.Topology.Algebra.InfiniteSum.Nonarchimedean
public import Mathlib.Topology.Algebra.InfiniteSum.Module

/-!
# Convergent families over a nonarchimedean ring

We model packets (below: `Pack ι E`) as elements of a convolution algebra
over the additive group of carrier labels, coefficients vanishing at infinity.
When `E` is complete and ultrametric, such coefficients are summable. Products
are convolution, with evaluation at the trivial character (`total`) as a continuous
ring homomorphism. Star reverses labels.

This file also treats projections onto sets of labels (`part`), coefficientwise
application of a uniformly bounded family of maps (`diag`) or constant family (`map`),
and Leibniz rules (particularly `scale_mul`).
-/

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace HarmonicTransfer

open Filter Topology

theorem tsum_induction {ι E : Type*} [AddCommMonoid E] [TopologicalSpace E] {p : E → Prop}
    (zero : p 0) (add : ∀ ⦃x y⦄, p x → p y → p (x + y)) (closed : IsClosed {x | p x})
    {u : ι → E} (hu : ∀ i, p (u i)) : p (∑' i, u i) :=
  tsum_mem (s := ({ carrier := {x | p x}, zero_mem' := zero, add_mem' := @add } :
    AddSubmonoid E)) closed hu

opaque sealedId (α : Sort*) : {f : α → α // ∀ x, f x = x} :=
  ⟨id, fun _ => rfl⟩

/-- Identity function implemented opaquely, to avoid unfolding large
expressions during definitional equality checks. -/
def sealImpl {α : Sort*} (x : α) : α := (sealedId α).1 x

theorem sealImpl_eq {α : Sort*} (x : α) : sealImpl x = x :=
  (sealedId α).2 x

/-- A packet coefficient family with the `c₀` property. -/
structure Pack (ι E : Type) [NormedAddCommGroup E] where
  toFun : ι → E
  tendsto : Tendsto toFun cofinite (𝓝 0)

namespace Pack

section
variable {ι κ E F R S : Type} [NormedAddCommGroup E]

instance : FunLike (Pack ι E) ι E where
  coe := toFun
  coe_injective := by rintro ⟨⟩ ⟨⟩ rfl; rfl

/-! ## Additive and normed structure -/

@[ext]
theorem ext {f g : Pack ι E} (h : ∀ i, f i = g i) : f = g :=
  DFunLike.ext f g h

@[simp]
lemma toFun_eq_coe (f : Pack ι E) : f.toFun = f := rfl

@[simp]
lemma coe_mk (f : ι → E) (h) : (mk f h : ι → E) = f := rfl

instance : Zero (Pack ι E) := ⟨⟨0, tendsto_const_nhds⟩⟩

-- Performance: factor through regular definitions with instance-like reducibility.
-- When comparing e.g. two 'add' expressions whose implicit arguments are definitionally
-- but not syntactically equal, this gives the defeq check another chance to compare
-- arguments, instead of looking inside the structure/limit proofs etc.
@[implicit_reducible] def negImpl : Pack ι E → Pack ι E :=
  fun f => ⟨fun i => -f i, by simpa using f.tendsto.neg⟩

instance : Neg (Pack ι E) := ⟨negImpl⟩

@[implicit_reducible] def addImpl : Pack ι E → Pack ι E → Pack ι E :=
  fun f g => ⟨fun i => f i + g i, by simpa using f.tendsto.add g.tendsto⟩

instance : Add (Pack ι E) := ⟨addImpl⟩

@[implicit_reducible] def subImpl : Pack ι E → Pack ι E → Pack ι E :=
  fun f g => ⟨fun i => f i - g i, by simpa using f.tendsto.sub g.tendsto⟩

instance : Sub (Pack ι E) := ⟨subImpl⟩

@[implicit_reducible] def smulImpl [Semiring R] [Module R E] [ContinuousConstSMul R E] :
    R → Pack ι E → Pack ι E :=
  fun r f => ⟨fun i => r • f i, by simpa using f.tendsto.const_smul r⟩

instance [Semiring R] [Module R E] [ContinuousConstSMul R E] : SMul R (Pack ι E) := ⟨smulImpl⟩

instance : AddCommGroup (Pack ι E) :=
  DFunLike.coe_injective.addCommGroup _ rfl (fun _ _ => rfl) (fun _ => rfl) (fun _ _ => rfl)
    (fun _ _ => rfl) (fun _ _ => rfl)

@[simp] lemma zero_apply (i : ι) : (0 : Pack ι E) i = 0 := rfl
@[simp] lemma neg_apply (f : Pack ι E) (i) : (-f) i = -f i := rfl
@[simp] lemma add_apply (f g : Pack ι E) (i) : (f + g) i = f i + g i := rfl
@[simp] lemma sub_apply (f g : Pack ι E) (i) : (f - g) i = f i - g i := rfl

section

variable [Semiring R] [Module R E] [ContinuousConstSMul R E]

@[simp] lemma smul_apply (r : R) (f : Pack ι E) (i) : (r • f) i = r • f i := rfl

instance : Module R (Pack ι E) where
  one_smul _ := ext fun _ => one_smul R _
  mul_smul _ _ _ := ext fun _ => mul_smul _ _ _
  smul_zero _ := ext fun _ => smul_zero _
  smul_add _ _ _ := ext fun _ => smul_add _ _ _
  add_smul _ _ _ := ext fun _ => add_smul _ _ _
  zero_smul _ := ext fun _ => zero_smul R _

variable [Semiring S] [Module S E] [ContinuousConstSMul S E]

instance [SMul R S] [IsScalarTower R S E] : IsScalarTower R S (Pack ι E) :=
  ⟨fun _ _ _ => ext fun _ => smul_assoc _ _ _⟩

instance [SMulCommClass R S E] : SMulCommClass R S (Pack ι E) :=
  ⟨fun _ _ _ => ext fun _ => smul_comm _ _ _⟩

end

@[implicit_reducible] def normImpl : Pack ι E → ℝ :=
  fun f => ⨆ i, ‖f i‖

instance : Norm (Pack ι E) := ⟨normImpl⟩

theorem norm_apply_le (f : Pack ι E) (i : ι) : ‖f i‖ ≤ ‖f‖ :=
  le_ciSup f.tendsto.norm.bddAbove_range_of_cofinite i

variable [Nonempty ι]

theorem norm_le {f : Pack ι E} {C : ℝ} (h : ∀ i, ‖f i‖ ≤ C) : ‖f‖ ≤ C := ciSup_le h

theorem norm_le_iff {f : Pack ι E} {C : ℝ} : ‖f‖ ≤ C ↔ ∀ i, ‖f i‖ ≤ C :=
  ⟨fun h i => (norm_apply_le f i).trans h, norm_le⟩

instance : NormedAddCommGroup (Pack ι E) :=
  let n : AddGroupNorm (Pack ι E) := {
    toFun := norm
    map_zero' := by change ⨆ i, ‖(0 : Pack ι E) i‖ = _; simp
    add_le' f g := norm_le fun i =>
      (norm_add_le (f i) (g i)).trans (add_le_add (norm_apply_le _ _) (norm_apply_le _ _))
    neg' f := iSup_congr fun i => norm_neg (f i)
    eq_zero_of_map_eq_zero' f h := ext fun i => norm_le_zero_iff.mp ((norm_apply_le f i).trans h.le)
  }
  n.toNormedAddCommGroup

instance [IsUltrametricDist E] : IsUltrametricDist (Pack ι E) :=
  .isUltrametricDist_of_isNonarchimedean_norm fun f g => norm_le fun i =>
    (IsUltrametricDist.norm_add_le_max (f i) (g i)).trans
      (max_le_max (norm_apply_le _ _) (norm_apply_le _ _))

instance [SeminormedRing R] [Module R E] [IsBoundedSMul R E] :
    IsBoundedSMul R (Pack ι E) :=
  .of_norm_smul_le fun r f => norm_le fun i =>
    (norm_smul_le r (f i)).trans (mul_le_mul_of_nonneg_left (norm_apply_le _ _) (norm_nonneg r))

instance [NormedField R] [NormedSpace R E] : NormedSpace R (Pack ι E) where
  norm_smul_le := norm_smul_le

lemma dist_apply_le (f g : Pack ι E) (i) : dist (f i) (g i) ≤ dist f g := by
  rw [dist_eq_norm, dist_eq_norm]; exact norm_apply_le (f - g) i

lemma lipschitz_apply (i : ι) : LipschitzWith 1 (fun f : Pack ι E => f i) :=
  lipschitzWith_iff_dist_le_mul.mpr fun f g => by simpa using dist_apply_le f g i

@[fun_prop]
lemma continuous_apply (i : ι) : Continuous fun f : Pack ι E => f i := (lipschitz_apply i).continuous

instance [CompleteSpace E] : CompleteSpace (Pack ι E) := by
  apply Metric.complete_of_cauchySeq_tendsto
  intro u hu
  have (i : ι) : CauchySeq fun n => u n i :=
    (lipschitz_apply i).uniformContinuous.comp_cauchySeq hu
  choose v hv using fun i => cauchySeq_tendsto_of_complete (this i)
  have h (ε : ℝ) (hε : 0 < ε) : ∀ᶠ n in atTop, ∀ i, dist (u n i) (v i) ≤ ε := by
    obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp hu ε hε
    filter_upwards [eventually_ge_atTop N] with n hn i
    apply le_of_tendsto (tendsto_const_nhds.dist (hv i))
    filter_upwards [eventually_ge_atTop N] with m hm
    exact (dist_apply_le _ _ _).trans (hN n hn m hm).le
  have hv0 : Tendsto v cofinite (𝓝 0) := by
    refine Metric.tendsto_nhds.mpr fun ε hε => ?_
    obtain ⟨n, hn⟩ := (h _ (half_pos hε)).exists
    filter_upwards [Metric.tendsto_nhds.mp (u n).tendsto _ (half_pos hε)] with i hi
    refine (dist_triangle _ (u n i) _).trans_lt ?_
    rw [dist_comm (v i)]
    exact (add_lt_add_of_le_of_lt (hn i) hi).trans_eq (add_halves ε)
  refine ⟨⟨v, hv0⟩, Metric.tendsto_nhds.mpr fun ε hε => ?_⟩
  filter_upwards [h _ (half_pos hε)] with n hn
  rw [dist_eq_norm]
  simp only [dist_eq_norm] at hn
  exact (norm_le hn).trans_lt (half_lt_self hε)

variable (R) in
/-- Project to one coefficient. -/
def proj [Semiring R] [Module R E] [ContinuousConstSMul R E] (i : ι) : Pack ι E →L[R] E where
  toFun f := f i
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  cont := continuous_apply i

@[simp]
lemma proj_apply [Semiring R] [Module R E] [ContinuousConstSMul R E] (f : Pack ι E) (i) :
    proj R i f = f i := rfl

@[simp]
lemma sum_apply (s : Finset κ) (f : κ → Pack ι E) (i) :
    (∑ j ∈ s, f j) i = ∑ j ∈ s, f j i :=
  map_sum (proj ℕ i) f s

lemma tsum_apply {f : κ → Pack ι E} (hf : Summable f) (i) :
    (∑' j, f j) i = ∑' j, f j i :=
  hf.map_tsum (proj ℕ i) (continuous_apply _)

lemma isClosed_coeff (p : ι → E → Prop) (hp : ∀ i, IsClosed {x | p i x}) :
    IsClosed {f : Pack ι E | ∀ i, p i (f i)} := by
  rw [Set.ofPred_forall]
  exact isClosed_iInter fun i => (hp i).preimage (continuous_apply i)

/-! ## Singletons and expansion -/

section

omit [Nonempty ι]

open Classical in
/-- A single-term packet. -/
def single (i : ι) (x : E) : Pack ι E :=
  ⟨fun j => if i = j then x else 0, by
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_cofinite_ne i] with j hj
    simp [Ne.symm hj]⟩

lemma single_apply [DecidableEq ι] (i : ι) (x : E) (j) :
    single i x j = if i = j then x else 0 := by
  unfold single; split <;> simp_all

@[simp] lemma single_self (i : ι) (x : E) : single i x i = x := by
  classical simp [single_apply]

@[simp]
lemma single_of_ne {i j : ι} (h : j ≠ i) (x : E) : single i x j = 0 := by
  classical simp [single_apply, Ne.symm h]

@[simp] lemma single_zero (i : ι) : single i (0 : E) = 0 := by
  classical ext; simp [single_apply]

lemma single_coeff (p : ι → E → Prop) (zero : ∀ i, p i 0) {i : ι} {x : E}
    (hx : p i x) : ∀ j, p j (single i x j) := by
  intro j
  obtain rfl | h := eq_or_ne j i
  · rw [single_self]; exact hx
  · rw [single_of_ne h]; exact zero _

lemma single_add (i : ι) (x y : E) : single i (x + y) = single i x + single i y := by
  ext j; rcases eq_or_ne j i with rfl | h <;> simp [*]

lemma single_sub (i : ι) (x y : E) : single i (x - y) = single i x - single i y := by
  ext j; rcases eq_or_ne j i with rfl | h <;> simp [*]

lemma single_smul [Semiring R] [Module R E] [ContinuousConstSMul R E] (i : ι) (r : R) (x : E) :
    single i (r • x) = r • single i x := by
  ext j; rcases eq_or_ne j i with rfl | h <;> simp [*]

end

@[simp]
lemma norm_single (i : ι) (x : E) : ‖single i x‖ = ‖x‖ := by
  apply le_antisymm
  · refine norm_le fun j => ?_
    rcases eq_or_ne j i with rfl | h <;> simp [*]
  · simpa using norm_apply_le (single i x) i

@[fun_prop]
lemma continuous_single (i : ι) : Continuous (single i : E → _) :=
  (show LipschitzWith 1 _ from lipschitzWith_iff_dist_le_mul.mpr fun x y => by
    simp [dist_eq_norm, ← single_sub]).continuous

variable (R) in
def singleL [Semiring R] [Module R E] [ContinuousConstSMul R E] (i : ι) : E →L[R] Pack ι E where
  toFun := single i
  map_add' := single_add i
  map_smul' := single_smul i
  cont := continuous_single i

@[simp]
lemma singleL_apply [Semiring R] [Module R E] [ContinuousConstSMul R E] (i : ι) (x : E) :
    singleL R i x = single i x := rfl

section

variable [IsUltrametricDist E] [CompleteSpace E]

omit [Nonempty ι] in
lemma summable (f : Pack ι E) : Summable f :=
  NonarchimedeanAddGroup.summable_of_tendsto_cofinite_zero f.tendsto

lemma hasSum (f : Pack ι E) : HasSum (fun i => single i (f i)) f := by
  have h : Summable (fun i => single i (f i)) :=
    NonarchimedeanAddGroup.summable_of_tendsto_cofinite_zero
      (tendsto_zero_iff_norm_tendsto_zero.mpr (by simpa using f.tendsto.norm))
  suffices ∑' i, single i (f i) = f from by simpa only [this] using h.hasSum
  classical
  ext i
  rw [tsum_apply h]
  simp [single_apply]

theorem induction {p : Pack ι E → Prop} (f : Pack ι E)
    (single : ∀ i x, p (single i x)) (add : ∀ f g, p f → p g → p (f + g))
    (closed : IsClosed {f | p f}) : p f := by
  have z : p 0 := by simpa using single (Classical.ofNonempty) 0
  exact closed.mem_of_tendsto f.hasSum (Eventually.of_forall fun _ =>
    Finset.sum_induction _ p add z (fun _ _ => single _ _))

theorem eq_of_single [TopologicalSpace F] [T2Space F] [Add F] {u v : Pack ι E → F} (f : Pack ι E)
    (hs : ∀ i x, u (single i x) = v (single i x))
    (hu : ∀ f g, u (f + g) = u f + u g) (hv : ∀ f g, v (f + g) = v f + v g)
    (cu : Continuous u) (cv : Continuous v) : u f = v f :=
  induction f hs (fun f g hf hg => (hu f g).trans (by rw [hv, hf, hg])) (isClosed_eq cu cv)

end

/-! ## Coefficientwise bounds and maps -/

section

variable [NormedAddCommGroup F]

omit [Nonempty ι] in
lemma tendsto_of_bound (f : Pack ι E) {g : ι → F} {C : ℝ} (h : ∀ i, ‖g i‖ ≤ C * ‖f i‖) :
    Tendsto g cofinite (𝓝 0) :=
  squeeze_zero_norm h (by simpa using f.tendsto.norm.const_mul C)

omit [Nonempty ι] in
lemma summable_of_bound [IsUltrametricDist F] [CompleteSpace F] (f : Pack ι E)
    {g : ι → F} {C : ℝ} (h : ∀ i, ‖g i‖ ≤ C * ‖f i‖) :
    Summable g :=
  NonarchimedeanAddGroup.summable_of_tendsto_cofinite_zero (f.tendsto_of_bound h)

lemma norm_of_bound (f : Pack ι E) {g : Pack ι F} {C : ℝ}
    (hC : 0 ≤ C) (h : ∀ i, ‖g i‖ ≤ C * ‖f i‖) : ‖g‖ ≤ C * ‖f‖ :=
  norm_le fun i => (h i).trans (mul_le_mul_of_nonneg_left (norm_apply_le _ _) hC)

variable [Ring R] [Module R E] [ContinuousConstSMul R E] [Module R F] [ContinuousConstSMul R F]
variable (L : ι → E →L[R] F) {C : ℝ} (hC : 0 ≤ C) (h : ∀ i x, ‖L i x‖ ≤ C * ‖x‖)

/-- Apply a uniformly bounded family of operators. -/
def diag (L : ι → E →L[R] F) {C : ℝ} (hC : 0 ≤ C) (h : ∀ i x, ‖L i x‖ ≤ C * ‖x‖) :
    Pack ι E →L[R] Pack ι F :=
  let l : Pack ι E →ₗ[R] Pack ι F := {
    toFun f := ⟨fun i => L i (f i), f.tendsto_of_bound fun i => h i _⟩
    map_add' _ _ := ext fun i => map_add (L i) _ _
    map_smul' _ _ := ext fun i => map_smul (L i) _ _
  }
  l.mkContinuous C (fun f => norm_of_bound f hC fun i => h i _)

@[simp]
lemma diag_apply (f : Pack ι E) (i) : diag L hC h f i = L i (f i) := rfl

lemma diag_single (i : ι) (x : E) : diag L hC h (single i x) = single i (L i x) := by
  ext j; rcases eq_or_ne j i with rfl | hne <;> simp [*]

end

section

variable [NormedAddCommGroup F] [NontriviallyNormedField R] [NormedSpace R E] [NormedSpace R F]

/-- Apply a single continuous linear operator to all coefficients. -/
def map (l : E →L[R] F) : Pack ι E →L[R] Pack ι F :=
  diag (fun _ => l) (norm_nonneg l) (fun _ => l.le_opNorm)

@[simp]
lemma map_apply (l : E →L[R] F) (f : Pack ι E) (i) : map l f i = l (f i) := rfl

lemma map_single (l : E →L[R] F) (i : ι) (x : E) : map l (single i x) = single i (l x) :=
  diag_single ..

end

/-! ## Total -/

section

variable [IsUltrametricDist E] [CompleteSpace E]

/-- Sum of coefficients. -/
def total (f : Pack ι E) : E := ∑' i, f i

omit [CompleteSpace E] in
lemma norm_total_le (f : Pack ι E) : ‖f.total‖ ≤ ‖f‖ :=
  IsUltrametricDist.norm_tsum_le_of_forall_le (norm_apply_le f)

omit [Nonempty ι] in
lemma total_add (f g : Pack ι E) : (f + g).total = f.total + g.total :=
  f.summable.tsum_add g.summable

omit [Nonempty ι] [IsUltrametricDist E] [CompleteSpace E] in
@[simp]
lemma total_single (i : ι) (x : E) : (single i x).total = x := by
  classical simp [total, single_apply]

variable [Ring R] [Module R E] [ContinuousConstSMul R E]

omit [Nonempty ι] in
lemma total_smul (r : R) (f : Pack ι E) : (r • f).total = r • f.total :=
  (f.summable.hasSum.const_smul r).tsum_eq

variable (R) in
def totalL : Pack ι E →L[R] E :=
  let l : Pack ι E →ₗ[R] E := {
    toFun := total
    map_add' := total_add
    map_smul' := total_smul
  }
  l.mkContinuous 1 (fun f => (one_mul ‖f‖).symm ▸ norm_total_le f)

@[simp]
lemma totalL_apply (f : Pack ι E) : totalL R f = f.total := rfl

@[fun_prop]
lemma continuous_total : Continuous fun f : Pack ι E => f.total :=
  (totalL ℤ).continuous

end

end

/-! ## Selecting labels -/

section

variable {ι E F R : Type} [NormedAddCommGroup E]

open Classical in
/-- Project to a set of labels. -/
def part (p : ι → Prop) (f : Pack ι E) : Pack ι E :=
  ⟨fun i => if p i then f i else 0,
    f.tendsto_of_bound (C := 1) (fun i => by split <;> simp)⟩

section

variable (p : ι → Prop)

lemma part_apply [DecidablePred p] (f : Pack ι E) (i) :
    part p f i = if p i then f i else 0 := by
  unfold part; split <;> simp_all

@[simp]
lemma part_pos (f : Pack ι E) {i} (h : p i) : part p f i = f i := by
  classical simp [part_apply, h]

@[simp]
lemma part_neg (f : Pack ι E) {i} (h : ¬p i) : part p f i = 0 := by
  classical simp [part_apply, h]

lemma part_add_not (f : Pack ι E) : part p f + part (¬p ·) f = f := by
  classical
  ext i; by_cases p i <;> simp [*]

lemma part_add (f g : Pack ι E) : part p (f + g) = part p f + part p g := by
  ext i; by_cases p i <;> simp [*]

lemma part_smul [Semiring R] [Module R E] [ContinuousConstSMul R E] (r : R) (f : Pack ι E) :
    part p (r • f) = r • part p f := by
  ext i; by_cases p i <;> simp [*]

variable [Nonempty ι]

lemma norm_part_le (f : Pack ι E) : ‖part p f‖ ≤ ‖f‖ := by
  refine norm_le fun i => ?_
  by_cases h : p i
  · simpa only [part_pos p f h] using norm_apply_le f i
  · simp [h]

variable (R) in
def partL [Ring R] [Module R E] [ContinuousConstSMul R E] :
    Pack ι E →L[R] Pack ι E :=
  let l : Pack ι E →ₗ[R] Pack ι E := {
    toFun := part p
    map_add' := part_add p
    map_smul' := part_smul p
  }
  l.mkContinuous 1 fun f => (norm_part_le p f).trans_eq (one_mul ‖f‖).symm

@[simp]
lemma partL_apply [Ring R] [Module R E] [ContinuousConstSMul R E] (f : Pack ι E) :
    partL R p f = part p f := rfl

@[fun_prop]
lemma continuous_part : Continuous (part p : Pack ι E → _) :=
  (partL ℤ p).continuous

end

variable [Nonempty ι] [NormedAddCommGroup F]
  [NontriviallyNormedField R] [NormedSpace R E] [NormedSpace R F]

lemma map_part (l : E →L[R] F) (p : ι → Prop) (f : Pack ι E) :
    map l (part p f) = part p (map l f) := by
  ext i; by_cases p i <;> simp [*]

lemma total_map [IsUltrametricDist E] [CompleteSpace E] (l : E →L[R] F) (f : Pack ι E) :
    (map l f).total = l f.total :=
  (f.summable.map_tsum l l.continuous).symm

end

/-! ## Convolution -/

section

variable {ι E F R : Type} [AddCommGroup ι] [NormedCommRing E]

instance : One (Pack ι E) := ⟨single 0 1⟩

lemma one_apply [DecidableEq ι] (i : ι) :
    (1 : Pack ι E) i = if 0 = i then 1 else 0 :=
  single_apply ..

lemma single_zero_one : single 0 (1 : E) = (1 : Pack ι E) := rfl

def shift (i : ι) (f : Pack ι E) : Pack ι E :=
  ⟨fun j => f (j - i), f.tendsto.comp (Equiv.subRight i).injective.tendsto_cofinite⟩

@[simp]
lemma shift_apply (i : ι) (f : Pack ι E) (j) : shift i f j = f (j - i) := rfl

lemma norm_shift_le (i : ι) (f : Pack ι E) : ‖shift i f‖ ≤ ‖f‖ :=
  norm_le fun j => norm_apply_le f (j - i)

instance : Mul (Pack ι E) :=
  ⟨sealImpl (fun f g => ∑' i, f i • shift i g)⟩

variable [IsUltrametricDist E] [CompleteSpace E]

private lemma sum_mul (f g : Pack ι E) : HasSum (fun i => f i • shift i g) (f * g) := by
  change HasSum _ (sealImpl (fun f g : Pack ι E => ∑' i, f i • shift i g) f g)
  rw [sealImpl_eq]
  exact Summable.hasSum (f.summable_of_bound fun i =>
    (norm_smul_le (f i) (shift i g)).trans
      ((mul_le_mul_of_nonneg_left (norm_shift_le i g) (norm_nonneg _)).trans_eq (mul_comm _ _)))

lemma hasSum_mul (f g : Pack ι E) (i) :
    HasSum (fun j => f j * g (i - j)) ((f * g) i) :=
  (sum_mul f g).map (proj ℕ i) (continuous_apply i)

lemma mul_apply (f g : Pack ι E) (i) : (f * g) i = ∑' j, f j * g (i - j) :=
  (hasSum_mul f g i).tsum_eq.symm

lemma single_mul_apply (i : ι) (x : E) (f : Pack ι E) (j) :
    (single i x * f) j = x * f (j - i) := by
  rw [mul_apply, tsum_eq_single i]
  · simp
  · intro k hk; simp [hk]

lemma mul_apply_mem {f g : Pack ι E} {i : ι} {p : E → Prop}
    (zero : p 0) (add : ∀ x y, p x → p y → p (x + y)) (closed : IsClosed {x | p x})
    (h : ∀ j k, j + k = i → p (f j * g k)) : p ((f * g) i) := by
  rw [mul_apply]
  exact tsum_induction zero add closed fun j => h _ _ (add_sub_cancel _ _)

lemma norm_mul_apply_le {f g : Pack ι E} {i : ι} {C : ℝ}
    (h : ∀ j k, j + k = i → ‖f j * g k‖ ≤ C) : ‖(f * g) i‖ ≤ C := by
  rw [mul_apply]
  exact IsUltrametricDist.norm_tsum_le_of_forall_le fun j => h _ _ (add_sub_cancel _ _)

lemma mul_apply_eq_zero {f g : Pack ι E} {i : ι}
    (h : ∀ j k, j + k = i → f j * g k = 0) : (f * g) i = 0 := by
  rw [mul_apply, tsum_congr fun j => h j _ (add_sub_cancel _ _), tsum_zero]

namespace RingAux

lemma comm (f g : Pack ι E) : f * g = g * f := by
  ext i
  rw [mul_apply, mul_apply, ← (Equiv.subLeft i).tsum_eq]
  simp [mul_comm]

lemma distrib (f g h : Pack ι E) : (f + g) * h = f * h + g * h := by
  ext i
  rw [add_apply, ← ((hasSum_mul f h i).add (hasSum_mul g h i)).tsum_eq, mul_apply]
  simp [add_mul]

lemma zm (f : Pack ι E) : 0 * f = 0 := by
  ext i
  simp [mul_apply]

lemma om (f : Pack ι E) : 1 * f = f := by
  ext i
  simp [← single_zero_one, single_mul_apply]

lemma norm_mul (f g : Pack ι E) : ‖f * g‖ ≤ ‖f‖ * ‖g‖ := by
  exact norm_le fun _ => norm_mul_apply_le fun _ _ _ =>
    (norm_mul_le _ _).trans
      (mul_le_mul (norm_apply_le _ _) (norm_apply_le _ _) (norm_nonneg _) (norm_nonneg _))

lemma cont (g : Pack ι E) : Continuous fun f : Pack ι E => f * g := by
  let φ : Pack ι E →+ Pack ι E := ⟨⟨(· * g), zm g⟩, fun _ _ => distrib _ _ _⟩
  exact (φ.toIntLinearMap.mkContinuous ‖g‖ fun f =>
    (norm_mul f g).trans_eq (mul_comm _ _)).continuous

lemma assoc (f g h : Pack ι E) : f * g * h = f * (g * h) := by
  -- Suffices to check when the first factor is a singleton.
  refine eq_of_single (u := fun f => f * g * h) (v := fun f => f * (g * h))
    f ?_ (by simp [distrib]) (fun _ _ => distrib _ _ _) ((cont h).comp (cont g)) (cont _)
  intro i x
  ext j
  rw [mul_apply, single_mul_apply i x (g * h),
    ← ((hasSum_mul g h _).mul_left x).tsum_eq, ← (Equiv.addRight i).tsum_eq]
  apply tsum_congr; intro k
  simp [single_mul_apply, mul_assoc, add_comm k i, ← sub_sub]

instance : NormedCommRing (Pack ι E) where
  __ := (inferInstance : NormedAddCommGroup (Pack ι E))
  mul_assoc := assoc
  mul_comm := comm
  left_distrib f g h := by rw [comm f, distrib, comm f g, comm f h]
  right_distrib := distrib
  one_mul := om
  mul_one f := (comm f 1).trans (om f)
  zero_mul := zm
  mul_zero f := (comm f 0).trans (zm f)
  norm_mul_le := norm_mul
  natCast n := single 0 n
  natCast_zero := by simp
  natCast_succ n := by simp [single_add, single_zero_one]
  intCast n := single 0 n
  intCast_ofNat n := by rw [Int.cast_natCast]; rfl
  intCast_negSucc n := by
    change single 0 (_ : E) = (-single 0 (↑(n+1 : ℕ) : E) : Pack ι E)
    ext i
    rcases eq_or_ne i 0 with rfl | h <;> simp [*]

end RingAux

instance [NormOneClass E] : NormOneClass (Pack ι E) where
  norm_one := by simp [← single_zero_one]

lemma single_mul_single (i j : ι) (x y : E) :
    single i x * single j y = single (i + j) (x * y) := by
  classical
  ext k
  rw [single_mul_apply, single_apply, eq_sub_iff_add_eq, add_comm j i, single_apply]
  split <;> simp

def embed : E →+* Pack ι E where
  toFun := single 0
  map_one' := rfl
  map_mul' _ _ := by simp [single_mul_single]
  map_zero' := single_zero 0
  map_add' := single_add 0

lemma embed_eq (x : E) : (embed x : Pack ι E) = single 0 x := rfl

instance [CommSemiring R] [Algebra R E] [ContinuousConstSMul R E] :
    Algebra R (Pack ι E) where
  algebraMap := embed.comp (algebraMap R E)
  commutes' _ _ := mul_comm _ _
  smul_def' r f := by
    ext i
    rw [smul_apply, RingHom.comp_apply, embed_eq, single_mul_apply, sub_zero, Algebra.smul_def]

lemma algebraMap_eq [CommSemiring R] [Algebra R E] [ContinuousConstSMul R E] (r : R) :
    algebraMap R (Pack ι E) r = single 0 (algebraMap R E r) := rfl

instance [NormedField R] [NormedAlgebra R E] : NormedAlgebra R (Pack ι E) where
  norm_smul_le := norm_smul_le

lemma total_mul (f g : Pack ι E) : (f * g).total = f.total * g.total := by
  refine eq_of_single (u := fun f => (f * g).total) (v := fun f => f.total * g.total)
    f ?_ (by simp [total_add, add_mul]) (by simp [total_add, add_mul]) (by fun_prop) (by fun_prop)
  intro i x
  rw [total_single]
  unfold total
  rw [← (Equiv.addRight i).tsum_eq, ← (g.summable.hasSum.mul_left x).tsum_eq]
  simp [single_mul_apply]

def totalRing : Pack ι E →+* E where
  toFun := total
  map_one' := by simp [← single_zero_one]
  map_mul' := total_mul
  map_zero' := by simp [total]
  map_add' := total_add

@[simp] lemma total_zero : (0 : Pack ι E).total = 0 := totalRing.map_zero
@[simp] lemma total_one : (1 : Pack ι E).total = 1 := totalRing.map_one

lemma total_sub (f g : Pack ι E) : (f - g).total = f.total - g.total := totalRing.map_sub f g

lemma single_zero_mul (x : E) (f : Pack ι E) :
    single 0 x * f = x • f := (Algebra.smul_def x f).symm

@[simp] lemma total_natCast (n : ℕ) : (n : Pack ι E).total = n :=
  map_natCast totalRing n

@[simp]
lemma total_algebraMap [CommSemiring R] [Algebra R E] [ContinuousConstSMul R E] (r : R) :
    (algebraMap R (Pack ι E) r).total = algebraMap R E r := total_single ..

/-! ## Involution -/

variable [StarRing E] [NormedStarGroup E]

@[implicit_reducible] def starImpl : Pack ι E → Pack ι E :=
  fun f => ⟨fun i => star (f (-i)), by
    simpa using (f.tendsto.comp (Equiv.neg ι).injective.tendsto_cofinite).star⟩

instance : Star (Pack ι E) := ⟨starImpl⟩

omit [IsUltrametricDist E] [CompleteSpace E] in
@[simp]
lemma star_apply (f : Pack ι E) (i) : star f i = star (f (-i)) := rfl

instance : StarRing (Pack ι E) where
  star_involutive _ := ext fun _ => by simp
  star_mul f g := by
    rw [mul_comm (star g)]
    ext i
    rw [star_apply, ← (hasSum_mul f g (-i)).star.tsum_eq,
      mul_apply, ← (Equiv.neg ι).tsum_eq]
    simp [sub_eq_add_neg, add_comm]
  star_add _ _ := ext fun _ => by simp

instance : NormedStarGroup (Pack ι E) where
  norm_star_le f := norm_le fun i => by simpa using norm_apply_le f (-i)

instance [Semiring R] [Module R E] [ContinuousConstSMul R E] [Star R] [StarModule R E] :
    StarModule R (Pack ι E) :=
  ⟨fun _ _ => ext fun _ => by simp⟩

omit [IsUltrametricDist E] [CompleteSpace E] in
lemma star_single (i : ι) (x : E) : star (single i x) = single (-i) (star x) := by
  classical
  ext j
  rw [star_apply, single_apply, single_apply, neg_eq_iff_eq_neg]; split <;> simp

omit [IsUltrametricDist E] [CompleteSpace E] in
lemma real_single {x : E} (hx : star x = x) : star (single (0 : ι) x) = single 0 x := by
  rw [star_single, neg_zero, hx]

lemma total_star (f : Pack ι E) : (star f).total = star f.total := by
  unfold total
  rw [← f.summable.hasSum.star.tsum_eq, ← (Equiv.neg ι).tsum_eq]
  simp

end

/-! ## Lifting coefficient identities -/

section

variable {ι E F R : Type} [AddCommGroup ι]
  [NormedCommRing E] [IsUltrametricDist E] [CompleteSpace E]
  [NormedCommRing F] [IsUltrametricDist F] [CompleteSpace F]
  [NontriviallyNormedField R] [NormedSpace R E] [NormedSpace R F]

lemma lift_mul (l k m : E →L[R] F) (h : ∀ x y, l (x * y) = k x * m y) (f g : Pack ι E) :
    map l (f * g) = map k f * map m g := by
  ext i
  have h1 := (hasSum_mul f g i).map l l.continuous
  simp only [Function.comp_def, h] at h1
  exact h1.unique (hasSum_mul (map k f) (map m g) i)

lemma lift_deriv (l : E →L[R] E) (h : ∀ x y, l (x * y) = l x * y + x * l y) (f g : Pack ι E) :
    map l (f * g) = map l f * g + f * map l g := by
  ext i
  have h1 := (hasSum_mul f g i).map l l.continuous
  simp only [Function.comp_def, h] at h1
  exact h1.unique ((hasSum_mul (map l f) g i).add (hasSum_mul f (map l g) i))

omit [IsUltrametricDist E] [CompleteSpace E] [IsUltrametricDist F] [CompleteSpace F] in
lemma lift_star [StarRing E] [NormedStarGroup E] [StarRing F] [NormedStarGroup F]
    (l : E →L[R] F) (h : ∀ x, l (star x) = star (l x)) (f : Pack ι E) :
    map l (star f) = star (map l f) :=
  ext fun _ => h _

def ringLift (l : E →L[R] F) (one : l 1 = 1) (mul : ∀ x y, l (x * y) = l x * l y) :
    Pack ι E →+* Pack ι F where
  toFun := map l
  map_one' := by rw [← single_zero_one, map_single, one, single_zero_one]
  map_zero' := map_zero _
  map_mul' := lift_mul l l l mul
  map_add' := map_add _

@[simp] lemma ringLift_apply (l : E →L[R] F) (one mul) (f : Pack ι E) :
    ringLift l one mul f = map l f := rfl

end

section

variable {ι E R : Type} [Nonempty ι] [NormedAddCommGroup E]
  [NormedField R] [NormedSpace R E] (r : ι → R) {C : ℝ} (h : ∀ i, ‖r i‖ ≤ C)

/-- Multiply by a bounded scalar weight. -/
def scale (r : ι → R) {C : ℝ} (h : ∀ i, ‖r i‖ ≤ C) : Pack ι E →L[R] Pack ι E :=
  diag (fun i => r i • ContinuousLinearMap.id R E)
    ((norm_nonneg _).trans (h (Classical.ofNonempty))) fun i x =>
      (norm_smul_le (r i) x).trans (mul_le_mul_of_nonneg_right (h i) (norm_nonneg x))

@[simp] lemma scale_apply (f : Pack ι E) (i) : scale r h f i = r i • f i := rfl

theorem scale_single (i : ι) (x : E) : scale r h (single i x) = single i (r i • x) :=
  diag_single ..

end

variable {ι E R : Type} [AddCommGroup ι] [NormedCommRing E]
  [IsUltrametricDist E] [CompleteSpace E] [NormedField R] [NormedAlgebra R E]

theorem scale_mul (r : ι →+ R) {C : ℝ} (h : ∀ i, ‖r i‖ ≤ C) (f g : Pack ι E) :
    scale r h (f * g) = scale r h f * g + f * scale r h g := by
  ext i
  rw [add_apply, ← ((hasSum_mul _ _ _).add (hasSum_mul _ _ _)).tsum_eq, scale_apply,
    ← ((hasSum_mul _ _ _).const_smul _).tsum_eq]
  apply tsum_congr; intro j
  simp [← add_smul]

end Pack
end HarmonicTransfer

end

end OAI.MathematicalPhysics.NavierStokes
