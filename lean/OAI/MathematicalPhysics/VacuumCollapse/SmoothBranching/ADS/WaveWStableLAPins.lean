module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseIntegrationGenericAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ZRead.Builtin
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseZPrice
public import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Pins: Hyperfinite linear algebra

A `Pins` is a discrete set varying along the ultrafilter, of moderate cardinal.
The emerging spectral problems thus have dimension possibly going to infinity.
We treat them by the same conventions (`Price`, `Reads`) as the perturbative analysis.

* `p.Pin`: a node (modulo equality along the filter).
* `p.V`: a vector, i.e., a liftable function from nodes to `KC`.
* `p.pinZ`: counting measure.
* `p.V` has price via the ℓ² norm, `size`. Sesquilinear pairing `ip` is
  linear in the second variable.
* Operator interface `CoOp`: adjoint pair. Constructions via kernels, and a
  converse which exploits liftability: liftable linear maps have adjoints
  (`CoOp.exists_adjoint`).
* For raw vector representatives we use functions on the whole index type
  (restriction `p.cut` to usual finite-dimensional Euclidean space).

User notes:

* Work under `[GenericTheory]` for most of the API here.
* `Reads` on vectors means exactly `Models` (definitional). `zread` knows
  rules for vector operations (and counting measure). `zprice` knows e.g.
  the Cauchy–Schwarz estimate, but doesn't automatically use properties
  of linear operators.
* Treat vector operations and `ip` as opaque. E.g., use
  `rw [Pins.V.ip_add]`, `rw [Pins.V.ip_def]`, etc.
* Prefer `ext i : 1` to avoid splitting `KC`.

This is formalization infrastructure for the stability spectral analysis
(cf. hstable of the AdS reference).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS

set_option autoImplicit false

public section
noncomputable section
namespace Wave.WStable
open scoped ZoomCalc.ZPrice ZoomCalc.ZRead
open Ultra ZoomCalc
open scoped ComplexConjugate
variable [Zoom]

structure Pins where
  Index : Type
  nodes : Hy (Finset Index)
  small : Moderate (Nat.cast nodes.card)

namespace Pins
variable (p : Pins)

private def rel : Setoid {x : Hy p.Index // Ev (x ∈ p.nodes)} where
  r x y := Ev (x.1 = y.1)
  iseqv := {
    refl _ := by filter_upwards; exact fun _ => rfl
    symm h := h.mono fun a => a.symm
    trans h g := (h.and g).mono fun a => a.1.trans a.2
  }

def Pin : Type := Quotient p.rel

def pin (x : Hy p.Index) (h : Ev (x ∈ p.nodes)) : p.Pin :=
  Quotient.mk _ ⟨x, h⟩

@[no_expose] instance : Reps p.Pin p.Index where
  Reads i x := ∃ h, pin p x h = i
  exists_reads i := by
    obtain ⟨⟨x, h⟩, hi⟩ := Quotient.exists_rep i
    exact ⟨x, h, hi⟩
  unique := by rintro x _ _ ⟨_, rfl⟩ ⟨_, rfl⟩; rfl
  congr := by
    rintro x y _ ⟨h, rfl⟩ g
    exact ⟨(h.and g).mono fun a => by dsimp only; exact a.2 ▸ a.1, (Quotient.sound g).symm⟩

theorem reads_pin {x : Hy p.Index} (h : Ev (x ∈ p.nodes)) :
    Reads (p.pin x h) x := ⟨h, rfl⟩

variable {p} {i j : p.Pin} {x y : Hy p.Index}

theorem _root_.OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.Reads.pin_mem (h : Reads i x) :
    Ev (x ∈ p.nodes) := h.choose

theorem _root_.OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.Reads.ev_pin_eq (h : Reads i x) (g : Reads j y) :
    Ev (x = y ↔ i = j) := by
  by_cases hij : i = j
  · exact ((Quotient.exact <| h.choose_spec.trans (hij.trans g.choose_spec.symm)) :
      Ev (x = y)).mono fun a => iff_of_true a hij
  · have : Ev (x ≠ y) := ev_not.mpr fun he => hij (h.eq g he)
    exact this.mono fun a => iff_of_false a hij

variable (p)

theorem compactModel : CompactModel (Set.univ : Set p.Pin) (↑p.nodes) where
  sound h := ⟨_, trivial, p.reads_pin h⟩
  complete {i} _ := by
    obtain ⟨x, h⟩ := exists_reads i
    exact ⟨x, h.pin_mem, h⟩

theorem compact : CompactZ (Set.univ : Set p.Pin) :=
  ⟨_, p.compactModel⟩
/-! ## Counting measure -/

@[expose] def rule : Hy (Rule p.Index) := ⟨_, p.nodes, id, fun _ => 1⟩

theorem valid : Rule.Valid (Set.univ : Set p.Pin) p.rule where
  signed := by filter_upwards; exact fun _ => Or.inl fun _ _ => zero_le_one
  nodes h := p.compactModel.sound (by simp only [rule, Rule.set, Set.image_id] at h; exact h)
  mass := by simpa [Rule.mass, rule] using p.small

@[expose] def pinZ : MeasureZ p.Pin := MeasureZ.ofRule Set.univ p.rule

@[simp] theorem pinZ_set : p.pinZ.set = Set.univ := rfl

section
variable [GenericTheory]

instance : p.pinZ.Finite := p.valid.finite p.compact

theorem samples : Samples p.pinZ p.rule := p.valid.samples

variable {p} {B S : Type} [AddCommGroup B] [Module K B] [Prices B] [Arcs B] [Cart B]
  [Reps B S] [AddCommGroup S] [Module ℝ S] [RepsCart B S]

theorem reads_sum {f : p.Pin → B} {g : Hy (p.Index → S)} (hf : Models f g) :
    Reads (integralZ p.pinZ f) (p.nodes.sum g) := by
  simpa only [rule, Rule.eval, one_smul, id_eq] using p.samples.reads hf

end

/-! ## Vectors -/

structure V where
  val : p.Pin → KC
  lifts : Lifts val

variable {p}
namespace V
instance : CoeFun p.V (fun _ => p.Pin → KC) := ⟨val⟩

@[ext] theorem ext {u v : p.V} (h : ∀ i, u i = v i) : u = v := by
  cases u
  cases v
  exact V.mk.injEq .. |>.mpr (funext h)

instance : Reps p.V (p.Index → ℂ) where
  Reads u x := Models u x
  exists_reads u := u.lifts
  unique h g := ext fun _ => h.uniq g trivial
  congr h g := by
    intro i _ z hz
    exact (h trivial hz).congr (g.mono fun e => congrFun e z)

variable {u : p.V} {x : Hy (p.Index → ℂ)}

@[zread] theorem _root_.OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.Reads.pin_apply (h : Reads u x)
    {z : Hy p.Index} (hi : Reads i z) : Reads (u i) (x z) :=
  h trivial hi

@[zread] theorem reads_mk {f : p.Pin → KC} (hf : Lifts f)
    (h : Models f x) : Reads (V.mk f hf) x := h

@[no_expose] instance : AddCommGroup p.V :=
  letI : Add p.V := ⟨fun u v => ⟨_, u.lifts.add v.lifts⟩⟩
  letI : Neg p.V := ⟨fun u => ⟨_, u.lifts.neg⟩⟩
  letI : Zero p.V := ⟨⟨fun _ => 0, by zread⟩⟩
  {
    sub u v := ⟨_, u.lifts.sub v.lifts⟩
    sub_eq_add_neg u v := ext fun i => sub_eq_add_neg (u i) (v i)
    nsmul := nsmulRec
    zsmul := zsmulRec
    add_assoc u v w := ext fun i => add_assoc (u i) (v i) (w i)
    zero_add u := ext fun i => zero_add (u i)
    add_zero u := ext fun i => add_zero (u i)
    neg_add_cancel u := ext fun i => neg_add_cancel (u i)
    add_comm u v := ext fun i => add_comm (u i) (v i)
  }

variable (u v : p.V) (i : p.Pin)

@[no_expose] instance : Module KC p.V where
  smul z w := ⟨_, (LiftsOn.const z).mul w.lifts⟩
  mul_smul x y u := ext fun i => mul_assoc x y (u i)
  one_smul u := ext fun i => one_mul (u i)
  smul_zero z := ext fun _ => mul_zero z
  smul_add z u v := ext fun i => mul_add z (u i) (v i)
  add_smul x y u := ext fun i => add_mul x y (u i)
  zero_smul u := ext fun i => zero_mul (u i)

@[no_expose] instance : Module K p.V := Module.compHom p.V (algebraMap K KC)

-- Concrete shortcuts to keep instance-synthesis costs down for vectors.

@[reducible] instance : Zero p.V := by infer_instance
@[reducible] instance : Add p.V := by infer_instance
@[reducible] instance : Neg p.V := by infer_instance
@[reducible] instance : Sub p.V := by infer_instance
@[reducible] instance : SMul KC p.V := by infer_instance
@[reducible] instance : SMul K p.V := by infer_instance

@[simp] theorem zero_apply : (0 : p.V) i = 0 := by rfl
@[simp] theorem add_apply : (u + v) i = u i + v i := by rfl
@[simp] theorem neg_apply : (-u) i = -u i := by rfl
@[simp] theorem sub_apply : (u - v) i = u i - v i := by rfl
@[simp] theorem smul_apply (z : KC) : (z • u) i = z * u i := by rfl

theorem ksmul (a : K) : a • u = (a : KC) • u := by rfl
@[simp] theorem ksmul_apply (a : K) : (a • u) i = (a : KC) * u i := by rfl

instance : IsScalarTower K KC p.V where
  smul_assoc a z u := by rw [KC.smul_def, ksmul, mul_smul]
def select : p.V →ₗ[KC] KC where
  toFun x := x i
  map_add' _ _ := add_apply ..
  map_smul' _ _ := smul_apply ..

theorem select_apply : select i u = u i := by rfl

@[simp] theorem sum_apply {ι : Type*} (s : Finset ι) (f : ι → p.V) :
    (∑ j ∈ s, f j) i = ∑ j ∈ s, f j i :=
  map_sum (select i) f s

instance : RepsGroup p.V (p.Index → ℂ) where
  zero := by intro _ _ _ _; exact Reads.zero
  add h g := by intro _ _ _ hi; exact (h.pin_apply hi).add (g.pin_apply hi)
  neg h := by intro _ _ _ hi; exact (h.pin_apply hi).neg

instance : RepsSMul KC ℂ p.V (p.Index → ℂ) where
  smul h g := by intro _ _ _ hi; exact h.mul (g.pin_apply hi)
instance : RepsSMul K ℝ p.V (p.Index → ℂ) where
  smul h g := by intro _ _ _ hi; exact h.ofK.mul (g.pin_apply hi)

end V

/-! ## Vector expressions -/
open scoped Classical

/-- Bundle a vector expression. -/
def vec (p : Pins) (f : p.Pin → KC) : p.V :=
  if h : Lifts f then ⟨f, h⟩ else 0

theorem vec_val {f : p.Pin → KC} (hf : Lifts f) : (p.vec f).val = f := by
  unfold vec
  rw [dite_eq_left hf]

theorem vec_apply {f : p.Pin → KC} (hf : Lifts f) (i) : p.vec f i = f i :=
  congrFun (vec_val hf) i

@[zread] theorem reads_vec {f : p.Pin → KC} {g : Hy (p.Index → ℂ)}
    (h : Models f g) : Reads (p.vec f) g := by
  change Models (p.vec f) _
  rwa [vec_val ⟨g, h⟩]

def diag (p : Pins) (u v : p.V) : p.V := ⟨_, u.lifts.mul v.lifts⟩

def bar (p : Pins) (u : p.V) : p.V := ⟨_, u.lifts.conj⟩

@[simp] theorem diag_apply (u v : p.V) (i) : p.diag u v i = u i * v i := by rfl
@[simp] theorem bar_apply (u : p.V) (i) : p.bar u i = conj (u i) := by rfl

section
variable {u v : p.V} {x y : Hy (p.Index → ℂ)}

@[zread] theorem reads_diag (hu : Reads u x) (hv : Reads v y) :
    Reads (p.diag u v) (x * y) := by
  intro _ _ _ hi
  exact (hu.pin_apply hi).mul (hv.pin_apply hi)

@[zread] theorem reads_bar (hu : Reads u x) : Reads (p.bar u) (fun i => conj (x i)) := by
  intro _ _ _ hi
  exact (hu.pin_apply hi).conj
end

def e (p : Pins) (i : p.Pin) : p.V := p.vec fun j => if j = i then 1 else 0

private theorem model_unit (h : Reads i x) :
    Models (fun j => if j = i then (1 : KC) else 0)
      (fun z => if z = x then 1 else 0) := by
  intro j _ z hz
  dsimp only
  split
  · exact Reads.one.congr ((hz.ev_pin_eq h).mono fun hiff => (ite_eq_left (hiff.mpr ‹_›)).symm)
  · exact Reads.zero.congr ((hz.ev_pin_eq h).mono fun hiff => (ite_eq_right (mt hiff.mp ‹_›)).symm)

@[zread] theorem reads_e (h : Reads i x) :
    Reads (p.e i) (fun z => if z = x then 1 else 0) :=
  reads_vec (model_unit h)

@[simp] theorem e_apply (i j : p.Pin) : p.e i j = if j = i then 1 else 0 := by
  obtain ⟨_, h⟩ := exists_reads i
  exact vec_apply ⟨_, model_unit h⟩ j

/-! ## Finite side -/
section
variable (p) [UIdx]

abbrev Room := EuclideanSpace ℂ ↥p.nodes

@[expose] def cut (x : p.Index → ℂ) : p.Room := WithLp.toLp _ fun j => x j.val

def extend (x : p.Room) (j : p.Index) : ℂ := if h : j ∈ p.nodes then x ⟨j, h⟩ else 0

theorem extend_mem (x : p.Room) {j : p.Index} (hj : j ∈ p.nodes) :
    p.extend x j = x ⟨j, hj⟩ := dite_eq_left hj

@[simp] theorem cut_extend (x : p.Room) : p.cut (p.extend x) = x :=
  WithLp.ofLp_injective _ (funext fun j => p.extend_mem _ j.2)

theorem norm_le_cut (x : p.Index → ℂ) {j : p.Index} (hj : j ∈ p.nodes) :
    ‖x j‖ ≤ ‖p.cut x‖ :=
  PiLp.norm_apply_le (p.cut x) ⟨j, hj⟩

theorem cut_inner (x y : p.Index → ℂ) :
    inner ℂ (p.cut x) (p.cut y) = ∑ j ∈ p.nodes, conj (x j) * y j := by
  rw [PiLp.inner_apply, ← Finset.sum_coe_sort p.nodes]
  refine Finset.sum_congr rfl fun j _ => ?_
  exact mul_comm (y j) (conj (x j))
end

/-! ## Hermitian product, algebraic rules -/

theorem pinZ_mul (z : KC) (f : p.Pin → KC) :
    ∫ᶻ i, z * f i ∂p.pinZ = z * integralZ p.pinZ f :=
  (map_integralZ p.pinZ f (LinearMap.mulLeft K z)).symm

theorem conj_pinZ (f : p.Pin → KC) :
    conj (integralZ p.pinZ f) = ∫ᶻ i, conj (f i) ∂p.pinZ := by
  let T : KC →ₗ[K] KC := {
    toFun := conj
    map_add' := map_add _
    map_smul' := by
      intro a x
      simp only [KC.smul_def, map_mul, KC.conj_ofK, RingHom.id_apply] }
  exact map_integralZ _ f T

namespace V
variable (u v w : p.V)

def ip : KC := ∫ᶻ i, conj (u i) * v i ∂p.pinZ

theorem ip_def : u.ip v = ∫ᶻ i, conj (u i) * v i ∂p.pinZ := by rfl

@[simp] theorem conj_ip : conj (u.ip v) = v.ip u := by
  simp only [ip, conj_pinZ, map_mul, starRingEnd_self_apply]
  exact integralZ_congr fun i _ => mul_comm _ _

theorem ip_re : (u.ip v).re = (v.ip u).re := by rw [← conj_ip v, KC.conj_re]

theorem add_ip : (u + v).ip w = u.ip w + v.ip w := by
  simp only [ip, add_apply, map_add, add_mul, integralZ_add]

theorem smul_ip (z : KC) : (z • u).ip v = conj z * u.ip v := by
  simp only [ip, smul_apply, map_mul, mul_assoc, pinZ_mul]

theorem ip_add : u.ip (v + w) = u.ip v + u.ip w := by
  rw [← conj_ip, add_ip, map_add, conj_ip, conj_ip]

theorem ip_smul (z : KC) : u.ip (z • v) = z * u.ip v := by
  rw [← conj_ip, smul_ip, map_mul, starRingEnd_self_apply, conj_ip]

theorem ip_ksmul (a : K) : u.ip (a • v) = a * u.ip v := by rw [ksmul, ip_smul]
theorem ksmul_ip (a : K) : (a • u).ip v = a * u.ip v := by rw [ksmul, smul_ip, KC.conj_ofK]

def ipRight : p.V →ₗ[KC] KC := ⟨⟨_, u.ip_add⟩, fun z v => u.ip_smul v z⟩

theorem ipRight_apply : u.ipRight v = u.ip v := by rfl

@[simp] theorem ip_zero : u.ip 0 = 0 := map_zero u.ipRight
@[simp] theorem zero_ip : (0 : p.V).ip u = 0 := by rw [← conj_ip, ip_zero, map_zero]

@[simp] theorem ip_neg : u.ip (-v) = -u.ip v := map_neg u.ipRight v
@[simp] theorem neg_ip : (-u).ip v = -u.ip v := by rw [← conj_ip, ip_neg, map_neg, conj_ip]

theorem ip_sub : u.ip (v - w) = u.ip v - u.ip w := map_sub u.ipRight v w
theorem sub_ip : (u - v).ip w = u.ip w - v.ip w := by
  rw [← conj_ip, ip_sub, map_sub, conj_ip, conj_ip]

variable {ι : Type*} (s : Finset ι) (f : ι → p.V)
theorem ip_sum : u.ip (∑ i ∈ s, f i) = ∑ i ∈ s, u.ip (f i) := map_sum u.ipRight f s

theorem sum_ip : (∑ i ∈ s, f i).ip u = ∑ i ∈ s, (f i).ip u := by
  rw [← conj_ip, ip_sum, map_sum]
  simp only [conj_ip]

def size : K := K.sqrt (u.ip u).re

theorem size_def : u.size = K.sqrt (u.ip u).re := by rfl
theorem size_nonneg : 0 ≤ u.size := K.sqrt_nonneg _

/-! ## Calculation via finite sums -/
variable [GenericTheory]

section
variable {u v} {x y : Hy (p.Index → ℂ)}

theorem _root_.OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.Reads.ip_sum (hu : Reads u x) (hv : Reads v y) :
    Reads (u.ip v) (∑ j ∈ p.nodes, conj (x j) * y j) :=
  reads_sum (by zread [hu, hv])

@[zread] theorem _root_.OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.Reads.ip (hu : Reads u x) (hv : Reads v y) :
    Reads (u.ip v) (inner ℂ (p.cut x) (p.cut y)) := by
  simp only [cut_inner]
  exact hu.ip_sum hv

@[zread] theorem _root_.OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.Reads.pin_size (hu : Reads u x) :
    Reads u.size ‖p.cut x‖ := by
  exact (hu.ip hu).re.sqrt.congr <| .of_forall <|
    (congrArg Real.sqrt (inner_self_eq_norm_sq (𝕜 := ℂ) _)).trans
      (Real.sqrt_sq (norm_nonneg _))
end
theorem ip_self : u.ip u = (u.size : KC) ^ 2 := by
  have h := Reads.rep u
  exact (h.ip h).eq (h.pin_size.ofK.pow _) (.of_forall (inner_self_eq_norm_sq_to_K _))

theorem sq_size : u.size ^ 2 = (u.ip u).re := by rw [ip_self, ← KC.ofK_pow, KC.ofK_re]
theorem ip_self_nonneg : 0 ≤ (u.ip u).re := by rw [← sq_size]; exact sq_nonneg _

theorem cs : (u.ip v).abs ≤ u.size * v.size := by
  have h := Reads.rep u
  have g := Reads.rep v
  exact (h.ip g).norm.le (h.pin_size.mul g.pin_size) (.of_forall (norm_inner_le_norm ..))

theorem size_add_le : (u + v).size ≤ u.size + v.size := by
  have h := Reads.rep u
  have g := Reads.rep v
  exact (h.add g).pin_size.le (h.pin_size.add g.pin_size)
    (.of_forall (norm_add_le (p.cut _) (p.cut _)))

omit [GenericTheory] in
@[simp] theorem size_zero : (0 : p.V).size = 0 := by
  rw [size, zero_ip, KC.zero_re, K.sqrt_zero]

omit [GenericTheory] in
@[simp] theorem size_neg : (-u).size = u.size := by
  rw [size, neg_ip, ip_neg, neg_neg, size]

theorem size_sub_le : (u - v).size ≤ u.size + v.size := by
  simpa only [sub_eq_add_neg, size_neg] using u.size_add_le (-v)

@[simp] theorem size_smul (z : KC) : (z • u).size = z.abs * u.size := by
  have h := Reads.rep z
  have g := Reads.rep u
  exact (h.smul g).pin_size.eq (h.norm.mul g.pin_size)
    (.of_forall (norm_smul (rep z) (p.cut _)))

@[simp] theorem size_ksmul (a : K) : (a • u).size = |a| * u.size := by
  rw [ksmul, size_smul, KC.abs_ofK]

theorem abs_le (i) : (u i).abs ≤ u.size := by
  have h := Reads.rep u
  have g := Reads.rep i
  exact (h.pin_apply g).norm.le h.pin_size (g.pin_mem.mono (p.norm_le_cut _))

@[simp] theorem size_eq_zero : u.size = 0 ↔ u = 0 := by
  refine ⟨fun h => ext fun i => ?_, fun h => h ▸ size_zero⟩
  rw [zero_apply, ← KC.abs_eq_zero]
  exact le_antisymm ((u.abs_le i).trans h.le) (KC.abs_nonneg _)

@[simp] theorem size_pos : 0 < u.size ↔ u ≠ 0 := by
  rw [lt_iff_le_and_ne', ne_eq, size_eq_zero, and_iff_right u.size_nonneg]
@[simp] theorem ip_self_eq_zero : u.ip u = 0 ↔ u = 0 := by
  rw [ip_self, sq_eq_zero_iff, KC.ofK_eq_zero, size_eq_zero]

@[simp] theorem e_ip (i) : (p.e i).ip u = u i := by
  obtain ⟨x, h⟩ := exists_reads u
  obtain ⟨j, hj⟩ := exists_reads i
  apply ((reads_e hj).ip_sum h).eq (h.pin_apply hj)
  filter_upwards [hj.pin_mem] with _ hm
  rw [Finset.sum_eq_single_of_mem _ hm]
  · rw [ite_eq_left rfl, map_one, one_mul]
  · intro k _ hk
    rw [ite_eq_right hk, map_zero, zero_mul]

@[simp] theorem ip_e (i) : u.ip (p.e i) = conj (u i) := by rw [← conj_ip, e_ip]

@[simp] theorem size_e (i) : (p.e i).size = 1 := by
  rw [size, e_ip, e_apply, ite_eq_left rfl, KC.one_re, K.sqrt_one]

theorem ext_ip {u v : p.V} (h : ∀ w : p.V, w.ip u = w.ip v) : u = v := by
  ext i : 1
  rw [← e_ip, ← e_ip, h]

theorem ext_ip' {u v : p.V} (h : ∀ w : p.V, u.ip w = v.ip w) : u = v :=
  ext_ip fun _ => by rw [← conj_ip, h, conj_ip]
end V

/-! ## Prices -/
namespace V
variable {a b : ℝ} {u v : p.V}

@[no_expose] instance : Prices p.V where
  price a u := Price a u.size
  mono := Price.mono
  close := Price.close

instance : PriceFinite p.V where
  exists_price u := exists_price u.size

@[simp] theorem price_size_iff : Price a u.size ↔ Price a u := by rfl

@[zprice_rule size] theorem valZ_size (u : p.V) : valZ u.size = valZ u :=
  le_antisymm (valZ_le_valZ.mpr fun _ => id) (valZ_le_valZ.mpr fun _ => id)

theorem _root_.OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.Price.size (h : Price a u) : Price a u.size :=
  price_size_iff.mpr h

variable [GenericTheory]

instance : PriceGroup p.V where
  zero := price_size_iff.mp (by rw [size_zero]; exact .zero)
  add h g := (h.size.add g.size).of_le (size_nonneg _) (size_add_le ..)
  neg h := price_size_iff.mp (by rw [size_neg]; exact h.size)
  sep h := (size_eq_zero _).mp (zero_of_price h)

instance : PriceSMul KC p.V where
  smul h g := price_size_iff.mp (by rw [size_smul]; exact h.norm.mul g.size)
instance : PriceSMul K p.V where
  smul h g := by rw [ksmul]; exact h.ofK.smul g

theorem _root_.OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.Price.ip (h : Price a u) (g : Price b v) :
    Price (a + b) (u.ip v) :=
  price_norm_iff.mp ((h.size.mul g.size).of_le (KC.abs_nonneg _) (u.cs v))

theorem _root_.OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.Price.pin_apply (h : Price a u) (i) : Price a (u i) :=
  price_norm_iff.mp (h.size.of_le (KC.abs_nonneg _) (u.abs_le i))

@[zprice_rule ip] theorem ip_valZ (u v : p.V) : valZ u + valZ v ≤ valZ (u.ip v) :=
  sum_le_valZ.mpr fun _ _ => Price.ip

@[zprice_rule val] theorem at_valZ (u : p.V) (i) : valZ u ≤ valZ (u i) :=
  valZ_le_valZ.mpr fun _ h => h.pin_apply i

@[zprice_rule e] theorem valZ_e (i) : valZ (p.e i) = 0 := by
  rw [← valZ_size, size_e, valZ_one]
end V
/-! ## Compactness -/

theorem exists_reads_vec_of_each {x : Hy (p.Index → ℂ)}
    (hx : ∀ i : p.Pin, ∃ z : KC, Reads z (x (rep i))) :
    ∃ u : p.V, Reads u x := by
  choose f hf using hx
  exact ⟨_, reads_vec fun i _ _ hi =>
    (hf i).congr (((Reads.rep i).ev_pin_eq hi).mono fun ha => congrArg x (ha.mpr rfl))⟩

theorem exists_reads_vec {x : Hy (p.Index → ℂ)} (hx : Moderate ‖p.cut x‖) :
    ∃ u : p.V, Reads u x := by
  apply exists_reads_vec_of_each
  intro i
  have le : Ev (‖x (rep i)‖ ≤ |‖p.cut x‖|) :=
    (Reads.rep i).pin_mem.mono fun h => (p.norm_le_cut _ h).trans (le_abs_self _)
  have h : Moderate (x (rep i)).re := hx.of_bound (.of_abs_le
    (le.mono fun l => (Complex.abs_re_le_norm _).trans l))
  have g : Moderate (x (rep i)).im := hx.of_bound (.of_abs_le
    (le.mono fun l => (Complex.abs_im_le_norm _).trans l))
  exact ⟨_, h.reads.mk g.reads⟩

section
variable [GenericTheory]

theorem sphere_model : CompactModel {u : p.V | u.size = 1} {x | ‖p.cut x‖ = 1} where
  sound {x} hx := by
    change Ev (‖p.cut x‖ = 1) at hx
    obtain ⟨u, h⟩ := exists_reads_vec ((Moderate.const 1).congr (hx.mono Eq.symm))
    exact ⟨u, h.pin_size.eq .one hx, h⟩
  complete {u} hu := by
    obtain ⟨x, h⟩ := exists_reads u
    have hs : Reads (1 : K) ‖p.cut x‖ := (show u.size = 1 from hu) ▸ h.pin_size
    have hr := (hs.inv one_ne_zero).smul h
    rw [inv_one, one_smul] at hr
    refine ⟨_, (Reads.zero.ev_lt hs zero_lt_one).mono fun hpos => ?_, hr⟩
    change ‖‖p.cut x‖⁻¹ • p.cut x‖ = 1
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hpos), inv_mul_cancel₀ hpos.ne']

theorem compact_sphere : CompactZ {u : p.V | u.size = 1} := ⟨_, sphere_model⟩

open Filter in
-- Same diagonal argument as for scalars in Price.
instance : PriceComplete p.V where
  complete {f} h := by
    choose N hN using h
    let m (n : ℕ) := N (n + 1)
    let y (n : ℕ) : Hy (p.Index → ℂ) := rep (f (m n))
    have hy (n : ℕ) : Reads (f (m n)) (y n) := .rep _
    have step (k : ℕ) (j : ℕ) (hj : m k ≤ j) : Price (k + 1) (f (m k) - f j) :=
      hN _ _ le_rfl _ hj
    obtain ⟨x, hx⟩ := sat (fun k x => |‖p.cut (y k - x)‖| < stepR k) (by
      intro n
      let j := (Finset.Iic n).sup m
      have : Ev (∀ k ≤ n, |‖p.cut (y k - rep (f j))‖| < stepR k) := by
        refine (eventually_all_finite (Set.finite_Iic n)).mpr fun k hk => ?_
        exact ((hy k).sub (.rep _)).pin_size.price_raw_iff.mp
          (step k j (Finset.le_sup (Finset.mem_Iic.mpr hk))).size _ (lt_add_one _)
      exact this.mono fun e => ⟨_, e⟩)
    obtain ⟨z, hz⟩ := exists_reads_vec (moderate_iff.mpr ⟨_, (hx 0).mono le_of_lt⟩)
    have ha := (hy 0).sub hz
    simp only [sub_sub_cancel] at ha
    refine ⟨f (m 0) - z, fun r => ?_⟩
    obtain ⟨n, hn⟩ := exists_nat_gt r
    filter_upwards [eventually_ge_atTop (m n)] with j hj
    refine ((step n j hj).mono (hn.trans (lt_add_one _)).le).sub_symm.sub_trans ?_
    exact V.price_size_iff.mp ((Price.of_mon
      (((hy n).sub ha).pin_size.abs.le (.mon _) ((hx n).mono le_of_lt))).mono hn.le)
end

/-! ## Finite columns -/
open scoped Matrix

section
variable {ι κ : Type}

@[expose] def row (p : Pins) (w : ι → p.V) (u : p.V) (i : ι) : KC :=
  (w i).ip u

@[expose] def gram (p : Pins) (w : ι → p.V) (v : κ → p.V) : Matrix ι κ KC :=
  Matrix.of fun i j => (w i).ip (v j)

theorem gram_conjTranspose (w : ι → p.V) (v : κ → p.V) :
    (p.gram w v)ᴴ = p.gram v w := Matrix.ext fun _ _ => V.conj_ip ..

theorem row_add (w : ι → p.V) (u v) :
    p.row w (u + v) = p.row w u + p.row w v := funext fun _ => V.ip_add ..

theorem row_sub (w : ι → p.V) (u v) :
    p.row w (u - v) = p.row w u - p.row w v := funext fun _ => V.ip_sub ..

theorem row_smul (w : ι → p.V) (u) (z : KC) :
    p.row w (z • u) = z • p.row w u := funext fun _ => V.ip_smul ..

@[zread] theorem reads_row [GenericTheory] {w : ι → p.V} {u : p.V}
    {x : Hy (ι → p.Index → ℂ)} {y : Hy (p.Index → ℂ)}
    (h : Reads w x) (g : Reads u y) :
    Reads (p.row w u) (fun i => inner ℂ (p.cut (x i)) (p.cut y)) :=
  fun i => (h.apply i).ip g

variable [Fintype ι]

def frame (p : Pins) (w : ι → p.V) (c : ι → KC) : p.V :=
  ∑ i, c i • w i

@[zread] theorem reads_frame {w : ι → p.V} {c : ι → KC}
    {x : Hy (ι → p.Index → ℂ)} {z : Hy (ι → ℂ)}
    (h : Reads w x) (g : Reads c z) :
    Reads (p.frame w c) (∑ i, z i • x i) :=
  Reads.sum fun i _ => (g.apply i).smul (h.apply i)

variable (w v : ι → p.V) (c d : ι → KC)

theorem frame_def : p.frame w c = ∑ i, c i • w i := by rfl

theorem add_frame : p.frame (w + v) c = p.frame w c + p.frame v c := by
  simp only [frame, Pi.add_apply, smul_add, Finset.sum_add_distrib]

theorem frame_add : p.frame w (c + d) = p.frame w c + p.frame w d := by
  simp only [frame, Pi.add_apply, add_smul, Finset.sum_add_distrib]

theorem frame_sub : p.frame w (c - d) = p.frame w c - p.frame w d := by
  simp only [frame, Pi.sub_apply, sub_smul, Finset.sum_sub_distrib]

theorem frame_smul (z : KC) : p.frame w (z • c) = z • p.frame w c := by
  simp only [frame, Pi.smul_apply, smul_eq_mul, mul_smul, Finset.smul_sum]

@[simp] theorem frame_zero : p.frame w 0 = 0 := by simp [frame]

@[simp] theorem frame_single [DecidableEq ι] (i : ι) (z : KC) :
    p.frame w (Pi.single i z) = z • w i := by
  rw [frame, Finset.sum_eq_single_of_mem _ (Finset.mem_univ i), Pi.single_eq_same]
  exact fun _ _ h => by rw [Pi.single_eq_of_ne h, zero_smul]

theorem frame_ip (u : p.V) : (p.frame w c).ip u = star c ⬝ᵥ p.row w u := by
  simp only [frame, V.sum_ip, V.smul_ip]
  rfl

theorem ip_frame (u : p.V) : u.ip (p.frame w c) = star (p.row w u) ⬝ᵥ c := by
  simp only [frame, V.ip_sum, V.ip_smul, dotProduct, Pi.star_apply, row, KC.star_def, V.conj_ip]
  exact Finset.sum_congr rfl fun _ _ => mul_comm ..

theorem row_frame (f : κ → p.V) :
    p.row f (p.frame w c) = p.gram f w *ᵥ c := by
  funext j
  simp only [row, frame, V.ip_sum, V.ip_smul]
  exact Finset.sum_congr rfl fun _ _ => mul_comm ..

/-- Change of columns. -/
@[expose] def mix (p : Pins) (w : ι → p.V) (M : Matrix ι κ KC) (j : κ) :=
  p.frame w (fun i => M i j)

theorem row_mix (M : Matrix ι κ KC) (u : p.V) :
    p.row (p.mix w M) u = Mᴴ *ᵥ p.row w u :=
  funext fun _ => frame_ip ..

theorem frame_mix [Fintype κ] (M : Matrix ι κ KC) (x) :
    p.frame (p.mix w M) x = p.frame w (M *ᵥ x) := by
  simp only [frame, mix, Finset.smul_sum, ← mul_smul, Matrix.mulVec, dotProduct, Finset.sum_smul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by rw [mul_comm]
end

section
variable [GenericTheory] {ι κ : Type} (w : ι → p.V)

@[zprice_rule row] theorem row_valZ (u : p.V) :
    valZ w + valZ u ≤ valZ (p.row w u) :=
  sum_le_valZ.mpr fun _ _ h g i => (h.apply i).ip g

@[zprice_rule gram] theorem gram_valZ (v : κ → p.V) :
    valZ w + valZ v ≤ valZ (p.gram w v) :=
  sum_le_valZ.mpr fun _ _ h g i j => (h.apply i).ip (g.apply j)

variable [Fintype ι]

theorem _root_.OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.Price.frame {w : ι → p.V} {c : ι → KC} {a b : ℝ}
    (h : Price a w) (g : Price b c) : Price (a + b) (p.frame w c) := by
  rw [frame_def, add_comm]
  exact .sum fun i _ => (g.apply i).smul (h.apply i)

@[zprice_rule frame] theorem frame_valZ (c : ι → KC) :
    valZ w + valZ c ≤ valZ (p.frame w c) :=
  sum_le_valZ.mpr fun _ _ => Price.frame

@[zprice_rule mix] theorem mix_valZ (M : Matrix ι κ KC) :
    valZ w + valZ M ≤ valZ (p.mix w M) :=
  sum_le_valZ.mpr fun _ _ h g j => h.frame (fun i => g i j)

end
end Pins

/-! ## Adjoint pairs -/

open Pins

structure CoOp {p q : Pins} (A : p.V → q.V) (B : q.V → p.V) : Prop where
  lifts : Lifts A
  lifts_symm : Lifts B
  ip (u v) : (A u).ip v = u.ip (B v)

abbrev Herm {p : Pins} (A : p.V → p.V) := CoOp A A

namespace CoOp

variable {p q r : Pins} {A A' : p.V → q.V} {B B' : q.V → p.V}

theorem symm (h : CoOp A B) : CoOp B A where
  lifts := h.lifts_symm
  lifts_symm := h.lifts
  ip u v := by rw [← V.conj_ip, ← h.ip, V.conj_ip]

theorem comp {C : r.V → p.V} {D : p.V → r.V} (h : CoOp A B) (g : CoOp C D) :
    CoOp (fun u => A (C u)) (fun v => D (B v)) where
  lifts := by zread [h.lifts, g.lifts]
  lifts_symm := by zread [g.lifts_symm, h.lifts_symm]
  ip u v := (h.ip _ _).trans (g.ip _ _)

theorem id (p : Pins) : Herm (fun u : p.V => u) :=
  ⟨by zread, by zread, fun _ _ => rfl⟩

theorem zero (p q : Pins) : CoOp (fun _ : p.V => (0 : q.V)) (fun _ => 0) where
  lifts := .const _
  lifts_symm := .const _
  ip _ _ := by simp

theorem add (h : CoOp A B) (g : CoOp A' B') :
    CoOp (fun u => A u + A' u) (fun v => B v + B' v) where
  lifts := h.lifts.add g.lifts
  lifts_symm := h.lifts_symm.add g.lifts_symm
  ip u v := by rw [V.add_ip, h.ip, g.ip, V.ip_add]

theorem sub (h : CoOp A B) (g : CoOp A' B') :
    CoOp (fun u => A u - A' u) (fun v => B v - B' v) where
  lifts := h.lifts.sub g.lifts
  lifts_symm := h.lifts_symm.sub g.lifts_symm
  ip u v := by rw [V.sub_ip, h.ip, g.ip, V.ip_sub]

theorem neg (h : CoOp A B) : CoOp (fun u => -A u) (fun v => -B v) where
  lifts := h.lifts.neg
  lifts_symm := h.lifts_symm.neg
  ip u v := by rw [V.neg_ip, V.ip_neg, h.ip]

theorem smul (h : CoOp A B) (z : KC) :
    CoOp (fun u => z • A u) (fun v => conj z • B v) where
  lifts := (LiftsOn.const z).smul h.lifts
  lifts_symm := (LiftsOn.const _).smul h.lifts_symm
  ip u v := by rw [V.smul_ip, V.ip_smul, h.ip]

theorem ksmul (h : CoOp A B) (a : K) :
    CoOp (fun u => a • A u) (fun v => a • B v) where
  lifts := (LiftsOn.const a).smul h.lifts
  lifts_symm := (LiftsOn.const a).smul h.lifts_symm
  ip u v := by rw [V.ksmul_ip, V.ip_ksmul, h.ip]

theorem diag (u : p.V) : CoOp (p.diag u) (p.diag (p.bar u)) where
  lifts := by zread
  lifts_symm := by zread
  ip x y := by
    rw [V.ip_def, V.ip_def]
    refine integralZ_congr fun i _ => ?_
    rw [diag_apply, diag_apply, bar_apply, map_mul, mul_comm (conj (u i)), mul_assoc]

theorem diag_herm {u : p.V} (hu : ∀ i, conj (u i) = u i) : Herm (p.diag u) := by
  have h : p.bar u = u := V.ext fun i => (bar_apply _ _).trans (hu i)
  simpa only [h] using diag u

variable [GenericTheory]

theorem unique (h : CoOp A B) (g : CoOp A B') : B = B' :=
  funext fun _ => V.ext_ip fun _ => (h.ip ..).symm.trans (g.ip ..)

theorem map_add (h : CoOp A B) (u v) : A (u + v) = A u + A v :=
  V.ext_ip' fun _ => by rw [h.ip, V.add_ip, V.add_ip, h.ip, h.ip]

theorem map_smul (h : CoOp A B) (z : KC) (u) : A (z • u) = z • A u :=
  V.ext_ip' fun _ => by rw [h.ip, V.smul_ip, V.smul_ip, h.ip]

theorem map_ksmul (h : CoOp A B) (a : K) (u) : A (a • u) = a • A u := by
  rw [V.ksmul, h.map_smul, V.ksmul]

@[expose] def lin (h : CoOp A B) : p.V →ₗ[KC] q.V where
  toFun := A
  map_add' := h.map_add
  map_smul' := h.map_smul

theorem map_zero (h : CoOp A B) : A 0 = 0 := h.lin.map_zero
theorem map_neg (h : CoOp A B) (u) : A (-u) = -A u := h.lin.map_neg u
theorem map_sub (h : CoOp A B) (u v) : A (u - v) = A u - A v := h.lin.map_sub u v
theorem map_sum {ι : Type*} (h : CoOp A B) (s : Finset ι) (f : ι → p.V) :
    A (∑ i ∈ s, f i) = ∑ i ∈ s, A (f i) :=
  _root_.map_sum h.lin f s

theorem map_frame {ι : Type} [Fintype ι] (h : CoOp A B) (f : ι → p.V) (c) :
    A (p.frame f c) = q.frame (fun i => A (f i)) c := by
  rw [frame_def, h.map_sum, frame_def]
  exact Finset.sum_congr rfl fun i _ => h.map_smul ..

theorem outer (u : q.V) (v : p.V) :
    CoOp (fun x => v.ip x • u) (fun y => u.ip y • v) where
  lifts := by zread
  lifts_symm := by zread
  ip _ _ := by rw [V.smul_ip, V.conj_ip, V.ip_smul, mul_comm]

theorem frame_row {ι : Type} [Fintype ι] (u : ι → q.V) (v : ι → p.V) :
    CoOp (fun x => q.frame u (p.row v x)) (fun y => p.frame v (q.row u y)) where
  lifts := by zread
  lifts_symm := by zread
  ip _ _ := by rw [frame_ip, ip_frame]

/-- An adjointable map is determined by its columns. -/
theorem ext (h : CoOp A B) (g : CoOp A' B') (he : ∀ i, A (p.e i) = A' (p.e i)) :
    A = A' := by
  have : B = B' := funext fun _ => V.ext fun i => by
    rw [← V.e_ip, ← V.e_ip, ← h.ip, he, g.ip]
  subst B'
  exact h.symm.unique g.symm

theorem kernel (h : CoOp A B) (u : p.V) (j) :
    A u j = ∫ᶻ i, A (p.e i) j * u i ∂p.pinZ := by
  rw [← V.e_ip, ← h.symm.ip, V.ip_def]
  refine integralZ_congr fun i _ => ?_
  rw [← V.ip_e, h.symm.ip, V.e_ip]

end CoOp

/-! ## Liftable linear functionals

Hyperfinite dimensionality matters: we cannot simply use a basis expansion
for a linear functional (the coordinate units don't span!). But liftability
lets us maximize on the sphere.
-/

namespace Pins

variable [GenericTheory] {p : Pins}

theorem V.to_unit {u : p.V} (hu : u ≠ 0) : ∃ v : p.V, v.size = 1 ∧ u.size • v = u := by
  have h := u.size_pos.mpr hu
  refine ⟨_ , ?_, smul_inv_smul₀ h.ne' u⟩
  rw [V.size_ksmul, abs_of_pos (inv_pos.mpr h), inv_mul_cancel₀ h.ne']

theorem V.unit_induction {M : p.V → Prop} (zero : M 0)
    (step : ∀ v : p.V, v.size = 1 → ∀ a : K, 0 < a → M (a • v)) (u : p.V) : M u := by
  by_cases hu : u = 0
  · exact hu ▸ zero
  obtain ⟨v, h, e⟩ := V.to_unit hu
  exact e ▸ step v h _ (u.size_pos.mpr hu)

theorem V.pythagoras {u v : p.V} (h : u.ip v = 0) :
    (u + v).size ^ 2 = u.size ^ 2 + v.size ^ 2 := by
  rw [V.sq_size, V.add_ip, V.ip_add, V.ip_add, h, ← V.conj_ip u v, h,
    map_zero, add_zero, zero_add, KC.add_re, V.sq_size, V.sq_size]

theorem V.lt_full {u v : p.V} (h : u.ip v = 0) (hv : v ≠ 0) :
    u.size < (u + v).size := by
  rw [← sq_lt_sq₀ u.size_nonneg (V.size_nonneg _), V.pythagoras h]
  exact lt_add_of_pos_right _ (pow_pos (v.size_pos.mpr hv) _)

theorem dual_zero {f : p.V → K} (hl : Lifts f) (ha : IsLinearMap K f)
    (h : ∀ (i : p.Pin) (z : KC), f (z • p.e i) = 0) (x : p.V) : f x = 0 := by
  by_contra hfx
  obtain ⟨v, hv, _⟩ := V.to_unit (u := x) (fun e => hfx (e.symm ▸ ha.map_zero))
  obtain ⟨u, hu, hmax⟩ := compact_sphere.exists_isMaxOn (f := fun v => |f v|) ⟨v, hv⟩
    (by zread [hl])
  change u.size = 1 at hu
  have bound (w : p.V) : |f w| ≤ w.size * |f u| := by
    induction w using V.unit_induction with
    | zero => rw [ha.map_zero, V.size_zero, abs_zero, zero_mul]
    | step v hv a ha' =>
      rw [ha.map_smul, smul_eq_mul, abs_mul, V.size_ksmul, hv, mul_one]
      exact mul_le_mul_of_nonneg_left (hmax hv) (abs_nonneg _)
  have pos : 0 < |f u| :=
    pos_of_mul_pos_right ((abs_pos.mpr hfx).trans_le (bound x)) x.size_nonneg
  have hzero : u = 0 := by
    refine V.ext fun i => ?_
    rw [V.zero_apply]
    by_contra hi
    let y := u i • p.e i
    have hy : y ≠ 0 := fun he => hi (by
      simpa only [y, V.smul_apply, e_apply, ↓reduceIte, mul_one, V.zero_apply] using
        congrArg (fun v : p.V => v i) he)
    have ortho : (u - y).ip y = 0 := by
      unfold y
      rw [V.ip_smul, V.ip_e, V.sub_apply, V.smul_apply, e_apply, ite_eq_left rfl,
        mul_one, sub_self, map_zero, mul_zero]
    have bad := (bound _).trans_lt (mul_lt_mul_of_pos_right (V.lt_full ortho hy) pos)
    rw [sub_add_cancel, hu, one_mul, ha.map_sub, show f y = 0 from h _ _, sub_zero] at bad
    exact lt_irrefl _ bad
  exact (hu ▸ one_ne_zero) ((u.size_eq_zero).mpr hzero)

theorem dual_repr {f : p.V → K} (hl : Lifts f) (ha : IsLinearMap K f) :
    ∃ y : p.V, ∀ x, f x = (y.ip x).re := by
  let y : p.V :=
    ⟨fun i => KC.mk (f (p.e i)) (f (KC.I • p.e i)), by zread [hl]⟩
  refine ⟨y, fun x => sub_eq_zero.mp (dual_zero (f := fun x => f x - (y.ip x).re)
    (by zread [hl]) ⟨?_, ?_⟩ ?_ x)⟩
  · intro u v
    rw [ha.map_add, V.ip_add, KC.add_re, add_sub_add_comm]
  · intro a u
    rw [ha.map_smul, V.ip_ksmul, ← KC.smul_def, KC.smul_re, smul_sub, smul_eq_mul a (y.ip u).re]
  · intro i z
    have hz : z • p.e i = z.re • p.e i + z.im • (KC.I • p.e i) := by
      rw [V.ksmul, V.ksmul, ← mul_smul, ← add_smul, KC.re_add_im]
    rw [V.ip_smul, V.ip_e, KC.mul_re, KC.conj_re, KC.conj_im, mul_neg, sub_neg_eq_add, hz,
      ha.map_add, ha.map_smul, ha.map_smul]
    change _ - (_ * (KC.mk _ _).re + _ * (KC.mk _ _).im) = 0
    rw [KC.mk_re, KC.mk_im]
    exact sub_self _

theorem dual_repr_kc {f : p.V → KC} (hl : Lifts f) (ha : IsLinearMap KC f) :
    ∃ y : p.V, ∀ x, f x = y.ip x := by
  have h : IsLinearMap K (fun x => (f x).re) := by
    constructor
    · intro u v; rw [ha.map_add, KC.add_re]
    · intro a u
      rw [V.ksmul, ha.map_smul, smul_eq_mul, ← KC.smul_def, KC.smul_re, smul_eq_mul]
  obtain ⟨y, hy⟩ := dual_repr (by zread [hl]) h
  refine ⟨y, fun x => KC.ext (hy x) ?_⟩
  simpa only [ha.map_smul, V.ip_smul, smul_eq_mul, KC.mul_re,
    KC.I_re, KC.I_im, zero_mul, one_mul, zero_sub, neg_inj] using hy (KC.I • x)

end Pins

namespace CoOp
variable [GenericTheory] {p q : Pins} {A : p.V → q.V}

theorem exists_adjoint (hl : Lifts A) (ha : IsLinearMap KC A) :
    ∃ B, CoOp A B := by
  have aux (v : q.V) : IsLinearMap KC (fun x => v.ip (A x)) := {
    map_add _ _ := by rw [ha.map_add, V.ip_add]
    map_smul _ _ := by rw [ha.map_smul, V.ip_smul, smul_eq_mul]
  }
  refine ⟨fun v => p.vec (fun i => (A (p.e i)).ip v), hl, by zread [hl], fun u v => ?_⟩
  obtain ⟨y, hy⟩ := dual_repr_kc (by zread [hl]) (aux v)
  rw [← V.conj_ip, hy, V.conj_ip]
  congr 1
  ext i : 1
  rw [vec_apply (by zread [hl]), ← V.conj_ip, hy, V.conj_ip, V.e_ip]

theorem of_entries {B : q.V → p.V}
    (al : Lifts A) (ha : IsLinearMap KC A) (bl : Lifts B) (hb : IsLinearMap KC B)
    (h : ∀ i j, conj (A (p.e i) j) = B (q.e j) i) : CoOp A B := by
  obtain ⟨B', hA⟩ := exists_adjoint al ha
  obtain ⟨_, hB⟩ := exists_adjoint bl hb
  have : B' = B := hA.symm.ext hB fun _ => V.ext fun _ => by
    rw [← V.e_ip, ← hA.ip, V.ip_e, h]
  exact this ▸ hA

theorem of_columns {w : p.Pin → q.V} (h : Lifts w) :
    ∃ A B, CoOp A B ∧ ∀ i, A (p.e i) = w i := by
  let B (v : q.V) : p.V := ⟨fun i => (w i).ip v, by zread [h]⟩
  have bl : Lifts B := by unfold B; zread [h]
  have hb : IsLinearMap KC B := {
    map_add _ _ := V.ext fun i => V.ip_add (w i) _ _
    map_smul _ _ := V.ext fun i => V.ip_smul (w i) _ _
  }
  obtain ⟨A, hA⟩ := exists_adjoint bl hb
  exact ⟨_, _, hA.symm, fun _ => V.ext_ip' fun _ => by rw [hA.symm.ip, V.e_ip]⟩

end CoOp

/-! ## Building an operator from a kernel -/
namespace Pins
variable {p q : Pins}

/-- The action of a liftable kernel, row index first. -/
def matrix (q : Pins) {p : Pins} (k : q.Pin → p.Pin → KC) (u : p.V) : q.V :=
  q.vec fun j => ∫ᶻ i, k j i * u i ∂p.pinZ

variable [GenericTheory] {k : q.Pin → p.Pin → KC}

attribute [local zread] reads_sum

theorem matrix_apply (h : Lifts (fun t : q.Pin × p.Pin => k t.1 t.2)) (u j) :
    q.matrix k u j = ∫ᶻ i, k j i * u i ∂p.pinZ :=
  vec_apply (by zread [h]) j

theorem matrix_e (h : Lifts (fun t : q.Pin × p.Pin => k t.1 t.2)) (i j) :
    q.matrix k (p.e i) j = k j i := by
  let v : p.V := ⟨fun i => conj (k j i), by zread [h]⟩
  rw [matrix_apply h]
  have : _ = v.ip (p.e i) := integralZ_congr fun _ _ =>
    congrArg (· * _) (starRingEnd_self_apply _).symm
  rw [this, V.ip_e]
  exact starRingEnd_self_apply _

theorem matrix_exists (h : Lifts (fun t : q.Pin × p.Pin => k t.1 t.2)) :
    ∃ B, CoOp (q.matrix k) B := by
  let w (i : p.Pin) : q.V := ⟨fun j => k j i, by zread [h]⟩
  obtain ⟨A, B, hA, he⟩ := CoOp.of_columns (w := w) (by unfold w; zread [h])
  have : q.matrix k = A := funext fun u => V.ext fun j => by
    rw [matrix_apply h, hA.kernel]
    exact integralZ_congr fun i _ => by rw [he]
  exact ⟨_, this.symm ▸ hA⟩

theorem matrix_coOp (h : Lifts (fun t : q.Pin × p.Pin => k t.1 t.2)) :
    CoOp (q.matrix k) (p.matrix (fun i j => conj (k j i))) := by
  have g : Lifts (fun t : p.Pin × q.Pin => conj (k t.2 t.1)) := by zread [h]
  obtain ⟨B, hA⟩ := matrix_exists h
  have : p.matrix (fun i j => conj (k j i)) = B :=
    funext fun u => V.ext fun i => by
      rw [matrix_apply (k := fun i j => conj (k j i)) g, ← V.e_ip (B u) i, ← hA.ip, V.ip_def]
      exact integralZ_congr fun _ _ => by rw [matrix_e h]
  rwa [this]

@[zread] theorem reads_matrix {g : Hy (q.Index × p.Index → ℂ)}
    {u : p.V} {x : Hy (p.Index → ℂ)}
    (hk : Models (fun t : q.Pin × p.Pin => k t.1 t.2) g)
    (hu : Reads u x) :
    Reads (q.matrix k u) (fun j => ∑ i ∈ p.nodes, g (j, i) * x i) :=
  reads_vec (by zread [hk, hu])
end Pins

/-! ## Operator bounds -/

variable {p q r : Pins}
variable {A A' : p.V → q.V} {B : q.V → p.V} {a b : ℝ}

/-- Operator norm price estimate (primarily for linear operators). -/
@[expose] def OpBound (a : ℝ) (A : p.V → q.V) : Prop :=
  ∀ x, Price 0 x → Price a (A x)

namespace Pins.V
variable [GenericTheory] {u : p.V}

/-- Dual test. -/
theorem price_of_ip (h : ∀ v : p.V, v.size = 1 → Price a (u.ip v)) :
    Price a u := by
  by_cases hu : u = 0
  · exact hu ▸ Price.zero
  obtain ⟨v, hv, e⟩ := to_unit hu
  have hi : u.ip v = u.size := by
    calc
      _ = (u.size • v).ip v := by rw [e]
      _ = _ := by rw [ksmul_ip, ip_self, hv, KC.ofK_one, one_pow, mul_one]
  exact price_size_iff.mp (price_ofK_iff.mp (hi ▸ h v hv))

omit [GenericTheory] in
theorem price_of_unit {u : p.V} (h : u.size = 1) : Price 0 u :=
  price_size_iff.mp (h ▸ Price.one)

end Pins.V

namespace OpBound

theorem mono (h : OpBound a A) (he : b ≤ a) : OpBound b A :=
  fun _ hx => (h _ hx).mono he

theorem id (p : Pins) : OpBound 0 (fun u : p.V => u) := fun _ hx => hx

variable [GenericTheory]

theorem add (h : OpBound a A) (g : OpBound a A') : OpBound a (fun u => A u + A' u) :=
  fun _ hx => (h _ hx).add (g _ hx)

theorem sub (h : OpBound a A) (g : OpBound a A') : OpBound a (fun u => A u - A' u) :=
  fun _ hx => (h _ hx).sub (g _ hx)

theorem neg (h : OpBound a A) : OpBound a (fun u => -A u) :=
  fun _ hx => (h _ hx).neg

theorem smul (h : OpBound b A) {z : KC} (hz : Price a z) :
    OpBound (a + b) (fun u => z • A u) := fun _ hx => hz.smul (h _ hx)

theorem ksmul (h : OpBound b A) {z : K} (hz : Price a z) :
    OpBound (a + b) (fun u => z • A u) := fun _ hx => hz.smul (h _ hx)

private theorem unit_eval (h : ∀ u : p.V, u.size = 1 → Price a (A u))
    (g : CoOp A B) {u : p.V} (hu : Price b u) : Price (a + b) (A u) := by
  by_cases hz : u = 0
  · rw [hz, g.map_zero]
    exact Price.zero
  obtain ⟨v, hv, e⟩ := V.to_unit hz
  rw [← e, g.map_ksmul, add_comm]
  exact hu.size.smul (h _ hv)
theorem of_unit (g : CoOp A B) (h : ∀ u : p.V, u.size = 1 → Price a (A u)) :
    OpBound a A :=
  fun _ hu => add_zero a ▸ unit_eval h g hu

theorem price (h : OpBound a A) (g : CoOp A B) {u : p.V} (hu : Price b u) :
    Price (a + b) (A u) :=
  unit_eval (fun _ hv => h _ (V.price_of_unit hv)) g hu

theorem val (h : OpBound a A) (g : CoOp A B) (u : p.V) :
    (a : EReal) + valZ u ≤ valZ (A u) := by
  rw [← valZ_mon a]
  exact sum_le_valZ.mpr fun _ _ h' hu => (h.mono (h'.le (ExactPrice.mon _).low)).price g hu

theorem keep (h : OpBound 0 A) (g : CoOp A B) {u : p.V} (hu : Price a u) :
    Price a (A u) := zero_add a ▸ h.price g hu

theorem comp {C : r.V → p.V} (h : OpBound a A) (g : CoOp A B) (j : OpBound b C) :
    OpBound (a + b) (fun x => A (C x)) :=
  fun _ hx => h.price g (j _ hx)

theorem adjoint (h : OpBound a A) (g : CoOp A B) : OpBound a B := by
  intro v hv
  apply V.price_of_ip
  intro u hu
  rw [g.symm.ip]
  exact zero_add a ▸ hv.ip (h _ (V.price_of_unit hu))

end OpBound

theorem CoOp.exists_bound [GenericTheory] (h : CoOp A B) : ∃ a, OpBound a A := by
  obtain ⟨a, ha⟩ := compact_sphere.exists_price_image
    (f := fun u => (A u).size) (by zread [h.lifts])
  exact ⟨a, .of_unit h fun _ hu => V.price_size_iff.mp (ha _ hu)⟩

/-! ## Pointwise domination -/

namespace Pins
variable [GenericTheory]

theorem reads_mass (p : Pins) : Reads p.pinZ.mass (Nat.cast p.nodes.card) := by
  simpa [rule, Rule.mass] using p.samples.mass

theorem mass_nonneg (p : Pins) : 0 ≤ p.pinZ.mass :=
  Reads.zero.le p.reads_mass (.of_forall (Nat.cast_nonneg _))

instance : p.pinZ.Pos := pos_of_mass_nonneg p.mass_nonneg

theorem V.size_sq (u : p.V) : u.size ^ 2 = ∫ᶻ i, (u i).abs ^ 2 ∂p.pinZ := by
  rw [V.sq_size, V.ip_def, ← KC.reₗ_apply, map_integralZ]
  exact integralZ_congr fun _ _ => by
    rw [mul_comm, KC.mul_conj, KC.reₗ_apply, KC.ofK_re, KC.sq_abs]

theorem V.size_mono {u v : p.V} (h : ∀ i, (u i).abs ≤ (v i).abs) : u.size ≤ v.size := by
  rw [← sq_le_sq₀ u.size_nonneg v.size_nonneg, V.size_sq, V.size_sq]
  exact integralZ_mono_finite p.mass_nonneg (by zread) (by zread) fun i _ =>
    pow_le_pow_left₀ (KC.abs_nonneg _) (h i) _

theorem V.price_mono {u v : p.V} (h : ∀ i, (u i).abs ≤ (v i).abs) (hv : Price a v) :
    Price a u :=
  V.price_size_iff.mp (hv.size.of_le u.size_nonneg (V.size_mono h))

theorem diag_le (w : p.V) {c : K} (hc : 0 ≤ c) (h : ∀ i, (w i).abs ≤ c) (u : p.V) :
    (p.diag w u).size ≤ c * u.size := by
  calc
    _ ≤ (c • u).size := ?_
    _ = _ := by rw [V.size_ksmul, abs_of_nonneg hc]
  refine V.size_mono fun i => ?_
  rw [diag_apply, V.ksmul_apply, KC.abs_mul, KC.abs_mul, KC.abs_ofK, abs_of_nonneg hc]
  exact mul_le_mul_of_nonneg_right (h i) (KC.abs_nonneg _)

theorem price_diag {w : p.V} (h : ∀ i, Price a (w i)) {u : p.V} (hu : Price b u) :
    Price (a + b) (p.diag w u) := by
  cases isEmpty_or_nonempty p.Pin
  · have : p.diag w u = 0 := V.ext (isEmptyElim)
    exact this ▸ Price.zero
  · obtain ⟨i, _, hi⟩ := p.compact.exists_isMaxOn (f := fun i => (w i).abs)
      Set.univ_nonempty (by zread)
    apply V.price_size_iff.mp
    exact ((h i).norm.mul hu.size).of_le (V.size_nonneg _)
      (diag_le _ (KC.abs_nonneg _) (fun _ => hi trivial) _)

@[zprice_rule diag] theorem diag_valZ (w u : p.V) :
    valZ w + valZ u ≤ valZ (p.diag w u) :=
  sum_le_valZ.mpr fun _ _ hw => price_diag hw.pin_apply

@[simp] theorem bar_size (w : p.V) : (p.bar w).size = w.size := by
  rw [← sq_eq_sq₀ (V.size_nonneg _) w.size_nonneg, V.size_sq, V.size_sq]
  exact integralZ_congr fun _ _ => by rw [bar_apply, KC.abs_conj]

@[zprice_rule bar] theorem valZ_bar (w : p.V) : valZ (p.bar w) = valZ w := by
  rw [← V.valZ_size, bar_size, V.valZ_size]
end Pins

theorem OpBound.diag [GenericTheory] {w : p.V} (h : ∀ i, Price a (w i)) :
    OpBound a (p.diag w) :=
  fun _ hu => add_zero a ▸ price_diag h hu

theorem Pins.V.ip_disjoint {u v : p.V} (h : ∀ i, u i ≠ 0 → v i = 0) : u.ip v = 0 := by
  rw [V.ip_def, ← integralZ_zero p.pinZ]
  refine integralZ_congr fun i _ => ?_
  by_cases hi : u i = 0
  · rw [hi, map_zero, zero_mul]
  · rw [h i hi, mul_zero]

attribute [zread 1200] Pins.reads_sum
end Wave.WStable

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS
