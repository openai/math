module

public import OAI.Analysis.AsymptoticField.Taylor
public import Mathlib.RingTheory.Derivation.Basic
public import OAI.Analysis.AsymptoticField.Vector
public import OAI.Analysis.AsymptoticField.GaugeSpace.Basic
import OAI.Analysis.AsymptoticField.Param
import OAI.Analysis.AsymptoticField.Derivative

/-!
# Symbol boxes for nested shear layers

Compare Paper III §RD, in particular RD.j, where expansions at arbitrarily high finite
order are used. Here we realize the same scale separation argument as convergence in a
Banach algebra: the room between wavelength exponents beats every background cost,
including those of derivative operators.

Points are (time, labels, angles); `Dom` specifies domain, periods and bandwidths.
`A` is the ring of scalar symbols on the box. The norm is supremum over points; for
these symbols it equals a full jet supremum, by interpolation. Periodicity is built
in and angles are independent variables.
-/

open OAI.Analysis.AsymptoticField GaugeSpace
open OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace PressureFeedback.SymbolAlgebra

open Analysis.AsymptoticField

variable [Scale]

/-- Time, label and angles. -/
abbrev Pt (I : Type) := 𝓡 × AsymptoticVector3 × (I → 𝓡)

end PressureFeedback.SymbolAlgebra

/-!
## Optional caches for angle types

`open scoped FastCol FastAngles` after opening `AsymptoticField`.
The latter scope caches instances for the vector of phases
(with an arbitrary finite index type) and its extensions with
space or spacetime variables as in `SymbolAlgebra.Pt`. Priority below
`FastCol`. As with the other caches, use as needed; watch for
effects on elaboration and definitional equality costs.

It may introduce hidden dependencies on `[Fintype I]` even for
operations not requiring it (e.g. vector addition).
-/

namespace PressureFeedback.Asymptotic.FastAngles
open scoped FastCol

variable [Scale] {I : Type} [Fintype I]

local macro "stage_cache " X:term:max : command => `(
  cached_group (high-1) $X
  cached_action (high-1) 𝓡 $X
  cached_instances (high-1) $X [] [FiniteDimensional 𝓡])

stage_cache (I → 𝓡)
stage_cache (AsymptoticVector3 × (I → 𝓡))
stage_cache (SymbolAlgebra.Pt I)

end PressureFeedback.Asymptotic.FastAngles

namespace PressureFeedback.SymbolAlgebra

open Set Analysis.AsymptoticField Metric Real Filter Topology

/-! ## Domain, coordinates, thickness -/

variable [Scale]

/-- A domain for nested layers. `U` is the time interval; `W` is the workspace.
The log bandwidths are `bt` in time and `b` in every other variable. -/
structure Dom (I : Type) where
  U : Set 𝓡
  W : Set AsymptoticVector3
  bt : ℝ
  b : ℝ
  per : I → 𝓡
  bt_nonneg : 0 ≤ bt
  b_nonneg : 0 ≤ b
  U₀ : 0 ∈ U
  time_ord : U.OrdConnected
  time_norm : ∀ t ∈ U, ‖t‖ ≤ 1
  U_ball : ∀ t ∈ U, ball t (exp (-bt)) ⊆ U
  W_ball : ∀ x ∈ W, ball x (exp (-b)) ⊆ W
  W_ne : W.Nonempty
  per_pos : ∀ i, 0 < per i

variable {I : Type}

/-- Time entry of the coordinate basis. -/
def et : Pt I := (1, 0)

/-- Spatial entry of the coordinate basis. -/
def ex (i : Fin 3) : Pt I := (0, asymptoticUnitVec i, 0)

/-- Angular entry of the coordinate basis. -/
def ea [DecidableEq I] (i : I) : Pt I := (0, 0, Pi.single i 1)

namespace Dom

variable (D : Dom I)

def S : Set (Pt I) := D.U ×ˢ (D.W ×ˢ univ)

/-- Direction increments tested in jet bounds. -/
def dirs [Fintype I] : Set (Pt I) :=
  closedBall 0 (exp (-D.bt)) ×ˢ closedBall 0 (exp (-D.b))

def base : Pt I := (0, D.W_ne.some, 0)

@[simp] theorem mem_S {p : Pt I} : p ∈ D.S ↔ p.1 ∈ D.U ∧ p.2.1 ∈ D.W := by simp [S]

theorem base_mem : D.base ∈ D.S := D.mem_S.mpr ⟨D.U₀, D.W_ne.some_mem⟩

theorem isOpen_U : IsOpen D.U :=
  Metric.isOpen_iff.mpr fun _ h => ⟨_, exp_pos _, D.U_ball _ h⟩

theorem isOpen_W : IsOpen D.W :=
  Metric.isOpen_iff.mpr fun _ h => ⟨_, exp_pos _, D.W_ball _ h⟩

theorem isOpen_S : IsOpen D.S :=
  D.isOpen_U.prod (D.isOpen_W.prod isOpen_univ)

theorem uIcc {a b} (ha : a ∈ D.U) (hb : b ∈ D.U) : Set.uIcc a b ⊆ D.U :=
  D.time_ord.uIcc_subset ha hb

theorem add_ea_mem [DecidableEq I] {p : Pt I} (hp : p ∈ D.S) (i : I) (r : 𝓡) :
    p + r • ea i ∈ D.S := by simpa [ea] using hp

end Dom

section
variable [Fintype I] {p v : Pt I}

local instance : IsUltrametricDist (AsymptoticVector3 × (I → 𝓡)) := ModelVectorSpace.ultraDist

namespace Dom

variable (D : Dom I)

theorem mem_dirs :
    v ∈ D.dirs ↔ ‖v.1‖ ≤ exp (-D.bt) ∧ ‖v.2‖ ≤ exp (-D.b) := by simp [dirs]

theorem dirs_nhds : D.dirs ∈ 𝓝 0 :=
  prod_mem_nhds (closedBall_mem_nhds _ (exp_pos _)) (closedBall_mem_nhds _ (exp_pos _))

theorem zero_mem_dirs : (0 : Pt I) ∈ D.dirs := mem_of_mem_nhds D.dirs_nhds

/-- Product ball, using the open rather than closed bandwidth radii. -/
def box (p : Pt I) : Set (Pt I) :=
  ball p.1 (exp (-D.bt)) ×ˢ ball p.2 (exp (-D.b))

theorem mem_box (p) : p ∈ D.box p := ⟨mem_ball_self (exp_pos _), mem_ball_self (exp_pos _)⟩

theorem box_spatial (h : v ∈ D.box p) : v.2.1 ∈ ball p.2.1 (exp (-D.b)) :=
  mem_ball.mpr <| lt_of_le_of_lt
    (show _ ≤ dist v.2 p.2 from le_max_left _ _) (mem_ball.mp h.2)

theorem box_subset (hp : p ∈ D.S) : D.box p ⊆ D.S :=
  fun _ h => ⟨D.U_ball _ hp.1 h.1, D.W_ball _ hp.2.1 (D.box_spatial h), trivial⟩

theorem thick_box (p) : JetThick (D.box p) D.dirs :=
  fun x hx v hv => ((JetThick.ball _ _).prod (JetThick.ball _ _))
    x hx v (D.mem_dirs.mp hv)

theorem thick : JetThick D.S D.dirs :=
  fun p hp v hv t ht => D.box_subset hp (D.thick_box p _ (D.mem_box p) v hv t ht)

end Dom

end

section

/-! ## Algebra and norm -/

variable [Fintype I] [DecidableEq I]

/-- A function represents a scalar symbol. Its values off the domain are arbitrary. -/
structure Nice (D : Dom I) (f : Pt I → 𝓡) : Prop where
  reg : RegularOn f D.S
  periodic : ∀ i, ∀ p ∈ D.S, f (p + D.per i • ea i) = f p
  jet : ∃ B, ∀ p ∈ D.S, JetBound D.dirs f p B

/-- Banach algebra of scalar symbols. The dummy value off the domain is taken from
a basepoint, to make evaluation a unital algebra morphism at every point. -/
structure A (D : Dom I) where
  toFun : Pt I → 𝓡
  isNice : Nice D toFun
  fallback : ∀ p ∉ D.S, toFun p = toFun D.base

variable {D : Dom I}

namespace A

instance : FunLike (A D) (Pt I) 𝓡 where
  coe := toFun
  coe_injective := by rintro ⟨⟩ ⟨⟩ h; cases h; rfl

theorem nice (a : A D) : Nice D a := a.isNice

theorem reg (a : A D) : RegularOn a D.S := a.nice.reg

theorem periodic (a : A D) (i : I) {p} (hp : p ∈ D.S) :
    a (p + D.per i • ea i) = a p :=
  a.nice.periodic i p hp

@[ext] theorem ext {a b : A D} (h : ∀ p ∈ D.S, a p = b p) : a = b := by
  apply DFunLike.ext
  intro p
  by_cases hp : p ∈ D.S
  · exact h p hp
  · exact (a.fallback p hp).trans ((h _ D.base_mem).trans (b.fallback p hp).symm)

instance : Norm (A D) := ⟨fun a => ⨆ p, ‖a p‖⟩

private theorem lift_bound {a : A D} {b : ℝ} (h : ∀ p ∈ D.S, ‖a p‖ ≤ b)
    (p : Pt I) : ‖a p‖ ≤ b := by
  by_cases hp : p ∈ D.S
  · exact h p hp
  · have e : a p = a D.base := a.fallback p hp
    exact e.symm ▸ h _ D.base_mem

theorem norm_apply_le (a : A D) (p : Pt I) : ‖a p‖ ≤ ‖a‖ := by
  apply le_ciSup (f := fun p => ‖a p‖) _ p
  obtain ⟨B, hb⟩ := a.nice.jet
  exact ⟨B, forall_mem_range.mpr (lift_bound (fun _ hp => (hb _ hp).norm))⟩

theorem norm_le_iff {a : A D} {b : ℝ} : ‖a‖ ≤ b ↔ ∀ p ∈ D.S, ‖a p‖ ≤ b :=
  ⟨fun h p _ => (a.norm_apply_le p).trans h, fun h => ciSup_le (lift_bound h)⟩

end A

namespace Nice

variable {f g : Pt I → 𝓡}

theorem congr (hf : Nice D f) (h : EqOn g f D.S) : Nice D g where
  reg := hf.reg.congr h
  periodic i _ hp :=
    (h (D.add_ea_mem hp _ _)).trans ((hf.periodic i _ hp).trans (h hp).symm)
  jet := hf.jet.imp (fun _ hj _ hp => (hj _ hp).congr
    (h.eventuallyEq_of_mem (D.isOpen_S.mem_nhds hp)))

theorem const (x : 𝓡) : Nice D (fun _ => x) :=
  ⟨.const x, fun _ _ _ => rfl, ⟨‖x‖, fun _ _ => .const x⟩⟩

theorem add (hf : Nice D f) (hg : Nice D g) : Nice D (fun p => f p + g p) where
  reg := hf.reg.add hg.reg
  periodic i _ hp := congrArg₂ (· + ·) (hf.periodic i _ hp) (hg.periodic i _ hp)
  jet := hf.jet.elim fun _ hj => hg.jet.elim fun _ hk =>
    ⟨_, fun _ hp => (hj _ hp).add (hk _ hp)⟩

theorem neg (hf : Nice D f) : Nice D (fun p => -f p) where
  reg := hf.reg.neg
  periodic i _ hp := congrArg (- ·) (hf.periodic i _ hp)
  jet := hf.jet.imp (fun _ hj _ hp => (hj _ hp).neg)

theorem mul (hf : Nice D f) (hg : Nice D g) : Nice D (fun p => f p * g p) where
  reg := hf.reg.mul hg.reg
  periodic i _ hp := congrArg₂ (· * ·) (hf.periodic i _ hp) (hg.periodic i _ hp)
  jet := hf.jet.elim fun _ hj => hg.jet.elim fun _ hk =>
    ⟨_, fun _ hp => (hj _ hp).mul (hk _ hp)⟩

end Nice

namespace A

open Classical in
/-- Constructor from an admissible representative. -/
def of {f : Pt I → 𝓡} (hf : Nice D f) : A D where
  toFun p := if p ∈ D.S then f p else f D.base
  isNice := hf.congr fun _ hp => ite_eq_left hp
  fallback p hp := by rw [ite_eq_right hp, ite_eq_left D.base_mem]

theorem of_apply {f : Pt I → 𝓡} (hf : Nice D f) {p} (hp : p ∈ D.S) : of hf p = f p := ite_eq_left hp

def constant (x : 𝓡) : A D := ⟨_, Nice.const x, fun _ _ => rfl⟩

instance : Zero (A D) := ⟨constant 0⟩
instance : One (A D) := ⟨constant 1⟩

instance : Add (A D) :=
  ⟨fun a b => ⟨_, a.nice.add b.nice, fun p hp =>
    congrArg₂ (· + ·) (a.fallback p hp) (b.fallback p hp)⟩⟩

instance : Neg (A D) :=
  ⟨fun a => ⟨_, a.nice.neg, fun p hp => congrArg (- ·) (a.fallback p hp)⟩⟩

instance : Mul (A D) :=
  ⟨fun a b => ⟨_, a.nice.mul b.nice, fun p hp =>
    congrArg₂ (· * ·) (a.fallback p hp) (b.fallback p hp)⟩⟩

variable (a b : A D) (p : Pt I)

@[simp] theorem zero_apply : (0 : A D) p = 0 := rfl
@[simp] theorem one_apply : (1 : A D) p = 1 := rfl
@[simp] theorem add_apply : (a + b) p = a p + b p := rfl
@[simp] theorem neg_apply : (-a) p = -a p := rfl
@[simp] theorem mul_apply : (a * b) p = a p * b p := rfl

instance : CommRing (A D) where
  nsmul := nsmulRec
  zsmul := zsmulRec
  add_assoc a b c := ext fun _ _ => add_assoc (a _) (b _) (c _)
  add_comm a b := ext fun _ _ => add_comm (a _) (b _)
  add_zero a := ext fun _ _ => add_zero (a _)
  zero_add a := ext fun _ _ => zero_add (a _)
  neg_add_cancel a := ext fun _ _ => neg_add_cancel (a _)
  mul_assoc a b c := ext fun _ _ => mul_assoc (a _) (b _) (c _)
  mul_comm a b := ext fun _ _ => mul_comm (a _) (b _)
  mul_one a := ext fun _ _ => mul_one (a _)
  one_mul a := ext fun _ _ => one_mul (a _)
  mul_zero a := ext fun _ _ => mul_zero (a _)
  zero_mul a := ext fun _ _ => zero_mul (a _)
  left_distrib a b c := ext fun _ _ => mul_add (a _) (b _) (c _)
  right_distrib a b c := ext fun _ _ => add_mul (a _) (b _) (c _)

@[simp] theorem sub_apply : (a - b) p = a p - b p := by simp [sub_eq_add_neg]

/-- Embedding of scalars. -/
def const : 𝓡 →+* A D where
  toFun := constant
  map_zero' := rfl
  map_one' := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl

@[simp] theorem const_apply (x : 𝓡) : (const x : A D) p = x := rfl

instance : Algebra 𝓡 (A D) := const.toAlgebra

instance : Algebra ℚ (A D) := (const.comp (algebraMap ℚ 𝓡)).toAlgebra

/-- Evaluation as an algebra hom. -/
def eval (q : Pt I) : A D →ₐ[𝓡] 𝓡 where
  toFun x := x q
  map_zero' := rfl
  map_one' := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl
  commutes' _ := rfl

@[simp] theorem eval_apply : eval p a = a p := rfl

@[simp] theorem algebraMap_eq_const : algebraMap 𝓡 (A D) = const := rfl

@[simp] theorem smul_apply (x : 𝓡) : (x • a) p = x * a p := rfl

@[simp] theorem rat_smul_apply (x : ℚ) : (x • a) p = x • a p :=
  map_rat_smul (eval p) _ _

@[simp] theorem natCast_apply (n : ℕ) : (n : A D) p = n := map_natCast (eval p) _

@[simp] theorem intCast_apply (n : ℤ) : (n : A D) p = n := map_intCast (eval p) _

@[simp] theorem pow_apply (n : ℕ) : (a ^ n) p = a p ^ n := map_pow (eval p) _ _

@[simp] theorem sum_apply {J : Type*} (s : Finset J) (f : J → A D) :
    (∑ j ∈ s, f j) p = ∑ j ∈ s, f j p := map_sum (eval p) _ _

@[simp] theorem prod_apply {J : Type*} (s : Finset J) (f : J → A D) :
    (∏ j ∈ s, f j) p = ∏ j ∈ s, f j p := map_prod (eval p) _ _

@[simp] theorem norm_const (x : 𝓡) : ‖(const x : A D)‖ = ‖x‖ :=
  le_antisymm (norm_le_iff.mpr fun _ _ => le_rfl) ((const x : A D).norm_apply_le 0)

instance : NormedAddCommGroup (A D) :=
  AddGroupNorm.toNormedAddCommGroup {
    toFun := norm
    map_zero' := (norm_const (D := D) 0).trans (norm_zero)
    add_le' a b := norm_le_iff.mpr fun p _ =>
      (norm_add_le (a p) (b p)).trans (add_le_add (a.norm_apply_le p) (b.norm_apply_le p))
    neg' a := iSup_congr fun p => norm_neg (a p)
    eq_zero_of_map_eq_zero' a h := ext fun p _ =>
      norm_le_zero_iff.mp ((a.norm_apply_le p).trans h.le)
  }

instance : NormedCommRing (A D) where
  __ := (inferInstance : CommRing (A D))
  __ := (inferInstance : NormedAddCommGroup (A D))
  norm_mul_le a b := norm_le_iff.mpr fun p _ =>
    (norm_mul (a p) (b p)).le.trans
      (mul_le_mul (a.norm_apply_le p) (b.norm_apply_le p) (norm_nonneg _) (norm_nonneg _))

instance : NormOneClass (A D) := ⟨(norm_const 1).trans norm_one⟩

instance : NormedAlgebra 𝓡 (A D) where
  toAlgebra := inferInstance
  norm_smul_le x a := by
    rw [Algebra.smul_def, algebraMap_eq_const]
    exact (norm_mul_le _ _).trans_eq (by rw [norm_const])

theorem dist_apply_le : dist (a p) (b p) ≤ dist a b := by
  rw [dist_eq_norm, dist_eq_norm, ← sub_apply]
  exact norm_apply_le _ _

instance : IsUltrametricDist (A D) where
  dist_triangle_max a b c := by
    rw [dist_eq_norm]
    refine norm_le_iff.mpr fun p _ => ?_
    rw [sub_apply, ← dist_eq_norm]
    exact (IsUltrametricDist.dist_triangle_max _ (b p) _).trans
      (max_le_max (a.dist_apply_le b p) (b.dist_apply_le c p))

@[fun_prop] theorem continuous_apply : Continuous fun a : A D => a p :=
  (LipschitzWith.of_dist_le_mul (K := 1) fun a b => by simpa using a.dist_apply_le b p).continuous

end A

/-! ## Interpolation and completeness

Sup norm bounds give full jet bounds at the same price. This also
allows us to use smooth-limit theory directly for Cauchy sequences.
-/

section
variable {p : Pt I} {c : ℝ}

theorem Nice.jet_thick {f} (hf : Nice D f) {U} (hu : U ⊆ D.S)
    (ht : JetThick U D.dirs) (hb : ∀ q ∈ U, ‖f q‖ ≤ c) (hp : p ∈ U) :
    JetBound D.dirs f p c := by
  obtain ⟨_, h⟩ := hf.jet
  exact hf.reg.interp D.isOpen_S hu ht.step (fun q hq => h q (hu hq)) hb _ hp

theorem Nice.jet_box {f} (hf : Nice D f) (hp : p ∈ D.S)
    (hb : ∀ q ∈ D.box p, ‖f q‖ ≤ c) : JetBound D.dirs f p c :=
  hf.jet_thick (D.box_subset hp) (D.thick_box _) hb (D.mem_box _)

theorem A.jet_box (a : A D) (hp : p ∈ D.S)
    (hb : ∀ q ∈ D.box p, ‖a q‖ ≤ c) : JetBound D.dirs a p c :=
  a.nice.jet_box hp hb

end

namespace A

/-- The norm controls all derivatives. -/
theorem jet (a : A D) {p} (hp : p ∈ D.S) : JetBound D.dirs a p ‖a‖ :=
  a.nice.jet_thick subset_rfl D.thick (fun _ _ => norm_apply_le ..) hp

instance : CompleteSpace (A D) := by
  apply Metric.complete_of_cauchySeq_tendsto
  intro a ha
  have hc : UniformCauchySeqOn (fun n p => a n p) atTop D.S := by
    refine Metric.uniformCauchySeqOn_iff.mpr fun ε hε => ?_
    obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp ha ε hε
    exact ⟨N, fun _ hm _ hn _ _ => (dist_apply_le ..).trans_lt (hN _ hm _ hn)⟩
  let f p := limUnder atTop (fun n => a n p)
  have ht (p) (hp : p ∈ D.S) : Tendsto (fun n => a n p) atTop (𝓝 (f p)) :=
    tendsto_nhds_limUnder (cauchySeq_tendsto_of_complete (hc.cauchySeq hp))
  have hu := hc.tendstoUniformlyOn_of_tendsto ht
  obtain ⟨C, hC⟩ := ha.isBounded_range.exists_norm_le
  obtain ⟨hr, hj, _⟩ := regularOn_limit_cjet D.isOpen_S D.dirs_nhds D.thick.step (fun n => (a n).reg)
    (fun n _ hp => (jet _ hp).mono (hC _ (mem_range_self n))) hu
  have hf : Nice D f := ⟨hr, fun i _ hp =>
    tendsto_nhds_unique_of_eventuallyEq (ht _ (D.add_ea_mem hp _ _)) (ht _ hp)
      (.of_forall fun n => (a n).periodic i hp), ⟨C, hj⟩⟩
  refine ⟨of hf, Metric.tendsto_nhds.mpr fun ε hε => ?_⟩
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp hu _ (half_pos hε)] with n hn
  rw [dist_comm, dist_eq_norm]
  refine lt_of_le_of_lt (norm_le_iff.mpr fun p hp => ?_) (half_lt_self hε)
  rw [A.sub_apply, of_apply _ hp, ← dist_eq_norm]
  exact (hn p hp).le

/-! ## Construction of the operators

In particular we need to check they land back in the algebra, including the
uniform jet condition: for antiderivatives this uses differentiation under
the integral. We treat angular operations as instances of folding against
an integral kernel. See "Operator API" below for their pointwise meanings.
-/

section
variable {p : Pt I}

theorem regAt (a : A D) (hp : p ∈ D.S) : RegularAt a p :=
  a.reg.regAt (D.isOpen_S.mem_nhds hp)

omit [Fintype I] [DecidableEq I] in
theorem time_mem (hp : p ∈ D.S) {t} (ht : t ∈ D.U) : (t, p.2) ∈ D.S := ⟨ht, hp.2⟩

theorem ni_time (a : A D) (hp : p ∈ D.S) : NearlyInternalOn (fun t => a (t, p.2)) D.U :=
  a.reg.ni.comp (.prod .id (.const _)) (fun _ ht => ⟨ht, hp.2⟩)

/-- Angular path. -/
def arc (D : Dom I) (i : I) (p : Pt I) (t : 𝓡) : Pt I :=
  p + (t * D.per i) • ea i

omit [Fintype I] in
theorem arc_mem (i : I) (hp : p ∈ D.S) (t) : arc D i p t ∈ D.S :=
  D.add_ea_mem hp _ _

theorem ni_arc (i : I) (a : A D) (hp : p ∈ D.S) :
    NearlyInternalOn (fun t => a (arc D i p t)) (uIcc 0 1) :=
  a.reg.ni.comp (by unfold arc; fun_prop) (fun _ _ => arc_mem _ hp _)

/-- Fold against an integral kernel in a single angle. -/
def kern (i : I) (k : 𝓡 → 𝓡) (a : A D) (p : Pt I) : 𝓡 :=
  intervalIntegral 0 1 (fun t => k t * a (arc D i p t))

def saw (D : Dom I) (i : I) (t : 𝓡) : 𝓡 := D.per i * (t - 1/2)

omit [Fintype I] [DecidableEq I] in
theorem reg_saw (D : Dom I) (i : I) : RegularOn (saw D i) (uIcc 0 1) := by
  unfold saw; fun_prop

theorem ni_saw_arc (i : I) (a : A D) (hp : p ∈ D.S) :
    NearlyInternalOn (fun t => (t - 1/2) * a (arc D i p t)) (uIcc 0 1) :=
  .mul (.sub .id (.const _)) (ni_arc i a hp)

theorem kern_one (i : I) (a : A D) (p : Pt I) :
    kern i (fun _ => 1) a p = intervalIntegral 0 1 (fun t => a (arc D i p t)) := by
  simp only [kern, one_mul]

theorem kern_saw (i : I) (a : A D) (hp : p ∈ D.S) :
    kern i (saw D i) a p =
      D.per i * intervalIntegral 0 1 (fun t => (t - 1/2) * a (arc D i p t)) := by
  simp only [kern, saw, mul_assoc]
  exact intervalIntegral_smul (ni_saw_arc i a hp) _

theorem reg_kern_arg (i : I) {k} (hk : RegularOn k (uIcc 0 1)) (a : A D) :
    RegularOn (fun z : Pt I × 𝓡 => k z.2 * a (arc D i z.1 z.2)) (D.S ×ˢ uIcc 0 1) :=
  .mul (hk.comp (by fun_prop) (fun _ hz => hz.2))
    (a.reg.comp (by unfold arc; fun_prop) (fun _ hz => arc_mem _ hz.1 _))

end

omit [DecidableEq I] in
theorem exists_scale_mem (D : Dom I) (v : Pt I) : ∃ s, cpowN (-s) • v ∈ D.dirs := by
  have h : Filter.Tendsto (fun s => cpowN (-s)) Filter.atTop (nhds 0) :=
    tendsto_zero_iff_norm_tendsto_zero.mpr (by simpa using tendsto_exp_neg_atTop_nhds_zero)
  have hv := h.smul (tendsto_const_nhds (x := v))
  rw [zero_smul] at hv
  exact (hv.eventually D.dirs_nhds).exists

section
open scoped FastCol Asymptotic.FastAngles

private theorem liftAdd (F : A D → Pt I → 𝓡) (hf : ∀ a, Nice D (F a))
    (h : ∀ a b, ∀ p ∈ D.S, F (a + b) p = F a p + F b p) :
    ∃ f : A D →+ A D, ∀ a, ∀ p ∈ D.S, f a p = F a p :=
  ⟨AddMonoidHom.mk' (fun a => of (hf a)) (fun _ _ => ext fun _ hp => by
    simp only [A.add_apply, of_apply _ hp, h _ _ _ hp]), fun _ _ hp => of_apply (hf _) hp⟩

private theorem nice_deriv (v) (a : A D) : Nice D (dirDerivWithin univ v a) where
  reg := a.reg.cds_univ D.isOpen_S [v]
  periodic i p hp := by
    rw [← dirDerivWithin_comp_add_right]
    exact dirDerivWithin_congr_open D.isOpen_S hp (fun _ h => a.periodic i h) v
  jet := by
    obtain ⟨s, hs⟩ := exists_scale_mem D v
    refine ⟨_, fun _ hp => ((JetBound.const (cpowN s)).smul ((jet a hp).cd hs)).congr
      (.of_forall fun _ => ?_)⟩
    dsimp only
    rw [dirDerivWithin_smul_dir, smul_smul, ← cpowN_add, add_neg_cancel, cpowN_zero, one_smul]

theorem makeDeriv (v) :
    ∃ L : Derivation ℤ (A D) (A D), ∀ a, ∀ p ∈ D.S, L a p = dirDerivWithin univ v a p := by
  obtain ⟨f, hf⟩ := liftAdd (D := D) _ (nice_deriv v) (fun a b _ hp =>
    (a.regAt hp).cdr.dirDerivWithin_add (b.regAt hp).cdr v)
  refine ⟨Derivation.mk' f.toIntLinearMap ?_, hf⟩
  intro a b
  change f (a * b) = a * f b + b * f a
  ext p hp
  simp only [A.add_apply, A.mul_apply, hf _ p hp]
  rw [add_comm, mul_comm (b p)]
  exact (a.regAt hp).cdr.dirDerivWithin_mul (b.regAt hp).cdr v

private theorem nice_start (a : A D) : Nice D (fun p => a (0, p.2)) where
  reg := a.reg.comp (by fun_prop) (fun _ hp => time_mem hp D.U₀)
  periodic i p hp := by simpa [ea] using a.periodic i (time_mem hp D.U₀)
  jet := by
    let L : Pt I →L[𝓡] Pt I := ContinuousLinearMap.prod 0 (ContinuousLinearMap.snd ..)
    exact ⟨‖a‖, fun _ hp => (jet a (time_mem hp D.U₀)).comp_linear L
      (fun _ hv => ⟨D.zero_mem_dirs.1, hv.2⟩)⟩

theorem makeStart (D : Dom I) :
    ∃ f : A D →+* A D, ∀ a, ∀ p ∈ D.S, f a p = a (0, p.2) := by
  obtain ⟨f, hf⟩ := liftAdd (D := D) _ nice_start (fun _ _ _ _ => rfl)
  exact ⟨{ f with
    map_one' := ext fun _ hp => hf _ _ hp
    map_mul' := fun _ _ => ext fun _ hp => by simp [hf _ _ hp] }, hf⟩

private theorem nice_prim (a : A D) :
    Nice D (fun p => intervalIntegral 0 p.1 (fun t => a (t, p.2))) where
  reg := a.reg.intervalIntegral_first D.isOpen_U (D.isOpen_W.prod isOpen_univ) D.time_ord D.U₀
  periodic i p hp := by
    simp only [ea, Prod.fst_add, Prod.smul_fst, smul_zero, add_zero]
    exact intervalIntegral_congr fun _ ht => by
      simpa [ea] using a.periodic i (time_mem hp (D.uIcc D.U₀ hp.1 ht))
  jet := ⟨1 * ‖a‖, fun p hp => a.reg.cjet_intervalIntegral_first D.isOpen_U
    (D.isOpen_W.prod isOpen_univ)
    D.time_ord D.U₀ hp (fun _ ht => jet a (time_mem hp (D.uIcc D.U₀ hp.1 ht)))
    (exp_le_one_iff.mpr (neg_nonpos.mpr D.bt_nonneg)) (by rw [sub_zero]; exact D.time_norm _ hp.1)⟩

theorem makePrim (D : Dom I) :
    ∃ f : A D →+ A D, ∀ a, ∀ p ∈ D.S, f a p = intervalIntegral 0 p.1 (fun t => a (t, p.2)) :=
  liftAdd _ nice_prim fun a b _ hp =>
    intervalIntegral_add ((ni_time a hp).mono (D.uIcc D.U₀ hp.1))
      ((ni_time b hp).mono (D.uIcc D.U₀ hp.1))

private theorem jet_arc (i) (a : A D) {p} (hp : p ∈ D.S) (t) :
    JetBound D.dirs (fun x => a (arc D i x t)) p ‖a‖ := by
  simp only [arc, add_comm _ ((t * D.per i) • ea i)]
  exact JetBound.comp_affine _ (ContinuousLinearMap.id ..)
    (jet a (by rw [add_comm]; exact arc_mem i hp t)) (fun _ hv => hv)

private theorem nice_kern (i) {k} (hk : RegularOn k (uIcc 0 1)) (a : A D) : Nice D (kern i k a) where
  reg := (reg_kern_arg i hk a).intervalIntegral_const_open D.isOpen_S
  periodic j p hp := intervalIntegral_congr fun _ _ => congrArg (k _ * ·) (by
    rw [arc, add_right_comm]
    exact a.periodic j (arc_mem i hp _))
  jet := by
    obtain ⟨B, hB⟩ := hk.ni.interval_bounded
    exact ⟨_, fun _ hp => JetBound.ci (reg_kern_arg i hk a) D.isOpen_S hp
      (fun _ ht => ((JetBound.const _).mono (hB _ ht)).mul (jet_arc i a hp _))⟩

theorem makeAngle (D : Dom I) (i) {k} (hk : RegularOn k (uIcc 0 1)) :
    ∃ f : A D →+ A D, ∀ a, ∀ p ∈ D.S, f a p = kern i k a p := by
  refine liftAdd _ (nice_kern i hk) fun a b _ hp => ?_
  simp only [kern, A.add_apply, mul_add]
  exact intervalIntegral_add (hk.ni.mul (ni_arc i a hp)) (hk.ni.mul (ni_arc i b hp))

end

/-! ## Operator API -/

/-- Directional derivative. -/
def deriv (v : Pt I) : Derivation ℤ (A D) (A D) := (makeDeriv v).choose

/-- Time derivative. -/
def dt : Derivation ℤ (A D) (A D) := deriv et

/-- Label derivative. -/
def dx (i : Fin 3) : Derivation ℤ (A D) (A D) := deriv (ex i)

/-- Angle derivative. -/
def da (i : I) : Derivation ℤ (A D) (A D) := deriv (ea i)

/-- Time evaluation at zero. -/
def start : A D →+* A D := (makeStart D).choose

/-- Time primitive with zero initial value. -/
def prim : A D →+ A D := (makePrim D).choose

/-- Angular average. -/
def avg (i : I) : A D →+ A D := (makeAngle D i (.const 1)).choose

/-- Mean-free angular primitive (of the oscillatory part). -/
def anti (i : I) : A D →+ A D := (makeAngle D i (reg_saw D i)).choose

theorem deriv_apply (v) (a : A D) {p} (hp : p ∈ D.S) :
    deriv v a p = dirDerivWithin univ v a p := (makeDeriv v).choose_spec a p hp

theorem dt_apply (a : A D) {p} (hp : p ∈ D.S) :
    dt a p = dirDerivWithin univ et a p := deriv_apply _ a hp

theorem dx_apply (i) (a : A D) {p} (hp : p ∈ D.S) :
    dx i a p = dirDerivWithin univ (ex i) a p := deriv_apply _ a hp

theorem da_apply (i) (a : A D) {p} (hp : p ∈ D.S) :
    da i a p = dirDerivWithin univ (ea i) a p := deriv_apply _ a hp

theorem start_apply (a : A D) {p} (hp : p ∈ D.S) :
    start a p = a (0, p.2) := (makeStart D).choose_spec a p hp

theorem prim_apply (a : A D) {p} (hp : p ∈ D.S) :
    prim a p = intervalIntegral 0 p.1 (fun t => a (t, p.2)) := (makePrim D).choose_spec a p hp

theorem avg_apply (i) (a : A D) {p} (hp : p ∈ D.S) :
    avg i a p = intervalIntegral 0 1 (fun t => a (p + (t * D.per i) • ea i)) :=
  ((makeAngle D i (.const 1)).choose_spec a p hp).trans (kern_one ..)

theorem anti_apply (i) (a : A D) {p} (hp : p ∈ D.S) :
    anti i a p = D.per i * intervalIntegral 0 1 (fun t => (t - 1/2) * a (p + (t * D.per i) • ea i)) :=
  ((makeAngle D i (reg_saw D i)).choose_spec a p hp).trans (kern_saw _ _ hp)

end A

end

variable {D : Dom I} [Fintype I] [DecidableEq I]

namespace A

/-! ## Splitting, independence and weighting -/

/-- Oscillatory part (single angle). -/
def osc (i : I) : A D →+ A D := AddMonoidHom.id _ - avg i

theorem osc_eq (i : I) (a : A D) : osc i a = a - avg i a := rfl

/-- Independence from a single angle. -/
def Indep (i : I) (a : A D) : Prop := avg i a = a

/-- Time independence. -/
def Static (a : A D) : Prop := start a = a

/-- Time- and label-dependent log allowances on the mean and on the oscillatory part. -/
structure Window where
  mean : 𝓡 → AsymptoticVector3 → ℝ
  osc : 𝓡 → AsymptoticVector3 → ℝ

/-- Scalar gauge for weighted estimates. -/
def Window.gauge (w : Window) (i : I) : Gauge (A D) where
  B a q := ∀ p ∈ D.S, ‖avg i a p‖ ≤ exp (q + w.mean p.1 p.2.1) ∧
    ‖A.osc i a p‖ ≤ exp (q + w.osc p.1 p.2.1)
  zero _ _ := by simp [(exp_pos _).le]
  add hx hy p hp := by
    simp only [map_add, add_apply]
    exact ⟨um_add (hx p hp).1 (hy p hp).1, um_add (hx p hp).2 (hy p hp).2⟩
  neg hx p hp := by simpa using hx p hp
  mono hx h p hp := ⟨(hx p hp).1.trans (by gcongr), (hx p hp).2.trans (by gcongr)⟩

def Window.constOsc (r : ℝ) : Window := ⟨fun _ _ => 0, fun _ _ => r⟩

/-- Constant window with no weight on the mean. -/
def probe (i : I) (r : ℝ) : Gauge (A D) := (Window.constOsc r).gauge i

/-- Admissible log weight at an angular endpoint or aggregate. -/
structure GoodWeight (D : Dom I) (w : 𝓡 → AsymptoticVector3 → ℝ) : Prop where
  bound : ∃ c, ∀ t ∈ D.U, ∀ x ∈ D.W, |w t x| ≤ c
  causal : ∀ t ∈ D.U, ∀ x ∈ D.W, ∀ s ∈ uIcc 0 t, w s x ≤ w t x
  stable : ∀ t ∈ D.U, ∀ x ∈ D.W, ∀ s ∈ ball t (exp (-D.bt)), ∀ y ∈ ball x (exp (-D.b)),
    w s y = w t x

/-- Conditions for using a window alongside the nominal probe budget `r`. -/
structure Window.Good (w : Window) (D : Dom I) (r : ℝ) : Prop where
  mean : GoodWeight D w.mean
  osc : GoodWeight D w.osc
  toOsc : ∀ t ∈ D.U, ∀ x ∈ D.W, r + w.mean t x ≤ w.osc t x
  toMean : ∀ t ∈ D.U, ∀ x ∈ D.W, r + w.osc t x ≤ w.mean t x

/-- Gauge allowing amplitudes up to an offset `w` depending on time and label.
For a more general gauge weighting oscillations in a specified angle separately,
see `Window.gauge`. -/
def amp {D : Dom I} (w : 𝓡 → AsymptoticVector3 → ℝ) : Gauge (A D) where
  B a q := ∀ p ∈ D.S, ‖a p‖ ≤ Real.exp (q + w p.1 p.2.1)
  zero _ _ := by simp [(Real.exp_pos _).le]
  add hx hy p hp := um_add (hx p hp) (hy p hp)
  neg hx p hp := by simpa using hx p hp
  mono hx h p hp := (hx p hp).trans (Real.exp_le_exp.mpr (by gcongr))

end A

end PressureFeedback.SymbolAlgebra

end

end OAI.MathematicalPhysics.NavierStokes
