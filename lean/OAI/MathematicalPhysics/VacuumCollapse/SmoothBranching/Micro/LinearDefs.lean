module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Micro.FourierDefs
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Gauge.Gauge
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.Algebra.Module.Projective

/-!
# Paths, testing linear wellposedness

Core of the linear wellposedness part of V A5.

* Raw paths `Traj I`, values in arrays (`Arr I`).
* Weak = coordinatewise; use `ContinuousOn`, `PathDerivOn`.
* `pg T q`: gauge for weakly continuous paths on `T`, bounded in possibly
  time-dependent gauge `q` (e.g. Sobolev weights and support conditions).
* `WP q a b L C`: criterion of linear wellposedness, explicit constant for
  IVP estimates. `L` path operator; often `instant G`.
* `wpSolve q a b L`: linear solver.
* `WP.perturb` for a perturbation satisfying `RetardedBd`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Micro

set_option autoImplicit false

public section

noncomputable section

open Set

variable {I J K : Type}

@[expose] section

abbrev Traj (I : Type) := ℝ → Arr I
abbrev TrajOp (I J : Type) := Traj I →ₗ[ℂ] Traj J

/-- Operator acting time-pointwise. -/
def instant : (ℝ → Op I J) →ₗ[ℂ] TrajOp I J where
  toFun A := LinearMap.pi fun t => A t ∘ₗ LinearMap.proj t
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem instant_apply (A : ℝ → Op I J) (y) (t) :
    instant A y t = A t (y t) := rfl

/-- Derivative equation coordinatewise within `T`, including endpoints. -/
def PathDerivOn (T : Set ℝ) (y y' : Traj I) : Prop :=
  ∀ i, ∀ t ∈ T, HasDerivWithinAt (fun s => y s i) (y' t i) T t

/-- Matrix entries continuous on `T`. -/
def EntryContinuousOn (T : Set ℝ) (A : ℝ → Op I J) : Prop :=
  ∀ j i, ContinuousOn (fun t => mat (A t) j i) T

/-- Derivative of matrix entries. -/
def EntryDerivOn (T : Set ℝ) (A A' : ℝ → Op I J) : Prop :=
  ∀ j i, ∀ t ∈ T, HasDerivWithinAt (fun s => mat (A s) j i) (mat (A' t) j i) T t

/-- Path ball predicate. -/
structure PathBall (T : Set ℝ) (q : ℝ → Gauge (Arr I)) (y : Traj I) (r : ℝ) : Prop where
  nonneg : 0 ≤ r
  cont : ContinuousOn y T
  bound (t) : t ∈ T → q t (y t) r

/-- Weak continuity + sup bound. No constraint outside `T`. -/
def pg (T : Set ℝ) (q : ℝ → Gauge (Arr I)) : Gauge (Traj I) := ⟨PathBall T q⟩

/-- Good family of gauges. -/
structure PathGood (T : Set ℝ) (q : ℝ → Gauge (Arr I)) : Prop where
  valid (t) : t ∈ T → (q t).Valid
  smul (t) : t ∈ T → ∀ (z : ℂ) ⦃x r⦄, q t x r → q t (z • x) (‖z‖ * r)
  closed (t) : t ∈ T → ∀ r, IsClosed {x | q t x r}
  coord (i : I) : ∃ C : ℝ, ∀ t ∈ T, ∀ ⦃x r⦄, q t x r → ‖x i‖ ≤ C * r

/-- Trajectory solving the linear IVP. -/
structure TrajSol (q : ℝ → Gauge (Arr I)) (a b : ℝ) (L : TrajOp I I)
    (x : Arr I) (f y : Traj I) : Prop where
  mem : (pg (Icc a b) q).mem y
  init : y a = x
  deriv : PathDerivOn (Icc a b) y (L y + f)

/-- Linear wellposedness forward for `y' = L y + f` on `[a,b]`.
No axiom about causality of `L`: equation uses full path `y`.
The estimate implies uniqueness (on `[a,b]`) and bounded dependence for
the initial-value problem. -/
structure WP (q : ℝ → Gauge (Arr I)) (a b : ℝ) (L : TrajOp I I) (C : ℝ) : Prop where
  le : a ≤ b
  good : PathGood (Icc a b) q
  nonneg : 0 ≤ C
  ex {x f} : (q a).mem x → (pg (Icc a b) q).mem f → ∃ y, TrajSol q a b L x f y
  est {x f y r t} {d : ℝ → ℝ} :
    TrajSol q a b L x f y → (pg (Icc a b) q).mem f →
    q a x r → t ∈ Icc a b → ContinuousOn d (Icc a t) →
    (∀ u ∈ Icc a t, q u (f u) (d u)) →
    q t (y t) (C * (r + ∫ u in a..t, d u))

end

variable {S T : Set ℝ} {q : ℝ → Gauge (Arr I)} {a b C : ℝ} {L : TrajOp I I}
  {x : Arr I} {y z f : Traj I} {r : ℝ}

/-! ## Weak derivatives -/

namespace PathDerivOn

variable {y' z' : Traj I}

theorem continuousOn (h : PathDerivOn T y y') : ContinuousOn y T :=
  continuousOn_pi.mpr fun i t ht => (h i t ht).continuousWithinAt

theorem mono (h : PathDerivOn T y y') (hst : S ⊆ T) : PathDerivOn S y y' :=
  fun i t ht => (h i t (hst ht)).mono hst

theorem congr_deriv (h : PathDerivOn T y y') (he : EqOn y' z' T) :
    PathDerivOn T y z' := fun i t ht => he ht ▸ h i t ht

theorem congr (h : PathDerivOn T y y') (he : EqOn y z T) (he' : EqOn y' z' T) :
    PathDerivOn T z z' :=
  fun i t ht => (h.congr_deriv he' i t ht).congr
    (fun _ hs => congrFun (he hs).symm i) (congrFun (he ht).symm i)

theorem const (T : Set ℝ) (x : Arr I) : PathDerivOn T (fun _ => x) 0 :=
  fun _ _ _ => hasDerivWithinAt_const _ _ _

theorem zero (T : Set ℝ) : PathDerivOn T (0 : Traj I) 0 := const T 0

theorem add (h : PathDerivOn T y y') (g : PathDerivOn T z z') :
    PathDerivOn T (y + z) (y' + z') := fun i t ht => (h i t ht).add (g i t ht)

theorem sub (h : PathDerivOn T y y') (g : PathDerivOn T z z') :
    PathDerivOn T (y - z) (y' - z') := fun i t ht => (h i t ht).sub (g i t ht)

theorem neg (h : PathDerivOn T y y') : PathDerivOn T (-y) (-y') :=
  fun i t ht => (h i t ht).neg

theorem const_smul (h : PathDerivOn T y y') (c : ℂ) :
    PathDerivOn T (c • y) (c • y') := fun i t ht => (h i t ht).const_smul c

theorem smul {p p' : ℝ → ℝ} (hp : ∀ t ∈ T, HasDerivWithinAt p (p' t) T t)
    (h : PathDerivOn T y y') :
    PathDerivOn T (fun t => p t • y t) (fun t => p t • y' t + p' t • y t) :=
  fun i t ht => (hp t ht).smul (h i t ht)

end PathDerivOn

theorem EntryContinuousOn.mono {A : ℝ → Op I J}
    (h : EntryContinuousOn T A) (hst : S ⊆ T) : EntryContinuousOn S A :=
  fun j i => (h j i).mono hst

theorem EntryDerivOn.cont {A A' : ℝ → Op I J}
    (h : EntryDerivOn T A A') : EntryContinuousOn T A :=
  fun j i t ht => (h j i t ht).continuousWithinAt

theorem EntryDerivOn.mono {A A' : ℝ → Op I J}
    (h : EntryDerivOn T A A') (hst : S ⊆ T) : EntryDerivOn S A A' :=
  fun j i t ht => (h j i t (hst ht)).mono hst

/-! ## Path gauges -/

theorem PathBall.mono (h : PathBall T q y r) (hst : S ⊆ T) : PathBall S q y r :=
  ⟨h.nonneg, h.cont.mono hst, fun t ht => h.bound t (hst ht)⟩

theorem PathBall.congr (h : PathBall T q y r) (he : EqOn y z T) : PathBall T q z r :=
  ⟨h.nonneg, h.cont.congr he.symm, fun t ht => he ht ▸ h.bound t ht⟩

theorem PathBall.mem (h : PathBall T q y r) : (pg T q).mem y := ⟨_, h⟩

theorem pathBall (h : pg T q y r) : PathBall T q y r := h

theorem pg_cont (h : (pg T q).mem y) : ContinuousOn y T :=
  let ⟨_, hy⟩ := h; hy.cont

theorem pg_eval (h : (pg T q).mem y) {t} (ht : t ∈ T) : (q t).mem (y t) :=
  let ⟨_, hy⟩ := h; ⟨_, hy.bound t ht⟩

theorem pg_mono (h : (pg T q).mem y) (hst : S ⊆ T) : (pg S q).mem y :=
  let ⟨_, hy⟩ := h; ⟨_, hy.mono hst⟩

theorem pg_congr (h : (pg T q).mem y) (he : EqOn y z T) : (pg T q).mem z :=
  let ⟨_, hy⟩ := h; ⟨_, hy.congr he⟩

theorem pg_valid (hq : ∀ t ∈ T, (q t).Valid) : (pg T q).Valid where
  nonneg _ _ h := h.nonneg
  mono _ _ _ h hrs :=
    ⟨h.nonneg.trans hrs, h.cont, fun t ht => (hq t ht).mono (h.bound t ht) hrs⟩
  closed _ r h :=
    ⟨le_of_forall_gt_imp_ge_of_dense (fun s hs => (h s hs).nonneg),
      (h _ (lt_add_one r)).cont, fun t ht => (hq t ht).closed fun s hs => (h s hs).bound t ht⟩
  zero := ⟨le_rfl, continuousOn_const, fun t ht => (hq t ht).zero⟩
  add _ _ _ _ hx hy :=
    ⟨add_nonneg hx.nonneg hy.nonneg, hx.cont.add hy.cont,
      fun t ht => (hq t ht).add (hx.bound t ht) (hy.bound t ht)⟩
  smul c _ _ hx :=
    ⟨mul_nonneg (abs_nonneg _) hx.nonneg, continuousOn_const.smul hx.cont,
      fun t ht => (hq t ht).smul c (hx.bound t ht)⟩

namespace PathGood

theorem mono (h : PathGood T q) (hst : S ⊆ T) : PathGood S q where
  valid t ht := h.valid t (hst ht)
  smul t ht := h.smul t (hst ht)
  closed t ht := h.closed t (hst ht)
  coord i := let ⟨_, hC⟩ := h.coord i; ⟨_, fun t ht => hC t (hst ht)⟩

variable (h : PathGood T q)
include h

theorem pgValid : (pg T q).Valid := pg_valid h.valid

theorem pg_smul (c : ℂ) (hy : PathBall T q y r) :
    PathBall T q (c • y) (‖c‖ * r) :=
  ⟨mul_nonneg (norm_nonneg _) hy.nonneg, continuousOn_const.smul hy.cont,
    fun t ht => h.smul t ht c (hy.bound t ht)⟩

theorem pg_smul_mem (c : ℂ) (hy : (pg T q).mem y) : (pg T q).mem (c • y) :=
  let ⟨_, hyr⟩ := hy; ⟨_, h.pg_smul c hyr⟩

theorem sep {t} (ht : t ∈ T) : (q t).Separated := by
  intro x hx
  funext i
  obtain ⟨C, hC⟩ := h.coord i
  exact norm_le_zero_iff.mp (by simpa only [mul_zero] using hC t ht hx)

theorem pg_zero_iff : pg T q y 0 ↔ EqOn y 0 T :=
  ⟨fun hy t ht => h.sep ht (hy.bound t ht), fun he => h.pgValid.zero.congr he.symm⟩

theorem pg_sub_zero_iff : pg T q (y - z) 0 ↔ EqOn y z T := by
  rw [h.pg_zero_iff]
  exact ⟨fun he t ht => sub_eq_zero.mp (he ht), fun he t ht => sub_eq_zero.mpr (he ht)⟩

end PathGood

/-! ## Wellposedness API -/

namespace TrajSol

variable {x' : Arr I} {f' y' : Traj I}

theorem of_deriv (hy : (pg (Icc a b) q).mem y)
    (hd : PathDerivOn (Icc a b) y (L y + f)) : TrajSol q a b L (y a) f y :=
  ⟨hy, rfl, hd⟩

theorem restrict {c d : ℝ} (hy : TrajSol q a b L x f y) (h : Icc c d ⊆ Icc a b) :
    TrajSol q c d L (y c) f y :=
  ⟨pg_mono hy.mem h, rfl, hy.deriv.mono h⟩

variable (hq : PathGood (Icc a b) q)
include hq

theorem zero : TrajSol q a b L 0 0 0 where
  mem := hq.pgValid.zero_mem
  init := rfl
  deriv := by rw [map_zero, add_zero]; exact .zero _

theorem add (hy : TrajSol q a b L x f y) (hy' : TrajSol q a b L x' f' y') :
    TrajSol q a b L (x + x') (f + f') (y + y') where
  mem := hq.pgValid.add_mem hy.mem hy'.mem
  init := congrArg₂ (· + ·) hy.init hy'.init
  deriv := by rw [map_add, add_add_add_comm]; exact hy.deriv.add hy'.deriv

theorem sub (hy : TrajSol q a b L x f y) (hy' : TrajSol q a b L x' f' y') :
    TrajSol q a b L (x - x') (f - f') (y - y') where
  mem := hq.pgValid.sub_mem hy.mem hy'.mem
  init := congrArg₂ (· - ·) hy.init hy'.init
  deriv := by rw [map_sub, sub_add_sub_comm]; exact hy.deriv.sub hy'.deriv

theorem smul (hy : TrajSol q a b L x f y) (c : ℂ) :
    TrajSol q a b L (c • x) (c • f) (c • y) where
  mem := hq.pg_smul_mem c hy.mem
  init := congrArg (c • ·) hy.init
  deriv := by rw [map_smul, ← smul_add]; exact hy.deriv.const_smul c

end TrajSol

namespace WP

variable (h : WP q a b L C)
include h

theorem left : a ∈ Icc a b := left_mem_Icc.mpr h.le
theorem right : b ∈ Icc a b := right_mem_Icc.mpr h.le

theorem pgValid : (pg (Icc a b) q).Valid := h.good.pgValid
theorem valid {t} (ht : t ∈ Icc a b) : (q t).Valid := h.good.valid _ ht
theorem initValid : (q a).Valid := h.valid h.left

theorem mono {D} (hle : C ≤ D) : WP q a b L D where
  le := h.le
  good := h.good
  nonneg := h.nonneg.trans hle
  ex := h.ex
  est hy hf hx ht hd hfd := (h.valid ht).mono (h.est hy hf hx ht hd hfd)
    (mul_le_mul_of_nonneg_right hle <| add_nonneg (h.initValid.nonneg hx) <|
      intervalIntegral.integral_nonneg ht.1 fun u hu =>
        (h.valid ⟨hu.1, hu.2.trans ht.2⟩).nonneg (hfd u hu))

theorem est_const (hy : TrajSol q a b L x f y) (hf : (pg (Icc a b) q).mem f)
    (hx : q a x r) {t s : ℝ} (ht : t ∈ Icc a b)
    (hf' : ∀ u ∈ Icc a t, q u (f u) s) :
    q t (y t) (C * (r + (t - a) * s)) := by
  simpa only [intervalIntegral.integral_const, smul_eq_mul] using
    h.est hy hf hx ht continuousOn_const hf'

theorem bound (hy : TrajSol q a b L x f y) (hx : q a x r) {s : ℝ}
    (hf : PathBall (Icc a b) q f s) :
    PathBall (Icc a b) q y (C * (r + (b - a) * s)) where
  nonneg := mul_nonneg h.nonneg <| add_nonneg (h.initValid.nonneg hx)
    (mul_nonneg (sub_nonneg.mpr h.le) hf.nonneg)
  cont := pg_cont hy.mem
  bound _ ht := (h.valid ht).mono
    (h.est_const hy hf.mem hx ht (hf.mono (Icc_subset_Icc_right ht.2)).bound) <|
    mul_le_mul_of_nonneg_left (by gcongr; exacts [hf.nonneg, ht.2]) h.nonneg

theorem bound_zero (hy : TrajSol q a b L x 0 y) (hx : q a x r) :
    PathBall (Icc a b) q y (C * r) := by
  simpa only [mul_zero, add_zero] using h.bound hy hx h.pgValid.zero

theorem unique (hy : TrajSol q a b L x f y) (hz : TrajSol q a b L x f z) :
    EqOn y z (Icc a b) := by
  have hd := hy.sub h.good hz
  rw [sub_self, sub_self] at hd
  have h0 := h.bound_zero hd h.initValid.zero
  rw [mul_zero] at h0
  exact h.good.pg_sub_zero_iff.mp h0

end WP

/-! ## Linear solver -/

/-- Choice of linear section for an arbitrary linear relation. -/
theorem linear_choice {k E F : Type} [Field k]
    [AddCommGroup E] [Module k E] [AddCommGroup F] [Module k F]
    (P : E → F → Prop) (hz : P 0 0)
    (ha : ∀ ⦃x y u v⦄, P x u → P y v → P (x + y) (u + v))
    (hs : ∀ (c : k) ⦃x u⦄, P x u → P (c • x) (c • u)) :
    ∃ R : E →ₗ[k] F, ∀ ⦃x⦄, (∃ u, P x u) → P x (R x) := by
  let S : Submodule k (E × F) := {
    carrier := {p | P p.1 p.2}
    zero_mem' := hz
    add_mem' := fun hx hy => ha hx hy
    smul_mem' := fun c _ hx => hs c hx
  }
  let f := LinearMap.fst k E F ∘ₗ S.subtype
  obtain ⟨g, hg⟩ := f.rangeRestrict.exists_rightInverse_of_surjective f.range_rangeRestrict
  obtain ⟨R, hR⟩ := (LinearMap.snd k E F ∘ₗ S.subtype ∘ₗ g).exists_extend
  refine ⟨R, ?_⟩
  rintro x ⟨u, hu⟩
  let p : LinearMap.range f := ⟨x, ⟨⟨(x, u), hu⟩, rfl⟩⟩
  have he : R x = (g p).val.2 := DFunLike.congr_fun hR p
  have he' : (g p).val.1 = x := congrArg Subtype.val (DFunLike.congr_fun hg p)
  rw [he, ← he']
  exact (g p).property

private theorem wpSolve_exists (q : ℝ → Gauge (Arr I)) (a b : ℝ) (L : TrajOp I I) :
    ∃ R : Arr I × Traj I →ₗ[ℂ] Traj I, PathGood (Icc a b) q →
      ∀ x f, (∃ y, TrajSol q a b L x f y) → TrajSol q a b L x f (R (x, f)) := by
  by_cases h : PathGood (Icc a b) q
  · obtain ⟨R, hR⟩ := linear_choice (k := ℂ)
      (fun p : Arr I × Traj I => TrajSol q a b L p.1 p.2)
      (.zero h) (fun _ _ _ _ => TrajSol.add h) (fun c _ _ hy => hy.smul h c)
    exact ⟨R, fun _ x f => @hR (x, f)⟩
  · exact ⟨0, fun h' => (h h').elim⟩

/-- Linear solver on the data for `WP`, defined everywhere. -/
def wpSolve (q : ℝ → Gauge (Arr I)) (a b : ℝ) (L : TrajOp I I) :
    Arr I × Traj I →ₗ[ℂ] Traj I :=
  (wpSolve_exists q a b L).choose

theorem wpSolve_sol (hq : PathGood (Icc a b) q) (h : ∃ y, TrajSol q a b L x f y) :
    TrajSol q a b L x f (wpSolve q a b L (x, f)) :=
  (wpSolve_exists q a b L).choose_spec hq x f h

/-- Homogeneous propagator from `a` to `b`. -/
@[expose] def wpFlow (q : ℝ → Gauge (Arr I)) (a b : ℝ) (L : TrajOp I I) : Op I I :=
  LinearMap.proj b ∘ₗ wpSolve q a b L ∘ₗ LinearMap.inl ℂ _ _

theorem wpFlow_apply : wpFlow q a b L x = wpSolve q a b L (x, 0) b := rfl

namespace WP

variable (h : WP q a b L C)
include h

theorem solve (hx : (q a).mem x) (hf : (pg (Icc a b) q).mem f) :
    TrajSol q a b L x f (wpSolve q a b L (x, f)) :=
  wpSolve_sol h.good (h.ex hx hf)

theorem solve_eq (hy : TrajSol q a b L x f y) :
    EqOn (wpSolve q a b L (x, f)) y (Icc a b) :=
  h.unique (wpSolve_sol h.good ⟨_, hy⟩) hy

theorem flow_bound (hx : q a x r) : q b (wpFlow q a b L x) (C * r) :=
  (h.bound_zero (h.solve ⟨_, hx⟩ h.pgValid.zero_mem) hx).bound b h.right

theorem flow_eq (hy : TrajSol q a b L x 0 y) : wpFlow q a b L x = y b :=
  h.solve_eq hy h.right

end WP

/-! ## Completeness -/

open Filter Topology

theorem PathGood.pgComplete (h : PathGood T q) : (pg T q).Complete := by
  intro f hf hc
  have hu (i) : UniformCauchySeqOn (fun n t => f n t i) atTop T := by
    refine Metric.uniformCauchySeqOn_iff.mpr fun ε hε => ?_
    obtain ⟨c, hc'⟩ := h.coord i
    have hp : 0 < |c| + 1 := by positivity
    have hd := div_pos hε hp
    obtain ⟨n, hn⟩ := hc _ hd
    refine ⟨n, fun m hm l hl t ht => ?_⟩
    rw [dist_eq_norm]
    refine (hc' t ht ((hn m hm l hl).bound t ht)).trans_lt ?_
    calc
      _ < (|c| + 1) * _ := mul_lt_mul_of_pos_right
        ((le_abs_self c).trans_lt (lt_add_one _)) hd
      _ = ε := mul_div_cancel₀ _ hp.ne'
  let y : Traj I := fun t i => limUnder atTop fun n => f n t i
  have ht (i t) (ht : t ∈ T) : Tendsto (fun n => f n t i) atTop (𝓝 (y t i)) :=
    ((hu i).cauchySeq ht).tendsto_limUnder
  have hcont : ContinuousOn y T :=
    continuousOn_pi.mpr fun i =>
      ((hu i).tendstoUniformlyOn_of_tendsto (ht i)).continuousOn
        (Eventually.of_forall fun n => continuousOn_pi.mp (pg_cont (hf n)) i).frequently
  have ht' : (pg T q).Tendsto f atTop y := by
    intro ε hε
    obtain ⟨n, hn⟩ := hc ε hε
    filter_upwards [eventually_ge_atTop n] with m hm
    refine ⟨hε.le, (pg_cont (hf m)).sub hcont, fun t hT => ?_⟩
    have hy : Tendsto (fun l => f l t) atTop (𝓝 (y t)) :=
      tendsto_pi_nhds.mpr fun i => ht i t hT
    exact (h.closed t hT ε).mem_of_tendsto (hy.const_sub (f m t))
      ((eventually_ge_atTop n).mono fun l hl => (hn m hm l hl).bound t hT)
  obtain ⟨n, hn⟩ := (ht' 1 zero_lt_one).exists
  exact ⟨y, by simpa using h.pgValid.sub_mem (hf n) ⟨_, hn⟩, ht'⟩

/-! ## Perturbation -/

/-- A bounded retarded (causal) trajectory operator over a closed interval:
maps allowed paths to allowed paths, with bound on every prefix. No condition on
paths inadmissible on the whole interval. -/
structure RetardedBd (q : ℝ → Gauge (Arr I)) (p : ℝ → Gauge (Arr J)) (a b : ℝ)
    (B : TrajOp I J) (N : ℝ) : Prop where
  nonneg : 0 ≤ N
  prefix_bound {y t r} :
    (pg (Icc a b) q).mem y → t ∈ Icc a b →
    PathBall (Icc a t) q y r → PathBall (Icc a t) p (B y) (N * r)

variable {N : ℝ}

namespace RetardedBd

variable {p : ℝ → Gauge (Arr J)} {B : TrajOp I J}

theorem bound (h : RetardedBd q p a b B N) (hab : a ≤ b)
    (hy : PathBall (Icc a b) q y r) : PathBall (Icc a b) p (B y) (N * r) :=
  h.prefix_bound hy.mem (right_mem_Icc.mpr hab) hy

theorem mem (h : RetardedBd q p a b B N) (hab : a ≤ b)
    (hy : (pg (Icc a b) q).mem y) : (pg (Icc a b) p).mem (B y) :=
  let ⟨_, hyr⟩ := hy; (h.bound hab hyr).mem

theorem causal (h : RetardedBd q p a b B N)
    (hq : PathGood (Icc a b) q) (hp : PathGood (Icc a b) p)
    (hy : (pg (Icc a b) q).mem y) (hz : (pg (Icc a b) q).mem z)
    {t} (ht : t ∈ Icc a b)
    (he : EqOn y z (Icc a t)) : EqOn (B y) (B z) (Icc a t) := by
  have hs : Icc a t ⊆ Icc a b := Icc_subset_Icc_right ht.2
  have he' := h.prefix_bound (hq.pgValid.sub_mem hy hz) ht
    ((hq.mono hs).pg_sub_zero_iff.mpr he)
  rw [map_sub, mul_zero] at he'
  exact (hp.mono hs).pg_sub_zero_iff.mp he'

theorem of_instant {A : ℝ → Op I J} (hN : 0 ≤ N)
    (hbd : ∀ t ∈ Icc a b, ∀ ⦃x r⦄, q t x r → p t (A t x) (N * r))
    (hcont : ∀ y, (pg (Icc a b) q).mem y → ContinuousOn (instant A y) (Icc a b)) :
    RetardedBd q p a b (instant A) N where
  nonneg := hN
  prefix_bound hy ht hyr := ⟨mul_nonneg hN hyr.nonneg,
    (hcont _ hy).mono (Icc_subset_Icc_right ht.2),
    fun u hu => hbd u ⟨hu.1, hu.2.trans ht.2⟩ (hyr.bound u hu)⟩

theorem comp {p' : ℝ → Gauge (Arr K)} {B' : TrajOp J K} {N'}
    (h' : RetardedBd p p' a b B' N') (h : RetardedBd q p a b B N) :
    RetardedBd q p' a b (B' ∘ₗ B) (N' * N) where
  nonneg := mul_nonneg h'.nonneg h.nonneg
  prefix_bound hy ht hyr := by
    rw [mul_assoc]
    exact h'.prefix_bound (h.mem (ht.1.trans ht.2) hy) ht (h.prefix_bound hy ht hyr)

end RetardedBd

namespace WP

-- Bielecki trick: contract the perturbed integral-equation operator in a gauge
-- decreasing exponentially in time. No need to cut the interval in pieces.

private def weight (a k t : ℝ) : ℝ := Real.exp (k * (t - a))

private def bq (q : ℝ → Gauge (Arr I)) (a k t : ℝ) : Gauge (Arr I) :=
  ⟨fun x r => q t x (weight a k t * r)⟩

variable {k : ℝ}

private theorem weight_pos {t} : 0 < weight a k t := Real.exp_pos _

private theorem weight_mono (h : 0 < k) : Monotone (weight a k) :=
  fun _ _ ht => Real.exp_le_exp.mpr
    (mul_le_mul_of_nonneg_left (sub_le_sub_right ht a) h.le)

private theorem one_le_weight (h : 0 < k) {t} (ht : a ≤ t) : 1 ≤ weight a k t :=
  Real.one_le_exp (mul_nonneg h.le (sub_nonneg.mpr ht))

private theorem weight_cont : Continuous (weight a k) :=
  (continuous_const.mul (continuous_id.sub continuous_const)).rexp

private theorem weight_integral :
    k * (∫ t in a..b, weight a k t) ≤ weight a k b := by
  have hd (t) : HasDerivAt (weight a k) (k * weight a k t) t := by
    rw [mul_comm]
    unfold weight
    simpa only [mul_one] using (((hasDerivAt_id' t).sub_const a).const_mul k).exp
  rw [← intervalIntegral.integral_const_mul]
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hd t)
    ((continuous_const.mul weight_cont).intervalIntegrable _ _)]
  exact sub_le_self _ weight_pos.le

private theorem bq_good (h : PathGood (Icc a b) q) (hk : 0 < k) :
    PathGood (Icc a b) (bq q a k) where
  valid t ht :=
    have hp : 0 < weight a k t := weight_pos
    have v := h.valid t ht
    {
      nonneg := fun _ _ hx => nonneg_of_mul_nonneg_right (v.nonneg hx) hp
      mono := fun _ _ _ hx hrs => v.mono hx (mul_le_mul_of_nonneg_left hrs hp.le)
      closed := fun _ _ hx => v.closed fun s hs => by
        have hq : q t _ _ := hx _ ((lt_div_iff₀' hp).mpr hs)
        rwa [mul_div_cancel₀ _ hp.ne'] at hq
      zero := v.zero_of_nonneg (mul_nonneg hp.le le_rfl)
      add := fun x y _ _ hx hy => show q t (x + y) _ from by rw [mul_add]; exact v.add hx hy
      smul := fun c x _ hx => show q t (c • x) _ from by rw [mul_left_comm]; exact v.smul c hx
    }
  closed t ht r := h.closed t ht (weight a k t * r)
  smul t ht c x _ hx :=
    show q t (c • x) _ from by rw [mul_left_comm]; exact h.smul t ht c hx
  coord i := by
    obtain ⟨c, hc⟩ := h.coord i
    refine ⟨|c| * weight a k b, fun t ht x r hx => (hc t ht hx).trans ?_⟩
    rw [← mul_assoc]
    apply mul_le_mul_of_nonneg_right
    · exact mul_le_mul (le_abs_self _) (weight_mono hk ht.2) weight_pos.le (abs_nonneg _)
    · exact nonneg_of_mul_nonneg_right ((h.valid t ht).nonneg hx) weight_pos

private theorem bq_mem (h : PathGood (Icc a b) q) (hk : 0 < k)
    (hy : (pg (Icc a b) q).mem y) : (pg (Icc a b) (bq q a k)).mem y :=
  let ⟨r, hyr⟩ := hy
  ⟨r, hyr.nonneg, hyr.cont, fun _ ht => (h.valid _ ht).mono (hyr.bound _ ht)
    (le_mul_of_one_le_left hyr.nonneg (one_le_weight hk ht.1))⟩

private theorem of_bq (h : PathGood (Icc a b) q) (hk : 0 < k)
    (hy : PathBall (Icc a b) (bq q a k) y r) :
    PathBall (Icc a b) q y (weight a k b * r) :=
  ⟨mul_nonneg weight_pos.le hy.nonneg, hy.cont, fun _ ht =>
    (h.valid _ ht).mono (hy.bound _ ht)
      (mul_le_mul_of_nonneg_right (weight_mono hk ht.2) hy.nonneg)⟩

open MeasureTheory

private theorem integral_mono_right {d : ℝ → ℝ}
    (hd : ContinuousOn d (Icc a b)) (hn : ∀ t ∈ Icc a b, 0 ≤ d t) {t} (ht : t ∈ Icc a b) :
    (∫ u in a..t, d u) ≤ ∫ u in a..b, d u :=
  intervalIntegral.integral_mono_interval le_rfl ht.1 ht.2
    ((ae_restrict_mem measurableSet_Ioc).mono fun _ hu => hn _ ⟨hu.1.le, hu.2⟩)
    (hd.intervalIntegrable_of_Icc (ht.1.trans ht.2))

private theorem bq_algebra {r D D' I w R : ℝ} (hk : 0 < k) (hK : 2 * C * N ≤ k)
    (hc : 0 ≤ C) (hn : 0 ≤ N) (hs : 0 ≤ r + D) (hR : 0 ≤ R)
    (hw : 1 ≤ w) (hi : k * I ≤ w) (hd : D' ≤ D) :
    C * (r + (D' + N * (I * R))) ≤ w * (C * (r + D) + (1 / 2) * R) := by
  rw [← add_assoc, mul_add, mul_add w]
  refine add_le_add ((mul_le_mul_of_nonneg_left (by gcongr : r + D' ≤ r + D) hc).trans
    (le_mul_of_one_le_left (mul_nonneg hc hs) hw)) ?_
  simp only [← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ hR
  apply le_of_mul_le_mul_right _ hk
  calc
    _ = (2 * C * N) * (k * I) / 2 := by ring
    _ ≤ (2 * C * N) * w / 2 := by gcongr
    _ ≤ k * w / 2 := by gcongr
    _ = _ := by ring

variable (h : WP q a b L C) {B : TrajOp I I} (hB : RetardedBd q q a b B N)
include h hB

private theorem bq_est (hk : 0 < k) (hK : 2 * C * N ≤ k)
    (hy : TrajSol q a b L x (f + B z) y) (hx : q a x r)
    (hf : (pg (Icc a b) q).mem f) (hz : (pg (Icc a b) q).mem z)
    {t} (ht : t ∈ Icc a b) {d : ℝ → ℝ} (hd : ContinuousOn d (Icc a t))
    (hfd : ∀ u ∈ Icc a t, q u (f u) (d u))
    {R} (hzR : PathBall (Icc a t) (bq q a k) z R) :
    PathBall (Icc a t) (bq q a k) y (C * (r + ∫ u in a..t, d u) + (1 / 2) * R) := by
  have ht' : Icc a t ⊆ Icc a b := Icc_subset_Icc_right ht.2
  have hn (u) (hu : u ∈ Icc a t) := (h.valid (ht' hu)).nonneg (hfd u hu)
  have hs : 0 ≤ r + ∫ u in a..t, d u :=
    add_nonneg (h.initValid.nonneg hx) (intervalIntegral.integral_nonneg ht.1 hn)
  have hd' (u) (hu : u ∈ Icc a t) :
      q u ((f + B z) u) (d u + N * (weight a k u * R)) :=
    (h.valid (ht' hu)).add (hfd u hu)
      ((hB.prefix_bound hz (ht' hu)
        (of_bq (h.good.mono (Icc_subset_Icc_right (ht' hu).2)) hk
          (hzR.mono (Icc_subset_Icc_right hu.2)))).bound u (right_mem_Icc.mpr hu.1))
  refine ⟨add_nonneg (mul_nonneg h.nonneg hs) (mul_nonneg (by norm_num) hzR.nonneg),
    (pg_cont hy.mem).mono ht', fun u hu => ?_⟩
  have hu' : Icc a u ⊆ Icc a t := Icc_subset_Icc_right hu.2
  have hw : Continuous fun v => N * (weight a k v * R) :=
    continuous_const.mul (weight_cont.mul continuous_const)
  have hb := h.est hy (h.pgValid.add_mem hf (hB.mem h.le hz)) hx (ht' hu)
    ((hd.mono hu').add hw.continuousOn) (fun v hv => hd' _ (hu' hv))
  simp only [Pi.add_apply] at hb
  rw [intervalIntegral.integral_add ((hd.mono hu').intervalIntegrable_of_Icc hu.1)
    (hw.intervalIntegrable a u), intervalIntegral.integral_const_mul,
    intervalIntegral.integral_mul_const] at hb
  exact (h.valid (ht' hu)).mono hb (bq_algebra hk hK h.nonneg hB.nonneg hs hzR.nonneg
    (one_le_weight hk hu.1) weight_integral (integral_mono_right hd hn hu))

private theorem perturb_ex (hk : 0 < k) (hK : 2 * C * N ≤ k)
    (hx : (q a).mem x) (hf : (pg (Icc a b) q).mem f) :
    ∃ y, TrajSol q a b (L + B) x f y := by
  let F (z) := wpSolve q a b L (x, f + B z)
  have hF {z} (hz : (pg (Icc a b) q).mem z) : TrajSol q a b L x (f + B z) (F z) :=
    h.solve hx (h.pgValid.add_mem hf (hB.mem h.le hz))
  have hg := bq_good h.good hk
  let p := pg (Icc a b) (bq q a k)
  have hc {z z' s R} (hz : p z R) (hz' : p z' R) (hd : p (z - z') s) :
      p (F z - F z') (1 / 2 * s) := by
    have h1 := (of_bq h.good hk hz).mem
    have h2 := (of_bq h.good hk hz').mem
    have hy : TrajSol q a b L 0 (0 + B (z - z')) (F z - F z') := by
      simpa only [sub_self, add_sub_add_left_eq_sub, map_sub, zero_add] using
        (hF h1).sub h.good (hF h2)
    have he := h.bq_est hB hk hK hy h.initValid.zero h.pgValid.zero_mem
      (h.pgValid.sub_mem h1 h2) h.right (d := fun _ => 0)
      continuousOn_const (fun _ ht => (h.valid ht).zero) hd
    rw [intervalIntegral.integral_zero, add_zero, mul_zero, zero_add] at he
    exact he
  obtain ⟨r, hr⟩ := bq_mem h.good hk (hF h.pgValid.zero_mem).mem
  have hr' : p (F 0) ((1 - 1 / 2) * (2 * r)) := by
    rw [← mul_assoc, show (1 - 1 / 2 : ℝ) * 2 = 1 by norm_num, one_mul]
    exact hr
  obtain ⟨z, hz, he⟩ := hg.pgValid.contraction hg.pgComplete (by norm_num) (by norm_num) hr'
    (fun _ _ _ => hc)
  have hz' := (of_bq h.good hk hz).mem
  have hy := hF hz'
  have he' := hB.causal h.good h.good hz' hy.mem h.right (hg.pg_sub_zero_iff.mp he)
  refine ⟨F z, hy.mem, hy.init, hy.deriv.congr_deriv (fun t ht => ?_)⟩
  simp only [LinearMap.add_apply, Pi.add_apply, he' ht]
  rw [add_assoc, add_comm (f t)]

/-- Stability under a bounded retarded perturbation. -/
theorem perturb_of_pos (hk : 0 < k) (hK : 2 * C * N ≤ k) :
    WP q a b (L + B) (Real.exp (k * (b - a)) * (2 * C)) where
  le := h.le
  good := h.good
  nonneg := mul_nonneg (Real.exp_pos _).le (mul_nonneg zero_le_two h.nonneg)
  ex := h.perturb_ex hB hk hK
  est := by
    intro x f y r t d hy hf hx ht hd hfd
    have hy' : TrajSol q a b L x (f + B y) y :=
      ⟨hy.mem, hy.init, by rw [add_comm f, ← add_assoc]; exact hy.deriv⟩
    have hs : Icc a t ⊆ Icc a b := Icc_subset_Icc_right ht.2
    have hq := h.good.mono hs
    have hv := (bq_good hq hk).pgValid
    have hb := hv.self (bq_mem hq hk (pg_mono hy.mem hs))
    have he := h.bq_est hB hk hK hy' hx hf hy.mem ht hd hfd hb
    have halg {R D : ℝ} (hR : R ≤ C * D + 1 / 2 * R) : R ≤ 2 * C * D := by
      rw [mul_assoc]; linarith only [hR]
    rw [mul_assoc]
    exact (h.valid ht).mono ((of_bq hq hk hb).bound t (right_mem_Icc.mpr ht.1))
      (mul_le_mul (weight_mono hk ht.2) (halg (hv.norm_le he))
        (hv.nonneg hb) weight_pos.le)

theorem perturb :
    WP q a b (L + B) (Real.exp ((2 * C * N + 1) * (b - a)) * (2 * C)) :=
  h.perturb_of_pos hB
    (add_pos_of_nonneg_of_pos
      (mul_nonneg (mul_nonneg zero_le_two h.nonneg) hB.nonneg) zero_lt_one)
    (lt_add_one _).le

end WP

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Micro
