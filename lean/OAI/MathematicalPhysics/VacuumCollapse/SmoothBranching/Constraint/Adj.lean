module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.FastInstances.FastInstances
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Constraint.ConstraintAdj
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Constraint.Change.ChangeAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManTends
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.FiniteType
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManTendsOps
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Tactic.ScopedNS
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManCoordsBasic
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PDE.Periodize
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PDE.SobolevFourier
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.VariesAt
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.LorSignatureTopology
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Matrix.PosDef

/-!
# Classical witness implies analytic witness (Zd1.2)

Assume density fails; adjoint regularity gives a nonzero classical annihilator.
Integrating by parts shows it solves the adjoint equation pointwise.
By finite-type propagation from the witness patch it vanishes, a contradiction.

Also includes a Green identity, characterizing solutions of the
adjoint kernel by testing on compactly supported variations
(`variation_zero`, `of_variation`).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Constraint.Adj

set_option autoImplicit false
noncomputable section

open SmoothBranching.Extensions
open scoped VacuumCollapse.Extensions.Matrix

section Propagation

/-! ## Propagation and stability via the finite type argument -/

open Change _root_.Set _root_.Filter
open FiniteType (Solution state state_zero)
open scoped Matrix.Norms.Elementwise Topology _root_.ContDiff
open scoped FastInstances FastInstances.Elementwise
sb_fix_matrix

variable {Λ : ℝ} {w : Pair} {y : Source} {S U : Set (V 3)} {x : V 3}

@[expose] public def systemDir (i j : Fin 3) : FiniteType.Mode 3 → Jet
  | .a => hDir i j
  | .b k => dDir i j k
  | .c => kDir i j

@[expose] public def systemCoeff (Λ : ℝ) (w : Pair) : FiniteType.Coeff 3 :=
  fun i j q => coef Λ w (systemDir i j q)

public theorem kernel_iff_solution (ho : IsOpen U) :
    AdjKernel Λ w y U ↔ ∀ z ∈ U, Solution (systemCoeff Λ w) y z := by
  constructor
  · exact fun h z hz => ⟨h.1.contDiffAt (ho.mem_nhds hz),
      fun i j => (h.2 z hz i j).1, fun i j => (h.2 z hz i j).2⟩
  · exact fun h => ⟨fun z hz => (h z hz).cd.contDiffWithinAt,
      fun z hz i j => ⟨(h z hz).sc i j, (h z hz).vec i j⟩⟩

theorem solution (h : AdjKernel Λ w y U) (ho : IsOpen U) (hx : x ∈ U) :
    ∀ᶠ z in 𝓝 x, Solution (systemCoeff Λ w) y z :=
  (ho.eventually_mem hx).mono ((kernel_iff_solution ho).mp h)

public theorem momentum_deriv (h : AdjKernel Λ w y U) (ho : IsOpen U) (hx : x ∈ U) (i j k : Fin 3) :
    pd k (pair y (coef Λ w (kDir i j))) x =
      pd k (pd j (vec y i)) x + pd k (pd i (vec y j)) x :=
  FiniteType.momentum_deriv (solution h ho hx) i j k

theorem vanish_state (h : AdjKernel Λ w y U) (ho : IsOpen U)
    (hc : ∀ z ∈ U, ∀ q, ContDiffAt ℝ 1 (coef Λ w q) z)
    (hs : IsPreconnected S) (hu : S ⊆ U) (hx : x ∈ S) (hz : state y x = 0) :
    EqOn y 0 S :=
  FiniteType.vanish (fun _ hp => solution h ho (hu hp))
    (fun p hp i j q => hc p (hu hp) (systemDir i j q)) hs hx hz

public theorem vanish_local (h : AdjKernel Λ w y U) (ho : IsOpen U)
    (hc : ∀ z ∈ U, ∀ q, ContDiffAt ℝ 1 (coef Λ w q) z)
    (hs : IsPreconnected S) (hu : S ⊆ U) (hx : x ∈ S) (hz : y =ᶠ[𝓝 x] 0) :
    EqOn y 0 S :=
  vanish_state h ho hc hs hu hx (state_zero hz)

public theorem vanish_jet (h : AdjKernel Λ w y U) (ho : IsOpen U)
    (hc : ∀ z ∈ U, ∀ q, ContDiffAt ℝ 1 (coef Λ w q) z)
    (hs : IsPreconnected S) (hu : S ⊆ U) (hx : x ∈ S)
    (hz : y x = 0) (hn : ∀ i, pd i (sc y) x = 0)
    (hv : ∀ i j, pd i (vec y j) x = pd j (vec y i) x) :
    EqOn y 0 S := by
  apply vanish_state h ho hc hs hu hx
  funext p
  rcases p with ⟨a, _ | j⟩
  · cases a <;> simp [state, FiniteType.field, hz]
  rcases a with _ | i
  · exact hn j
  change pd j (vec y i) x = 0
  have z (f : Source) : pair y f x = 0 := by simp [pair, sc, vec, hz]
  have eq := (h.2 x (hu hx) i j).2
  rw [momentum, z, hv i j] at eq
  linarith

open PDE in
theorem vanish {D : Set (V 3)} (h : AdjKernel Λ w y (interior D)) (hp : IsPeriodic y)
    (hc : ∀ q, ContDiff ℝ 1 (coef Λ w q)) (hw : AdjWitness Λ w D) :
    EqOn y 0 (interior D) := by
  intro x hx
  obtain ⟨n, W, hW, ho, ⟨z, hz, hz'⟩, hpatch⟩ := hw x hx
  let p := x + fun i => (n i : ℝ)
  let S := connectedComponentIn (interior D) p
  change z ∈ S at hz'
  have h0 := hpatch y (h.mono hW)
  have hpS : p ∈ S := by
    refine mem_connectedComponentIn ?_
    by_contra he
    simp [S, connectedComponentIn, he] at hz'
  rw [← hp x n]
  exact vanish_local h isOpen_interior (fun _ _ q => (hc q).contDiffAt)
    isPreconnected_connectedComponentIn (connectedComponentIn_subset _ _) hz'
    (h0.eventuallyEq_of_mem (ho.mem_nhds hz)) hpS

variable [Change.API] {I : Type} {l : Filter I} {f : I → ℝ} {v : I → Pair}

omit [Change.API] in
lemma affine (Λ : ℝ) :
    lower Λ = fun z => lower 0 z + Λ • (lower 1 z - lower 0 z) := by
  funext z
  rw [lower, lower, lower]
  refine Prod.ext ?_ ?_
  · simp only [Prod.fst_add, Prod.smul_fst, Prod.fst_sub, smul_eq_mul, extrinsic]
    ring
  · simp

public lemma tends_coef {n : ℕ∞ω} (hn : n + 1 ≤ ∞)
    (hf : Tendsto f l (𝓝 Λ)) (hv : TendsCAt (n + 1) l v w x)
    (hd : 0 < (w x).1.det) (q : Jet) :
    TendsCAt n l (fun i => coef (f i) (v i) q) (coef Λ w q) x := by
  have he : TendsCAt (n + 1) l (fun i => encode (v i)) (encode w) x :=
    hv.post ((Change.API.enc hd).of_le hn)
  let z := jet (encode w) x
  have hj : TendsCAt n l (fun i => jet (encode (v i))) (jet (encode w)) x := by
    unfold jet
    refine (he.of_le le_self_add).prodMk ?_
    exact TendsCAt.pi fun j => FiniteType.t_pd he.fst j
  have hz : 0 < z.1.1.det := show 0 < (toH (w x).1).det by
    rw [det_toH hd]
    exact pow_pos hd _
  have hl : TendsCAt (n + 1) l (fun i => lower (f i)) (lower Λ) z := by
    rw [funext (fun i => affine (f i)), affine Λ]
    have c t := ((Change.API.lower t hz).of_le hn).tendsCAt (l := l)
    exact (c 0).add ((tendsCAt_const hf).smul ((c 1).sub (c 0)))
  exact (hj.andThen (hl.fderiv_right le_rfl)).clm (ContinuousLinearMap.apply ℝ _ q)

public lemma cd_coef {k : ℕ} (hw : ContDiffAt ℝ (k + 1) w x)
    (hd : 0 < (w x).1.det) (q : Jet) :
    ContDiffAt ℝ k (coef Λ w q) x :=
  (tends_coef (l := pure ()) (WithTop.coe_le_coe.mpr le_top) tendsto_const_nhds hw.tendsCAt hd q).contDiffAt

public lemma boot {k : ℕ} (h : AdjKernel Λ w y U) (ho : IsOpen U) (hx : x ∈ U)
    (hw : ContDiffAt ℝ (k + 1) w x) (hd : 0 < (w x).1.det) :
    ContDiffAt ℝ (k + 1) y x :=
  FiniteType.boot (solution h ho hx) (fun i j q => cd_coef hw hd (systemDir i j q))

lemma normalized (ho : IsOpen U) (hc : IsPreconnected U) (hx : x ∈ U)
    (hw : ∀ z ∈ U, ContDiffAt ℝ 2 w z ∧ (w z).1.det > 0)
    (h : ¬ ∀ y, AdjKernel Λ w y U → EqOn y 0 U) :
    ∃ y, ‖state y x‖ = 1 ∧ ∀ z ∈ U, Solution (systemCoeff Λ w) y z := by
  push Not at h
  obtain ⟨y, hy, hn⟩ := h
  have hne : state y x ≠ 0 := fun hz => hn (vanish_state hy ho
    (fun p hp => cd_coef (k := 1) (hw p hp).1 (hw p hp).2)
    hc Subset.rfl hx hz)
  exact ⟨_, FiniteType.normalization hne, fun z hz => ((kernel_iff_solution ho).mp hy z hz).smul _⟩

public theorem kernel_stable {W : Set (V 3)}
    (ho : IsOpen U) (hc : IsPreconnected U)
    (hw : ∀ x ∈ U, 0 < (w x).1.det)
    (ho' : IsOpen W) (hne : W.Nonempty) (hsub : W ⊆ U)
    (h : ∀ y, AdjKernel Λ w y W → EqOn y 0 W)
    (ht : Tendsto f l (𝓝 Λ)) (hv : TendsCOn 2 l v w U)
    (he : ∀ᶠ i in l, ∀ x ∈ U, ContDiffAt ℝ 2 (v i) x ∧ (v i x).1.det > 0) :
    ∀ᶠ i in l, ∀ y, AdjKernel (f i) (v i) y U → EqOn y 0 U := by
  obtain ⟨x, hx⟩ := hne
  refine mem_iff_ultrafilter.mpr fun u hu => ?_
  change ∀ᶠ i in (u : Filter I), ∀ y, AdjKernel (f i) (v i) y U → EqOn y 0 U
  by_contra hn
  obtain ⟨Y, hY⟩ := ((((not_eventually.mp hn).eventually).and (he.filter_mono hu)).mono
    fun _ hi => normalized ho hc (hsub hx) hi.2 hi.1).choice
  have hs p (hp : p ∈ U) :
      ∀ᶠ z in (u : Filter I) ×ˢ 𝓝 p, Solution (systemCoeff (f z.1) (v z.1)) (Y z.1) z.2 := by
    filter_upwards [tendsto_fst.eventually hY, tendsto_snd.eventually (ho.eventually_mem hp)]
      with z hz hz'
    exact hz.2 _ hz'
  obtain ⟨y, _, h1, hy⟩ := FiniteType.compact
    (B := fun i => systemCoeff (f i) (v i)) (A := systemCoeff Λ w) ho hc (hsub hx) hs
    (fun p hp i j q => (tends_coef (n := 1) (by decide) ht (hv p hp)
      (hw p hp) (systemDir i j q)).filter_mono hu)
    (hY.mono fun _ e => e.1)
  have hz := h y ((kernel_iff_solution ho').mpr fun z hz => hy z (hsub hz))
  rw [state_zero (hz.eventuallyEq_of_mem (ho'.mem_nhds hx)), norm_zero] at h1
  exact zero_ne_one h1

end Propagation

/-!
Next is the integration by parts argument. We track formal transposes,
in both periodic and ordinary versions.
-/

open Change PDE _root_.Filter MeasureTheory _root_.Set
open scoped Matrix.Norms.Elementwise Topology _root_.ContDiff
open scoped FastInstances FastInstances.Elementwise
sb_fix_matrix

inductive Place
  | torus
  | space

def measure : Place → Measure (V 3)
  | .torus => vol
  | .space => volume

abbrev Scalar := V 3 → ℝ

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

structure Regular (p : Place) (U : Set (V 3)) (n : ℕ∞ω) (f : V 3 → E) : Prop where
  periodic : p = .torus → IsPeriodic f
  smooth : ∀ x ∈ U, ContDiffAt ℝ n f x

structure Test (p : Place) (U : Set (V 3)) (n : ℕ∞ω) (φ : V 3 → E) : Prop where
  periodic : p = .torus → IsPeriodic φ
  compact : p = .space → HasCompactSupport φ
  smooth : ContDiff ℝ n φ
  supp : tsupport φ ⊆ U

variable {p : Place} {U : Set (V 3)} {m n : ℕ∞ω}

section
variable {f φ : V 3 → E}

theorem Regular.lower (hf : Regular p U n f) (hm : m ≤ n) : Regular p U m f :=
  ⟨hf.periodic, fun x hx => (hf.smooth x hx).of_le hm⟩

theorem Test.lower (hφ : Test p U n φ) (hm : m ≤ n) : Test p U m φ :=
  { hφ with smooth := hφ.smooth.of_le hm }

theorem Test.comp (hφ : Test p U n φ) {g : E → F}
    (hg : ContDiff ℝ n g) (hz : g 0 = 0) : Test p U n (fun x => g (φ x)) :=
  ⟨fun h => (hφ.periodic h).comp g, fun h => (hφ.compact h).comp_left hz,
    hg.comp hφ.smooth, (tsupport_comp_subset hz φ).trans hφ.supp⟩

theorem Test.zero (hφ : Test p U n φ) (x : V 3) (hx : x ∉ U) :
    φ =ᶠ[𝓝 x] 0 :=
  notMem_tsupport_iff_eventuallyEq.mp (fun h => hx (hφ.supp h))

end

variable {f g φ : Scalar}

theorem Regular.deriv (hf : Regular p U n f) (i : Fin 3) (hm : m + 1 ≤ n) :
    Regular p U m (pd i f) :=
  ⟨fun h => (hf.periodic h).fderiv.comp (fun L => L (Pi.single i 1)),
   fun x hx => (hf.smooth x hx).pd i hm⟩

theorem Regular.neg (hf : Regular p U n f) : Regular p U n (fun x => -f x) :=
  ⟨fun h => (hf.periodic h).comp Neg.neg, fun x hx => (hf.smooth x hx).neg⟩

theorem Test.deriv (hφ : Test p U n φ) (i : Fin 3) (hm : m + 1 ≤ n) :
    Test p U m (pd i φ) :=
  ⟨fun h => (hφ.periodic h).fderiv.comp (fun L => L (Pi.single i 1)),
    fun h => (hφ.compact h).fderiv_apply ℝ _,
    hφ.smooth.pd i hm, (tsupport_fderiv_apply_subset ℝ _).trans hφ.supp⟩

theorem mul_periodic (hf : IsPeriodic f) (hg : IsPeriodic g) :
    IsPeriodic (fun x => f x * g x) :=
  (hf.prodMk hg).comp (fun p => p.1 * p.2)

theorem Test.mul_zero (hφ : Test p U n φ) (f : Scalar) (x : V 3) (hx : x ∉ U) :
    (fun y => φ y * f y) =ᶠ[𝓝 x] 0 := by
  filter_upwards [hφ.zero x hx] with y hy
  rw [hy, Pi.zero_apply, zero_mul]

theorem Test.mul (hφ : Test p U n φ) (hf : Regular p U n f) :
    Test p U n (fun x => φ x * f x) := by
  refine ⟨fun h => mul_periodic (hφ.periodic h) (hf.periodic h),
    fun h => (hφ.compact h).mul_right, ?_, tsupport_mul_subset_left.trans hφ.supp⟩
  refine contDiff_iff_contDiffAt.mpr fun x => ?_
  by_cases hx : x ∈ U
  · exact hφ.smooth.contDiffAt.mul (hf.smooth x hx)
  · exact contDiffAt_const.congr_of_eventuallyEq (hφ.mul_zero f x hx)

theorem Test.int (hφ : Test p U n φ) : Integrable φ (measure p) := by
  cases p with
  | torus => exact integrable_vol hφ.smooth.continuous
  | space =>
    rw [measure]
    exact hφ.smooth.continuous.integrable_of_hasCompactSupport (hφ.compact rfl)

theorem Regular.int (hf : Regular p U 0 f) (hφ : Test p U n φ) :
    Integrable (fun x => φ x * f x) (measure p) :=
  ((hφ.lower (by simp)).mul hf).int

theorem Test.int_deriv (hφ : Test p U 1 φ) (i : Fin 3) :
    (∫ x, pd i φ x ∂(measure p)) = 0 := by
  cases p with
  | torus => exact integral_fderiv (hφ.periodic rfl) hφ.smooth _
  | space =>
    have hi : Integrable φ volume := hφ.int
    have hd : Integrable (pd i φ) volume := (hφ.deriv i (m := 0) (by decide)).int
    rw [measure]
    simpa [pd] using integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
      (μ := volume) (f := fun _ => (1 : ℝ)) (g := φ) (v := Pi.single i 1)
      (by simp) (by simp only [one_mul]; exact hd) (by simpa using hi)
      (fun _ _ => differentiableAt_const _)
      (fun x _ => hφ.smooth.differentiable one_ne_zero x)

theorem parts (hf : Regular p U 1 f) (hφ : Test p U 1 φ) (i : Fin 3) :
    (∫ x, pd i φ x * f x ∂(measure p)) = ∫ x, φ x * -pd i f x ∂(measure p) := by
  have hf0 : Regular p U 0 f := hf.lower (by decide)
  have hd : Regular p U 0 (pd i f) := hf.deriv i (by decide)
  have eq x : pd i φ x * f x + φ x * pd i f x = pd i (fun y => φ y * f y) x := by
    by_cases hx : x ∈ U
    · rw [pd_fun_mul (hφ.smooth.differentiable (by decide) x)
        ((hf.smooth x hx).differentiableAt (by decide))]
    · rw [(hφ.mul_zero f x hx).pd_eq, (hφ.zero x hx).pd_eq, pd_zero,
        (hφ.zero x hx).self_of_nhds, Pi.zero_apply, zero_mul, zero_mul, add_zero]
  simp_rw [mul_neg]
  rw [integral_neg, eq_neg_iff_add_eq_zero,
    ← integral_add (hf0.int (hφ.deriv i (m := 0) (by decide))) (hd.int hφ)]
  simp_rw [eq]
  exact (hφ.mul hf).int_deriv i

/-! ## Tracking a formal transpose through the terms -/

/-- `Transpose p U A f` if `∫ A φ = ∫ φ * f` for test functions φ in U. -/
structure Transpose (p : Place) (U : Set (V 3)) (A : Scalar → Scalar) (f : Scalar) : Prop where
  reg : Regular p U 0 f
  int {φ : Scalar} : Test p U 2 φ → Integrable (A φ) (measure p)
  eq {φ : Scalar} : Test p U 2 φ → (∫ x, A φ x ∂(measure p)) = ∫ x, φ x * f x ∂(measure p)

namespace Transpose

variable {A B : Scalar → Scalar}

theorem mul (hf : Regular p U 0 f) : Transpose p U (fun ψ x => ψ x * f x) f :=
  ⟨hf, fun hφ => hf.int hφ, fun _ => rfl⟩

theorem add (ha : Transpose p U A f) (hb : Transpose p U B g) :
    Transpose p U (fun ψ x => A ψ x + B ψ x) (fun x => f x + g x) := by
  refine ⟨⟨fun h => (ha.reg.periodic h).add (hb.reg.periodic h),
    fun x hx => (ha.reg.smooth x hx).add (hb.reg.smooth x hx)⟩,
    fun hφ => (ha.int hφ).add (hb.int hφ), fun {φ} hφ => ?_⟩
  simp_rw [mul_add]
  rw [integral_add (ha.int hφ) (hb.int hφ), ha.eq hφ, hb.eq hφ,
    integral_add (ha.reg.int hφ) (hb.reg.int hφ)]

theorem sum {A : Fin 3 → Scalar → Scalar} {f : Fin 3 → Scalar}
    (ha : ∀ i, Transpose p U (A i) (f i)) :
    Transpose p U (fun ψ x => ∑ i, A i ψ x) (fun x => ∑ i, f i x) := by
  simp only [Fin.sum_univ_three]
  exact ((ha 0).add (ha 1)).add (ha 2)

theorem first (hf : Regular p U 1 f) (i : Fin 3) :
    Transpose p U (fun ψ x => pd i ψ x * f x) (fun x => -pd i f x) :=
  ⟨(hf.deriv i (by decide)).neg,
    fun hφ => (hf.lower (by decide)).int (hφ.deriv i (m := 1) (by decide)),
    fun hφ => parts hf (hφ.lower (by decide)) i⟩

theorem second (hf : Regular p U 2 f) (i j : Fin 3) :
    Transpose p U (fun ψ x => pd i (pd j ψ) x * f x) (pd j (pd i f)) := by
  have hd : Regular p U 1 (pd i f) := hf.deriv i (by decide)
  refine ⟨hd.deriv j (by decide),
    fun hφ => (hf.lower (by decide)).int
      ((hφ.deriv j (m := 1) (by decide)).deriv i (m := 0) (by decide)), fun hφ => ?_⟩
  rw [parts (hf.lower (by decide)) (hφ.deriv j (by decide)), parts hd.neg (hφ.lower (by decide))]
  simp only [pd_fun_neg, neg_neg]

theorem congr (ha : Transpose p U A f)
    (he : ∀ ψ, ContDiff ℝ 2 ψ → B ψ = A ψ) :
    Transpose p U B f :=
  ⟨ha.reg,
    fun hφ => (he _ hφ.smooth).symm ▸ ha.int hφ,
    fun hφ => by rw [he _ hφ.smooth, ha.eq hφ]⟩

end Transpose

def Detects (p : Place) (U : Set (V 3)) : Prop :=
  ∀ f : Scalar, Regular p U 0 f →
    (∀ ψ : Scalar, Test p U ∞ ψ → ∫ x, ψ x * f x ∂(measure p) = 0) →
    EqOn f 0 U

-- If all test integrals vanish then multiplying by a cutoff gives a
-- continuous periodic function with all Fourier coefficients zero.

theorem detects_torus (hu : ∀ x ∈ U, ∃ φ : Scalar, Test .torus U ∞ φ ∧ φ x ≠ 0) :
    Detects .torus U := by
  intro f hf hz x hxu
  obtain ⟨φ, ht, hx⟩ := hu x hxu
  let g y := φ y * f y
  have hg := (ht.lower (by decide)).mul hf
  have hc : Continuous g := hg.smooth.continuous
  suffices he : g = fun _ => 0 from
    (mul_eq_zero.mp (congrFun he x)).resolve_left hx
  refine eq_of_coeff_eq (hg.periodic rfl) hc
    (isPeriodic_const _) continuous_const fun k => ?_
  rw [coeff_zero]
  have h (L : ℂ →L[ℝ] ℝ) : L (PDE.coeff g k) = 0 := by
    have hf' : Regular .torus U ∞ (fun x => L (mode (-k) x)) :=
      ⟨fun _ => (isPeriodic_mode _).comp L,
        fun _ _ => (L.contDiff.comp (contDiff_mode _)).contDiffAt⟩
    have hi : Integrable (fun y => mode (-k) y * (g y : ℂ)) vol :=
      integrable_vol ((continuous_mode (-k)).mul (Complex.continuous_ofReal.comp hc))
    rw [PDE.coeff, ← L.integral_comp_comm hi]
    refine Eq.trans ?_ (hz _ (ht.mul hf'))
    congr 1
    funext y
    change L (_ * (g y : ℂ)) = _
    rw [mul_comm, ← Complex.real_smul, map_smul, smul_eq_mul]
    exact mul_right_comm _ _ _
  exact Complex.ext (h Complex.reCLM) (h Complex.imCLM)

theorem detects_space (ho : IsOpen U) : Detects .space U := by
  intro f hf hz x hx
  change f x = 0
  by_contra hn
  have pos : {y | 0 < f x * f y} ∈ 𝓝 x :=
    (continuousAt_const.mul (hf.smooth x hx).continuousAt)
      (Ioi_mem_nhds (mul_self_pos.mpr hn))
  obtain ⟨χ, hs, hc, hd, hr, he⟩ :=
    exists_contDiff_tsupport_subset (n := ⊤) (inter_mem (ho.mem_nhds hx) pos)
  have ht : Test .space U ∞ χ :=
    ⟨by simp, fun _ => hc, hd, hs.trans inter_subset_left⟩
  let ψ y := χ y * f x
  have hψ : Test .space U ∞ ψ :=
    ht.comp (contDiff_id.mul contDiff_const) (zero_mul _)
  have hg := (hψ.lower (by decide)).mul hf
  suffices 0 < ∫ y, ψ y * f y by exact this.ne' (hz ψ hψ)
  refine integral_pos_of_integrable_nonneg_nonzero hg.smooth.continuous hg.int
    (fun y => ?_) (x := x) ?_
  · change 0 ≤ χ y * f x * f y
    by_cases hy : χ y = 0
    · simp [hy]
    rw [mul_assoc]
    exact mul_nonneg (hr ⟨y, rfl⟩).1 (hs (subset_tsupport χ hy)).2.le
  · simp only [ψ, he, one_mul]
    exact mul_ne_zero hn hn

/-! ## Evaluating the linearized operator on symmetric component tests -/

def trial (φ : Scalar) (a b : Mat 3 3) : Pair :=
  fun x => φ x • (a, b)

def pairL (y : Source) (x : V 3) : (ℝ × V 3) →ₗ[ℝ] ℝ where
  toFun z := sc y x * z.1 + ∑ i, vec y i x * z.2 i
  map_add' u v := by simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply, mul_add,
    Finset.sum_add_distrib]; abel
  map_smul' c u := by
    simp only [Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, smul_eq_mul,
      RingHom.id_apply, mul_add, Finset.mul_sum, mul_left_comm c]

def pairCoef (Λ : ℝ) (w : Pair) (y : Source) (x : V 3) : Jet →ₗ[ℝ] ℝ :=
  (pairL y x).comp (fderiv ℝ (lower Λ) (jet (encode w) x)).toLinearMap

theorem pd_fst (hs : ContDiff ℝ 2 φ) (a b : Mat 3 3) (i : Fin 3) :
    pd i (fst (trial φ a b)) = fun x => pd i φ x • a :=
  funext fun x => pd_smul_const (hs.differentiable (by decide) x) a

theorem pd_snd (hs : ContDiff ℝ 2 φ) (a b : Mat 3 3) (i : Fin 3) (x : V 3) :
    pd i (snd (trial φ a b)) x = pd i φ x • b :=
  pd_smul_const (hs.differentiable (by decide) x) b

theorem pd_pd_fst (hs : ContDiff ℝ 2 φ) (a b : Mat 3 3) (i j : Fin 3) (x : V 3) :
    pd i (pd j (fst (trial φ a b))) x = pd i (pd j φ) x • a := by
  have h : ContDiff ℝ 1 (pd j φ) := hs.pd j (by decide)
  rw [pd_fst hs]
  exact pd_smul_const (h.differentiable (by decide) x) a

theorem L_h (hs : ContDiff ℝ 2 φ) (y : Source) (i j : Fin 3) (x : V 3) :
    pair y (L (trial φ (sym i j) 0)) x =
      pd i (pd j φ) x * sc y x + pd j (pd i φ) x * sc y x := by
  simp [pair, sc, vec, L, pd_pd_fst hs, pd_snd hs, sym,
    Matrix.single_apply, ite_and, mul_add, Finset.sum_add_distrib]
  ring

theorem L_k (hs : ContDiff ℝ 2 φ) (y : Source) (i j : Fin 3) (x : V 3) :
    pair y (L (trial φ 0 (sym i j))) x =
      pd j φ x * vec y i x + pd i φ x * vec y j x := by
  simp [pair, sc, vec, L, pd_pd_fst hs, pd_snd hs, sym,
    Matrix.single_apply, ite_and, mul_add, Finset.sum_add_distrib]
  ring

theorem jet_h (hs : ContDiff ℝ 2 φ) (i j : Fin 3) (x : V 3) :
    jet (trial φ (sym i j) 0) x =
      φ x • hDir i j + ∑ k, pd k φ x • dDir i j k := by
  simp only [jet, pd_fst hs, trial, hDir, dDir]
  refine Prod.ext ?_ (funext fun l => ?_)
  · simp [Prod.fst_sum]
  · simp [Prod.snd_sum, Finset.sum_apply, ← Pi.single_smul, Pi.single_apply]

theorem jet_k (hs : ContDiff ℝ 2 φ) (i j : Fin 3) (x : V 3) :
    jet (trial φ 0 (sym i j)) x = φ x • kDir i j := by
  simp only [jet, pd_fst hs, trial, kDir]
  refine Prod.ext rfl (funext fun l => ?_)
  simp

def testOp (Λ : ℝ) (w : Pair) (y : Source) (a b : Mat 3 3) (φ : Scalar) : Scalar :=
  pair y (L (trial φ a b) + DN Λ (encode w) (trial φ a b))

theorem testOp_eq (Λ : ℝ) (w : Pair) (y : Source) (a b : Mat 3 3) (φ : Scalar) (x : V 3) :
    testOp Λ w y a b φ x =
      pair y (L (trial φ a b)) x + pairCoef Λ w y x (jet (trial φ a b) x) :=
  (pairL y x).map_add _ _

/-! ## From annihilator to pointwise equations -/

theorem sym_isSymm (i j : Fin 3) : (sym i j).IsSymm := by
  simp [sym, Matrix.IsSymm, add_comm]

variable {Λ : ℝ} {w : Pair} {y : Source}

theorem transpose (hy : Regular p U 2 y)
    (hc : ∀ q, Regular p U 1 (coef Λ w q)) (i j : Fin 3) :
    Transpose p U (testOp Λ w y (sym i j) 0) (cofactor Λ w y i j) ∧
    Transpose p U (testOp Λ w y 0 (sym i j)) (momentum Λ w y i j) := by
  have scalar : Regular p U 2 (sc y) :=
    ⟨fun h => (hy.periodic h).comp Prod.fst, fun z hz => (hy.smooth z hz).fst⟩
  have vector i : Regular p U 1 (vec y i) :=
    ⟨fun h => (hy.periodic h).comp (fun p => p.2 i), fun z hz =>
      (contDiffAt_pi.mp (hy.smooth z hz).snd i).of_le (by decide)⟩
  have lowerReg q : Regular p U 1 (pair y (coef Λ w q)) := by
    constructor
    · intro h z k
      simp only [pair, sc, vec, hy.periodic h z k, (hc q).periodic h z k]
    · intro z hz
      have cd := (hc q).smooth z hz
      exact (((hy.smooth z hz).fst.of_le (by decide)).mul cd.fst).add
        (ContDiffAt.sum fun i _ =>
          ((vector i).smooth z hz).mul (contDiffAt_pi.mp cd.snd i))
  have zeroOrder q := Transpose.mul ((lowerReg q).lower (by decide))
  constructor
  · -- Adjoint tested against cofactor variations.
    have principal := (Transpose.second scalar i j).add (Transpose.second scalar j i)
    have gradTerm := Transpose.sum fun k => Transpose.first (lowerReg (dDir i j k)) k
    refine (principal.add ((zeroOrder (hDir i j)).add gradTerm)).congr fun ψ hψ => ?_
    funext z
    simp only [testOp_eq, L_h hψ, jet_h hψ, map_add, map_sum, map_smul]
    rfl
  · -- Adjoint tested against momentum variations.
    have principal := (Transpose.first (vector i) j).add (Transpose.first (vector j) i)
    refine (principal.add (zeroOrder (kDir i j))).congr fun ψ hψ => ?_
    funext z
    simp only [testOp_eq, L_k hψ, jet_k hψ, map_smul]
    rfl

def form (Λ : ℝ) (w : Pair) (y : Source) (u : Pair) : Scalar :=
  pair y (L u + DN Λ (encode w) u)

theorem of_weak (detect : Detects p U) (hy : Regular p U 2 y)
    (hc : ∀ q, Regular p U 1 (coef Λ w q))
    (hw : ∀ u : Pair, Test p U ∞ u → IsSymm u →
      (∫ x, form Λ w y u x ∂(measure p)) = 0) :
    AdjKernel Λ w y U := by
  refine ⟨fun z hz => (hy.smooth z hz).contDiffWithinAt, fun x hx i j => ?_⟩
  have step {a b : Mat 3 3} (ha : a.IsSymm) (hb : b.IsSymm)
      {f : Scalar} (ht : Transpose p U (testOp Λ w y a b) f) : f x = 0 := by
    refine detect f ht.reg (fun ψ hψ => ?_) hx
    rw [← ht.eq (hψ.lower (by decide))]
    exact hw (trial ψ a b) (hψ.comp (contDiff_id.smul contDiff_const) (zero_smul ℝ _))
      (fun _ => ⟨ha.smul _, hb.smul _⟩)
  obtain ⟨h₁, h₂⟩ := transpose hy hc i j
  exact ⟨step (sym_isSymm i j) Matrix.isSymm_zero h₁, step Matrix.isSymm_zero (sym_isSymm i j) h₂⟩

/-! ## The periodic witness -/

section
public theorem of_weak' [Ell.API] {Λ : ℝ} {w : Pair} {D : Set (V 3)} {y : Source}
    (hp : IsPeriodic w) (hs : ContDiff ℝ 48 w) (hv : Valid w) (hd : IsPeriodic fun x => x ∈ D)
    (hy : IsPeriodic y) (hy2 : ContDiffOn ℝ 2 y (interior D))
    (heq : ∀ u : Pair, IsPeriodic u → ContDiff ℝ ∞ u → IsSymm u → tsupport u ⊆ interior D →
      ∫ x, pair y (L u + DN Λ (encode w) u) x ∂vol = 0) :
    AdjKernel Λ w y (interior D) := by
  have hu := detects_torus (U := interior D) (by
    have hd' : IsPeriodicSet D := fun z k => iff_of_eq (hd z k)
    intro z hz
    obtain ⟨χ, h1, h2, _, h3, h4⟩ :=
      exists_contDiff_cutoff_at hd'.interior isOpen_interior hz
    refine ⟨χ, ⟨fun _ => h1, by simp, h2, ?_⟩, h3.self_of_nhds ▸ one_ne_zero⟩
    intro t ht
    by_contra hn
    exact (notMem_tsupport_iff_eventuallyEq.mpr (h4.filter_mono (nhds_le_nhdsSet hn))) ht)
  have hc (q) : Regular .torus (interior D) 1 (coef Λ w q) := by
    obtain ⟨h1, h2⟩ := Ell.API.coefficients (Λ := Λ) hp hs hv q
    exact ⟨fun _ => h1, fun _ _ => h2.contDiffAt.of_le (by decide)⟩
  exact of_weak hu
    ⟨fun _ => hy, fun _ hz => hy2.contDiffAt (isOpen_interior.mem_nhds hz)⟩ hc
    (fun u t e => heq u (t.periodic rfl) t.smooth e t.supp)

public theorem makeAPI [Ell.API] : API := by
  refine ⟨?_⟩
  intro Λ w D hp hs hv hd hw
  by_contra h
  obtain ⟨y, hy, hy2, ⟨x, hx, hne⟩, heq⟩ := Ell.API.failure hp hs hv hd h
  exact hne (vanish (of_weak' hp hs hv hd hy hy2 heq) hy
    (fun q => (Ell.API.coefficients hp hs hv q).2.of_le (by decide)) hw hx)

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.Constraint.Adj.makeAPI

end

/-! ## Conversely, adjoint solutions annihilate all variations -/

variable {u v : Pair}

theorem form_add (hu : ContDiff ℝ 2 u) (hv : ContDiff ℝ 2 v) :
    form Λ w y (u + v) = form Λ w y u + form Λ w y v := by
  have h₁ : ContDiff ℝ 2 (fst u) := hu.fst
  have h₂ : ContDiff ℝ 2 (fst v) := hv.fst
  have du (i) : ContDiff ℝ 1 (pd i (fst u)) := h₁.pd i (by decide)
  have dv (i) : ContDiff ℝ 1 (pd i (fst v)) := h₂.pd i (by decide)
  have a (i) : pd i (fst (u + v)) = pd i (fst u) + pd i (fst v) :=
    funext fun x => pd_add (h₁.differentiable (by decide) x) (h₂.differentiable (by decide) x)
  have b (i) : pd i (snd (u + v)) = pd i (snd u) + pd i (snd v) :=
    funext fun x => pd_add (hu.snd.differentiable (by decide) x)
      (hv.snd.differentiable (by decide) x)
  funext x
  have j : jet (u + v) x = jet u x + jet v x := by simp only [jet, a]; rfl
  have l : L (u + v) x = L u x + L v x := by
    have aa (i j) : pd i (pd j (fst (u + v))) x i j =
        pd i (pd j (fst u)) x i j + pd i (pd j (fst v)) x i j := by
      rw [a]
      exact congrArg (fun M : Mat 3 3 => M i j)
        (pd_add (i := i) ((du j).differentiable one_ne_zero x)
          ((dv j).differentiable one_ne_zero x))
    simp only [L, b, aa, Pi.add_apply, Matrix.add_apply, Finset.sum_add_distrib]
    rfl
  have d : DN Λ (encode w) (u + v) x = DN Λ (encode w) u x + DN Λ (encode w) v x := by
    rw [DN, j, map_add]
    rfl
  have e (u) : form Λ w y u x = pairL y x (L u x + DN Λ (encode w) u x) := rfl
  rw [Pi.add_apply, e, e u, e v, l, d, add_add_add_comm, map_add]

theorem trial_sum (hu : IsSymm u) :
    u = ∑ i, ∑ j,
      (trial (fun x => (u x).1 i j / 2) (sym i j) 0 +
       trial (fun x => (u x).2 i j / 2) 0 (sym i j)) := by
  funext x
  simp only [Finset.sum_apply, Pi.add_apply, trial]
  have h (M : Mat 3 3) (hM : M.IsSymm) :
      M = ∑ i, ∑ j, (M i j / 2) • sym i j := by
    ext k l
    simp [sym, Matrix.sum_apply, Matrix.single_apply, ite_and, Finset.sum_add_distrib]
    rw [hM.apply k l]
    ring
  apply Prod.ext
  · simpa [Prod.fst_sum] using h _ (hu x).1
  · simpa [Prod.snd_sum] using h _ (hu x).2

theorem green (h : AdjKernel Λ w y U) (hy : Regular p U 2 y)
    (hc : ∀ q, Regular p U 1 (coef Λ w q))
    (hu : Test p U 2 u) (hs : IsSymm u) :
    (∫ x, form Λ w y u x ∂(measure p)) = 0 := by
  let Pass (u : Pair) := ContDiff ℝ 2 u ∧ Integrable (form Λ w y u) (measure p) ∧
    ∫ x, form Λ w y u x ∂(measure p) = 0
  have add {u v} (a : Pass u) (b : Pass v) : Pass (u + v) := by
    refine ⟨a.1.add b.1, ?_⟩
    rw [form_add a.1 b.1]
    exact ⟨a.2.1.add b.2.1, (integral_add a.2.1 b.2.1).trans (by rw [a.2.2, b.2.2, add_zero])⟩
  have sum {U : Fin 3 → Pair} (g : ∀ i, Pass (U i)) : Pass (∑ i, U i) := by
    rw [Fin.sum_univ_three]
    exact add (add (g _) (g _)) (g _)
  have step {a b : Mat 3 3} {f} (ht : Transpose p U (testOp Λ w y a b) f)
      (hz : ∀ x ∈ U, f x = 0) {ψ : Scalar} (hψ : Test p U 2 ψ) :
      Pass (trial ψ a b) := by
    refine ⟨hψ.smooth.smul contDiff_const, ht.int hψ, (ht.eq hψ).trans ?_⟩
    have eq x : ψ x * f x = 0 := by
      by_cases hx : x ∈ U
      · rw [hz x hx, mul_zero]
      · exact mul_eq_zero_of_left (hψ.zero x hx).self_of_nhds _
    simp_rw [eq, integral_zero]
  suffices Pass u from this.2.2
  rw [trial_sum hs]
  refine sum fun i => sum fun j => add
    (step (transpose hy hc i j).1 (fun x hx => (h.2 x hx i j).1) ?_)
    (step (transpose hy hc i j).2 (fun x hx => (h.2 x hx i j).2) ?_)
  · refine hu.comp (g := fun z => z.1 i j / 2) ?_ (by simp)
    exact (contDiff_pi.mp (contDiff_pi.mp contDiff_fst i) j).div_const _
  · refine hu.comp (g := fun z => z.2 i j / 2) ?_ (by simp)
    exact (contDiff_pi.mp (contDiff_pi.mp contDiff_snd i) j).div_const _

/-! ## Characterization using actual variations of the data

This is a convenient form of the Green identity for the spacetime wiring
argument and for pulling back.
-/

local notation "M" => Mat 3 3

/-- A variation through valid data as germs around variation parameter zero. -/
public structure Variation (U : Set (V 3)) (w : Pair) (r : ℝ → Pair) : Prop where
  smooth (x) (hx : x ∈ U) : ContDiffAt ℝ 3 (Function.uncurry r) (0, x)
  base : EqOn (r 0) w U
  valid (x) (hx : x ∈ U) :
    ∀ᶠ z in 𝓝 ((0 : ℝ), x), (r z.1 z.2).1.PosDef ∧ (r z.1 z.2).2.IsSymm
  fixed : ∃ K, IsCompact K ∧ K ⊆ U ∧
    ∀ x ∈ U, x ∉ K → ∀ᶠ t in 𝓝 0, r t x = w x

/-- Velocity of residual. -/
@[expose] public def delta (Λ : ℝ) (r : ℝ → Pair) (x : V 3) :=
  deriv (fun t => Res Λ (r t) x) 0

variable {x : V 3} {r : ℝ → Pair}

lemma entry {g : ℝ → M} {g' : M} (h : HasDerivAt g g' 0) (i j) :
    HasDerivAt (fun t => g t i j) (g' i j) 0 :=
  hasDerivAt_pi.mp (hasDerivAt_pi.mp h i) j

variable [Change.API]

lemma dn {r : ℝ → Pair} (h : VariesAt 3 r x v u) (hd : 0 < (v x).1.det) :
    HasDerivAt (fun t => L (r t) x + N Λ (r t) x) (L u x + DN Λ v u x) 0 := by
  have a (i) : VariesAt 2 (fun t => pd i (fst (r t))) x (pd i (fst v)) (pd i (fst u)) :=
    (h.map (ContinuousLinearMap.fst ℝ M M)).pd i (by decide) (by decide)
  have b (i) : VariesAt 2 (fun t => pd i (snd (r t))) x (pd i (snd v)) (pd i (snd u)) :=
    (h.map (ContinuousLinearMap.snd ℝ M M)).pd i (by decide) (by decide)
  have j : VariesAt 2 (fun t => jet (r t)) x (jet v) (jet u) :=
    (h.of_le (by decide)).prodMk (.pi a)
  refine HasDerivAt.add ?_ ?_
  · refine HasDerivAt.prodMk (HasDerivAt.fun_sum fun i _ =>
      HasDerivAt.fun_sum fun k _ => ?_) (hasDerivAt_pi.mpr fun i =>
      HasDerivAt.fun_sum fun k _ => ?_)
    · exact entry ((a k).pd i (m := 1) (by decide) (by decide)).deriv i k
    · exact entry (b k).deriv i k
  · exact (j.post ((Change.API.lower Λ hd).of_le (by decide)) (by decide)).deriv

omit [Change.API] in
lemma Variation.pos (h : Variation U w r) (hx : x ∈ U) : (w x).1.PosDef := by
  rw [← h.base hx]
  exact (h.valid x hx).self_of_nhds.1

lemma Variation.cd_encode (h : Variation U w r) (hx : x ∈ U) :
    ContDiffAt ℝ 3 (fun z : ℝ × V 3 => encode (r z.1) z.2) (0, x) :=
  ((Change.API.enc (h.valid x hx).self_of_nhds.1.det_pos).of_le (show 3 ≤ _ by decide)).comp (0, x)
    (f := Function.uncurry r) (h.smooth x hx)

lemma Variation.derivative (h : Variation U w r) (hx : x ∈ U)
    (hu : VariesAt 3 (fun t => encode (r t)) x (encode w) u) :
    HasDerivAt (fun t => Res Λ (r t) x) (L u x + DN Λ (encode w) u x) 0 := by
  refine (dn hu (toH_posDef (h.pos hx)).det_pos).congr_of_eventuallyEq ?_
  have ht : Tendsto (fun t : ℝ => (t, x)) (𝓝 0) (𝓝 (0, x)) :=
    tendsto_id.prodMk_nhds tendsto_const_nhds
  filter_upwards [ht.eventually (h.valid x hx).eventually_nhds,
    ht.eventually ((h.smooth x hx).eventually (by decide))] with t hv hc
  exact Change.API.identity_at Λ
    ((tendsto_const_nhds.prodMk_nhds tendsto_id).eventually hv)
    ((hc.of_le (by decide)).comp _ (contDiffAt_const.prodMk contDiffAt_id))

open Classical in
def speed (U : Set (V 3)) (r : ℝ → Pair) : Pair :=
  U.indicator fun x => deriv (fun t => encode (r t) x) 0

lemma Variation.varies (h : Variation U w r) (ho : IsOpen U) (hx : x ∈ U) :
    VariesAt 3 (fun t => encode (r t)) x (encode w) (speed U r) := by
  have g := VariesAt.basic (f := fun t => encode (r t)) (n := 3) (h.cd_encode hx) (by decide)
  refine ⟨g.smooth, ?_, ?_⟩
  · filter_upwards [ho.mem_nhds hx] with y hy using congrArg enc (h.base hy)
  · filter_upwards [ho.mem_nhds hx, g.variation] with y hy hd
    rw [speed, indicator_of_mem hy]
    exact hd.differentiableAt.hasDerivAt

public lemma Variation.hasDerivAt (h : Variation U w r) (ho : IsOpen U) (hx : x ∈ U) :
    HasDerivAt (fun t => Res Λ (r t) x) (delta Λ r x) 0 := by
  have hd := h.derivative (Λ := Λ) hx (h.varies ho hx)
  rw [delta, hd.deriv]
  exact hd

omit [Change.API] in
lemma symmetric (g : ℝ → M) (hg : ∀ᶠ t in 𝓝 0, (g t).IsSymm)
    {g' : M} (hd : HasDerivAt g g' 0) : g'.IsSymm := by
  ext i j
  exact (entry hd j i).unique ((entry hd i j).congr_of_eventuallyEq
    (hg.mono fun t ht => ht.apply _ _))

lemma Variation.test (h : Variation U w r) (ho : IsOpen U) :
    Test .space U 2 (speed U r) ∧ IsSymm (speed U r) := by
  obtain ⟨K, cp, sub, hh⟩ := h.fixed
  have hk : tsupport (speed U r) ⊆ K := by
    refine closure_minimal (fun y hy => ?_) cp.isClosed
    by_contra hn
    apply hy
    by_cases hu : y ∈ U
    · exact (h.varies ho hu).deriv.unique
        ((hasDerivAt_const _ (encode w y)).congr_of_eventuallyEq
          ((hh y hu hn).mono fun _ e => congrArg enc e))
    · exact indicator_of_notMem hu _
  refine ⟨⟨by simp, fun _ => cp.of_isClosed_subset (isClosed_tsupport _) hk,
    contDiff_iff_contDiffAt.mpr fun y => ?_, hk.trans sub⟩, fun y => ?_⟩
  · by_cases hy : y ∈ U
    · exact (h.varies ho hy).velocity (m := 2) (by decide)
    · exact contDiffAt_const.congr_of_eventuallyEq
        (notMem_tsupport_iff_eventuallyEq.mp fun e => hy (sub (hk e)))
  by_cases hy : y ∈ U
  · have hv := (tendsto_id.prodMk_nhds tendsto_const_nhds).eventually (h.valid y hy)
    have d := h.varies ho hy
    exact ⟨symmetric _ (hv.mono fun _ h => (toH_posDef h.1).isSymm)
        (d.map (ContinuousLinearMap.fst ℝ M M)).deriv,
      symmetric _ (hv.mono fun _ h => toK_symm h.1.isSymm h.2)
        (d.map (ContinuousLinearMap.snd ℝ M M)).deriv⟩
  · simp [speed, hy, Matrix.IsSymm]

omit [Change.API] in
lemma outside (he : u =ᶠ[𝓝 x] 0) :
    form Λ w y u x = 0 := by
  have a (i) : pd i (fst u) =ᶠ[𝓝 x] 0 := by
    have e : fst u =ᶠ[𝓝 x] 0 := he.fun_comp Prod.fst
    filter_upwards [e.eventually_nhds] with z hz
    exact ((show fst u =ᶠ[𝓝 z] 0 from hz).pd_eq (i := i)).trans pd_zero
  have b : snd u =ᶠ[𝓝 x] 0 := he.fun_comp Prod.snd
  have j : jet u x = 0 :=
    Prod.ext he.self_of_nhds (funext fun i => (a i).self_of_nhds)
  have l : L u x = 0 := by
    have p (i j) : pd i (pd j (fst u)) x = 0 := ((a j).pd_eq (i := i)).trans pd_zero
    have q (i) : pd i (snd u) x = 0 := (b.pd_eq (i := i)).trans pd_zero
    simp [L, p, q]
    rfl
  have d : DN Λ (encode w) u x = 0 := by rw [DN, j, map_zero]
  change pairL y x (L u x + DN Λ (encode w) u x) = 0
  rw [l, d, add_zero, map_zero]

lemma Variation.identity (h : Variation U w r) (ho : IsOpen U)
    (hu : ∀ x ∈ U, VariesAt 3 (fun t => encode (r t)) x (encode w) u)
    (hs : tsupport u ⊆ U) :
    (∫ x in U, pair y (delta Λ r) x) = ∫ x, form Λ w y u x := by
  rw [← integral_indicator ho.measurableSet]
  congr 1
  funext x
  by_cases hx : x ∈ U
  · rw [indicator_of_mem hx]
    exact congrArg (pairL y x) (h.derivative hx (hu x hx)).deriv
  · rw [indicator_of_notMem hx]
    exact (outside (notMem_tsupport_iff_eventuallyEq.mp fun e => hx (hs e))).symm

public lemma variation_zero (h : AdjKernel Λ w y U)
    (ho : IsOpen U) (hr : Variation U w r) :
    ∫ x in U, pair y (delta Λ r) x = 0 := by
  obtain ⟨ht, hs⟩ := hr.test ho
  rw [hr.identity ho (fun _ hx => hr.varies ho hx) ht.supp]
  refine green h ⟨by simp, fun _ hx => h.1.contDiffAt (ho.mem_nhds hx)⟩
    (fun q => ⟨by simp, fun x hx => ?_⟩) ht hs
  have d : ContDiffAt ℝ 3 w x :=
    ((hr.smooth x hx).comp x (contDiffAt_const.prodMk contDiffAt_id)).congr_of_eventuallyEq
      (hr.base.symm.eventuallyEq_of_mem (ho.mem_nhds hx))
  exact cd_coef (k := 1) (d.of_le (by decide)) (hr.pos hx).det_pos q

public lemma of_variation (ho : IsOpen U)
    (hw : ContDiffOn ℝ 3 w U) (hv : ∀ x ∈ U, (w x).1.PosDef ∧ (w x).2.IsSymm)
    (hy : ContDiffOn ℝ 2 y U)
    (hz : ∀ r, Variation U w r → ∫ x in U, pair y (delta Λ r) x = 0) :
    AdjKernel Λ w y U := by
  have cd (x : V 3) (hx : x ∈ U) := hw.contDiffAt (ho.mem_nhds hx)
  have hc (q) : Regular .space U 1 (coef Λ w q) :=
    ⟨by simp, fun x hx =>
      cd_coef (k := 1) ((cd x hx).of_le (by decide)) (hv x hx).1.det_pos q⟩
  refine of_weak (detects_space ho)
    ⟨by simp, fun _ hx => hy.contDiffAt (ho.mem_nhds hx)⟩ hc (fun u ht hs => ?_)
  let a : ℝ → Pair := fun t x => encode w x + t • u x
  have base (x : V 3) : a 0 x = encode w x := by simp [a]
  have ha (x) (hx : x ∈ U) : VariesAt 3 a x (encode w) u :=
    .affine (((Change.API.enc (hv x hx).1.det_pos).of_le (by decide)).comp x (cd x hx))
      (ht.smooth.contDiffAt.of_le (by decide))
  have pa (x) (hx : x ∈ U) : (a 0 x).1.PosDef := by
    rw [base]
    exact toH_posDef (hv x hx).1
  have va (x) (hx : x ∈ U) :
      ∀ᶠ z in 𝓝 ((0 : ℝ), x), (a z.1 z.2).1.PosDef ∧ (a z.1 z.2).2.IsSymm := by
    filter_upwards [(ha x hx).smooth.continuousAt.fst.eventually
      (pa x hx).eventually_symm, continuousAt_snd (ho.mem_nhds hx)] with z hp hy
    exact ⟨hp ((toH_posDef (hv _ hy).1).isSymm.add ((hs _).1.smul _)),
      (toK_symm (hv _ hy).1.isSymm (hv _ hy).2).add ((hs _).2.smul _)⟩
  let r (t) := decode (a t)
  have hr : Variation U w r := by
    constructor
    · intro x hx
      exact ((Change.API.dec (pa x hx).det_pos).of_le (by decide)).comp (0, x)
        (f := Function.uncurry a) (ha x hx).smooth
    · intro x hx
      change dec (a 0 x) = _
      rw [base]
      exact dec_enc (hv x hx).1.det_pos
    · intro x hx
      filter_upwards [va x hx] with z h
      exact ⟨fromH_posDef h.1, fromK_symm (fromH_posDef h.1).isSymm h.2⟩
    · refine ⟨_, ht.compact rfl, ht.supp, fun x hx hout => .of_forall fun t => ?_⟩
      change dec (encode w x + t • u x) = _
      rw [image_eq_zero_of_notMem_tsupport hout, smul_zero, add_zero]
      exact dec_enc (hv x hx).1.det_pos
  have hu (x) (hx : x ∈ U) :
      VariesAt 3 (fun t => encode (r t)) x (encode w) u := by
    have g := hr.varies ho hx
    refine ⟨g.smooth, g.base, ?_⟩
    filter_upwards [ho.mem_nhds hx] with y hy
    exact (ha y hy).deriv.congr_of_eventuallyEq
      (((tendsto_id.prodMk_nhds tendsto_const_nhds).eventually (va y hy)).mono
        fun _ h => enc_dec h.1.det_pos)
  exact (hr.identity ho hu ht.supp).symm.trans (hz r hr)

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Constraint.Adj
