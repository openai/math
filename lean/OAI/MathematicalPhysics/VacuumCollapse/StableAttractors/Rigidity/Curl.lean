module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcBasic
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcX
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcColumns
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcHigher
import Mathlib.Analysis.Calculus.ContDiff.Convolution
import Mathlib.Analysis.Calculus.BumpFunction.Convolution
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import Mathlib.Analysis.Calculus.UniformLimitsDeriv
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcFastAdditive

/-!
# A weak curl criterion

If all one-forms `V^j dx^k − V^k dx^j` are continuous with continuous
curls (weakly, using C¹ tests), `V` is C¹. Assume dimension ≥ 3; then we can
extract all weak first derivatives. We pass to classical ones by mollification.

Local API with `CurlAt`: a module of one-forms over C¹ functions,
containing in particular differentials of C¹ functions.
The local version (`CurlAt.recover`) follows by cutoff.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Rigidity

set_option autoImplicit false

open scoped Accelerate FastAdditive

noncomputable section

open Set Filter Topology MeasureTheory

variable {d : ℕ} {u v : X d → ℝ} (i : Fin d)

/-! ## Weak partial derivatives -/

/-- Work on the whole space with compactly supported C¹ test functions.
No topology on the test space needed here. -/
structure Test (d : ℕ) where
  f : X d → ℝ
  reg : ContDiff ℝ 1 f
  supp : HasCompactSupport f

lemma continuous_pd (h : ContDiff ℝ 1 u) : Continuous (pd i u) :=
  (h.continuous_fderiv one_ne_zero).clm_apply continuous_const

lemma Test.int (φ : Test d) (hu : Continuous u) :
    Integrable (fun x => φ.f x * u x) :=
  (φ.reg.continuous.mul hu).integrable_of_hasCompactSupport φ.supp.mul_right

lemma Test.int' (φ : Test d) (hu : Continuous u) :
    Integrable (fun x => pd i φ.f x * u x) :=
  ((continuous_pd i φ.reg).mul hu).integrable_of_hasCompactSupport
    (φ.supp.fderiv_apply ℝ _).mul_right

def pair (u : X d → ℝ) (φ : Test d) : ℝ := ∫ x, φ.f x * u x

/-- Weak partial derivative, as a functional on tests. -/
def D (i : Fin d) (u : X d → ℝ) (φ : Test d) : ℝ :=
  -∫ x, pd i φ.f x * u x

lemma D_sub (hu : Continuous u) (hv : Continuous v) :
    D i (u - v) = D i u - D i v := by
  funext φ
  simp only [D, Pi.sub_apply, mul_sub, integral_sub (φ.int' i hu) (φ.int' i hv)]
  abel

lemma D_zero : D i (fun _ => 0) = 0 := by funext φ; simp [D]
lemma D_neg : D i (fun x => -u x) = -D i u := by funext φ; simp [D, integral_neg]

lemma D_classical (hu : ContDiff ℝ 1 u) : D i u = pair (pd i u) := by
  funext φ
  symm
  exact integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
    (φ.int' i hu.continuous) (φ.int (continuous_pd i hu)) (φ.int hu.continuous)
    (fun x _ => φ.reg.differentiable one_ne_zero x) (fun x _ => hu.differentiable one_ne_zero x)

def product (hu : ContDiff ℝ 1 u) (φ : Test d) : Test d :=
  ⟨φ.f * u, φ.reg.mul hu, φ.supp.mul_right⟩

lemma D_mul (hu : ContDiff ℝ 1 u) (hv : Continuous v) :
    D i (u * v) = pair (pd i u * v) + (D i v) ∘ product hu := by
  funext φ
  change -_ = pair (pd i u * v) φ + -(∫ x, pd i (fun y => φ.f y * u y) x * v x)
  simp_rw [pd_mul i (φ.reg.differentiable one_ne_zero _) (hu.differentiable one_ne_zero _),
    add_mul, mul_assoc]
  rw [integral_add]
  · simp only [pair, Pi.mul_apply]
    abel
  · exact φ.int' i (hu.continuous.mul hv)
  · exact φ.int ((continuous_pd i hu).mul hv)

/-- Representable by a continuous function. -/
def regular : Submodule ℝ (Test d → ℝ) where
  carrier := {T | ∃ u, Continuous u ∧ T = pair u}
  zero_mem' := by
    refine ⟨0, continuous_const, ?_⟩
    funext φ
    simp [pair]
  add_mem' := by
    rintro _ _ ⟨u, hu, rfl⟩ ⟨v, hv, rfl⟩
    refine ⟨u + v, hu.add hv, ?_⟩
    funext φ
    simp only [pair, Pi.add_apply, mul_add, integral_add (φ.int hu) (φ.int hv)]
  smul_mem' := by
    rintro c _ ⟨u, hu, rfl⟩
    refine ⟨fun x => u x * c, hu.mul continuous_const, ?_⟩
    funext φ
    simp only [pair, ← mul_assoc, integral_mul_const, Pi.smul_apply, smul_eq_mul]
    rw [mul_comm]

lemma reg_product {T : Test d → ℝ} (h : T ∈ regular) (hu : ContDiff ℝ 1 u) :
    T ∘ product hu ∈ regular := by
  obtain ⟨v, hv, rfl⟩ := h
  refine ⟨u * v, hu.continuous.mul hv, ?_⟩
  funext φ
  simp only [Function.comp_apply, product, pair, Pi.mul_apply, mul_assoc]

/-! ## Convolution -/

variable (φ : Test d)

def mirror (φ : Test d) (x : X d) : Test d :=
  ⟨fun y => φ.f (x - y), φ.reg.comp (contDiff_const.sub contDiff_id),
    φ.supp.comp_homeomorph (Homeomorph.subLeft x)⟩

lemma mirror_mirror (x : X d) : mirror (mirror φ x) x = φ := by
  cases φ
  simp [mirror]

lemma pd_mirror (x y : X d) : pd i (mirror φ x).f y = -pd i φ.f (x - y) := by
  have h := (φ.reg.differentiable one_ne_zero (x - y)).hasFDerivAt
  refine (pd_of i (h.comp y ((hasFDerivAt_id y).const_sub x))).trans ?_
  simp [pd]

/-- Convolve with a test. -/
def moll (φ : Test d) (u : X d → ℝ) : X d → ℝ :=
  convolution u φ.f (ContinuousLinearMap.lsmul ℝ ℝ).flip volume

lemma moll_c1 (hu : Continuous u) : ContDiff ℝ 1 (moll φ u) :=
  φ.supp.contDiff_convolution_right (n := 1) _ hu.locallyIntegrable φ.reg

lemma pd_moll (hu : Continuous u) (x : X d) :
    pd i (moll φ u) x = D i u (mirror φ x) := by
  unfold moll
  rw [pd_of i (φ.supp.hasFDerivAt_convolution_right _ hu.locallyIntegrable φ.reg x),
    convolution_precompR_apply _ hu.locallyIntegrable (φ.supp.fderiv ℝ)
      (φ.reg.continuous_fderiv one_ne_zero)]
  simp only [D, pd_mirror, neg_mul, integral_neg, neg_neg]
  rfl

lemma pd_moll_comm (hu : Continuous u) (hv : D i u = pair v) :
    pd i (moll φ u) = moll φ v := by
  funext x
  rw [pd_moll i φ hu, hv]
  rfl

/-- Closedness of the differential, tested against C¹ tests.
Convolve the function and the test: this gives a C² function,
so we can appeal to equality of mixed partials. -/
lemma D_pd_comm (j : Fin d) (hu : ContDiff ℝ 1 u) :
    D i (pd j u) = D j (pd i u) := by
  funext ψ
  let φ := mirror ψ 0
  have he k := pd_moll_comm k φ hu.continuous (D_classical k hu)
  have h : CAt 2 (moll φ u) 0 := by
    apply CAt.succ_of_pd (k := 1)
    · exact Eventually.of_forall ((moll_c1 φ hu.continuous).differentiable one_ne_zero)
    intro k
    rw [he]
    exact (moll_c1 φ (continuous_pd k hu)).contDiffAt
  have hc := pd_comm i j h
  rw [he, he, pd_moll i φ (continuous_pd j hu), pd_moll j φ (continuous_pd i hu),
    mirror_mirror] at hc
  exact hc

/-- Approximate identity; locally uniform convergence. -/
lemma exists_moll : ∃ ψ : ℕ → Test d, ∀ (v : X d → ℝ), Continuous v → ∀ x,
    Tendsto (fun p : ℕ × X d => moll (ψ p.1) v p.2) (atTop ×ˢ 𝓝 x) (𝓝 (v x)) := by
  let b : ℕ → ContDiffBump (0 : X d) := fun n =>
    ⟨1/(n+1)/2, 1/(n+1), by positivity, half_lt_self (by positivity)⟩
  have hb : Tendsto (fun n => (b n).rOut) atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  refine ⟨fun n => ⟨(b n).normed volume, (b n).contDiff_normed (n := 1),
    (b n).hasCompactSupport_normed⟩, fun v hv x => ?_⟩
  simp only [moll, convolution_flip]
  exact ContDiffBump.convolution_tendsto_right (hb.comp tendsto_fst)
    (.of_forall fun _ => hv.aestronglyMeasurable) ((hv.tendsto x).comp tendsto_snd) tendsto_snd

/-- If all weak partials are continuous, the (continuous) function is C¹. -/
lemma contDiff_of_D (hu : Continuous u) (h : ∀ i, D i u ∈ regular) : ContDiff ℝ 1 u := by
  choose v cv hv using h
  let L x := ∑ i, columnL (X d) ℝ i (v i x)
  have cL : Continuous L := continuous_finsetSum _ fun i _ => (columnL _ _ i).continuous.comp (cv i)
  refine contDiff_one_iff_hasFDerivAt.mpr ⟨L, cL, fun x => ?_⟩
  obtain ⟨ψ, hψ⟩ := exists_moll (d := d)
  -- Locally uniform convergence of all columns of the derivative.
  have ht : Tendsto (fun p : ℕ × X d => fderiv ℝ (moll (ψ p.1) u) p.2)
      (atTop ×ˢ 𝓝 x) (𝓝 (L x)) := by
    simp only [fderiv_columns, fun i φ => pd_moll_comm i φ hu (hv i)]
    exact tendsto_finsetSum _ fun i _ => ((columnL _ _ i).continuous.tendsto _).comp (hψ _ (cv i) x)
  apply hasFDerivAt_of_tendstoUniformlyOnFilter (l := atTop) (f := fun n => moll (ψ n) u)
      (f' := fun n => fderiv ℝ (moll (ψ n) u))
  · intro s hs
    exact (((cL.tendsto x).comp tendsto_snd).prodMk_nhds ht) (nhds_le_uniformity _ hs)
  · exact .of_forall fun _ => ((moll_c1 _ hu).differentiable one_ne_zero _).hasFDerivAt
  · exact .of_forall fun y =>
      (hψ u hu y).comp (f := fun n => (n, y)) (tendsto_id.prodMk tendsto_const_nhds)

/-! ## Continuous one-forms with continuous curl -/

/-- Continuous one-form with continuous weak curl. -/
structure Curl (w : Fin d → X d → ℝ) : Prop where
  cont : ∀ i, Continuous (w i)
  reg : ∀ i j, D i (w j) - D j (w i) ∈ regular

lemma curl_grad (hu : ContDiff ℝ 1 u) : Curl (fun i => pd i u) := by
  refine ⟨fun i => continuous_pd i hu, fun i j => ?_⟩
  rw [D_pd_comm i j hu, sub_self]
  exact regular.zero_mem

variable {w z : Fin d → X d → ℝ}

lemma curl_c1 (h : ∀ i, ContDiff ℝ 1 (w i)) : Curl w where
  cont i := (h i).continuous
  reg i j := regular.sub_mem ⟨_, continuous_pd i (h j), D_classical i (h j)⟩
    ⟨_, continuous_pd j (h i), D_classical j (h i)⟩

lemma Curl.sub (hw : Curl w) (hz : Curl z) : Curl (fun i => w i - z i) where
  cont i := (hw.cont i).sub (hz.cont i)
  reg i j := by
    rw [D_sub i (hw.cont j) (hz.cont j), D_sub j (hw.cont i) (hz.cont i), sub_sub_sub_comm]
    exact regular.sub_mem (hw.reg i j) (hz.reg i j)

lemma Curl.mul (hw : Curl w) (hu : ContDiff ℝ 1 u) : Curl (fun i => u * w i) where
  cont i := hu.continuous.mul (hw.cont i)
  reg i j := by
    have h k l : pair (pd k u * w l) ∈ regular := ⟨_, (continuous_pd k hu).mul (hw.cont l), rfl⟩
    rw [D_mul i hu (hw.cont j), D_mul j hu (hw.cont i), add_sub_add_comm]
    exact regular.add_mem (regular.sub_mem (h i j) (h j i)) (reg_product (hw.reg i j) hu)

/-- The one-form `V^j dx^k − V^k dx^j`. -/
@[expose] public def plane (V : Fin d → X d → ℝ) (j k i : Fin d) (y : X d) : ℝ :=
  (if i = k then 1 else 0) * V j y - (if i = j then 1 else 0) * V k y

lemma global_recovery {V : Fin d → X d → ℝ} (hd : 2 < d)
    (h : ∀ j k, Curl (plane V j k)) (j : Fin d) : ContDiff ℝ 1 (V j) := by
  unfold plane at h
  -- Sums of two diagonal derivatives
  have diag {k l : Fin d} (hne : k ≠ l) : D k (V k) + D l (V l) ∈ regular := by
    simpa [hne, hne.symm, D_neg] using (h k l).reg k l
  obtain ⟨k, hkj, -⟩ := Fin.exists_ne_and_ne_of_two_lt j j hd
  apply contDiff_of_D (by simpa [hkj] using (h j k).cont k)
  intro i
  by_cases hij : i = j
  · subst i
    obtain ⟨l, hlj, hlk⟩ := Fin.exists_ne_and_ne_of_two_lt j k hd
    apply (regular.smul_mem_iff (show (2 : ℝ) ≠ 0 by norm_num)).mp
    rw [two_smul]
    convert regular.sub_mem (regular.add_mem (diag hkj) (diag hlj)) (diag hlk) using 1
    abel
  · -- Off diagonal
    obtain ⟨m, hmi, hmj⟩ := Fin.exists_ne_and_ne_of_two_lt i j hd
    simpa [hij, hmj, hmi.symm, D_zero] using (h j m).reg i m

/-! ## Local API -/

variable {x : X d}

lemma cutoff {P : X d → Prop} (h : ∀ᶠ y in 𝓝 x, P y) :
    ∃ a : X d → ℝ, ContDiff ℝ 1 a ∧ a =ᶠ[𝓝 x] 1 ∧ ∀ y ∈ tsupport a, P y := by
  obtain ⟨r, hr, hP⟩ := Metric.nhds_basis_closedBall.mem_iff.mp h
  let b : ContDiffBump x := ⟨r/2, r, half_pos hr, half_lt_self hr⟩
  refine ⟨b, b.contDiff (n := 1), b.eventuallyEq_one, ?_⟩
  rw [b.tsupport_eq]
  exact fun _ hy => hP hy

lemma extend (h : CAt 1 u x) : ∃ v, ContDiff ℝ 1 v ∧ u =ᶠ[𝓝 x] v := by
  obtain ⟨a, ha, h₁, hs⟩ := cutoff (h.ev (by decide))
  refine ⟨a * u, contDiff_iff_contDiffAt.mpr fun y => ?_, ?_⟩
  · by_cases hy : y ∈ tsupport a
    · exact ha.contDiffAt.mul (hs y hy)
    · apply (CAt.const 0).congr
      simpa only [zero_mul] using!
        (notMem_tsupport_iff_eventuallyEq.mp hy).mul (EventuallyEq.refl _ u)
  · simpa using h₁.symm.mul (EventuallyEq.refl _ u)

/-- The germ of a continuous one-form with continuous weak curl. -/
public def CurlAt (x : X d) (w : Fin d → X d → ℝ) : Prop :=
  ∃ v, Curl v ∧ ∀ i, w i =ᶠ[𝓝 x] v i

public lemma CurlAt.of_c1 (h : ∀ i, CAt 1 (w i) x) : CurlAt x w := by
  choose v hv he using fun i => extend (h i)
  exact ⟨v, curl_c1 hv, he⟩

public lemma CurlAt.grad (h : CAt 1 u x) : CurlAt x (fun i => pd i u) := by
  obtain ⟨v, hv, he⟩ := extend h
  exact ⟨_, curl_grad hv, fun i => pd_congr_ev i he⟩

public lemma CurlAt.congr (h : CurlAt x w) (he : ∀ i, z i =ᶠ[𝓝 x] w i) : CurlAt x z := by
  obtain ⟨_, hw, hw'⟩ := h
  exact ⟨_, hw, fun i => (he i).trans (hw' i)⟩

public lemma CurlAt.sub (h : CurlAt x w) (g : CurlAt x z) :
    CurlAt x (fun i y => w i y - z i y) := by
  obtain ⟨_, hw, ew⟩ := h
  obtain ⟨_, hz, ez⟩ := g
  exact ⟨_, hw.sub hz, fun i => (ew i).sub (ez i)⟩

public lemma CurlAt.add (h : CurlAt x w) (g : CurlAt x z) :
    CurlAt x (fun i y => w i y + z i y) := by
  have h₀ : CurlAt x (fun _ _ => 0) := .of_c1 fun _ => CAt.const _
  simpa using h.sub (h₀.sub g)

public lemma CurlAt.mul (h : CurlAt x w) (g : CAt 1 u x) :
    CurlAt x (fun i y => u y * w i y) := by
  obtain ⟨_, hw, ew⟩ := h
  obtain ⟨_, hv, ev⟩ := extend g
  exact ⟨_, hw.mul hv, fun i => ev.mul (ew i)⟩

public lemma CurlAt.sum {ι : Type} {s : Finset ι} {W : ι → Fin d → X d → ℝ}
    (h : ∀ k, CurlAt x (W k)) :
    CurlAt x (fun i y => ∑ k ∈ s, W k i y) := by
  classical
  induction s using Finset.induction with
  | empty => simp only [Finset.sum_empty]; exact .of_c1 (fun _ => CAt.const _)
  | @insert k s hk ih =>
    simp only [Finset.sum_insert hk]
    exact (h k).add ih

/-- Recover the regularity of `V` from continuous curls. -/
public lemma CurlAt.recover {V : Fin d → X d → ℝ} (hd : 2 < d)
    (h : ∀ j k, CurlAt x (plane V j k))
    (j : Fin d) : CAt 1 (V j) x := by
  -- Choose extensions, then apply a single cutoff to preserve the relations.
  choose v hv he using h
  obtain ⟨a, ha, h₁, hs⟩ := cutoff (eventually_all.mpr fun k =>
    eventually_all.mpr fun l => eventually_all.mpr fun i => he k l i)
  have hall k l : Curl (plane (fun m => a * V m) k l) := by
    convert (hv k l).mul ha using 1
    funext i y
    rw [Pi.mul_apply]
    trans a y * plane V k l i y
    · simp only [plane, Pi.mul_apply]
      ring
    by_cases hy : y ∈ tsupport a
    · rw [hs y hy]
    · simp [image_eq_zero_of_notMem_tsupport hy]
  exact CAt.congr (global_recovery hd hall j).contDiffAt
    (by simpa using h₁.symm.mul (EventuallyEq.refl _ (V j)))

end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Rigidity
