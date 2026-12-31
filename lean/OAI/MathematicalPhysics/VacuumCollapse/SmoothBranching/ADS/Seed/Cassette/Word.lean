module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Seed.Cassette.APIScreen
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManTendsIntegral
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManJNormBounds
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.RealArith
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.Normed.Ring.InfiniteSum

/-!
# Bandwidth majorants and smooth series

We control all words in a few generators, allowing finite depth in the
time/parameter directions. This module:

* Elementary bandwidth bounds. Under multiplication the bandwidths add;
an angular derivative costs the bandwidth.
* A majorant estimate for the time primitive, using an adjustable geometric
profile. Against a cost growing like ℓ, integrating in time gains one power
of the inverse frequency, effectively compensating a lost angular derivative.
* Ordinary jet bounds from word bounds: `Test.zoom_bound` (in coordinates
rescaled to match the word weights), `Band.jet` (undoing the scaling).
* Normal convergence of smooth series. We apply it to radial power series
with geometrically bounded bandwidth majorants. `Adds` captures the
summation, including the regularity guaranteed, and has an algebra
for easy transfer of the hierarchy from formal series to smooth functions.

See `Cassette.API.Hierarchy` for definitions. This is used both in summing
the radial series and in the construction of the profiles on scri.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Seed.Cassette

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section

noncomputable section
open SmoothBranching.Extensions
open scoped RealArith
open _root_.Set _root_.Filter
open scoped Topology _root_.ContDiff

open scoped FastInstances

/-- Smooth coefficients. -/
abbrev Silk (f : Base) := ContDiff ℝ ∞ f

section

variable {f g : Base} {x : X} {a : Test}

lemma Silk.diff (h : Silk f) (x : X) : DifferentiableAt ℝ f x :=
  h.contDiffAt.differentiableAt (by simp)

lemma Silk.ang (h : Silk f) (i) : Silk (ang f i) :=
  X.cd_ang h i

lemma Silk.time (h : Silk f) : Silk (dt f) :=
  contDiff_iff_contDiffAt.mpr fun _ => cda_dt h.contDiffAt

lemma Silk.const (c : ℝ) : Silk (fun _ => c) := contDiff_const
lemma Silk.add (hf : Silk f) (hg : Silk g) : Silk (f + g) := ContDiff.add hf hg
lemma Silk.sub (hf : Silk f) (hg : Silk g) : Silk (f - g) := ContDiff.sub hf hg
lemma Silk.neg (hf : Silk f) : Silk (-f) := ContDiff.neg hf
lemma Silk.mul (hf : Silk f) (hg : Silk g) : Silk (f * g) := ContDiff.mul hf hg
lemma Silk.scale (hf : Silk f) (c : ℝ) : Silk (c • f) := contDiff_const.smul hf

/-! ## Letters and words -/

def Test.step (a : Test) (i : Letter) (f : Base) :=
  a.weight i • i.apply f

def Letter.vector (i : Letter) (x : X) : X :=
  match i with
  | .clock => (1, 0)
  | .par k => (0, 0, Pi.single k 1)
  | .frame k j => (0, Pi.single k (Pi.single j 1), 0)
  | .ray k => X.ray k x

lemma Letter.apply_eq (i : Letter) (f : Base) :
    i.apply f = fun x => fderiv ℝ f x (i.vector x) := by
  cases i <;> rfl

lemma Letter.cd_vector (i : Letter) : ContDiff ℝ ∞ i.vector := by
  cases i with
  | ray k => exact X.cd_ray _
  | _ => exact contDiff_const

lemma Silk.letter (h : Silk f) (i : Letter) : Silk (i.apply f) := by
  rw [Letter.apply_eq]
  exact (h.fderiv_right le_rfl).clm_apply i.cd_vector

lemma Silk.step (h : Silk f) (a : Test) (i) : Silk (a.step i f) :=
  contDiff_const.smul (h.letter i)

namespace Test

variable (a)

lemma step_at (i : Letter) (f x) :
    a.step i f x = fderiv ℝ f x (a.weight i • i.vector x) := by
  rw [step, Letter.apply_eq, map_smul]
  rfl

lemma step_const (i : Letter) (c) : a.step i (fun _ => c) = 0 := by
  funext x
  rw [step_at, fderiv_fun_const]
  rfl

lemma step_add (i : Letter) (hf : Silk f) (hg : Silk g) :
    a.step i (f + g) = a.step i f + a.step i g := by
  funext x
  rw [Pi.add_apply, step_at, step_at, step_at, fderiv_add (hf.diff _) (hg.diff _)]
  rfl

lemma step_smul (i) (c : ℝ) (hf : Silk f) :
    a.step i (c • f) = c • a.step i f := by
  funext x
  rw [Pi.smul_apply, step_at, step_at, fderiv_const_smul (hf.diff _)]
  rfl

lemma step_mul (i) (hf : Silk f) (hg : Silk g) :
    a.step i (f * g) = a.step i f * g + f * a.step i g := by
  funext x
  rw [Pi.add_apply, Pi.mul_apply, Pi.mul_apply, step_at, step_at, step_at,
    fderiv_mul (hf.diff _) (hg.diff _)]
  simp
  rarith

lemma read_cons (i w f) : a.read (i :: w) f = a.read w (a.step i f) := rfl

lemma read_zero (w) : a.read w 0 = 0 := by
  induction w with
  | nil => rfl
  | cons i w ih =>
    rw [read_cons, show a.step i 0 = 0 from step_const a i 0, ih]

lemma read_add (w) (hf : Silk f) (hg : Silk g) :
    a.read w (f + g) = a.read w f + a.read w g := by
  induction w generalizing f g with
  | nil => rfl
  | cons i w ih =>
    simp only [read_cons, step_add a i hf hg, ih (hf.step a i) (hg.step a i)]

lemma read_smul (w) (c : ℝ) (hf : Silk f) :
    a.read w (c • f) = c • a.read w f := by
  induction w generalizing f with
  | nil => rfl
  | cons i w ih =>
    simp only [read_cons, step_smul a i c hf, ih (hf.step a i)]

end Test

lemma Silk.read (hf : Silk f) (a : Test) (w) : Silk (a.read w f) := by
  induction w generalizing f with
  | nil => exact hf
  | cons i w ih => exact ih (hf.step a i)

lemma Test.read_congr {b : Test} {w : List Letter}
    (h : ∀ i ∈ w, a.weight i = b.weight i) (f) :
    a.read w f = b.read w f := by
  induction w generalizing f with
  | nil => rfl
  | cons i w ih =>
    rw [read, read, h i (by simp), ih (fun j hj => h j (List.mem_cons_of_mem _ hj))]

def Test.resize (a : Test) (j : ℕ) : Test := {a with depth := j}

lemma Test.read_resize (a : Test) (j w f) :
    (a.resize j).read w f = a.read w f :=
  read_congr (fun i _ => by cases i <;> rfl) f

/-! ## Bandwidth -/

/-- `Band a x f n s`: smooth function varying within bandwidth n at x.
Every allowed word of length k, read against the test weights a, is bounded by
s n^k in absolute value. Thus differentiating in angular directions costs n.
In particular this allows finite-degree angular data, since rotation generators
differentiate a product without increasing its degree. -/
structure Band (a : Test) (x : X) (f : Base) (n s : ℝ) : Prop where
  cd : Silk f
  nn : 0 ≤ n
  bound : a.Bound x f n s

variable {n m s t : ℝ}

namespace Band

lemma val (h : Band a x f n s) : |f x| ≤ s := by
  simpa [Test.read] using h.bound [] (Nat.zero_le _)

lemma size (h : Band a x f n s) : 0 ≤ s :=
  (abs_nonneg _).trans h.val

lemma mono (h : Band a x f n s) (hm : n ≤ m) (ht : s ≤ t) : Band a x f m t :=
  ⟨h.cd, h.nn.trans hm, fun w hw => (h.bound w hw).trans
    (mul_le_mul ht (pow_le_pow_left₀ h.nn hm _) (pow_nonneg h.nn _) (h.size.trans ht))⟩

lemma enlarge (h : Band a x f n s) (ht : s ≤ t) : Band a x f n t :=
  h.mono le_rfl ht

lemma const (c : ℝ) : Band a x (fun _ => c) 0 |c| := by
  refine ⟨contDiff_const, le_rfl, ?_⟩
  rintro (_|⟨i, w⟩) -
  · simp [Test.read]
  · rw [Test.read_cons, Test.step_const, Test.read_zero, Pi.zero_apply, abs_zero]
    exact mul_nonneg (abs_nonneg _) (pow_nonneg le_rfl _)

lemma zero (hn : 0 ≤ n) : Band a x 0 n 0 :=
  (const 0).mono hn (by simp)

lemma one : Band a x 1 0 1 :=
  (const 1).enlarge (by simp)

lemma add (hf : Band a x f n s) (hg : Band a x g n t) :
    Band a x (f + g) n (s + t) := by
  refine ⟨hf.cd.add hg.cd, hf.nn, fun w hw => ?_⟩
  rw [Test.read_add _ _ hf.cd hg.cd, Pi.add_apply, add_mul]
  exact (abs_add_le ..).trans (add_le_add (hf.bound w hw) (hg.bound w hw))

lemma smul (hf : Band a x f n s) (c : ℝ) :
    Band a x (c • f) n (|c| * s) := by
  refine ⟨contDiff_const.smul hf.cd, hf.nn, fun w hw => ?_⟩
  rw [Test.read_smul _ _ c hf.cd, Pi.smul_apply, smul_eq_mul, abs_mul, mul_assoc]
  exact mul_le_mul_of_nonneg_left (hf.bound w hw) (abs_nonneg _)

lemma neg (hf : Band a x f n s) : Band a x (-f) n s := by
  simpa using hf.smul (-1)

lemma sub (hf : Band a x f n s) (hg : Band a x g n t) :
    Band a x (f - g) n (s + t) := by
  rw [sub_eq_add_neg]
  exact hf.add hg.neg

lemma sum {ι : Type*} (I : Finset ι) {p : ι → Base} {s : ι → ℝ}
    (hn : 0 ≤ n) (h : ∀ i ∈ I, Band a x (p i) n (s i)) :
    Band a x (∑ i ∈ I, p i) n (∑ i ∈ I, s i) := by
  classical
  induction I using Finset.induction_on with
  | empty => simpa using (zero (a := a) (x := x) hn)
  | @insert i I hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self ..)).add
      (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

lemma resize {j : ℕ} (h : Band a x f n s) (hj : j ≤ a.depth) :
    Band (a.resize j) x f n s := by
  refine ⟨h.cd, h.nn, fun w hw => ?_⟩
  rw [Test.read_resize]
  exact h.bound w (hw.trans hj)

lemma step {i : Letter} {j : ℕ} (h : Band a x f n s) (hj : i.order + j ≤ a.depth) :
    Band (a.resize j) x (a.step i f) n (s * n) := by
  refine ⟨h.cd.step a i, h.nn, fun w hw => ?_⟩
  rw [Test.read_resize, mul_assoc, ← pow_succ']
  exact h.bound (i :: w) (le_trans (Nat.add_le_add_left hw _) hj)

lemma ang (h : Band a x f n s) (i) : Band a x (ang f i) n (s * n) := by
  rw [← one_smul ℝ (Cassette.ang f i)]
  exact h.step (i := .ray i) (j := a.depth) (by simp [Letter.order])

lemma mul (hf : Band a x f n s) (hg : Band a x g m t) :
    Band a x (f * g) (n + m) (s * t) := by
  refine ⟨hf.cd.mul hg.cd, add_nonneg hf.nn hg.nn, ?_⟩
  intro w
  induction w generalizing a f g s t with
  | nil =>
    intro _
    simpa [Test.read, abs_mul] using mul_le_mul hf.val hg.val (abs_nonneg _) hf.size
  | cons i w ih =>
    let j := (w.map Letter.order).sum
    intro (hw : i.order + j ≤ a.depth)
    have hj : j ≤ a.depth := by omega
    rw [Test.read_cons, Test.step_mul _ _ hf.cd hg.cd, Test.read_add _ _
        ((hf.cd.step a i).mul hg.cd) (hf.cd.mul (hg.cd.step a i)),
      ← a.read_resize j, ← a.read_resize j _ (f * _), Pi.add_apply]
    refine (abs_add_le ..).trans ((add_le_add
      (ih (hf.step hw) (hg.resize hj) le_rfl)
      (ih (hf.resize hj) (hg.step hw) le_rfl)).trans_eq ?_)
    rw [List.length_cons, pow_succ]
    rarith

end Band

lemma Test.read_eventuallyEq (a : Test) (w) (h : f =ᶠ[𝓝 x] g) :
    a.read w f =ᶠ[𝓝 x] a.read w g := by
  induction w generalizing f g with
  | nil => exact h
  | cons i w ih =>
    rw [read_cons, read_cons]
    apply ih
    filter_upwards [h.fderiv (𝕜 := ℝ)] with _ hx
    rw [step_at, step_at, hx]

lemma Band.congr (hf : Band a x f n s) (hg : Silk g) (h : g =ᶠ[𝓝 x] f) :
    Band a x g n s :=
  ⟨hg, hf.nn, fun w hw => by rw [(a.read_eventuallyEq w h).eq_of_nhds]; exact hf.bound w hw⟩

/-! ## Time primitive -/

def primitive (f : Base) : Base :=
  fun x => ∫ r in (0 : ℝ)..x.u, f (r, x.2)

lemma Silk.primitive (hf : Silk f) : Silk (primitive f) := by
  refine contDiff_iff_contDiffAt.mpr fun x => ?_
  refine ContDiffAt.integral (n := ∞) (a₀ := fun _ => 0) (r₀ := fun z => f (z.2, z.1.2))
    contDiffAt_const X.cd_u.contDiffAt (fun _ _ => ?_) (by simp)
  exact (ContDiff.comp hf (contDiff_snd.prodMk contDiff_fst.snd)).contDiffAt

lemma Silk.deriv (hf : Silk f) (u v) : HasDerivAt (fun r => f (r, v)) (dt f (u, v)) u :=
  (hf.diff _).hasFDerivAt.comp_hasDerivAt u
    ((hasDerivAt_id' u).prodMk (hasDerivAt_const _ _))

lemma Silk.path (hf : Silk f) (v) : Continuous (fun r => f (r, v)) :=
  continuous_iff_continuousAt.mpr fun u => (hf.deriv u v).continuousAt

lemma dt_primitive (hf : Silk f) : dt (primitive f) = f := by
  funext ⟨u, v⟩
  have h := hf.path v
  exact (hf.primitive.deriv u v).unique
    (intervalIntegral.integral_hasDerivAt_right
      (h.intervalIntegrable ..) (h.stronglyMeasurableAtFilter ..) h.continuousAt)

lemma primitive_add (hf : Silk f) (hg : Silk g) :
    primitive (f + g) = primitive f + primitive g := by
  funext x
  exact intervalIntegral.integral_add
    ((hf.path x.2).intervalIntegrable ..) ((hg.path x.2).intervalIntegrable ..)

lemma primitive_smul (c : ℝ) (f : Base) :
    primitive (c • f) = c • primitive f := by
  funext x
  exact intervalIntegral.integral_const_mul c (fun r => f (r, x.2))

lemma Letter.dv_time (i : Letter) (x) : fderiv ℝ i.vector x (1, 0) = 0 := by
  have hd := (i.cd_vector.contDiffAt.differentiableAt
    (x := x) (by simp)).hasFDerivAt
  rcases x with ⟨u, v⟩
  apply (hd.comp_hasDerivAt u ((hasDerivAt_id' u).prodMk (hasDerivAt_const u v))).unique
  have hz := hasDerivAt_const u (i.vector (u, v))
  cases i <;> exact hz

lemma Letter.dt_apply (i : Letter) (hf : Silk f) :
    dt (i.apply f) = i.apply (dt f) := by
  rw [apply_eq, apply_eq]
  funext x
  unfold dt
  have h : DifferentiableAt ℝ (fderiv ℝ f) x :=
    ((hf.fderiv_right (m := ∞) le_rfl).differentiable (by simp)) x
  rw [fderiv_clm_apply h (i.cd_vector.contDiffAt.differentiableAt (by simp)),
    fderiv_clm_apply h (differentiableAt_const _)]
  simp [dv_time]
  exact hf.contDiffAt.isSymmSndFDerivAt (by
    rw [minSmoothness_of_isRCLikeNormedField]
    exact WithTop.coe_le_coe.mpr (le_top : (2 : ℕ∞) ≤ ⊤)) _ _

lemma primitive_dt (hf : Silk f) (h0 : ∀ v, f (0, v) = 0) :
    primitive (dt f) = f := by
  funext ⟨u, v⟩
  change (∫ r in (0 : ℝ)..u, dt f (r, v)) = _
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun r _ => hf.deriv r v) ((hf.time.path v).intervalIntegrable ..), h0, sub_zero]

lemma primitive_zero_time (f : Base) (v) : primitive f (0, v) = 0 := by
  exact intervalIntegral.integral_same

lemma Letter.apply_primitive {i : Letter} (h : i ≠ .clock) (hf : Silk f) :
    i.apply (primitive f) = primitive (i.apply f) := by
  have hh := i.dt_apply hf.primitive
  rw [dt_primitive hf] at hh
  rw [← hh]
  refine (primitive_dt (hf.primitive.letter _) (fun v => ?_)).symm
  have hd := (hf.primitive.diff (0, v)).hasFDerivAt.comp v
    ((hasFDerivAt_const (𝕜 := ℝ) (0 : ℝ) v).prodMk (hasFDerivAt_id v))
  have hz := hd.unique (by
    simpa only [Function.comp_def, primitive_zero_time] using
      hasFDerivAt_const (𝕜 := ℝ) (0 : ℝ) v)
  have e := DFunLike.congr_fun hz (i.vector (0, v)).2
  cases i
  · exact (h rfl).elim
  all_goals exact e

namespace Test

lemma step_primitive {i} (h : i ≠ Letter.clock) (hf : Silk f) :
    a.step i (primitive f) = primitive (a.step i f) := by
  rw [step, Letter.apply_primitive h hf, step, primitive_smul]

lemma read_primitive {w} (hw : Letter.clock ∉ w) (hf : Silk f) :
    a.read w (primitive f) = primitive (a.read w f) := by
  induction w generalizing f with
  | nil => rfl
  | cons i w ih =>
    rw [List.mem_cons, not_or] at hw
    obtain ⟨h, hw'⟩ := hw
    rw [read_cons, read_cons, step_primitive (Ne.symm h) hf, ih hw' (hf.step a i)]

lemma read_primitive_clock {w} (hw : Letter.clock ∈ w) (hf : Silk f) :
    ∃ p : List Letter, w.length = p.length + 1 ∧
      (w.map Letter.order).sum = (p.map Letter.order).sum + 1 ∧
      a.read w (primitive f) = a.dc • a.read p f := by
  induction w generalizing f with
  | nil => cases hw
  | cons i w ih =>
    by_cases h : i = Letter.clock
    · subst i
      refine ⟨w, rfl, ?_, ?_⟩
      · simp [Letter.order, Nat.add_comm]
      · change a.read w (a.dc • dt (primitive f)) = _
        rw [dt_primitive hf, read_smul _ _ _ hf]
    · obtain ⟨p, he, he', hread⟩ :=
        ih ((List.mem_cons.mp hw).resolve_left (Ne.symm h)) (hf.step a i)
      refine ⟨i :: p, by simp [he], by simp [he', Nat.add_assoc], ?_⟩
      rw [read_cons, read_cons, step_primitive h hf, hread]

end Test

lemma primitive_le {u : ℝ} {v} {q r : ℝ → ℝ} (hf : Silk f) (hu : 0 ≤ u)
    (hq0 : 0 ≤ q 0) (hq : ∀ z ∈ Icc 0 u, HasDerivAt q (r z) z)
    (h : ∀ z ∈ Icc 0 u, |f (z, v)| ≤ r z) :
    |primitive f (u, v)| ≤ q u := by
  have hd (z) : HasDerivAt (fun s => primitive f (s, v)) (f (z, v)) z := by
    have hz := hf.primitive.deriv z v
    rwa [dt_primitive hf] at hz
  rw [← Real.norm_eq_abs]
  refine image_norm_le_of_norm_deriv_right_le_deriv_boundary'
    (hf.primitive.path v).continuousOn
    (fun z _ => (hd z).hasDerivWithinAt)
    (by simpa [primitive_zero_time] using hq0)
    (fun z hz => (hq z hz).continuousAt.continuousWithinAt)
    (fun z hz => (hq z (Ico_subset_Icc_self hz)).hasDerivWithinAt)
    ?_ ⟨hu, le_rfl⟩
  intro z hz
  simpa only [Real.norm_eq_abs] using h z (Ico_subset_Icc_self hz)

lemma Band.primitive {b : Budget} {u : ℝ} {v} {q r : ℝ → ℝ}
    (hu : 0 ≤ u) (hq0 : 0 ≤ q 0) (hq : ∀ z ∈ Icc 0 u, HasDerivAt q (r z) z)
    (h : ∀ z ∈ Icc 0 u, Band (b.test z) (z, v) f n (r z))
    (hc : |b.dc u| * r u ≤ q u * n) :
    Band (b.test u) (u, v) (primitive f) n (q u) := by
  have hf := h u ⟨hu, le_rfl⟩
  refine ⟨hf.cd.primitive, hf.nn, fun w hw => ?_⟩
  by_cases hm : Letter.clock ∈ w
  · obtain ⟨p, he, he', hread⟩ := Test.read_primitive_clock (a := b.test u) hm hf.cd
    have hp : (p.map Letter.order).sum ≤ (b.test u).depth := by omega
    rw [hread, Pi.smul_apply, smul_eq_mul, abs_mul, he, pow_succ', ← mul_assoc]
    refine (mul_le_mul_of_nonneg_left (hf.bound _ hp) (abs_nonneg _)).trans ?_
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right hc (pow_nonneg hf.nn _)
  rw [Test.read_primitive hm hf.cd]
  refine primitive_le (hf.cd.read ..) hu
    (q := fun z => q z * n ^ w.length) (mul_nonneg hq0 (pow_nonneg hf.nn _))
    (fun z hz => (hq z hz).mul_const _) (fun z hz => ?_)
  rw [Test.read_congr (b := b.test z)]
  · exact (h z hz).bound _ hw
  · intro i hi; cases i with
    | clock => exact (hm hi).elim
    | _ => rfl

namespace Budget

variable {b : Budget} {u z : ℝ}

lemma Ok.endpt (h : b.Ok u) (hu : 0 ≤ u) : b.OkAt u :=
  h.point _ ⟨hu, le_rfl⟩

lemma Ok.shorter (h : b.Ok u) (hz : z ≤ u) : b.Ok z :=
  { h with point := fun _ hr => h.point _ ⟨hr.1, hr.2.trans hz⟩ }

lemma Ok.eps_le (h : b.Ok u) (hu : 0 ≤ u) : b.ε ≤ b.s u :=
  le_mul_of_one_le_left h.eps (h.endpt hu).ℓ

lemma Ok.s_nn (h : b.Ok u) (hu : 0 ≤ u) : 0 ≤ b.s u :=
  h.eps.trans (h.eps_le hu)

/-- Geometric weight. Allowed a slight increase with the time-primitive cost L. -/
def W (b : Budget) (u : ℝ) := 1 + b.L u / (8 * b.κ)

lemma Ok.one_le (h : b.Ok u) (hu : 0 ≤ u) : 1 ≤ b.W u :=
  le_add_of_nonneg_right (div_nonneg (h.endpt hu).range.1
    (mul_nonneg (by norm_num) h.pos.le))

lemma Ok.W_nn (h : b.Ok u) (hu : 0 ≤ u) : 0 ≤ b.W u :=
  zero_le_one.trans (h.one_le hu)

lemma Ok.le (h : b.Ok u) (hu : 0 ≤ u) : b.W u ≤ 9 / 8 := by
  rw [W, ← le_sub_iff_add_le', div_le_iff₀ (mul_pos (by norm_num) h.pos)]
  rarith [(h.endpt hu).range.2]

end Budget

/-- Gain a power of the frequency by time integration.

Think of integrating a k-th coefficient against initial time data. A loss k
(e.g. from angular derivatives) is recovered by giving the coefficient the
geometric weight W^k. Also the cost ℓ in s is recovered because W grows at
that rate (or the clock radius has been shrunk accordingly). -/
lemma Band.primitive_gain {b : Budget} {u : ℝ} {v} {k : ℕ} {C : ℝ}
    (hb : b.Ok u) (hu : 0 ≤ u) (hn : k + 1 ≤ n) (hC : 0 ≤ C)
    (h : ∀ z ∈ Icc 0 u, Band (b.test z) (z, v) f n (C * b.W z ^ k * b.s z)) :
    Band (b.test u) (u, v) (Cassette.primitive f) n
      (C * b.W u ^ k * (9 * b.κ * b.ε / (k + 1))) := by
  let c := 8 * b.κ * b.ε / (k + 1)
  let q z := C * b.W z ^ (k + 1) * c
  have hk : (0 : ℝ) < k + 1 := by positivity
  have hc : 0 ≤ c := div_nonneg
    (mul_nonneg (mul_nonneg (by norm_num) hb.pos.le) hb.eps) hk.le
  have hc_eq : c * (k + 1) = 8 * b.κ * b.ε := div_mul_cancel₀ _ hk.ne'
  have hder (z : ℝ) (hz : z ∈ Icc 0 u) :
      HasDerivAt q (C * b.W z ^ k * b.s z) z := by
    have hd : HasDerivAt b.W (b.ℓ z / (8 * b.κ)) z :=
      ((hb.point z hz).deriv.div_const _).const_add _
    have hd' := ((hd.pow (k + 1)).const_mul C).mul_const c
    simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one] at hd'
    convert hd' using 1; try rfl
    rw [Budget.s]
    have he := div_mul_cancel₀ (b.ℓ z) (mul_pos (by norm_num : (0 : ℝ) < 8) hb.pos).ne'
    rarith [hc_eq * (C * b.W z ^ k * (b.ℓ z / (8 * b.κ))),
      he * (C * b.W z ^ k * b.ε)]
  have hW := hb.W_nn hu
  have he (z) : q z = (C * b.W z ^ k) * (b.W z * c) := by
    simp [q, pow_succ, mul_assoc]
  have hCw : 0 ≤ C * b.W u ^ k := by positivity
  refine (primitive hu ?_ hder h ?_).enlarge ?_
  · have := (hb.shorter hu).W_nn le_rfl
    unfold q
    positivity
  · rw [abs_of_nonneg (hb.endpt hu).clock0,
      mul_left_comm (b.dc u), Budget.s, ← mul_assoc (b.dc u), he, mul_assoc _ _ n]
    apply mul_le_mul_of_nonneg_left _ hCw
    calc
      _ ≤ b.κ * b.ε := mul_le_mul_of_nonneg_right (hb.endpt hu).clock hb.eps
      _ ≤ c * (k + 1) := by
        rw [hc_eq]
        exact mul_le_mul_of_nonneg_right
          (le_mul_of_one_le_left hb.pos.le (by norm_num)) hb.eps
      _ ≤ _ := mul_le_mul (le_mul_of_one_le_left hc (hb.one_le hu)) hn hk.le (by positivity)
  · rw [he]
    apply mul_le_mul_of_nonneg_left _ hCw
    refine (mul_le_mul_of_nonneg_right (hb.le hu) hc).trans_eq ?_
    simp only [c, div_eq_mul_inv]
    rarith

/-! ## Ordinary jets -/

def resizeX (c p : ℝ) : X →L[ℝ] X :=
  (c • ContinuousLinearMap.id ℝ ℝ).prodMap
    ((ContinuousLinearMap.id ℝ Fr).prodMap (p • ContinuousLinearMap.id ℝ _))

lemma resizeX_apply (c p : ℝ) (x : X) :
    resizeX c p x = (c * x.u, x.frame, p • x.par) := rfl

lemma norm_resizeX {c p r : ℝ} (hr : 1 ≤ r) (hc : |c| ≤ r) (hp : |p| ≤ r) :
    ‖resizeX c p‖ ≤ r := by
  refine ContinuousLinearMap.opNorm_le_bound _ (zero_le_one.trans hr) fun x => ?_
  rw [resizeX_apply, Prod.norm_def, Prod.norm_def, norm_smul, norm_mul]
  refine max_le ?_ (max_le ?_ ?_)
  · exact mul_le_mul hc (norm_fst_le x) (norm_nonneg _) (zero_le_one.trans hr)
  · exact ((norm_fst_le x.2).trans (norm_snd_le x)).trans
      (le_mul_of_one_le_left (norm_nonneg _) hr)
  · exact mul_le_mul hp ((norm_snd_le x.2).trans (norm_snd_le x)) (norm_nonneg _)
      (zero_le_one.trans hr)

namespace Test

def zoom (a : Test) (x : X) (f : Base) : Base :=
  fun z => f (x + resizeX a.dc a.dp z)

lemma zoom_cd (a : Test) (x : X) (hf : Silk f) : Silk (a.zoom x f) :=
  hf.comp (contDiff_const.add (resizeX ..).contDiff)

private abbrev Idx := Option ((Fin 3 × Fin 3) ⊕ Fin 4)
private abbrev Plane := Idx → ℝ

private def feed : Plane →L[ℝ] X := LinearMap.toContinuousLinearMap {
  toFun z := (z none, fun i j => z (some (.inl (i, j))), fun i => z (some (.inr i)))
  map_add' _ _ := rfl
  map_smul' _ _ := rfl }

private def spill : X →L[ℝ] Plane := LinearMap.toContinuousLinearMap {
  toFun z
    | none => z.u
    | some (.inl (i, j)) => z.frame i j
    | some (.inr i) => z.par i
  map_add' _ _ := by funext i; rcases i with _|(_|_) <;> rfl
  map_smul' _ _ := by funext i; rcases i with _|(_|_) <;> rfl }

private lemma spill_norm : ‖spill‖ ≤ 1 := by
  refine spill.opNorm_le_bound zero_le_one fun z => ?_
  rw [one_mul, pi_norm_le_iff_of_nonneg (norm_nonneg _)]
  rintro (_|(_|_))
  · exact norm_fst_le z
  · rename_i i
    exact (norm_le_pi_norm (z.frame i.1) i.2).trans ((norm_le_pi_norm z.frame i.1).trans
      ((norm_fst_le z.2).trans (norm_snd_le z)))
  · rename_i i
    exact (norm_le_pi_norm z.par i).trans ((norm_snd_le z.2).trans (norm_snd_le z))

private def key : Idx → Letter
  | none => .clock
  | some (.inl (i, j)) => .frame i j
  | some (.inr i) => .par i

private lemma feed_single (a : Test) (i : Idx) (x) :
    resizeX a.dc a.dp (feed (Pi.single i 1)) =
      a.weight (key i) • (key i).vector x := by
  let z := (Pi.single i 1 : Plane)
  change (a.dc * z none, fun j k => z (some (.inl (j, k))),
    a.dp • fun j => z (some (.inr j))) = _
  dsimp only [z]
  clear z
  rcases i with _|(⟨i, j⟩|i) <;> ext <;>
    simp [key, weight, Letter.vector, Pi.single_apply, ite_apply, ← ite_and]

private lemma pd_feed (a : Test) (i) (x) (hf : Silk f) :
    pd i (a.zoom x f ∘ feed) = a.zoom x (a.step (key i) f) ∘ feed := by
  funext z
  let y := x + resizeX a.dc a.dp (feed z)
  have hd := (hf.diff y).hasFDerivAt.comp z
    (((resizeX ..).hasFDerivAt.comp z feed.hasFDerivAt).const_add x)
  have he := DFunLike.congr_fun hd.fderiv (Pi.single i 1)
  change pd _ _ _ = fderiv ℝ f y (resizeX _ _ (feed _)) at he
  change _ = a.step (key i) f y
  rw [step_at, ← feed_single]
  exact he

private lemma pds_feed (a : Test) (l : List Idx) (x) (hf : Silk f) :
    pds l.reverse (a.zoom x f ∘ feed) 0 = a.read (l.map key) f x := by
  induction l generalizing f with
  | nil =>
    change a.zoom x f (feed 0) = f x
    simp [zoom]
  | cons i l ih =>
    rw [List.reverse_cons, pds_append]
    change pds _ (pd i _) _ = _
    rw [pd_feed _ _ _ hf, ih (hf.step ..)]
    rfl

lemma order_le (w : List Letter) : (w.map Letter.order).sum ≤ w.length := by
  induction w with
  | nil => exact le_rfl
  | cons i w ih =>
    have h : i.order ≤ 1 := by cases i <;> simp [Letter.order]
    simpa [Nat.add_comm] using Nat.add_le_add h ih

lemma zoom_bound (h : Band a x f n s) :
    jnorm a.depth (a.zoom x f) 0 ≤ (14 * max 1 n) ^ a.depth * s := by
  let j := a.depth
  let g := a.zoom x f ∘ feed
  have hg (z) : ContDiffAt ℝ j g z :=
    (((a.zoom_cd x h.cd).comp feed.contDiff).of_le
      (WithTop.coe_le_coe.mpr le_top)).contDiffAt
  have hp (l : List Idx) (hl : l.length ≤ j) : ‖pds l g 0‖ ≤ s * max 1 n ^ j := by
    rw [← List.reverse_reverse l, pds_feed _ _ x h.cd, Real.norm_eq_abs]
    have hl' : (l.reverse.map key).length ≤ j := by simpa
    exact (h.bound _ ((order_le _).trans hl')).trans (mul_le_mul_of_nonneg_left
      ((pow_le_pow_left₀ h.nn (le_max_right 1 n) _).trans
        (pow_le_pow_right₀ (le_max_left 1 n) hl')) h.size)
  refine (jnorm_comp_clm (y := 0) spill (hg _)).trans ?_
  rw [max_eq_left spill_norm, one_pow, one_mul, map_zero]
  refine (jnorm_le_of_pds (hg _) hp).trans_eq ?_
  have hcard : (Fintype.card Idx : ℝ) = 14 := by norm_num [Idx]
  rw [hcard, max_eq_right (by norm_num : (1 : ℝ) ≤ 14), mul_pow, mul_assoc, mul_comm s]

end Test

lemma Band.jet {d : ℝ} (h : Band a x f n s)
    (hd : 0 < d) (hle : d ≤ 1) (hc : d ≤ a.dc) (hp : d ≤ a.dp) :
    jnorm a.depth f x ≤ (d⁻¹ * 14 * max 1 n) ^ a.depth * s := by
  let L := resizeX a.dc⁻¹ a.dp⁻¹
  have he : (fun z => a.zoom x f (L z)) = (fun z => f (x + z)) := by
    funext z
    change f (x + (a.dc * (a.dc⁻¹ * z.u), z.frame, a.dp • a.dp⁻¹ • z.par)) = _
    rw [mul_inv_cancel_left₀ (hd.trans_le hc).ne', smul_smul,
      mul_inv_cancel₀ (hd.trans_le hp).ne', one_smul]
  have h1 : 1 ≤ d⁻¹ := one_le_inv₀ hd |>.mpr hle
  have hi {r} (hr : d ≤ r) : |r⁻¹| ≤ d⁻¹ := by
    rw [abs_of_pos (inv_pos.mpr (hd.trans_le hr))]
    exact (inv_le_inv₀ (hd.trans_le hr) hd).mpr hr
  have hL : max 1 ‖L‖ ≤ d⁻¹ := max_le h1 (norm_resizeX h1 (hi hc) (hi hp))
  have he' := jnorm_comp_clm (k := a.depth) (y := 0) L
    (((a.zoom_cd x h.cd).of_le (WithTop.coe_le_coe.mpr le_top)).contDiffAt)
  rw [he, jnorm_comp_add_left, add_zero, map_zero] at he'
  refine he'.trans ?_
  rw [mul_assoc _ 14, mul_pow, mul_assoc]
  exact mul_le_mul (pow_le_pow_left₀ (le_max_of_le_left zero_le_one) hL _)
    (Test.zoom_bound h) (jnorm_nonneg ..) (pow_nonneg (inv_nonneg.mpr hd.le) _)

end

/-! ## Summing smooth series -/

section

variable {E F : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- A normally summable series for all jet orders near every point in D. -/
structure Totals (D : Set E) (p : ℕ → E → F) (f : E → F) : Prop where
  cd (k) : ContDiff ℝ ∞ (p k)
  bound (x) : x ∈ D → ∀ j, ∃ r : ℕ → ℝ, Summable r ∧
    ∀ᶠ y in 𝓝 x, ∀ k, jnorm j (p k) y ≤ r k
  sum (x) : x ∈ D → HasSum (fun k => p k x) (f x)

namespace Totals

variable {D : Set E} {p q : ℕ → E → F} {f g : E → F} {x : E}

lemma finite_cd (h : Totals D p f) (j : ℕ) (k) (x) :
    ContDiffAt ℝ j (p k) x :=
  ((h.cd k).of_le (WithTop.coe_le_coe.mpr le_top)).contDiffAt

lemma has [CompleteSpace F] (h : Totals D p f) (ho : IsOpen D) (hx : x ∈ D) :
    HasFDerivAt f (∑' k, fderiv ℝ (p k) x) x := by
  obtain ⟨r, hr, hh⟩ := h.bound x hx 1
  obtain ⟨a, ha, hsub⟩ := Metric.eventually_nhds_iff.mp hh
  refine HasFDerivAt.congr_of_eventuallyEq
    (hasFDerivAt_tsum_of_isPreconnected hr Metric.isOpen_ball
      (convex_ball x a).isPreconnected
      (fun k z _ => ((h.cd k).differentiable (by simp) z).hasFDerivAt)
      (fun k _ hz => (fderiv_le_jnorm le_rfl).trans (hsub hz k))
      (Metric.mem_ball_self ha) (h.sum x hx).summable (Metric.mem_ball_self ha))
    ?_
  filter_upwards [ho.mem_nhds hx] with z hz
  exact (h.sum z hz).tsum_eq.symm

lemma diffSeries [CompleteSpace F] (h : Totals D p f) (ho : IsOpen D) :
    Totals D (fun k => fderiv ℝ (p k)) (fderiv ℝ f) := by
  constructor
  · exact fun k => (h.cd k).fderiv_right le_rfl
  · intro x hx j
    obtain ⟨r, hr, hh⟩ := h.bound x hx (j + 1)
    exact ⟨r, hr, hh.mono fun _ hh' k => jnorm_fderiv_le.trans (hh' k)⟩
  · intro x hx
    rw [(h.has ho hx).fderiv]
    obtain ⟨_, hr, hh⟩ := h.bound x hx 1
    exact (hr.of_norm_bounded
      (fun k => (fderiv_le_jnorm le_rfl).trans (hh.self_of_nhds k))).hasSum

lemma smoothOn [CompleteSpace F] (h : Totals D p f) (ho : IsOpen D) :
    ContDiffOn ℝ ∞ f D := by
  apply contDiffOn_infty.mpr
  intro j
  induction j generalizing F with
  | zero =>
    rw [Nat.cast_zero, contDiffOn_zero]
    exact fun _ hx => (h.has ho hx).continuousAt.continuousWithinAt
  | succ j ih =>
    rw [Nat.cast_succ, contDiffOn_succ_iff_fderiv_of_isOpen ho]
    exact ⟨fun _ hx => (h.has ho hx).differentiableAt.differentiableWithinAt,
      by simp, ih (h.diffSeries ho)⟩

lemma smooth [CompleteSpace F] (h : Totals D p f) (ho : IsOpen D) (hx : x ∈ D) :
    ContDiffAt ℝ ∞ f x :=
  (h.smoothOn ho).contDiffAt (ho.mem_nhds hx)

lemma jet [CompleteSpace F] (h : Totals D p f) (ho : IsOpen D) (hx : x ∈ D)
    {j} {r : ℕ → ℝ} {C : ℝ} (hr : HasSum r C)
    (hle : ∀ k, jnorm j (p k) x ≤ r k) : jnorm j f x ≤ C := by
  induction j generalizing F with
  | zero =>
    simp only [jnorm_zero] at *
    exact (h.sum x hx).norm_le_of_bounded hr hle
  | succ j ih =>
    rw [jnorm_succ']
    exact max_le
      ((h.sum x hx).norm_le_of_bounded hr
        (fun k => (norm_le_jnorm ..).trans (hle k)))
      (ih (h.diffSeries ho) (fun k => jnorm_fderiv_le.trans (hle k)))

private lemma jet_local {g : E → F} (hg : ContDiff ℝ ∞ g) (j : ℕ) (x : E) :
    ∃ C, ∀ᶠ z in 𝓝 x, jnorm j g z ≤ C := by
  obtain ⟨C, hC⟩ := exists_gt (jnorm j g x)
  exact ⟨C, ((hg.of_le (WithTop.coe_le_coe.mpr le_top)).continuous_jnorm.continuousAt.eventually
    (ge_mem_nhds hC))⟩

lemma tail_bound {j : ℕ} (hc : ∀ k, ContDiff ℝ ∞ (p k)) {n}
    {r : ℕ → ℝ} (hr : Summable r)
    (hb : ∀ᶠ y in 𝓝 x, ∀ k, n ≤ k → jnorm j (p k) y ≤ r k) :
    ∃ d : ℕ → ℝ, Summable d ∧ ∀ᶠ y in 𝓝 x, ∀ k, jnorm j (p k) y ≤ d k := by
  induction n generalizing r with
  | zero => exact ⟨r, hr, hb.mono fun _ h k => h k (Nat.zero_le _)⟩
  | succ n ih =>
    obtain ⟨C, hC⟩ := jet_local (hc n) j x
    apply ih (hr.update n C)
    filter_upwards [hb, hC] with y hy hy' k hk
    rcases hk.eq_or_lt with e|e
    · rw [← e, Function.update_self]
      exact hy'
    · rw [Function.update_of_ne e.ne']
      exact hy _ e

lemma build [CompleteSpace F] (hc : ∀ k, ContDiff ℝ ∞ (p k))
    (hb : ∀ x ∈ D, ∀ j, ∃ r : ℕ → ℝ, Summable r ∧
      ∀ᶠ y in 𝓝 x, ∀ k, jnorm j (p k) y ≤ r k) :
    Totals D p (fun y => ∑' k, p k y) := by
  refine ⟨hc, hb, fun x hx => ?_⟩
  obtain ⟨r, hr, hh⟩ := hb x hx 0
  simp only [jnorm_zero] at hh
  exact (hr.of_norm_bounded hh.self_of_nhds).hasSum

lemma finite (hc : ∀ k, ContDiff ℝ ∞ (p k)) {n} (hp : ∀ k ≥ n, p k = 0)
    (hs : ∀ x ∈ D, HasSum (fun k => p k x) (f x)) : Totals D p f := by
  refine ⟨hc, ?_, hs⟩
  intro x _ j
  apply tail_bound hc summable_zero (n := n)
  exact Eventually.of_forall fun y k hk => by rw [hp k hk, jnorm_zero_fun]

lemma add (h : Totals D p f) (i : Totals D q g) :
    Totals D (p + q) (f + g) := by
  refine ⟨fun k => (h.cd k).add (i.cd k), ?_, fun x hx => (h.sum _ hx).add (i.sum _ hx)⟩
  intro x hx j
  obtain ⟨u, hu, hh⟩ := h.bound _ hx j
  obtain ⟨v, hv, hi⟩ := i.bound _ hx j
  refine ⟨_, hu.add hv, ?_⟩
  filter_upwards [hh, hi] with y hy hy' k
  exact (jnorm_add (h.finite_cd j k _) (i.finite_cd j k _)).trans (add_le_add (hy _) (hy' _))

lemma affine (h : Totals D p f) (x : E) (L : E →L[ℝ] E) :
    Totals ((fun z => x + L z) ⁻¹' D)
      (fun k z => p k (x + L z)) (fun z => f (x + L z)) := by
  refine ⟨fun k => (h.cd k).comp (contDiff_const.add L.contDiff), ?_,
    fun _ hz => h.sum _ hz⟩
  intro z hz j
  obtain ⟨r, hr, hh⟩ := h.bound _ hz j
  refine ⟨_, hr.mul_left (max 1 ‖L‖ ^ j), ?_⟩
  have hz' : ContinuousAt (fun y => x + L y) z :=
    (continuous_const.add L.continuous).continuousAt
  filter_upwards [hz'.eventually hh] with y hy k
  refine (jnorm_comp_clm (f := fun z => p k (x + z)) L
    ((h.finite_cd j k _).comp _ (contDiffAt_const.add contDiffAt_id))).trans ?_
  rw [jnorm_comp_add_left]
  exact mul_le_mul_of_nonneg_left (hy k) (by positivity)

private lemma jet_pair {j : ℕ} {a b c d : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hc : a ≤ c) (hd : b ≤ d) :
    2 ^ j * a * b ≤ 2 ^ j * c * d :=
  mul_le_mul (mul_le_mul_of_nonneg_left hc (by positivity)) hd hb
    (mul_nonneg (by positivity) (ha.trans hc))

lemma deriv [CompleteSpace F] (h : Totals D p f) (ho : IsOpen D)
    {v : E → E} (hv : ContDiff ℝ ∞ v) :
    Totals D (fun k x => fderiv ℝ (p k) x (v x)) (fun x => fderiv ℝ f x (v x)) := by
  have g := h.diffSeries ho
  refine ⟨fun k => (g.cd k).clm_apply hv, ?_, ?_⟩
  · intro x hx j
    obtain ⟨r, hr, hh⟩ := g.bound _ hx j
    obtain ⟨C, hC⟩ := jet_local hv j x
    refine ⟨_, (hr.mul_left (2 ^ j)).mul_right C, ?_⟩
    filter_upwards [hh, hC] with y hy hy' k
    exact (jnorm_clm_apply (g.finite_cd j k y)
      (hv.contDiffAt.of_le (WithTop.coe_le_coe.mpr le_top))).trans
        (jet_pair (jnorm_nonneg ..) (jnorm_nonneg ..) (hy k) hy')
  · intro x hx
    exact (ContinuousLinearMap.apply ℝ F (v x)).hasSum (g.sum _ hx)

lemma mul {p q : ℕ → E → ℝ} {f g : E → ℝ}
    (h : Totals D p f) (i : Totals D q g) :
    Totals D (fun k => ∑ m ∈ Finset.antidiagonal k, p m.1 * q m.2) (f * g) := by
  constructor
  · intro k
    rw [Finset.sum_fn]
    apply ContDiff.sum
    exact fun _ _ => (h.cd _).mul (i.cd _)
  · intro x hx j
    obtain ⟨u, hu, hh⟩ := h.bound _ hx j
    obtain ⟨v, hv, hi⟩ := i.bound _ hx j
    refine ⟨_, (summable_norm_sum_mul_antidiagonal_of_summable_norm
      (hu.mul_left (2 ^ j)).norm hv.norm).of_norm, ?_⟩
    filter_upwards [hh, hi] with y hy hy' k
    refine (jnorm_sum ?_).trans (Finset.sum_le_sum ?_)
    · exact fun _ _ => (h.finite_cd j _ y).mul (i.finite_cd j _ y)
    · exact fun _ _ => (jnorm_mul (h.finite_cd j _ y) (i.finite_cd j _ y)).trans
        (jet_pair (jnorm_nonneg ..) (jnorm_nonneg ..) (hy _) (hy' _))
  · intro x hx
    have hu := (h.sum _ hx).summable.norm
    have hv := (i.sum _ hx).summable.norm
    rw [Pi.mul_apply, ← (h.sum _ hx).tsum_eq, ← (i.sum _ hx).tsum_eq,
      tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm hu hv]
    simp only [Finset.sum_apply, Pi.mul_apply]
    exact (summable_norm_sum_mul_antidiagonal_of_summable_norm hu hv).of_norm.hasSum

end Totals
end

/-! ## Radial series -/

/-- One term, with its radial power attached. -/
def term (k : ℕ) (f : Base) : Bulk :=
  liftBase f * Y.v ^ k

lemma Silk.term {f : Base} (hf : Silk f) (k) :
    ContDiff ℝ ∞ (term k f) :=
  (hf.comp contDiff_fst).mul (Y.cd_v.pow k)

private lemma jet_vpow (j : ℕ) {y : Y} (hv : |y.v| ≤ 2 / 3)
    (k : ℕ) (d : ℝ) (hd : k + 1 ≤ d) :
    jnorm j (Y.v ^ k) y ≤ (d * (3 / 2)) ^ j * (2 / 3) ^ k := by
  have hd1 : 1 ≤ d := (le_add_of_nonneg_left (Nat.cast_nonneg k)).trans hd
  have ha : 1 ≤ d * (3 / 2) := one_le_mul_of_one_le_of_one_le hd1 (by norm_num)
  induction j generalizing k with
  | zero =>
    rw [jnorm_zero, Pi.pow_apply, norm_pow, Real.norm_eq_abs, pow_zero, one_mul]
    exact pow_le_pow_left₀ (abs_nonneg _) hv _
  | succ j ih =>
    cases k with
    | zero =>
      rw [pow_zero, pow_zero, mul_one]
      change jnorm _ (fun _ => (1 : ℝ)) _ ≤ _
      rw [jnorm_const, norm_one]
      exact one_le_pow₀ ha
    | succ k =>
      rw [jnorm_succ']
      apply max_le
      · rw [Pi.pow_apply, norm_pow, Real.norm_eq_abs]
        exact (pow_le_pow_left₀ (abs_nonneg _) hv _).trans
          (le_mul_of_one_le_left (by positivity) (one_le_pow₀ ha))
      let L := ContinuousLinearMap.snd ℝ X ℝ
      let m : ℝ := k + 1
      have he : fderiv ℝ (Y.v ^ (k + 1)) =
          fun z => (Y.v ^ k) z • (m • L) := by
        funext z
        have hz : HasFDerivAt Y.v L z := L.hasFDerivAt
        rw [fderiv_pow _ hz.differentiableAt, hz.fderiv, Nat.add_sub_cancel,
          Pi.pow_apply, nsmul_eq_mul, Nat.cast_add, Nat.cast_one, mul_comm, mul_smul]
      rw [he]
      refine (jnorm_smul_const (f := Y.v ^ k) (Y.cd_v.contDiffAt.pow k) _).trans ?_
      have hm : m ≤ d := by
        rw [Nat.cast_succ] at hd
        exact (le_add_of_nonneg_right zero_le_one).trans hd
      have hc : ‖m • L‖ ≤ d := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by unfold m; positivity)]
        refine (mul_le_mul hm ?_ (norm_nonneg L) (zero_le_one.trans hd1)).trans_eq (mul_one d)
        exact L.opNorm_le_bound zero_le_one fun z => (one_mul ‖z‖).symm ▸ norm_snd_le z
      refine (mul_le_mul hc (ih _ hm) (jnorm_nonneg ..) (zero_le_one.trans hd1)).trans_eq ?_
      rw [pow_succ, pow_succ]
      rarith

variable {a : Test} {k j : ℕ} {f : Base} {y : Y} {A B : ℝ}

/-- Summable majorant in the radial power index at each fixed derivative order. -/
def stripe (j k : ℕ) : ℝ :=
  (3 * 14 * 32) ^ j * ((k + 1 : ℝ) ^ (2 * j) * (3 / 4) ^ k)

def stripeSum (j : ℕ) := ∑' k, stripe j k

lemma stripe_nn (j k : ℕ) : 0 ≤ stripe j k := by unfold stripe; positivity

lemma stripeSum_nn (j : ℕ) : 0 ≤ stripeSum j :=
  tsum_nonneg (stripe_nn _)

lemma stripe_summable (j : ℕ) : Summable (stripe j) := by
  have h := summable_pow_mul_geometric_of_norm_lt_one (2 * j)
    (show ‖(3 / 4 : ℝ)‖ < 1 by norm_num)
  apply Summable.mul_left
  refine (((summable_nat_add_iff 1).mpr h).mul_right (4 / 3)).congr fun k => ?_
  rw [Nat.cast_add, Nat.cast_one, pow_succ]
  rarith

private lemma stripe_bound (hf : Silk f) (hv : |y.v| ≤ 2 / 3)
    (h : jnorm j f y.1 ≤
      (B * 14 * (32 * (k + 1))) ^ j * (A * (9 / 8) ^ k)) :
    jnorm j (term k f) y ≤ B ^ j * A * stripe j k := by
  let L := ContinuousLinearMap.fst ℝ X ℝ
  have hL : ‖L‖ ≤ 1 :=
    L.opNorm_le_bound zero_le_one fun z => (norm_fst_le z).trans_eq (one_mul _).symm
  have cd : ContDiffAt ℝ j f (L y) :=
    hf.contDiffAt.of_le (WithTop.coe_le_coe.mpr le_top)
  have hl : jnorm j (liftBase f) y ≤ jnorm j f y.1 := by
    refine (jnorm_comp_clm L cd).trans ?_
    rw [max_eq_left hL, one_pow, one_mul]; exact le_rfl
  refine (jnorm_mul (f := liftBase f) (g := Y.v ^ k)
    (cd.comp y L.contDiff.contDiffAt) (Y.cd_v.contDiffAt.pow _)).trans ?_
  refine (Totals.jet_pair (jnorm_nonneg ..) (jnorm_nonneg ..)
    (hl.trans h) (jet_vpow _ hv k _ le_rfl)).trans_eq ?_
  rw [stripe, show (3 / 4 : ℝ) = (9 / 8) * (2 / 3) by norm_num,
    show (3 : ℝ) * 14 = (2 * (3 / 2)) * 14 by norm_num,
    two_mul j, pow_add]
  simp only [mul_pow]
  rarith

/-- Convenient coefficient bound. -/
def RadBand (a : Test) (x : X) (f : Base) (k : ℕ) (A : ℝ) :=
  Band a x f (32 * (k + 1)) (A * (9 / 8) ^ k)

private lemma freq_one (k : ℕ) : (1 : ℝ) ≤ 32 * (k + 1) :=
  one_le_mul_of_one_le_of_one_le (by norm_num)
    (le_add_of_nonneg_left (Nat.cast_nonneg _))

lemma RadBand.jet {d : ℝ} (hv : |y.v| ≤ 2 / 3) (h : RadBand a y.1 f k A)
    (hd : 0 < d) (hle : d ≤ 1) (hc : d ≤ a.dc) (hp : d ≤ a.dp) :
    jnorm a.depth (term k f) y ≤ d⁻¹ ^ a.depth * A * stripe a.depth k := by
  apply stripe_bound h.cd hv
  simpa only [max_eq_right (freq_one k)] using Band.jet h hd hle hc hp

lemma RadBand.norm (hv : |y.v| ≤ 2 / 3) (h : RadBand a y.1 f k A) :
    a.norm y (term k f) ≤ A * stripe a.depth k := by
  let g := a.zoom y.1 f
  have hh : a.norm y (term k f) =
      jnorm a.depth (fun z : Y => term k g ((0, y.v) + z)) 0 := by
    unfold Test.norm
    congr 1
    funext z
    change _ = g (0 + z.1) * _
    rw [zero_add]; rfl
  rw [hh, jnorm_comp_add_left, add_zero, ← one_mul A, ← one_pow a.depth]
  refine stripe_bound (y := (0, y.v)) (a.zoom_cd y.1 h.cd) hv ?_
  simpa only [max_eq_right (freq_one k), one_mul] using Test.zoom_bound h

/-- Evaluation of a radial series on the rectangle. -/
abbrev Adds (t : ℝ) (s : ℕ → Base) (f : Bulk) :=
  Totals {y | box t y} (fun k => term k (s k)) f

lemma Adds.build {t} {s : ℕ → Base} (hc : ∀ k, Silk (s k))
    (h : ∀ j, ∃ d : ℝ, 0 < d ∧ d ≤ 1 ∧ ∃ A : ℝ, ∃ n : ℕ,
      ∀ x, face t x → ∃ a : Test, a.depth = j ∧ d ≤ a.dc ∧ d ≤ a.dp ∧
        ∀ k ≥ n, RadBand a x (s k) k A) :
    Adds t s (fun y => ∑' k, term k (s k) y) := by
  refine Totals.build (fun k => (hc k).term k) ?_
  intro y hy j
  obtain ⟨d, hd, hd', A, n, hh⟩ := h j
  refine Totals.tail_bound (fun k => (hc k).term k) (n := n)
    ((stripe_summable j).mul_left (d⁻¹ ^ j * A)) ?_
  filter_upwards [(open_box _).mem_nhds hy] with z hz k hk
  obtain ⟨a, rfl, hc', hp, hh'⟩ := hh z.1 hz.1
  exact (hh' _ hk).jet hz.2.le hd hd' hc' hp

lemma Adds.norm {t} {s : ℕ → Base} {g : Bulk} (h : Adds t s g)
    (hy : box t y) (hc : ∀ k, RadBand a y.1 (s k) k A) :
    a.norm y g ≤ A * stripeSum a.depth := by
  let L := (resizeX a.dc a.dp).prodMap (ContinuousLinearMap.id ℝ ℝ)
  have ho := (open_box t).preimage
    (continuous_const (y := y) |>.add L.continuous)
  have hz : box t (y + L 0) := by rwa [map_zero, add_zero]
  exact (h.affine y L).jet ho hz ((stripe_summable _).hasSum.mul_left A)
    (fun k => (hc k).norm hy.2.le)

lemma term_apply (k f y) : term k f y = f y.1 * y.v ^ k := rfl

lemma term_zero (k) : term k 0 = 0 := by funext; simp [term_apply]

lemma df_term (hf : Silk f) (k) (y z : Y) :
    fderiv ℝ (term k f) y z =
      fderiv ℝ f y.1 z.1 * y.v ^ k +
      f y.1 * (k * y.v ^ (k - 1) * z.v) := by
  let L := ContinuousLinearMap.fst ℝ X ℝ
  let M := ContinuousLinearMap.snd ℝ X ℝ
  have hl : HasFDerivAt (liftBase f) ((fderiv ℝ f y.1).comp L) y :=
    (hf.diff _).hasFDerivAt.comp _ L.hasFDerivAt
  have hm : HasFDerivAt Y.v M y := M.hasFDerivAt
  rw [term, fderiv_mul hl.differentiableAt (hm.differentiableAt.pow _),
    fderiv_pow _ hm.differentiableAt, hl.fderiv, hm.fderiv, nsmul_eq_mul]
  change f y.1 * (_ * z.v) + y.v ^ k * fderiv ℝ f y.1 z.1 = _
  rw [add_comm, mul_comm (y.v ^ k)]

lemma dv_term (hf : Silk f) (k) : dv (term k f) = term (k - 1) ((k : ℝ) • f) := by
  funext y
  rw [dv, df_term hf, term_apply, Pi.smul_apply, smul_eq_mul]
  simp only [map_zero, Y.v]; rarith

namespace Adds

variable {t : ℝ} {s r : ℕ → Base} {g h : Bulk} {x : X}

lemma silk (h : Adds t s g) (k) : Silk (s k) := by
  have he : term k (s k) ∘ (fun x => (x, 1)) = s k := by
    funext x
    change s k x * 1 ^ k = _
    simp
  rw [← he]
  exact (h.cd k).comp (contDiff_id.prodMk contDiff_const)

lemma add (hs : Adds t s g) (hr : Adds t r h) : Adds t (s + r) (g + h) := by
  unfold Adds
  convert Totals.add hs hr using 1
  funext k y
  exact add_mul ..

lemma mul (hs : Adds t s g) (hr : Adds t r h) :
    Adds t (fun k => ∑ m ∈ Finset.antidiagonal k, s m.1 * r m.2) (g * h) := by
  unfold Adds
  convert Totals.mul hs hr using 1
  funext k y
  dsimp only
  rw [term_apply, Finset.sum_apply, Finset.sum_mul, Finset.sum_apply]
  refine Finset.sum_congr rfl (fun m hm => ?_)
  rw [← Finset.mem_antidiagonal.mp hm, pow_add, Pi.mul_apply, Pi.mul_apply,
    term_apply, term_apply]
  rarith

lemma single (hf : Silk f) (k) : Adds t (fun n => if n = k then f else 0) (term k f) := by
  unfold Adds
  dsimp only
  refine Totals.finite (n := k + 1) ?_ ?_ ?_
  · intro n; apply Silk.term; split
    · exact hf
    · exact contDiff_const
  · intro n hn; rw [ite_eq_right (by omega), term_zero]
  · intro y _
    refine (hasSum_ite_eq k _).congr_fun ?_
    intro n
    by_cases h : n = k <;> simp [h, term_zero]

lemma time (h : Adds t s g) : Adds t (fun k => dt (s k)) (dt' g) := by
  unfold Adds dt'
  convert Totals.deriv h (open_box _) contDiff_const using 1
  funext k y
  rw [df_term (h.silk k)]
  rw [show Y.v ((1, 0), 0) = 0 from rfl, mul_zero, mul_zero, add_zero]
  rfl

lemma angle (h : Adds t s g) (i) :
    Adds t (fun k => ang (s k) i) (ang g i) := by
  unfold Adds
  have he : ang g i = fun y => fderiv ℝ g y (Y.ray i y) := rfl
  rw [he]
  convert Totals.deriv h (open_box _) (Y.cd_ray i) using 1
  funext k y
  rw [df_term (h.silk k), show (Y.ray i y).v = 0 from rfl, mul_zero, mul_zero, add_zero]
  rfl

lemma euler (h : Adds t s g) :
    Adds t (fun k => (-(k : ℝ)) • s k) (P g) := by
  have he (f : Bulk) : P f = fun y => fderiv ℝ f y ((-y.v) • (0, 1)) := by
    funext y
    rw [map_smul, neg_smul]; rfl
  unfold Adds
  rw [he]
  convert Totals.deriv h (open_box _) (v := fun y => (-y.v) • (0, 1))
    (Y.cd_v.neg.smul contDiff_const) using 1
  funext k y
  change term k _ y = fderiv ℝ _ y ((-y.v) • (0, 1))
  rw [map_smul, ← dv, dv_term (h.silk k)]
  simp only [term_apply, Pi.smul_apply, smul_eq_mul]
  cases k with
  | zero => simp
  | succ k =>
    rw [pow_succ, Nat.add_sub_cancel]; rarith

lemma quad (h : Adds t s g) (hx : face t x) :
    Quad g x (s 0 x) (s 1 x) (s 2 x) := by
  have hd : Totals {y | box t y} (fun k => dv (term k (s k))) (dv g) :=
    h.deriv (open_box _) contDiff_const
  have hdd := hd.deriv (open_box _) (v := fun _ => (0, 1)) contDiff_const
  have hx' : box t (x, 0) := ⟨hx, by norm_num [Y.v]⟩
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · refine (h.sum _ hx').unique ((hasSum_ite_eq 0 _).congr_fun ?_)
    intro k; cases k <;> simp [term_apply, Y.v]
  · refine (hd.sum _ hx').unique ((hasSum_ite_eq 1 _).congr_fun ?_)
    intro k
    rw [dv_term (h.silk k)]
    rcases k with _|(_|k) <;> simp [term_apply, Y.v]
  · refine (hdd.sum _ hx').unique ((hasSum_ite_eq 2 _).congr_fun ?_)
    intro k
    change dv (dv (term k (s k))) _ = _
    rw [dv_term (h.silk k), dv_term ((h.silk k).scale _)]
    rcases k with _|(_|(_|k)) <;> norm_num [term_apply, Y.v]

lemma finite (h : Adds t s g) (hy : box t y)
    (n : ℕ) (hz : ∀ k ≥ n, s k = 0) :
    g y = ∑ k ∈ Finset.range n, term k (s k) y := by
  rw [← (h.sum _ hy).tsum_eq]
  refine tsum_eq_sum fun k hk => ?_
  rw [hz k (not_lt.mp (hk ∘ Finset.mem_range.mpr)), term_zero]
  rfl

lemma linear (h : Adds t s g) (hy : box t y)
    (hz : ∀ k ≥ 2, s k = 0) : linearAt y g := by
  have hq := h.quad hy.1
  rw [linearAt, hq.val, hq.d1, h.finite hy 2 hz]
  simp [Finset.sum_range_succ, term_apply, mul_comm]

lemma quadratic (h : Adds t s g) (hy : box t y)
    (hz : ∀ k ≥ 3, s k = 0) : quadraticAt y g := by
  have hq := h.quad hy.1
  rw [quadraticAt, hq.val, hq.d1, hq.d2, h.finite hy 3 hz]
  simp [Finset.sum_range_succ, term_apply]
  rarith

end Adds

end

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Seed.Cassette
