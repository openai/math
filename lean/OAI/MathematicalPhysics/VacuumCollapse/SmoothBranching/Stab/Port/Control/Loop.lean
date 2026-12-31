module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Port.Control.ControlLoop
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.UltraJetIntegral
public import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-!
# Kernel calculus for loop closure

For smooth devices on the physical strip; see `Loop`.

A useful trick: lift weak functional bounds directly to jet bounds by
applying them again to differences. This way we'll need **scalar**
device testing only.

* `Flat`: joint jet bound; `Soft`: angular low bound.
* `functional`: weak estimate → jet estimate.
* For a ready jack, `err_le`: compare to eye tester.
* `flat_blur`: jet estimate for error on the cross-kernel.
* `low_echo`, `peak_echo`: self-interaction bounds.
* `short_factor`: self-interaction at variable vs fixed cutoff,
  one order of time gain.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Port.Control.Loop

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open Ultra MeasureTheory Set
open scoped ContDiff FastInstances

variable {I : Type} {A B : ℝ} {j k : ℕ}
variable {X Y : Type}
  [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]

/-! ## Joint and partial bounds -/

structure Flat (k : ℕ) (f : X → ℂ) (B : ℝ) : Prop where
  cd : ContDiff ℝ ∞ f
  bound (x : X) : jnorm k f x ≤ B

section
variable {f g : X → ℂ}

private lemma cast_lt (k : ℕ) : k < (∞ : ℕ∞ω) := WithTop.coe_lt_coe.mpr (by simp)

private lemma cdAt (hf : ContDiff ℝ ∞ f) {x : X} :
    ContDiffAt ℝ k f x := hf.contDiffAt.of_le (cast_lt k).le

lemma cd_slice {f : X × Y → ℂ} (hf : ContDiff ℝ ∞ f) (x : X) :
    ContDiff ℝ ∞ (fun y => f (x, y)) :=
  hf.comp (contDiff_const.prodMk contDiff_id)

namespace Flat

lemma mono (hf : Flat k f A) (h : A ≤ B) : Flat k f B :=
  ⟨hf.cd, fun x => (hf.bound x).trans h⟩

lemma down (hf : Flat k f A) (h : j ≤ k) : Flat j f A :=
  ⟨hf.cd, fun x => (jnorm_mono h).trans (hf.bound x)⟩

lemma nn (hf : Flat k f A) : 0 ≤ A := (jnorm_nonneg ..).trans (hf.bound 0)

lemma zero : Flat k (0 : X → ℂ) 0 := ⟨contDiff_const, fun _ => jnorm_zero_fun.le⟩

lemma add (hf : Flat k f A) (hg : Flat k g B) : Flat k (f + g) (A + B) :=
  ⟨hf.cd.add hg.cd, fun x => (jnorm_add (cdAt hf.cd) (cdAt hg.cd)).trans
    (add_le_add (hf.bound x) (hg.bound x))⟩

lemma neg (hf : Flat k f A) : Flat k (-f) A :=
  ⟨hf.cd.neg, fun x => jnorm_neg.le.trans (hf.bound x)⟩

lemma smul (hf : Flat k f A) (c : ℂ) : Flat k (c • f) (‖c‖ * A) := by
  refine ⟨hf.cd.const_smul c, fun x => ?_⟩
  let L : ℂ →L[ℝ] ℂ := ContinuousLinearMap.lsmul ℝ ℂ c
  have hL : ‖L‖ ≤ ‖c‖ := L.opNorm_le_bound (norm_nonneg c) fun _ => (norm_mul c _).le
  exact (jnorm_clm_comp_of_le L (cdAt hf.cd) hL).trans
    (mul_le_mul_of_nonneg_left (hf.bound x) (norm_nonneg c))

lemma sum {F : I → X → ℂ} {a : I → ℝ} {s : Finset I} (h : ∀ i ∈ s, Flat k (F i) (a i)) :
    Flat k (∑ i ∈ s, F i) (∑ i ∈ s, a i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using (zero (X := X) (k := k))
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self ..)).add
      (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

lemma sum_card {F : I → X → ℂ} {s : Finset I} (h : ∀ i ∈ s, Flat k (F i) A) :
    Flat k (∑ i ∈ s, F i) (s.card * A) := by
  simpa only [Finset.sum_const, nsmul_eq_mul] using sum h

lemma slice {f : X × Y → ℂ} (hf : Flat k f A) (x : X) :
    Flat k (fun y => f (x, y)) A := by
  refine ⟨cd_slice hf.cd x, fun y => ?_⟩
  let L := ContinuousLinearMap.inr ℝ X Y
  have e (y : Y) : (x, 0) + L y = (x, y) := Prod.ext (add_zero _) (zero_add _)
  have h : ContDiff ℝ ∞ (fun z => f ((x, 0) + z)) :=
    hf.cd.comp (contDiff_const.add contDiff_id)
  have hj := jnorm_comp_clm L (cdAt (k := k) (x := L y) h)
  rw [jnorm_comp_add_left, e, max_eq_left (ContinuousLinearMap.norm_inr_le_one ..),
    one_pow, one_mul] at hj
  simpa only [e] using hj.trans (hf.bound (x, y))

lemma lip (hf : Flat (k+1) f A) (x y : X) :
    ‖f x - f y‖ ≤ A * ‖x - y‖ :=
  convex_univ.norm_image_sub_le_of_norm_fderiv_le
    (fun z _ => hf.cd.differentiable (by decide) z)
    (fun z _ => (fderiv_le_jnorm (Nat.succ_pos k)).trans (hf.bound z)) trivial trivial

end Flat

lemma smoothB_iff : SmoothB f ↔ ∀ k, ∃ A, Flat k f A := by
  constructor
  · intro h k
    obtain ⟨A, hA⟩ := h.bound k
    exact ⟨A, h.cd, hA⟩
  · intro h
    obtain ⟨_, h0⟩ := h 0
    refine ⟨h0.cd, fun k => ?_⟩
    obtain ⟨A, hA⟩ := h k
    exact ⟨A, hA.bound⟩

lemma SmoothB.flat (hf : SmoothB f) (k : ℕ) : ∃ A, Flat k f A := smoothB_iff.mp hf k

lemma Regular.flat (hf : Regular f A) : Flat 6 f A := ⟨hf.cd, hf.cost⟩

lemma SmoothB.zero : SmoothB (0 : X → ℂ) := smoothB_iff.mpr fun _ => ⟨_, Flat.zero⟩

lemma Regular.zero (hA : 0 ≤ A) : Regular (0 : X → ℂ) A :=
  ⟨SmoothB.zero, (Flat.zero.mono hA).bound⟩

lemma SmoothB.add (hf : SmoothB f) (hg : SmoothB g) : SmoothB (f + g) := by
  refine smoothB_iff.mpr fun k => ?_
  obtain ⟨_, hf⟩ := hf.flat k
  obtain ⟨_, hg⟩ := hg.flat k
  exact ⟨_, hf.add hg⟩

lemma SmoothB.smul (hf : SmoothB f) (c : ℂ) : SmoothB (c • f) := by
  refine smoothB_iff.mpr fun k => ?_
  obtain ⟨_, hf⟩ := hf.flat k
  exact ⟨_, hf.smul c⟩

lemma SmoothB.sum {F : I → X → ℂ} {s : Finset I} (h : ∀ i ∈ s, SmoothB (F i)) :
    SmoothB (∑ i ∈ s, F i) := by
  refine smoothB_iff.mpr fun k => ?_
  choose! A hA using fun i hi => (h i hi).flat k
  exact ⟨_, Flat.sum hA⟩

end

structure Soft (f : Strip) (A : ℝ) : Prop where
  cd : ContDiff ℝ ∞ f
  low : Low f A

section
variable {f g : Strip}

lemma Low.mono (hf : Low f A) (h : A ≤ B) : Low f B :=
  fun t w => (hf t w).trans h

lemma Flat.soft (hf : Flat 3 f A) : Soft f A :=
  ⟨hf.cd, fun t => (hf.slice t).bound⟩

lemma SmoothB.soft (hf : SmoothB f) : ∃ A, Soft f A := by
  obtain ⟨_, hf⟩ := hf.flat 3
  exact ⟨_, hf.soft⟩

namespace Soft

lemma slice (hf : Soft f A) (t : ℝ) : Flat 3 (fun w => f (t, w)) A :=
  ⟨cd_slice hf.cd t, hf.low t⟩

lemma mono (hf : Soft f A) (h : A ≤ B) : Soft f B := ⟨hf.cd, hf.low.mono h⟩

lemma nn (hf : Soft f A) : 0 ≤ A := (hf.slice 0).nn

lemma vanishes (hf : Soft f 0) : f = 0 :=
  funext fun l => norm_le_zero_iff.mp ((norm_le_jnorm 3 (fun p => f (l.1, p)) l.2).trans (hf.low l.1 l.2))

lemma zero : Soft 0 0 := Flat.zero.soft

lemma add (hf : Soft f A) (hg : Soft g B) : Soft (f + g) (A+B) :=
  ⟨hf.cd.add hg.cd, fun t => ((hf.slice t).add (hg.slice t)).bound⟩

lemma neg (hf : Soft f A) : Soft (-f) A :=
  ⟨hf.cd.neg, fun t => (hf.slice t).neg.bound⟩

lemma sub (hf : Soft f A) (hg : Soft g B) : Soft (f - g) (A+B) :=
  sub_eq_add_neg f g ▸ hf.add hg.neg

lemma smul (hf : Soft f A) (c : ℂ) : Soft (c • f) (‖c‖ * A) :=
  ⟨hf.cd.const_smul c, fun t => ((hf.slice t).smul c).bound⟩

end Soft
end

/-! ## Functional jet bound by differencing -/

section
variable {f : X → ℂ}

private def diff (f : X → ℂ) (a : X) : X → ℂ := fun x => f (x + a) - f x

private lemma iter_diff (hf : ContDiff ℝ ∞ f) (k : ℕ) (x a : X) :
    iteratedFDeriv ℝ k (diff f a) x =
      iteratedFDeriv ℝ k f (x + a) - iteratedFDeriv ℝ k f x := by
  have d : ContDiff ℝ ∞ (fun x => f (x+a)) := hf.comp (contDiff_id.add contDiff_const)
  rw [show diff f a = (fun x => f (x+a)) - f from rfl,
    iteratedFDeriv_sub_apply (cdAt d) (cdAt hf), iteratedFDeriv_comp_add_right]

private lemma flat_diff (hf : Flat (k+1) f A) (a : X) : Flat k (diff f a) (A * ‖a‖) := by
  refine ⟨(hf.cd.comp (contDiff_id.add contDiff_const)).sub hf.cd,
    fun x => jnorm_le_iff.mpr fun i hi => ?_⟩
  rw [iter_diff hf.cd]
  simpa only [add_sub_cancel_left] using convex_univ.norm_image_sub_le_of_norm_fderiv_le
    (fun z _ => hf.cd.differentiable_iteratedFDeriv (cast_lt i) z)
    (fun z _ => norm_fderiv_iteratedFDeriv.le.trans
      (jnorm_le_iff.mp (hf.bound z) _ (Nat.succ_le_succ hi)))
    (mem_univ x) (mem_univ (x+a))

private lemma flat_of_diff (hf : Flat k f A)
    (h : ∀ a, Flat k (diff f a) (A * ‖a‖)) :
    Flat (k+1) f A := by
  refine ⟨hf.cd, fun x => ?_⟩
  rw [jnorm_succ, ← norm_fderiv_iteratedFDeriv]
  refine max_le (hf.bound x)
    (norm_fderiv_le_of_lipschitz ℝ (C := ⟨A, hf.nn⟩) (LipschitzWith.of_dist_le_mul ?_))
  intro x y
  simpa only [dist_eq_norm, iter_diff hf.cd, add_sub_cancel] using!
    jnorm_le_iff.mp ((h (x-y)).bound y) k le_rfl

end

/-- A weak functional estimate on smooth tests, lifted to parameter families. -/
lemma functional (L : (Y → ℂ) → ℂ)
    (sub : ∀ {f g}, ContDiff ℝ ∞ f → ContDiff ℝ ∞ g → L (f-g) = L f - L g)
    (cd : ∀ {F : X × Y → ℂ}, ContDiff ℝ ∞ F →
      ContDiff ℝ ∞ (fun x => L (fun y => F (x, y))))
    (cost : ∀ {f A}, Flat k f A → ‖L f‖ ≤ B * A)
    {F : X × Y → ℂ} (h : Flat (k+j) F A) :
    Flat j (fun x => L (fun y => F (x, y))) (B * A) := by
  induction j generalizing F A with
  | zero =>
    exact ⟨cd h.cd, fun x => jnorm_zero.le.trans (cost (h.slice x))⟩
  | succ j ih =>
    refine flat_of_diff (ih (h.down (Nat.le_succ _))) fun a => ?_
    let z : X × Y := (a, 0)
    have eq : diff (fun x => L (fun y => F (x, y))) a =
        (fun x => L (fun y => diff F z (x, y))) := by
      funext x
      unfold diff
      rw [← sub (cd_slice h.cd ..) (cd_slice h.cd ..)]
      congr 1
      funext y
      rw [show (x, y) + z = (x + a, y) from Prod.ext rfl (add_zero _)]
      rfl
    rw [eq, mul_assoc, ← show ‖z‖ = ‖a‖ from by simp [z, Prod.norm_def]]
    exact ih (flat_diff h z)

/-! ## Eye test -/

section

private lemma cdMixed {y : X → V 2 → ℂ} (hy : ContDiff ℝ ∞ (Function.uncurry y)) :
    ContDiff ℝ ∞ (fun t => mixed (y t)) := by
  simp_rw [mixed, iteratedFDeriv_two_apply]
  have h₁ : ContDiff ℝ ∞ (Function.uncurry fun p : X × V 2 => y p.1) :=
    hy.comp (contDiff_fst.fst.prodMk contDiff_snd)
  have h₂ : ContDiff ℝ ∞ (Function.uncurry fun t => fderiv ℝ (y t)) :=
    h₁.fderiv (g := Prod.snd) contDiff_snd (by decide)
  exact ((h₂.fderiv (g := fun _ => 0) contDiff_const (by decide)).clm_apply
    contDiff_const).clm_apply contDiff_const

lemma mixed_clm {y : V 2 → X} (hy : ContDiff ℝ ∞ y) (L : X →L[ℝ] Y) :
    mixed (L ∘ y) = L (mixed y) := by
  rw [mixed, L.iteratedFDeriv_comp_left hy.contDiffAt (by decide)]
  rfl

private lemma mixedSub {f g : V 2 → ℂ} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) :
    mixed (f-g) = mixed f - mixed g := by
  rw [mixed, iteratedFDeriv_sub_apply (cdAt hf) (cdAt hg)]
  rfl

private lemma Flat.mixed_le {f : V 2 → ℂ} (h : Flat 2 f A) : ‖mixed f‖ ≤ A := by
  refine ((iteratedFDeriv ℝ 2 f 0).le_opNorm _).trans ?_
  simpa only [Pi.norm_single, norm_one, Finset.prod_const_one, mul_one] using
    jnorm_le_iff.mp (h.bound 0) 2 le_rfl

variable {f g : Strip} {K : Cross}

lemma eyeAt_sub (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) (t : ℝ) :
    eyeAt (f-g) t = eyeAt f t - eyeAt g t :=
  mixedSub (cd_slice hf t) (cd_slice hg t)

lemma eyeAt_add (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) (t : ℝ) :
    eyeAt (f+g) t = eyeAt f t + eyeAt g t := by
  rw [← sub_eq_iff_eq_add, ← eyeAt_sub (show ContDiff ℝ ∞ (f+g) from hf.add hg) hg,
    add_sub_cancel_right]

lemma eyeAt_smul (hf : ContDiff ℝ ∞ f) (c : ℂ) (t : ℝ) :
    eyeAt (c • f) t = c * eyeAt f t :=
  mixed_clm (cd_slice hf t) (ContinuousLinearMap.lsmul ℝ ℂ c)

lemma eyeAt_zero (t : ℝ) : eyeAt 0 t = 0 := by
  simpa only [zero_smul, zero_mul] using eyeAt_smul (f := 0) contDiff_const 0 t

lemma cd_eyeAt (hf : ContDiff ℝ ∞ f) : ContDiff ℝ ∞ (eyeAt f) :=
  cdMixed hf

lemma eye_sum {F : I → Strip} {s : Finset I} (h : ∀ i ∈ s, ContDiff ℝ ∞ (F i)) :
    eye (∑ i ∈ s, F i) = ∑ i ∈ s, eye (F i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty, eye, eyeAt_zero]
  | @insert i s hi ih =>
    have hs : ∀ j ∈ s, ContDiff ℝ ∞ (F j) := fun j hj => h j (Finset.mem_insert_of_mem hj)
    rw [Finset.sum_insert hi, Finset.sum_insert hi, ← ih hs, Finset.sum_fn]
    exact eyeAt_add (h i (Finset.mem_insert_self ..)) (ContDiff.sum hs) 0

lemma Soft.eyeAt_le (h : Soft f A) (t : ℝ) : ‖eyeAt f t‖ ≤ A :=
  ((h.slice t).down (by decide)).mixed_le

lemma Flat.eyeAt_lip (h : Flat 3 f A) (t : ℝ) :
    ‖eyeAt f t - eye f‖ ≤ A * |t| := by
  have h₁ : Flat 1 (eyeAt f) (1 * A) :=
    functional (k := 2) mixed mixedSub (fun {_} h => cdMixed h)
      (fun {_ _} h => h.mixed_le.trans (one_mul _).ge) h
  simpa only [sub_zero, one_mul, Real.norm_eq_abs, eye] using h₁.lip t 0

lemma cd_listen (h : ContDiff ℝ ∞ K) : ContDiff ℝ ∞ (listen K) :=
  cdMixed (h.comp (contDiff_fst.prodMk (contDiff_const.prodMk contDiff_snd)))

lemma Flat.listen' (h : Flat (3 + k) K A) : Flat k (listen K) A := by
  rw [← one_mul A]
  exact functional eye (fun hf hg => eyeAt_sub hf hg 0) cd_listen
    (fun {_ _} h => (h.soft.eyeAt_le 0).trans (one_mul _).ge) h

lemma Regular.heard (h : Regular K A) : Flat 3 (listen K) A :=
  Flat.listen' h.flat

lemma SmoothB.heard (h : SmoothB K) : SmoothB (listen K) := by
  refine smoothB_iff.mpr fun k => ?_
  obtain ⟨_, h⟩ := h.flat (3+k)
  exact ⟨_, h.listen'⟩

end

/-! ## Pairing with a strip density -/

section
variable [MeasurableSpace Y] [OpensMeasurableSpace Y] {μ : Measure Y}
  [IsFiniteMeasureOnCompacts μ] {Q : Set Y}

lemma cd_block {f : X → Y → ℂ}
    (hf : ContDiff ℝ ∞ (Function.uncurry f)) (hQ : IsCompact Q) :
    ContDiff ℝ ∞ (fun x => ∫ y in Q, f x y ∂μ) :=
  contDiff_iff_contDiffAt.mpr fun _ =>
    contDiffAt_setIntegral_compact hQ (fun _ _ => hf.contDiffAt) (by decide)

lemma cd_integral {f : X → Y → ℂ}
    (hf : ContDiff ℝ ∞ (Function.uncurry f))
    (hQ : IsCompact Q) (h : ∀ x y, y ∉ Q → f x y = 0) :
    ContDiff ℝ ∞ (fun x => ∫ y, f x y ∂μ) := by
  have eq : ∀ x, ∫ y in Q, f x y ∂μ = ∫ y, f x y ∂μ :=
    fun x => setIntegral_eq_integral_of_forall_compl_eq_zero (h x)
  simp_rw [← eq]
  exact cd_block hf hQ

omit [NormedSpace ℝ X] [NormedSpace ℝ Y] in
lemma int_cpt {f : Y → X} (hf : Continuous f)
    (hQ : IsCompact Q) (h : ∀ y, y ∉ Q → f y = 0) : Integrable f μ :=
  hf.integrable_of_hasCompactSupport
    (.of_support_subset_isCompact hQ fun y hy => not_not.mp fun hn => hy (h y hn))

end

def disk : Set (V 2) := Metric.closedBall 0 1

lemma disk_compact : IsCompact disk := isCompact_closedBall ..

structure Source (Z : Strip) (d : ℝ) : Prop where
  cd : ContDiff ℝ ∞ Z
  disk_out (t : ℝ) (w : V 2) : w ∉ disk → Z (t, w) = 0
  time_out (t : ℝ) (w : V 2) : t ∉ Icc (-d) d → Z (t, w) = 0

def chord (K Z : Strip) (t : ℝ) : ℂ := ∫ w, K (t, w) * Z (t, w)

section
variable {Z Z' K K' : Strip} {d : ℝ}

namespace Source
variable (h : Source Z d)
include h

lemma int_in (hK : ContDiff ℝ ∞ K) (t : ℝ) :
    Integrable (fun w => K (t, w) * Z (t, w)) :=
  int_cpt ((cd_slice hK t).mul (cd_slice h.cd t)).continuous disk_compact
    fun _ hw => mul_eq_zero_of_right _ (h.disk_out t _ hw)

lemma chord_out (K : Strip) (t : ℝ) (ht : t ∉ Icc (-d) d) : chord K Z t = 0 := by
  simp only [chord, fun w => h.time_out t w ht, mul_zero, integral_zero]

lemma chord_disk (K : Strip) (t : ℝ) :
    chord K Z t = ∫ w in disk, K (t, w) * Z (t, w) :=
  (setIntegral_eq_integral_of_forall_compl_eq_zero fun w hw =>
    mul_eq_zero_of_right _ (h.disk_out t w hw)).symm

lemma int_out (hK : ContDiff ℝ ∞ K) : Integrable (chord K Z) := by
  have cd : ContDiff ℝ ∞ (chord K Z) :=
    cd_integral (hK.mul h.cd) disk_compact fun t _ hw =>
      mul_eq_zero_of_right _ (h.disk_out t _ hw)
  exact int_cpt cd.continuous isCompact_Icc (h.chord_out K)

lemma cd_chord {S : Cross} (hS : ContDiff ℝ ∞ S) :
    ContDiff ℝ ∞ (fun l : Desk × ℝ => chord (fun p => S (l.1, p)) Z l.2) :=
  cd_integral ((hS.comp (contDiff_fst.fst.prodMk (contDiff_fst.snd.prodMk contDiff_snd))).mul
    (h.cd.comp (contDiff_fst.snd.prodMk contDiff_snd))) disk_compact
    fun l _ hw => mul_eq_zero_of_right _ (h.disk_out l.2 _ hw)

lemma cd_pushOn {S : Cross} (hS : ContDiff ℝ ∞ S) (T : Set ℝ) :
    ContDiff ℝ ∞ (fun l => pushOn T (fun p => S (l, p)) Z) :=
  cd_integral (h.cd_chord hS) isCompact_Icc fun l => h.chord_out (fun p => S (l, p))

lemma pushOn_sub_left (hK : ContDiff ℝ ∞ K) (hK' : ContDiff ℝ ∞ K') (T : Set ℝ) :
    pushOn T (K-K') Z = pushOn T K Z - pushOn T K' Z := by
  simp_rw [pushOn, Pi.sub_apply, sub_mul,
    fun t => integral_sub (h.int_in hK t) (h.int_in hK' t)]
  exact integral_sub (h.int_out hK).restrict (h.int_out hK').restrict

lemma pushOn_add (h' : Source Z' d) (hK : ContDiff ℝ ∞ K) (T : Set ℝ) :
    pushOn T K (Z+Z') = pushOn T K Z + pushOn T K Z' := by
  simp_rw [pushOn, Pi.add_apply, mul_add,
    fun t => integral_add (h.int_in hK t) (h'.int_in hK t)]
  exact integral_add (h.int_out hK).restrict (h'.int_out hK).restrict

end Source

lemma pushOn_smul (T : Set ℝ) (K Z : Strip) (c : ℂ) :
    pushOn T K (c • Z) = c * pushOn T K Z := by
  simp_rw [pushOn, Pi.smul_apply, smul_eq_mul, mul_left_comm _ c, integral_const_mul]

end

/-! ## Emission is linear and slice-local -/

private abbrev re (f : Strip) : Desk → ℝ := fun p => (f p).re
private abbrev im (f : Strip) : Desk → ℝ := fun p => (f p).im

variable {y z K : Strip} {u : Jack} {M ε : ℝ}

private lemma cdr (dy : ContDiff ℝ ∞ y) : ContDiff ℝ ∞ (re y) :=
  Complex.reCLM.contDiff.comp dy

private lemma cdi (dy : ContDiff ℝ ∞ y) : ContDiff ℝ ∞ (im y) :=
  Complex.imCLM.contDiff.comp dy

namespace Jack

private abbrev pre (u : Jack) (f : Desk → ℝ) : Desk → ℝ := fun p => f (u.δ * p.1, p.2)

private lemma cdp (u : Jack) {f : Desk → ℝ} (df : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (u.pre f) :=
  df.comp ((contDiff_const.mul contDiff_fst).prodMk contDiff_snd)

namespace Ready
variable (h : u.Ready M ε)
include h

section
variable {f g : Desk → ℝ}

private lemma cd_real (df : ContDiff ℝ ∞ f) : ContDiff ℝ ∞ (u.emitReal f) :=
  (((h.nice.cd (u.cdp df)).const_smul (u.h ^ 4)).comp
    ((contDiff_fst.div_const u.δ).prodMk contDiff_snd)).div_const u.δ

private lemma add_real (df : ContDiff ℝ ∞ f) (dg : ContDiff ℝ ∞ g) :
    u.emitReal (f+g) = u.emitReal f + u.emitReal g := by
  funext p
  unfold emitReal scaled
  rw [show (fun p => (f+g) (u.δ * p.1, p.2)) = u.pre f + u.pre g from rfl,
    h.nice.add (u.cdp df) (u.cdp dg), smul_add, Pi.add_apply, add_div]
  rfl

private lemma smul_real (df : ContDiff ℝ ∞ f) (c : ℝ) :
    u.emitReal (c • f) = c • u.emitReal f := by
  funext p
  unfold emitReal scaled
  rw [show (fun p => (c • f) (u.δ * p.1, p.2)) = c • u.pre f from rfl,
    h.nice.smul (u.cdp df), smul_comm _ c, Pi.smul_apply, smul_eq_mul, mul_div_assoc]
  rfl

private lemma slice_real (df : ContDiff ℝ ∞ f) (dg : ContDiff ℝ ∞ g)
    (t : ℝ) (e : ∀ w, ‖w‖ ≤ u.r → f (t, w) = g (t, w)) (w : V 2) :
    u.emitReal f (t, w) = u.emitReal g (t, w) := by
  change u.h ^ 4 * u.L (u.pre f) (t/u.δ, w) / _ = _
  rw [h.nice.slice (u.cdp df) (u.cdp dg)]
  · rfl
  · simpa only [pre, mul_div_cancel₀ _ h.pos.ne'] using e

end

lemma source (dy : ContDiff ℝ ∞ y) : Source (u.emit y) u.δ := by
  refine ⟨?_, ?_, ?_⟩
  · unfold emit
    simp_rw [Complex.mk_eq_add_mul_I]
    exact (Complex.ofRealCLM.contDiff.comp (h.cd_real (cdr dy))).add
      ((Complex.ofRealCLM.contDiff.comp (h.cd_real (cdi dy))).mul contDiff_const)
  · intro t w hw
    by_contra hn
    exact hw (mem_closedBall_zero_iff.mpr ((h.support dy hn).2.trans h.radius))
  · intro t w ht
    by_contra hn
    exact ht (abs_le.mp (h.support dy hn).1)

lemma slice (dy : ContDiff ℝ ∞ y) (dz : ContDiff ℝ ∞ z)
    (t : ℝ) (e : ∀ w, ‖w‖ ≤ u.r → y (t, w) = z (t, w)) (w : V 2) :
    u.emit y (t, w) = u.emit z (t, w) :=
  Complex.ext
    (h.slice_real (cdr dy) (cdr dz) t (fun p hp => congrArg _ (e p hp)) w)
    (h.slice_real (cdi dy) (cdi dz) t (fun p hp => congrArg _ (e p hp)) w)

lemma emit_add (dy : ContDiff ℝ ∞ y) (dz : ContDiff ℝ ∞ z) :
    u.emit (y+z) = u.emit y + u.emit z :=
  funext fun p => Complex.ext
    (congrFun (h.add_real (cdr dy) (cdr dz)) p)
    (congrFun (h.add_real (cdi dy) (cdi dz)) p)

lemma emit_smul (dy : ContDiff ℝ ∞ y) (c : ℂ) : u.emit (c • y) = c • u.emit y := by
  have lin (a b : ℝ) :
      u.emitReal (a • re y + b • im y) = a • u.emitReal (re y) + b • u.emitReal (im y) := by
    rw [h.add_real, h.smul_real (cdr dy), h.smul_real (cdi dy)]
    · exact (cdr dy).const_smul a
    · exact (cdi dy).const_smul b
  have r (z : Strip) : re (c • z) = c.re • re z + (-c.im) • im z := by
    funext p
    change (c * z p).re = _ + (-c.im) * _
    rw [Complex.mul_re, neg_mul, sub_eq_add_neg]
    rfl
  have i (z : Strip) : im (c • z) = c.im • re z + c.re • im z := by
    funext p
    change (c * z p).im = _
    rw [Complex.mul_im, add_comm]
    rfl
  have er : re (u.emit (c • y)) = re (c • u.emit y) := by
    change u.emitReal (re _) = _
    rw [r, r, lin]
    rfl
  have ei : im (u.emit (c • y)) = im (c • u.emit y) := by
    change u.emitReal (im _) = _
    rw [i, i, lin]
    rfl
  exact funext fun p => Complex.ext (congrFun er p) (congrFun ei p)

lemma emit_zero : u.emit 0 = 0 := by
  simpa only [zero_smul] using h.emit_smul (y := 0) contDiff_const 0

end Ready

/-! ## Duty averages -/

section
variable (u : Jack)

def weight (t : ℝ) : ℝ := u.c (t/u.δ) / u.δ

def avgOn (T : Set ℝ) (y : Strip) : ℂ :=
  ∫ t in T, u.weight t • eyeAt y t

def avg (y : Strip) : ℂ := u.avgOn univ y

def Peak (y : Strip) (B : ℝ) : Prop :=
  ∀ t, |t| ≤ u.δ → ‖eyeAt y t‖ ≤ B

lemma peak_soft (hy : Soft y B) : u.Peak y B := fun t _ => hy.eyeAt_le t

lemma avgOn_smul (T : Set ℝ) (dy : ContDiff ℝ ∞ y) (c : ℂ) :
    u.avgOn T (c • y) = c * u.avgOn T y := by
  simp_rw [avgOn, eyeAt_smul dy, Complex.real_smul,
    mul_left_comm _ c, integral_const_mul]

end

private lemma bound_restrict {F : ℝ → ℂ} {G : ℝ → ℝ} (T : Set ℝ)
    (hi : Integrable G) (h : ∀ t, ‖F t‖ ≤ G t) :
    ‖∫ t in T, F t‖ ≤ ∫ t, G t :=
  (norm_integral_le_of_norm_le hi.restrict (Filter.Eventually.of_forall h)).trans
    (setIntegral_le_integral hi (Filter.Eventually.of_forall fun t =>
      (norm_nonneg _).trans (h t)))

namespace Ready
variable (h : u.Ready M ε)
include h

lemma eps : 0 < ε := h.pos.trans_le h.width

lemma peak_nn (hp : u.Peak y B) : 0 ≤ B :=
  (norm_nonneg _).trans (hp 0 (abs_zero.le.trans h.pos.le))

lemma peak_max (dy : ContDiff ℝ ∞ y) : ∃ t, |t| ≤ u.δ ∧ u.Peak y ‖eyeAt y t‖ := by
  obtain ⟨t, ht, hmax⟩ := isCompact_Icc.exists_isMaxOn
    ⟨0, neg_nonpos.mpr h.pos.le, h.pos.le⟩ (cd_eyeAt dy).continuous.norm.continuousOn
  exact ⟨t, abs_le.mpr ht, fun _ hs => hmax (abs_le.mp hs)⟩

private lemma weight_nn (t : ℝ) : 0 ≤ u.weight t := div_nonneg (h.clock.nonneg _) h.pos.le

private lemma weight_int : ∫ t, u.weight t = 1 := by
  simp only [weight, integral_div, Measure.integral_comp_div, h.clock.integral, smul_eq_mul,
    mul_one, abs_of_pos h.pos, div_self h.pos.ne']

private lemma weight_out (t : ℝ) (ht : t ∉ Icc (-u.δ) u.δ) : u.weight t = 0 := by
  by_contra hn
  rw [weight, div_eq_mul_inv] at hn
  have hb := abs_le.mpr (h.clock.support (left_ne_zero_of_mul hn))
  rw [abs_div, abs_of_pos h.pos, div_le_iff₀ h.pos, one_mul] at hb
  exact ht (abs_le.mp hb)

private lemma cw : Continuous u.weight :=
  (h.clock.cd.continuous.comp (continuous_id.div_const u.δ)).div_const u.δ

private lemma iw : Integrable u.weight := int_cpt h.cw isCompact_Icc h.weight_out

private lemma ia (dy : ContDiff ℝ ∞ y) :
    Integrable (fun t => u.weight t • eyeAt y t) :=
  int_cpt (h.cw.smul (cd_eyeAt dy).continuous) isCompact_Icc
    fun t ht => by rw [h.weight_out t ht, zero_smul]

private lemma weight_est {F : ℝ → ℂ} (T : Set ℝ) (hp : ∀ t, |t| ≤ u.δ → ‖F t‖ ≤ B) :
    ‖∫ t in T, u.weight t • F t‖ ≤ B := by
  refine (bound_restrict T (h.iw.mul_const B) ?_).trans ?_
  · intro t
    rw [norm_smul, Real.norm_of_nonneg (h.weight_nn _)]
    by_cases ht : t ∈ Icc (-u.δ) u.δ
    · exact mul_le_mul_of_nonneg_left (hp t (abs_le.mpr ht)) (h.weight_nn _)
    · rw [h.weight_out t ht, zero_mul, zero_mul]
  · rw [integral_mul_const, h.weight_int, one_mul]

lemma avgOn_le (T : Set ℝ) (hp : u.Peak y B) : ‖u.avgOn T y‖ ≤ B :=
  h.weight_est T hp

lemma avg_sub_le (dy : ContDiff ℝ ∞ y) {c : ℂ}
    (hc : ∀ t, |t| ≤ u.δ → ‖eyeAt y t - c‖ ≤ B) : ‖u.avg y - c‖ ≤ B := by
  have ha := h.weight_est univ (F := fun t => eyeAt y t - c) hc
  simp_rw [setIntegral_univ, smul_sub, integral_sub (h.ia dy) (h.iw.smul_const c),
    integral_smul_const, h.weight_int, one_smul] at ha
  rwa [avg, avgOn, setIntegral_univ]

lemma avgOn_add (T : Set ℝ) (dy : ContDiff ℝ ∞ y) (dz : ContDiff ℝ ∞ z) :
    u.avgOn T (y+z) = u.avgOn T y + u.avgOn T z := by
  simp_rw [avgOn, eyeAt_add dy dz, smul_add]
  exact integral_add (h.ia dy).restrict (h.ia dz).restrict

end Ready

/-! ## Weak emission bound -/

namespace Ready

open Complex (reCLM imCLM)

private def Channel (R : ℂ →L[ℝ] ℝ) : Prop := R = reCLM ∨ R = imCLM

private lemma channel_norm {R} (h : Channel R) : ‖R‖ ≤ 1 := by
  refine R.opNorm_le_bound zero_le_one fun z => ?_
  rw [Real.norm_eq_abs, one_mul]
  rcases h with rfl|rfl
  · exact Complex.abs_re_le_norm z
  · exact Complex.abs_im_le_norm z

private lemma combine {f g : V 2 → ℂ} {x y : ℂ} {C : ℝ}
    (hi : Integrable fun w => f w * g w)
    (hp : ∀ R S : ℂ →L[ℝ] ℝ, Integrable fun w => R (f w) * S (g w))
    (hb : ∀ {R S}, Channel R → Channel S →
      |(∫ w, R (f w) * S (g w)) - R x * S y| ≤ C) :
    ‖(∫ w, f w * g w) - x*y‖ ≤ 4*C := by
  have hr : Channel reCLM := Or.inl rfl
  have hj : Channel imCLM := Or.inr rfl
  rw [show 4*C = (C+C)+(C+C) by ring]
  refine (Complex.norm_le_abs_re_add_abs_im _).trans (add_le_add ?_ ?_)
  · have eq : (∫ w, f w * g w).re =
        (∫ w, reCLM (f w) * reCLM (g w)) - (∫ w, imCLM (f w) * imCLM (g w)) := by
      rw [← integral_sub (hp _ _) (hp _ _)]
      simpa only [RCLike.re_to_complex, Complex.mul_re] using! (integral_re hi).symm
    rw [Complex.sub_re, eq, Complex.mul_re, sub_sub_sub_comm]
    exact (abs_sub ..).trans (add_le_add (hb hr hr) (hb hj hj))
  · have eq : (∫ w, f w * g w).im =
        (∫ w, reCLM (f w) * imCLM (g w)) + (∫ w, imCLM (f w) * reCLM (g w)) := by
      rw [← integral_add (hp _ _) (hp _ _)]
      simpa only [RCLike.im_to_complex, Complex.mul_im] using! (integral_im hi).symm
    rw [Complex.sub_im, eq, Complex.mul_im, add_sub_add_comm]
    exact (abs_add_le ..).trans (add_le_add (hb hr hj) (hb hj hr))

variable (h : u.Ready M ε)
include h

private lemma chord_err (hy : Soft y 1) (hk : Soft K 1) (t : ℝ) :
    ‖chord K (u.emit y) t - eyeAt K t * ((u.g * u.weight t) • eyeAt y t)‖ ≤
      4 * (ε / u.δ) := by
  have s := h.source hy.cd
  have dy := cd_slice hy.cd t
  have dk := cd_slice hk.cd t
  refine combine (s.int_in hk.cd t) (fun R S => ?_) ?_
  · refine int_cpt ((R.contDiff.comp dk).mul (S.contDiff.comp
      (cd_slice s.cd t))).continuous disk_compact fun w hw => ?_
    rw [s.disk_out t w hw, map_zero, mul_zero]
  intro R S hR hS
  let v := u.pre (S ∘ y)
  let f := R ∘ (fun w => K (t, w))
  have ev : (fun w => v (t/u.δ, w)) = S ∘ (fun w => y (t, w)) := by
    simp only [v, pre, mul_div_cancel₀ _ h.pos.ne']
    rfl
  have bv : ∀ w, jnorm 3 (fun p => v (t/u.δ, p)) w ≤ 1 := by
    rw [ev]
    exact fun w => (jnorm_clm_comp_of_le_one S (cdAt dy) (channel_norm hS)).trans (hy.low t w)
  have est := h.test (t/u.δ) v f (u.cdp (S.contDiff.comp hy.cd)) (R.contDiff.comp dk) bv
    (fun w => (jnorm_clm_comp_of_le_one R (cdAt dk) (channel_norm hR)).trans (hk.low t w))
  rw [ev, mixed_clm dy, mixed_clm dk] at est
  have ev' (w) : R (K (t, w)) * S (u.emit y (t, w)) =
      u.scaled v (t/u.δ, w) * f w / u.δ := by
    rw [mul_comm, mul_div_right_comm]
    rcases hS with rfl|rfl <;> rfl
  simp_rw [ev', integral_div, map_smul, smul_eq_mul]
  rw [mul_comm (R _), weight, ← mul_div_assoc, div_mul_eq_mul_div, div_mul_eq_mul_div,
    ← sub_div, abs_div, abs_of_pos h.pos]
  exact div_le_div_of_nonneg_right est h.pos.le

end Ready

def err (u : Jack) (T : Set ℝ) (y K : Strip) : ℂ :=
  pushOn T K (u.emit y) - eye K * (u.g * u.avgOn T y)

namespace Ready
variable (h : u.Ready M ε)
include h

private lemma err_unit (T : Set ℝ) (hy : Soft y 1) (hk : Flat 3 K 1) :
    ‖u.err T y K‖ ≤ (8+|u.g|)*ε := by
  have s := h.source hy.cd
  have hd := h.pos
  let box := (Icc (-u.δ) u.δ).indicator (fun _ => 4*(ε/u.δ))
  have ib : Integrable box :=
    (integrable_indicator_iff measurableSet_Icc).mpr continuous_const.integrableOn_Icc
  change ‖(∫ t in T, chord K (u.emit y) t) - _ * (_ * u.avgOn T y)‖ ≤ _
  rw [avgOn, ← integral_const_mul, ← integral_const_mul, ← integral_sub
    (s.int_out hk.cd).restrict (((h.ia hy.cd).const_mul _).const_mul _).restrict]
  refine (bound_restrict T (ib.add (h.iw.const_mul (ε * |u.g|))) ?_).trans ?_
  · intro t
    rw [Pi.add_apply]
    dsimp only [box]
    by_cases ht : t ∈ Icc (-u.δ) u.δ
    · rw [indicator_of_mem ht, ← Complex.real_smul, smul_smul]
      refine (norm_sub_le_norm_sub_add_norm_sub ..).trans
        (add_le_add (h.chord_err hy hk.soft t) ?_)
      rw [← sub_mul, norm_mul, norm_smul, Real.norm_eq_abs, abs_mul,
        abs_of_nonneg (h.weight_nn _)]
      have hw := h.weight_nn t
      have b := hk.eyeAt_lip t
      rw [one_mul] at b
      calc
        _ ≤ ε * (|u.g| * u.weight t * 1) := by
          have he := b.trans ((abs_le.mpr ht).trans h.width)
          have := h.eps
          gcongr
          exact hy.eyeAt_le t
        _ = _ := by ring
    · rw [indicator_of_notMem ht, s.chord_out K t ht, h.weight_out t ht]
      simp
  · rw [integral_add' ib (h.iw.const_mul _), integral_const_mul, h.weight_int]
    unfold box
    rw [integral_indicator measurableSet_Icc, setIntegral_const, Real.volume_real_Icc,
      sub_neg_eq_add, max_eq_left (by positivity), smul_eq_mul]
    apply le_of_eq
    field_simp
    ring

lemma err_smul (T : Set ℝ) (dy : ContDiff ℝ ∞ y) (c : ℂ) (K : Strip) :
    u.err T (c • y) K = c * u.err T y K := by
  rw [err, err, h.emit_smul dy, pushOn_smul, u.avgOn_smul T dy]
  ring

lemma err_add (T : Set ℝ) (dy : ContDiff ℝ ∞ y) (dz : ContDiff ℝ ∞ z)
    (dk : ContDiff ℝ ∞ K) : u.err T (y+z) K = u.err T y K + u.err T z K := by
  rw [err, err, err, h.emit_add dy dz, (h.source dy).pushOn_add (h.source dz) dk,
    h.avgOn_add T dy dz, mul_add, mul_add, add_sub_add_comm]

omit h in
private lemma err_smul_right (T : Set ℝ) (dk : ContDiff ℝ ∞ K) (c : ℂ) :
    u.err T y (c • K) = c * u.err T y K := by
  rw [err, err, eye, eyeAt_smul dk, mul_assoc, mul_sub]
  simp only [pushOn, Pi.smul_apply, smul_eq_mul, mul_assoc, integral_const_mul, eye]

omit h in
private lemma rescale {F : Strip → ℝ → Prop} (nn : 0 ≤ A) (hy : F y A)
    (zero : F 0 1) (vanish : F y 0 → y = 0)
    (smul : ∀ c : ℂ, F y A → F (c • y) (‖c‖*A)) :
    ∃ z, F z 1 ∧ y = (A : ℂ) • z := by
  rcases nn.eq_or_lt with rfl|hp
  · exact ⟨0, zero, (vanish hy).trans (smul_zero ..).symm⟩
  · have hn : (A : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hp.ne'
    refine ⟨_, ?_, (smul_inv_smul₀ hn y).symm⟩
    simpa only [norm_inv, Complex.norm_real, Real.norm_of_nonneg nn, inv_mul_cancel₀ hp.ne']
      using smul (A : ℂ)⁻¹ hy

lemma err_le (T : Set ℝ) (hy : Soft y A) (hk : Flat 3 K B) :
    ‖u.err T y K‖ ≤ (8+|u.g|)*ε*A*B := by
  obtain ⟨z, hz, ey⟩ := rescale hy.nn hy (Soft.zero.mono zero_le_one)
    Soft.vanishes fun c h => h.smul c
  obtain ⟨v, hv, ek⟩ := rescale hk.nn hk (Flat.zero.mono zero_le_one)
    (fun H => H.soft.vanishes) fun c h => h.smul c
  rw [ey, ek, h.err_smul T hz.cd, err_smul_right T hv.cd, norm_mul, norm_mul,
    Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg hy.nn,
    Real.norm_of_nonneg hk.nn, ← mul_assoc]
  exact (mul_le_mul_of_nonneg_left (h.err_unit T hz hv) (mul_nonneg hy.nn hk.nn)).trans
    (le_of_eq (by ring))

end Ready

/-! ## Weak bound lifted to fixed-cutoff bounds -/

section
variable (u : Jack)

def part (T : Set ℝ) (S : Cross) (y : Strip) : Strip :=
  fun l => pushOn T (fun p => S (l, p)) (u.emit y)

def blur (T : Set ℝ) (S : Cross) (y : Strip) : Strip :=
  fun l => u.err T y (fun p => S (l, p))

def echo (y : Strip) : Strip := early u.S (u.emit y)

lemma part_eq (T : Set ℝ) (S : Cross) (y : Strip) :
    u.part T S y = (u.g * u.avgOn T y) • listen S + u.blur T S y := by
  funext l
  rw [Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_comm, blur, err]
  exact (add_sub_cancel ..).symm

lemma sent_eq (S : Cross) (y : Strip) :
    sent S (u.emit y) = (u.g * u.avg y) • listen S + u.blur univ S y :=
  u.part_eq univ S y

lemma blur_zero_K (T : Set ℝ) (y : Strip) : u.blur T 0 y = 0 := by
  funext l
  change pushOn T 0 _ - eyeAt 0 0 * _ = 0
  simp only [eyeAt_zero, zero_mul, sub_zero, pushOn, Pi.zero_apply, integral_zero]

end

namespace Ready
variable {S : Cross} {P : ℝ}
variable (h : u.Ready M ε)
include h

lemma blur_add (T : Set ℝ) (dy : ContDiff ℝ ∞ y) (dz : ContDiff ℝ ∞ z)
    (d : ContDiff ℝ ∞ S) :
    u.blur T S (y+z) = u.blur T S y + u.blur T S z :=
  funext fun l => h.err_add T dy dz (cd_slice d l)

lemma blur_smul (T : Set ℝ) (S : Cross) (dy : ContDiff ℝ ∞ y) (c : ℂ) :
    u.blur T S (c • y) = c • u.blur T S y :=
  funext fun _ => h.err_smul T dy c _

lemma cd_blur (T : Set ℝ) (dy : ContDiff ℝ ∞ y) (d : ContDiff ℝ ∞ S) :
    ContDiff ℝ ∞ (u.blur T S y) :=
  ((h.source dy).cd_pushOn d T).sub ((cd_listen d).mul contDiff_const)

lemma flat_blur (T : Set ℝ) (hy : Soft y A) (hs : Flat (3+k) S B) :
    Flat k (u.blur T S y) ((8+|u.g|)*ε*A*B) := by
  refine functional (u.err T y) ?_ (fun d => h.cd_blur T hy.cd d) (h.err_le T hy) hs
  intro f g df dg
  unfold err eye
  rw [(h.source hy.cd).pushOn_sub_left df dg T, eyeAt_sub df dg, sub_mul,
    sub_sub_sub_comm]

lemma flat_part (T : Set ℝ) (hy : Soft y A) (hs : Flat (3+k) S B) (hp : u.Peak y P) :
    Flat k (u.part T S y) (|u.g| * P*B + (8+|u.g|)*ε*A*B) := by
  rw [part_eq]
  refine Flat.add ((hs.listen'.smul _).mono ?_) (h.flat_blur T hy hs)
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (h.avgOn_le T hp) (abs_nonneg _)) hs.nn

end Ready
end Jack

/-! ## Self interaction and reduced bounds

The variable cutoff costs nothing for angular derivatives.
-/

def D (M : ℝ) : ℝ := (8+M)*M + M*M

lemma D_nonneg (hM : 0 ≤ M) : 0 ≤ D M := by unfold D; positivity

namespace Jack.Ready
variable {P : ℝ}
variable (h : u.Ready M ε)
include h

lemma nn : 0 ≤ M := (abs_nonneg _).trans h.gain

private lemma absorb (hA : 0 ≤ A) :
    (8+|u.g|)*ε*A*M ≤ D M*ε*A := by
  have := h.eps
  have := h.nn
  unfold D
  rw [mul_right_comm _ A, mul_right_comm _ ε]
  gcongr
  exact (mul_le_mul_of_nonneg_right (add_le_add le_rfl h.gain) h.nn).trans
    (le_add_of_nonneg_right (mul_nonneg h.nn h.nn))

lemma err_bound (hy : Soft y A) (hk : Regular K M) :
    ‖push K (u.emit y) - eye K * (u.g * u.avg y)‖ ≤ D M*ε*A :=
  (h.err_le univ hy (hk.flat.down (by decide))).trans (h.absorb hy.nn)

lemma blur_bound {S : Cross} (hy : Soft y A) (hs : Regular S M) :
    Flat 3 (u.blur univ S y) (D M*ε*A) :=
  (h.flat_blur univ hy hs.flat).mono (h.absorb hy.nn)

lemma low_echo (hy : Soft y A) (hp : u.Peak y P) :
    Low (u.echo y) (M^2*P + D M*ε*A) := by
  intro t
  refine (((h.flat_part (k := 3) (Iio t) hy h.regular.flat hp).slice t).mono
    (add_le_add ?_ (h.absorb hy.nn))).bound
  rw [sq, mul_right_comm _ P]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h.gain h.nn) (h.peak_nn hp)

lemma peak_echo (hy : Soft y A) (hp : u.Peak y P) :
    u.Peak (u.echo y) (‖u.bias‖ * P + D M*ε*A) := by
  intro t ht
  let x := u.avgOn (Iio t) y
  let L := listen u.S
  let f := u.blur (Iio t) u.S y
  have hL : Flat 3 L M := h.regular.heard
  have hf : Flat 3 f _ := h.flat_blur (Iio t) hy h.regular.flat
  have e : eyeAt (u.echo y) t = (u.g * x) * eyeAt L t + eyeAt f t := by
    have e : eyeAt (u.echo y) t = eyeAt (u.part (Iio t) u.S y) t :=
      congrArg mixed (show (fun w => u.echo y (t, w)) =
        (fun w => u.part (Iio t) u.S y (t, w)) from rfl)
    rw [e]
    rw [Jack.part_eq, eyeAt_add, eyeAt_smul hL.cd]
    · exact hL.cd.const_smul (u.g * x)
    · exact hf.cd
  rw [e, ← sub_add_cancel (eyeAt L t) (eye L), add_comm _ (eye L), mul_add,
    add_assoc, mul_right_comm _ x, mul_comm (u.g : ℂ) (eye L)]
  refine (norm_add_le ..).trans (add_le_add ?_ ((norm_add_le ..).trans ?_))
  · rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (h.avgOn_le _ hp) (norm_nonneg _)
  · rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs]
    have := h.nn
    have := h.eps
    have := hy.nn
    have b := (hL.eyeAt_lip t).trans (mul_le_mul_of_nonneg_left (ht.trans h.width) h.nn)
    have p : ‖x‖ ≤ A := h.avgOn_le _ (u.peak_soft hy)
    have g := h.gain
    calc
      _ ≤ M*A*(M*ε) + (8+|u.g|)*ε*A*M := by
        gcongr
        exact hf.soft.eyeAt_le t
      _ ≤ M*A*(M*ε) + (8+M)*ε*A*M := by gcongr
      _ = _ := by unfold D; ring

lemma echo_add (dy : ContDiff ℝ ∞ y) (dz : ContDiff ℝ ∞ z) :
    u.echo (y+z) = u.echo y + u.echo z := by
  unfold Jack.echo
  rw [h.emit_add dy dz]
  exact funext fun l => (h.source dy).pushOn_add (h.source dz) (cd_slice h.regular.cd l) _

lemma echo_smul (dy : ContDiff ℝ ∞ y) (c : ℂ) : u.echo (c • y) = c • u.echo y := by
  unfold Jack.echo
  rw [h.emit_smul dy]
  exact funext fun _ => pushOn_smul ..

private lemma emit_past_time (dy : ContDiff ℝ ∞ y) {t : ℝ}
    (hy : ∀ l ∈ duty u.δ u.r, l.1 ≤ t → y l = 0)
    (l : Desk) (hl : l.1 ≤ t) : u.emit y l = 0 := by
  by_contra hn
  have ht := (h.support dy hn).1
  have e : u.emit y l = u.emit 0 l :=
    h.slice dy contDiff_const l.1 (fun w hw => hy (l.1, w) ⟨ht, hw⟩ hl) l.2
  rw [h.emit_zero] at e
  exact hn e

lemma emit_past (dy : ContDiff ℝ ∞ y) {t : ℝ}
    (hy : ∀ l ∈ duty u.δ u.r, l.1 ≤ t → y l = 0) :
    ∀ l ∈ duty u.δ u.r, l.1 ≤ t → u.emit y l = 0 :=
  fun l _ => h.emit_past_time dy hy l

lemma echo_past (dy : ContDiff ℝ ∞ y) {t : ℝ}
    (hy : ∀ l ∈ duty u.δ u.r, l.1 ≤ t → y l = 0)
    (l : Desk) (hl : l.1 ≤ t) : u.echo y l = 0 := by
  refine (setIntegral_congr_fun measurableSet_Iio ?_).trans (integral_zero ..)
  intro s hs
  simp only [fun w => h.emit_past_time dy hy (s, w) ((mem_Iio.mp hs).le.trans hl),
    mul_zero, integral_zero]

end Jack.Ready

/-! ## Moving cutoff

When treating jets at time a, write echo as the fixed part at a plus a
short integral. Profiling vanishing by factors (t-a)^k, this short term
always gains one order, without estimating its coefficients.
-/

private lemma slide {f : ℝ → ℂ} (hi : Integrable f) (a b : ℝ) :
    (∫ t in Iio b, f t) - (∫ t in Iio a, f t) =
      (b-a) • ∫ s in Icc 0 1, f ((b-a)*s+a) := by
  rw [← integral_Iic_eq_integral_Iio, ← integral_Iic_eq_integral_Iio,
    intervalIntegral.integral_Iic_sub_Iic hi.integrableOn hi.integrableOn,
    integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one,
    intervalIntegral.smul_integral_comp_mul_add, mul_zero, zero_add, mul_one, sub_add_cancel]

def factor (a : ℝ) (k : ℕ) (y : Strip) : Strip :=
  fun l => ((l.1-a)^k) • y l

lemma factor_zero (a : ℝ) (y : Strip) : factor a 0 y = y := by
  funext l
  rw [factor, pow_zero, one_smul]

lemma cd_factor (dy : ContDiff ℝ ∞ y) (a : ℝ) (k : ℕ) :
    ContDiff ℝ ∞ (factor a k y) :=
  ((contDiff_fst.sub contDiff_const).pow k).smul dy

namespace Jack

def short (u : Jack) (a : ℝ) (y : Strip) : Strip :=
  u.echo y - u.part (Iio a) u.S y

/-- Slope coefficients in the short integral. -/
def slope (u : Jack) (a : ℝ) (k : ℕ) (y : Strip) : Strip :=
  fun l => ∫ s in Icc (0 : ℝ) 1, (s^k) •
    chord (fun p => u.S (l, p)) (u.emit y) ((l.1-a)*s+a)

lemma echo_eq (u : Jack) (a : ℝ) (y : Strip) :
    u.echo y = u.part (Iio a) u.S y + u.short a y :=
  (add_sub_cancel ..).symm

namespace Ready
variable (h : u.Ready M ε)
include h

lemma short_add (dy : ContDiff ℝ ∞ y) (dz : ContDiff ℝ ∞ z) (a : ℝ) :
    u.short a (y+z) = u.short a y + u.short a z := by
  have e : u.part (Iio a) u.S (y+z) =
      u.part (Iio a) u.S y + u.part (Iio a) u.S z := by
    unfold part
    rw [h.emit_add dy dz]
    exact funext fun l => (h.source dy).pushOn_add (h.source dz) (cd_slice h.regular.cd l) _
  rw [short, h.echo_add dy dz, e, add_sub_add_comm]
  rfl

lemma cd_slope (dy : ContDiff ℝ ∞ y) (a : ℝ) (k : ℕ) :
    ContDiff ℝ ∞ (u.slope a k y) :=
  cd_block ((contDiff_snd.pow k).smul (((h.source dy).cd_chord h.regular.cd).comp
    (contDiff_fst.prodMk (((contDiff_fst.fst.sub contDiff_const).mul contDiff_snd).add
      contDiff_const)))) isCompact_Icc

private lemma emit_factor (dy : ContDiff ℝ ∞ y) (a : ℝ) (k : ℕ) :
    u.emit (factor a k y) = factor a k (u.emit y) := by
  funext l
  let c : ℂ := Complex.ofReal ((l.1-a)^k)
  have e : u.emit (factor a k y) l = u.emit (c • y) l :=
    h.slice (cd_factor dy a k) (dy.const_smul c) l.1
      (fun _ _ => Complex.real_smul ..) l.2
  rw [e, h.emit_smul dy]
  exact (Complex.real_smul ..).symm

private lemma chord_factor (dy : ContDiff ℝ ∞ y) (a : ℝ) (k : ℕ) (K : Strip) (r s : ℝ) :
    chord K (u.emit (factor a k y)) (r*s+a) =
      (r^k) • (s^k) • chord K (u.emit y) (r*s+a) := by
  rw [h.emit_factor dy]
  simp only [chord, factor, add_sub_cancel_right, mul_smul_comm, integral_smul, mul_pow,
    smul_smul]

lemma short_factor (dy : ContDiff ℝ ∞ y) (a : ℝ) (k : ℕ) :
    u.short a (factor a k y) = factor a (k+1) (u.slope a k y) := by
  funext l
  have hi := (h.source (cd_factor dy a k)).int_out (cd_slice h.regular.cd l)
  refine (slide hi a l.1).trans ?_
  simp_rw [h.chord_factor dy]
  rw [integral_smul, smul_smul, ← pow_succ']
  rfl

lemma short_eq (dy : ContDiff ℝ ∞ y) (a : ℝ) :
    u.short a y = factor a 1 (u.slope a 0 y) :=
  by simpa only [factor_zero, Nat.reduceAdd] using h.short_factor dy a 0

lemma cd_echo (dy : ContDiff ℝ ∞ y) : ContDiff ℝ ∞ (u.echo y) := by
  rw [echo_eq u 0, h.short_eq dy]
  exact ((h.source dy).cd_pushOn h.regular.cd _).add (cd_factor (h.cd_slope dy _ _) _ _)

end Ready
end Jack

private lemma factor_jet (dy : ContDiff ℝ ∞ y) (l : Desk) (hj : j < k) :
    ‖iteratedFDeriv ℝ j (factor l.1 k y) l‖ = 0 := by
  induction k generalizing j with
  | zero => omega
  | succ k ih =>
    have e : factor l.1 (k+1) y = fun p => (p.1 - l.1) • factor l.1 k y p := by
      funext p
      rw [factor, pow_succ', mul_smul, factor]
    rw [e]
    refine le_antisymm ((norm_iteratedFDeriv_smul_le (contDiff_fst.sub contDiff_const)
      (cd_factor dy _ k) l (cast_lt j).le).trans ?_) (norm_nonneg _)
    refine le_of_eq (Finset.sum_eq_zero fun i hi => ?_)
    obtain rfl|hi' := i.eq_zero_or_pos
    · rw [norm_iteratedFDeriv_zero, sub_self, norm_zero, mul_zero, zero_mul]
    · rw [Finset.mem_range] at hi
      rw [ih (by omega), mul_zero]

lemma factor_bound (dy : ContDiff ℝ ∞ y) (dz : ContDiff ℝ ∞ z) (l : Desk) (k : ℕ) :
    jnorm k (y + factor l.1 (k+1) z) l ≤ jnorm k y l :=
  (jnorm_add (cdAt dy) (cdAt (cd_factor dz ..))).trans
    (add_le_of_nonpos_right (jnorm_le_iff.mpr fun _ hj =>
      (factor_jet dz l (Nat.lt_succ_of_le hj)).le))

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Port.Control.Loop
