module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.WJ.WaveJet
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManCoordsIterated
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Gate.Stress
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManRadius
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Gate.Quad
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManCoordsMatrix
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PDEPrincipalCalc
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.RealArith
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Gate.Energy
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Gate.Slice
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManCoordsTX
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManJNormBounds
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Commuted wave energy (Ch4.2, Ch5.2)

An ingredient for step and full logarithmic-time wave energy bounds with
derivative growth. We want an energy growth exponent *linear* in the order
of differentiation; at the same time we have derivative bounds on the
coefficients, losing a small power per derivative.

We finish with an integration on disks subject to outflow and a Sobolev
step from energy to pointwise bounds (see `Window.read`). Also provided:
the linear extension argument so that our exact unfiltered Green operator
can be well defined everywhere.

Here is a direct treatment of the requisite commutator estimate. Use all
words up to given length and possibly only spatial letters. The tree has a
weighted square norm, with weight h² per differentiation (very small even
compared to the per-derivative cost on the coefficients). Recurse on the
innermost differentiation:

* When it all falls on the solution, the induction bound fits the tree norm
  losslessly (this will be key).
* When it falls on a coefficient, we use a subsidiary product estimate,
  proved on a slightly larger tree budget. Normalization kills the purely
  temporal second derivative slot there, allowing us to use only spatial
  branches.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.Ch.Tree

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section

noncomputable section

open SmoothBranching.Extensions
open scoped Extensions.Matrix RealArith

open WJ _root_.Filter
open scoped _root_.ContDiff Topology Matrix Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise FastInstances.Normed

sb_fix_matrix

-- Instance shortcut as in FastInstances

namespace Fast
@[reducible] scoped instance (priority := 1001) : NormedSpace ℝ ℂ := by infer_instance
end Fast

open scoped Fast

local notation "T" => Fin 4
local notation "X" => V 4

variable {A : Finset T} {m n : ℕ} {h : ℝ} {z : X}

def snoc : T × List T ↪ List T where
  toFun p := p.2 ++ [p.1]
  inj' _ _ hp := Prod.ext (List.append_singleton_inj.mp hp).2 (List.append_singleton_inj.mp hp).1

def words (A : Finset T) : ℕ → Finset (List T)
  | 0 => {[]}
  | n + 1 => insert [] ((A ×ˢ words A n).map snoc)

set_option backward.isDefEq.respectTransparency.types false in
lemma mem_words {w : List T} :
    w ∈ words A m ↔ w.length ≤ m ∧ ∀ i ∈ w, i ∈ A := by
  induction m generalizing w with
  | zero => cases w <;> simp [words]
  | succ m ih =>
    rw [words, Finset.mem_insert, Finset.mem_map]
    induction w using List.reverseRecOn with
    | nil => simp
    | append_singleton l i _ =>
      simp [snoc, List.append_singleton_inj, ih, or_imp, forall_and]
      tauto

lemma nil_mem : [] ∈ words A m := mem_words.mpr ⟨Nat.zero_le _, by simp⟩

lemma words_mono (hm : m ≤ n) : words A m ⊆ words A n :=
  fun _ hw => mem_words.mpr ⟨(mem_words.mp hw).1.trans hm, (mem_words.mp hw).2⟩

section

variable {E : Type*} [NormedAddCommGroup E]

def sumsq (A : Finset T) (h : ℝ) (m : ℕ) (f : List T → E) :=
  ∑ w ∈ words A m, (h ^ w.length) ^ 2 * ‖f w‖ ^ 2

variable {f : List T → E}

lemma sumsq_nonneg : 0 ≤ sumsq A h m f :=
  Finset.sum_nonneg fun _ _ => by positivity

lemma sumsq_mono (hm : m ≤ n) : sumsq A h m f ≤ sumsq A h n f :=
  Finset.sum_le_sum_of_subset_of_nonneg (words_mono hm) fun _ _ _ => by positivity

lemma le_sumsq {w : List T} (hw : w ∈ words A m) :
    (h ^ w.length) ^ 2 * ‖f w‖ ^ 2 ≤ sumsq A h m f :=
  Finset.single_le_sum (f := fun w => (h ^ w.length) ^ 2 * ‖f w‖ ^ 2) (fun _ _ => by positivity) hw

lemma sumsq_zero : sumsq A h 0 f = ‖f []‖ ^ 2 := by
  simp [sumsq, words]

set_option backward.isDefEq.respectTransparency.types false in
lemma sumsq_succ : sumsq A h (m + 1) f =
    ‖f []‖ ^ 2 + h ^ 2 * ∑ i ∈ A, sumsq A h m (fun w => f (w ++ [i])) := by
  unfold sumsq
  rw [words, Finset.sum_insert (by simp [snoc]), Finset.sum_map, Finset.sum_product]
  simp only [List.length_nil, pow_zero, one_pow, one_mul]
  simp [snoc, show ∀ w : List T, h ^ (w.length + 1) = h * h ^ w.length from
    fun _ => pow_succ' .., mul_pow, mul_assoc, ← Finset.mul_sum]

private lemma sumsq_add {f₁ f₂ : List T → E}
    (he : ∀ w ∈ words A m, f w = f₁ w + f₂ w)
    {r s : ℝ} (hr : 0 < r) (hs : 0 < s) :
    r * s * sumsq A h m f ≤
      (r+s) * (s * sumsq A h m f₁ + r * sumsq A h m f₂) := by
  unfold sumsq
  rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro w hw
  rw [he w hw]
  have hj : ‖f₁ w + f₂ w‖ ^ 2 ≤ (‖f₁ w‖ + ‖f₂ w‖) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) (norm_add_le ..) _
  rarith [hr * hs * (sq_nonneg (h ^ w.length)) * hj,
    sq_nonneg (s * ‖f₁ w‖ - r * ‖f₂ w‖) * (sq_nonneg (h ^ w.length))]

/-- Pay for the single-branch error terms `g₂` with an additive loss. -/
private lemma step (P : ℝ) (P0 : ℝ) (Pi : T → ℝ)
    (hP : P = P0 + h ^ 2 * ∑ i ∈ A, Pi i) (hp : 0 ≤ P)
    (g₁ g₂ : T → List T → E)
    (he : ∀ i ∈ A, ∀ w ∈ words A m, f (w ++ [i]) = g₁ i w + g₂ i w)
    {r t : ℝ} (hr : 0 < r) (ht : 0 < t)
    (h0 : ‖f []‖ ^ 2 ≤ r ^ 2 * P0)
    (h₁ : ∀ i ∈ A, sumsq A h m (g₁ i) ≤ r ^ 2 * Pi i)
    (h₂ : ∀ i ∈ A, h ^ 2 * sumsq A h m (g₂ i) ≤ t ^ 2 * P) :
    sumsq A h (m+1) f ≤ (r+2*t)^2 * P := by
  let s := 2*t
  have hs : 0 < s := mul_pos (by norm_num) ht
  have hstep (i : T) (hi : i ∈ A) :
      h ^ 2 * (r * s) * sumsq A h m (fun w => f (w ++ [i])) ≤
        (r+s) * (s * r ^ 2 * h ^ 2) * Pi i + (r+s) * r * (t ^ 2 * P) := by
    rarith [sumsq_add (h := h) (f := fun w => f (w ++ [i])) (he i hi) hr hs * sq_nonneg h,
      h₁ i hi * sq_nonneg h * hs * add_pos hr hs, h₂ i hi * hr * add_pos hr hs]
  have hs' := Finset.sum_le_sum hstep
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_const,
    nsmul_eq_mul] at hs'
  have ha : (A.card : ℝ) ≤ 4 := by exact_mod_cast A.card_le_univ.trans (by simp)
  rw [sumsq_succ]
  apply le_of_mul_le_mul_left _ (mul_pos hr hs)
  unfold s at *
  rarith [hs', ha * add_pos hr hs * hr * sq_nonneg t * hp, h0 * add_pos hr hs * hs,
    sq_nonneg (2*t) * sq_nonneg ‖f []‖, hP * ((r+2*t)*(2*t)*r^2)]

variable [NormedSpace ℝ E] {u : X → E}

/-- Tree budget for the solution, a squared norm on jets. -/
def energy (A : Finset T) (h : ℝ) (m : ℕ) (u : X → E) (z : X) :=
  sumsq A h m (fun w => j1 (pds w u) z)

lemma energy_nonneg : 0 ≤ energy A h m u z := sumsq_nonneg

lemma energy_mono (hle : m ≤ n) : energy A h m u z ≤ energy A h n u z :=
  sumsq_mono hle

lemma energy_zero : energy A h 0 u z = ‖j1 u z‖ ^ 2 := sumsq_zero

lemma energy_succ : energy A h (m+1) u z =
    ‖j1 u z‖ ^ 2 + h ^ 2 * ∑ i ∈ A, energy A h m (pd i u) z := by
  simp only [energy, sumsq_succ, pds_append, pds_cons, pds_nil]

/-- Slightly padded budget for product estimates. Interior depths are
counted twice since an estimate at a node can borrow one more level. -/
private def pad (A : Finset T) (h : ℝ) (m : ℕ) (u : X → E) (z : X) :=
  energy A h (m+1) u z + energy A h m u z - ‖j1 u z‖ ^ 2

private lemma pad_zero : pad A h 0 u z = energy A h 1 u z := by
  simp [pad, energy_zero]

private lemma pad_succ : pad A h (m+1) u z =
    energy A h 1 u z + h ^ 2 * ∑ i ∈ A, pad A h m (pd i u) z := by
  unfold pad
  rw [energy_succ, energy_succ (m := m) (u := u), energy_succ (m := 0),
    Finset.sum_sub_distrib, Finset.sum_add_distrib]
  simp only [energy_zero]
  rarith

private lemma pad_mono (hle : m ≤ n) : pad A h m u z ≤ pad A h n u z :=
  sub_le_sub (add_le_add (energy_mono (Nat.succ_le_succ hle)) (energy_mono hle)) le_rfl

private lemma pad_nonneg : 0 ≤ pad A h m u z := by
  apply le_trans _ (pad_mono (Nat.zero_le _))
  rw [pad_zero]
  exact energy_nonneg

private lemma pad_le : pad A h m u z ≤ 2 * energy A h (m+1) u z := by
  unfold pad
  rarith [energy_mono (A := A) (h := h) (u := u) (z := z) (Nat.le_succ m), sq_nonneg ‖j1 u z‖]

end

/-! ## Residual calculus -/

lemma pd_j2 {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {u : X → E}
    (i : T) (hu : ContDiffAt ℝ 3 u z) : pd i (j2 u) z = j2 (pd i u) z := by
  have hu' := hu.differentiableAt (by decide)
  have hg := (hu.grad (k := 1) (by decide)).differentiableAt (by decide)
  have hh := (hess_cd (m := 1) hu (by decide)).differentiableAt (by decide)
  unfold j2 j1
  rw [pd_prodMk (hu'.prodMk hg) hh, pd_prodMk hu' hg]
  refine Prod.ext (Prod.ext rfl ?_) ?_
  · change pd i (grad u) z = _
    funext j
    rw [← pd_apply hg]
    exact pd_comm (hu.of_le (by decide)) i j
  · change pd i (hess u) z = _
    funext j k
    rw [← pd_apply hh, ← pd_apply ((differentiableAt_pi.mp hh) j)]
    exact (pds_pd_comm (l := [j,k]) (hu.of_le (by norm_num)) i).symm

variable {I : Type} [Fintype I]

local notation "C" => LC I ℝ
local notation "U" => I → ℂ

variable (I) in
def liftC : C →L[ℝ] LC I ℂ :=
  LinearMap.toContinuousLinearMap {
    toFun := LC.toComplex
    map_add' := by intro a b; ext <;> simp [LC.toComplex, LC.a, LC.b, LC.c]
    map_smul' := by intro r a; ext <;> simp [LC.toComplex, LC.a, LC.b, LC.c]
  }

variable (I) in
def action : C →L[ℝ] Jet2 U →L[ℝ] U := (LC.residL I ℂ).comp (liftC I)

def residual (c : X → C) (u : X → U) (z : X) : U :=
  (c z).toComplex.resid (j2 u z)

variable {c : X → LC I ℝ} {u : X → I → ℂ}

lemma residual_cd {a : ℕ∞ω} (hc : ContDiffAt ℝ a c z) (hu : ContDiffAt ℝ (a + 2) u z) :
    ContDiffAt ℝ a (residual c u) z :=
  (((action I).contDiff.contDiffAt).fun_comp z hc).clm_apply (j2_cd hu le_rfl)

lemma pd_residual (hc : ContDiffAt ℝ 1 c z) (hu : ContDiffAt ℝ 3 u z) (i : T) :
    pd i (residual c u) z =
      residual c (pd i u) z + residual (pd i c) u z := by
  change pd i (fun y => action I (c y) (j2 u y)) z = _
  rw [pd_bilinear _ (hc.differentiableAt (by decide))
    ((j2_cd (m := 1) hu (by decide)).differentiableAt (by decide)),
    pd_j2 i hu, add_comm]
  rfl

private def tests (c : X → C) (u : X → U) (z : X) (w : List T) :=
  pds w (residual c u) z

-- Arithmetic for smoothness

local macro "order_tree" : tactic =>
  `(tactic| (norm_cast <;> omega))

private lemma tests_snoc (hc : ContDiffAt ℝ (m+1) c z)
    (hu : ContDiffAt ℝ (m+1+2) u z) (i : T) {w : List T} (hw : w.length ≤ m) :
    tests c u z (w ++ [i]) = tests c (pd i u) z w + tests (pd i c) u z w := by
  have hf : pd i (residual c u) =ᶠ[𝓝 z] residual c (pd i u) + residual (pd i c) u := by
    filter_upwards [(hc.of_le (show 1 ≤ _ by order_tree)).eventually (by decide),
      (hu.of_le (show 3 ≤ _ by order_tree)).eventually (by decide)] with y hc' hu'
    exact pd_residual hc' hu' i
  unfold tests
  rw [pds_append, pds_cons, pds_nil, hf.pds_eq]
  exact pds_add (residual_cd (hc.of_le (by order_tree)) (hu.pd i (by order_tree)))
    (residual_cd (hc.pd i (by order_tree)) (hu.of_le (by order_tree)))

private lemma to_zero (hc : ContDiffAt ℝ 1 c z) {a : ℝ}
    (ha : ∀ᶠ y in 𝓝 z, (c y).a 0 0 = a) (i : T) :
    ∀ᶠ y in 𝓝 z, (pd i c y).a 0 0 = 0 := by
  change (fun y => (c y).1 0 0) =ᶠ[𝓝 z] fun _ => a at ha
  filter_upwards [hc.eventually (by decide), ha.eventuallyEq_nhds] with y hc' he
  have hy := hc'.differentiableAt (by decide)
  rw [LC.a, ← pd_fst hy, ← pd_matrix_elem hy.fst, he.pd_eq, pd_const]

variable (I) in
def K := ‖action I‖ + 1

lemma K_pos : 0 < K I := by unfold K; positivity

private lemma action_le {d : C} {v : Jet2 U} {B p : ℝ} (hd : ‖d‖ ≤ B) (hv : ‖v‖ ^ 2 ≤ p) :
    ‖action I d v‖ ^ 2 ≤ (K I * B) ^ 2 * p := by
  have hK : ‖action I‖ ≤ K I := le_add_of_nonneg_right zero_le_one
  have hK0 : 0 < K I := K_pos
  calc
    _ ≤ (K I * B * ‖v‖) ^ 2 := by
      apply pow_le_pow_left₀ (norm_nonneg _)
      exact ((action I).le_opNorm₂ d v).trans (by gcongr)
    _ ≤ _ := by rw [mul_pow]; gcongr

private lemma cost_node (hA : ∀ i : T, i ≠ 0 → i ∈ A) (hpos : 0 < h) (hh : h ≤ 1)
    (hu : ContDiffAt ℝ 2 u z) (ha : (c z).a 0 0 = 0)
    {B : ℝ} (hb : ‖c z‖ ≤ B) :
    ‖tests c u z []‖ ^ 2 ≤ (K I * B * h⁻¹) ^ 2 * energy A h 1 u z := by
  let p := energy A h 1 u z
  have hp : 0 ≤ p := energy_nonneg
  let r := h⁻¹ ^ 2 * p
  have hr : 0 ≤ r := by unfold r; positivity
  have hslot (i j : T) (hj : j ≠ 0) : ‖pd i (pd j u) z‖ ≤ √r := by
    let v := j1 (pd j u) z
    have hv : h ^ 2 * ‖v‖ ^ 2 ≤ p := by
      have hmem : [j] ∈ words A 1 := mem_words.mpr (by simp [hA j hj])
      simpa only [List.length_singleton, pow_one] using!
        le_sumsq (h := h) (f := fun w => j1 (pds w u) z) hmem
    refine ((norm_le_pi_norm v.2 i).trans (norm_snd_le v)).trans
      ((Real.le_sqrt (norm_nonneg _) hr).mpr ?_)
    unfold r
    rw [inv_pow, le_inv_mul_iff₀ (by positivity)]
    exact hv
  let v : Jet2 U := (j1 u z,
    fun i j => if i = 0 ∧ j = 0 then 0 else hess u z i j)
  have hv : ‖v‖ ≤ √r := by
    rw [Prod.norm_def]
    apply max_le
    · apply (Real.le_sqrt (norm_nonneg _) hr).mpr
      show ‖j1 u z‖ ^ 2 ≤ _
      rw [← energy_zero (A := A) (h := h)]
      apply (energy_mono (Nat.zero_le 1)).trans
      exact le_mul_of_one_le_left hp (one_le_pow₀ ((one_le_inv₀ hpos).mpr hh))
    · refine (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).mpr fun i =>
        (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).mpr fun j => ?_
      simp only [v, hess]
      by_cases hj : j = 0
      · split_ifs with he
        · rw [norm_zero]; exact Real.sqrt_nonneg _
        · rw [pd_comm hu]; exact hslot _ _ (fun hi => he ⟨hi,hj⟩)
      · rw [ite_eq_right (fun he => hj he.2)]; exact hslot _ _ hj
  have eqn : tests c u z [] = action I (c z) v := by
    have e : boxJet (c z).a (hess u z) = boxJet (c z).a v.2 := by
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      simp only [v]
      split_ifs with he
      · rw [he.1, he.2, ha, zero_smul, zero_smul]
      · rfl
    change -(boxJet (c z).a (hess u z) + (c z).toComplex.lower (j1 u z)) = _
    rw [e]
    rfl
  rw [eqn, mul_pow _ h⁻¹, mul_assoc]
  exact action_le hb ((Real.le_sqrt (norm_nonneg _) hr).mp hv)

/-! ## Product estimate -/

variable {B L : ℝ}

def Tame (m : ℕ) (B L : ℝ) (c : X → C) (z : X) : Prop :=
  ∀ w : List T, w.length ≤ m → ‖pds w c z‖ ≤ B * L ^ w.length

lemma Tame.mono (hc : Tame n B L c z) (hm : m ≤ n) : Tame m B L c z :=
  fun w hw => hc w (hw.trans hm)

lemma Tame.value (hc : Tame m B L c z) : ‖c z‖ ≤ B := by
  simpa using hc [] (by simp)

lemma Tame.derivative (hc : Tame (m+1) B L c z) (i : T) : Tame m (B*L) L (pd i c) z := by
  intro w hw
  have h := hc (w ++ [i]) (by simpa using hw)
  rwa [pds_append, List.length_append, List.length_singleton, pow_succ', ← mul_assoc] at h

private lemma product (hA : ∀ i : T, i ≠ 0 → i ∈ A)
    (hpos : 0 < h) (hh : h ≤ 1) (hL : 0 < L)
    (hB : 0 < B) (hc : ContDiffAt ℝ m c z) (ht : Tame m B L c z)
    (ha : ∀ᶠ y in 𝓝 z, (c y).a 0 0 = 0)
    (hu : ContDiffAt ℝ (m+2) u z) :
    sumsq A h m (tests c u z)
      ≤ (K I * B * h⁻¹ * (1+2*h*L)^m)^2 * pad A h m u z := by
  induction m generalizing B c u with
  | zero =>
    rw [sumsq_zero, pow_zero, mul_one, pad_zero]
    exact cost_node hA hpos hh (by simpa using hu) ha.self_of_nhds ht.value
  | succ m ih =>
    let q := (1+2*h*L)^m
    have hq : 1 ≤ q := one_le_pow₀ (le_add_of_nonneg_right (by positivity))
    have hK : 0 < K I := K_pos
    let r := K I * B * h⁻¹ * q
    let t' := K I * (B*L) * h⁻¹ * q
    have he : K I * B * h⁻¹ * (1+2*h*L)^(m+1) = r + 2*(h*t') := by
      rw [pow_succ]; unfold r t' q; rarith
    have hr : 0 < r := by unfold r q; positivity
    have ht' : 0 < t' := by unfold t' q; positivity
    push_cast at hc hu
    rw [he]
    refine step _ _ _ pad_succ pad_nonneg
      (fun i => tests c (pd i u) z) (fun i => tests (pd i c) u z)
      (fun i _ w hw => tests_snoc hc hu i (mem_words.mp hw).1)
      hr (mul_pos hpos ht') ?_ (fun i _ => ?_) (fun i _ => ?_)
    · refine (cost_node hA hpos hh (hu.of_le (by order_tree)) ha.self_of_nhds ht.value).trans ?_
      have hle : K I * B * h⁻¹ ≤ r := le_mul_of_one_le_right (by positivity) hq
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hle _) energy_nonneg
    · exact ih hB (hc.of_le (by order_tree)) (ht.mono (Nat.le_succ m)) ha
        (hu.pd i (by order_tree))
    · rw [mul_pow, mul_assoc]
      apply mul_le_mul_of_nonneg_left _ (sq_nonneg h)
      exact (ih (mul_pos hB hL) (hc.pd i le_rfl) (ht.derivative i)
        (to_zero (hc.of_le (by order_tree)) ha i)
        (hu.of_le (by order_tree))).trans
          (mul_le_mul_of_nonneg_left (pad_mono (Nat.le_succ m)) (sq_nonneg t'))

/-! ## Commutator estimate -/

/-- The forcing error upon commuting. -/
def err (c : X → C) (u : X → U) (z : X) (w : List T) :=
  wavePrincipal (c z).a (pds w u) z + pds w (residual c u) z

private lemma err_nil (hc : ‖c z‖ ≤ B) :
    ‖err c u z []‖ ^ 2 ≤ (K I * B)^2 * ‖j1 u z‖ ^ 2 := by
  let l := (c z).toComplex
  have he : err c u z [] = action I (c z) (j1 u z, 0) := by
    change boxJet l.a (hess u z) + -(boxJet l.a (hess u z) + l.lower (j1 u z)) =
      -(boxJet l.a 0 + l.lower (j1 u z))
    rw [show boxJet l.a (0 : Hess U) = 0 by simp [boxJet], zero_add, neg_add, ← add_assoc]
    simp
  rw [he]
  exact action_le hc (by simp [Prod.norm_def])

private lemma err_snoc (hc : ContDiffAt ℝ (m+1) c z)
    (hu : ContDiffAt ℝ (m+1+2) u z) (i : T) {w : List T} (hw : w.length ≤ m) :
    err c u z (w ++ [i]) = err c (pd i u) z w + tests (pd i c) u z w := by
  change wavePrincipal _ _ _ + tests c u z _ = _
  rw [pds_append, tests_snoc hc hu i hw, ← add_assoc]
  rfl

/-- Bounds suitable for the tree estimate. A typical application
has `L` growing mildly, `h` much smaller than `L⁻¹` and hence
`(1+2*h*L)^m ≤ 2`. -/
structure Ready (A : Finset T) (h : ℝ) (m : ℕ) (B L : ℝ) (c : X → C) (z : X) : Prop where
  alphabet : ∀ i : T, i ≠ 0 → i ∈ A
  pos : 0 < h
  le : h ≤ 1
  loss : 0 < L
  bound : 0 < B
  small : (1+2*h*L)^m ≤ 2
  cd : ContDiffAt ℝ m c z
  normalized : ∀ᶠ y in 𝓝 z, (c y).a 0 0 = -1
  value : ‖c z‖ ≤ B
  deriv : ∀ i, Tame m B L (pd i c) z

lemma Ready.mono (H : Ready A h n B L c z) (hm : m ≤ n) : Ready A h m B L c z :=
  { H with
    small := (pow_le_pow_right₀
      (le_add_of_nonneg_right (mul_nonneg (mul_nonneg (by norm_num) H.pos.le) H.loss.le))
      hm).trans H.small
    cd := H.cd.of_le (by exact_mod_cast hm)
    deriv := fun i => (H.deriv i).mono hm }

/-- The weighted square sum of commutation errors is controlled
by energy, with a cost (before squaring) **linear** in `m`. -/
theorem tree (H : Ready A h m B L c z) (hu : ContDiffAt ℝ (m+2) u z) :
    sumsq A h m (err c u z) ≤ (8*K I*B*(m+1))^2 * energy A h m u z := by
  have hK : 0 < K I := K_pos
  have hB := H.bound
  have hr0 (k : ℕ) : (K I * B)^2 ≤ (8*K I*B*(k+1))^2 := by
    apply pow_le_pow_left₀ (by positivity)
    rarith [hK * hB, hK * hB * Nat.cast_nonneg (α := ℝ) k]
  induction m generalizing u with
  | zero =>
    rw [sumsq_zero, energy_zero]
    exact (err_nil H.value).trans (mul_le_mul_of_nonneg_right (hr0 0) (sq_nonneg _))
  | succ m ih =>
    have H' := H.mono (Nat.le_succ _)
    have hc := H.cd
    push_cast at hc hu ⊢
    rw [show 8*K I*B*(m+1+1) = 8*K I*B*(m+1) + 2*(4*K I*B) by rarith]
    refine step _ _ _ energy_succ energy_nonneg
      (fun i => err c (pd i u) z) (fun i => tests (pd i c) u z)
      (fun i _ w hw => err_snoc hc hu i (mem_words.mp hw).1)
      (by positivity) (by positivity)
      ((err_nil H.value).trans (mul_le_mul_of_nonneg_right (hr0 m) (sq_nonneg _)))
      (fun i _ => ih H' (hu.pd i (by order_tree))) (fun i _ => ?_)
    refine (mul_le_mul_of_nonneg_left
      (product H.alphabet H.pos H.le H.loss hB (hc.pd i le_rfl) (H'.deriv i)
        (to_zero (hc.of_le (by order_tree)) H.normalized i) (hu.of_le (by order_tree)))
      (sq_nonneg h)).trans ?_
    rw [← mul_assoc, ← mul_pow, ← mul_assoc, mul_left_comm h, mul_inv_cancel₀ H.pos.ne', mul_one]
    have hp := H.pos
    have hl := H.loss
    calc
      _ ≤ (K I * B * 2)^2 * (2 * energy A h (m+1) u z) :=
        mul_le_mul (pow_le_pow_left₀ (by positivity)
          (mul_le_mul_of_nonneg_left H'.small (by positivity)) _)
          pad_le pad_nonneg (sq_nonneg _)
      _ ≤ _ := by
        rw [← mul_assoc]
        exact mul_le_mul_of_nonneg_right (by rarith [sq_nonneg (K I*B)]) energy_nonneg

/-! ## Pointwise current -/

open Gate

local notation "Jt" => WJ.Jet1 U
local notation "MetricJet" => T → Mat 4 4

variable (I) in
/-- Uniform settings for the tree-current estimate. -/
structure Rig where
  G : Set (Mat 4 4)
  B : ℝ
  b : Fiber U
  D : ℝ
  good : ∀ g ∈ G, GoodWave g
  bound : 0 < B
  pos : PosFiber b
  one : 1 ≤ D
  lower : ∀ g ∈ G, ∀ J, ‖J‖ ^ 2 ≤ D * stress g b J 0
  upper : ∀ g ∈ G, ∀ J, ‖stress g b J‖ ≤ D * ‖J‖ ^ 2
  bulk : ∀ g ∈ G, ∀ dg, ‖dg‖ ≤ B → ∀ J s,
    ‖rawbulk g dg b 0 J s‖ ≤ D * ‖(J,s)‖ ^ 2

lemma exists_rig [StressAPI] {G : Set (Mat 4 4)} (hG : IsCompact G)
    (hg : ∀ g ∈ G, GoodWave g) (hB : 0 < B) :
    ∃ R : Rig I, R.G = G ∧ R.B = B := by
  obtain ⟨b,hb⟩ := StressAPI.exists_posFiber U
  let K' := Metric.closedBall (0 : MetricJet) B
  have : CompactSpace G := isCompact_iff_compactSpace.mp hG
  have : CompactSpace K' := isCompact_iff_compactSpace.mp (isCompact_closedBall ..)
  have h : Quad (fun g : G => stress g b) :=
    ⟨continuous_stress continuous_fst.subtype_val continuous_const continuous_snd,
      fun g => stress_smul g b⟩
  have hr : Quad (fun p : G × K' => fun q : Jt × U => rawbulk p.1 p.2 b 0 q.1 q.2) :=
    ⟨continuous_rawbulk continuous_fst.fst.subtype_val continuous_fst.snd.subtype_val
      continuous_const continuous_const continuous_snd.fst continuous_snd.snd,
     fun p c q => rawbulk_smul p.1 p.2 b 0 c q.1 q.2⟩
  have h₁ := Quad.normSq.dominate (h.coord 0)
    (fun g _ hn => StressAPI.positive (hg g g.prop) hb hn)
  have h₂ := h.norm.dominate Quad.normSq (fun _ _ hn => pow_pos (norm_pos_iff.mpr hn) _)
  have h₃ := hr.norm.dominate Quad.normSq (fun _ _ hn => pow_pos (norm_pos_iff.mpr hn) _)
  obtain ⟨D,hD,l,u,f⟩ := ((eventually_ge_atTop 1).and (h₁.and (h₂.and h₃))).exists
  exact ⟨⟨G,B,b,D,hg,hB,hb,hD, fun g h' => l ⟨g,h'⟩, fun g h' => u ⟨g,h'⟩,
    fun g h' d hd J s => f (⟨g,h'⟩, ⟨d, Metric.mem_closedBall.mpr (by simpa using hd)⟩) (J,s)⟩,
    rfl, rfl⟩

variable {R : Rig I}

lemma Rig.dpos (R : Rig I) : 0 < R.D := zero_lt_one.trans_le R.one

/-- Exponential rate per differentiation. -/
def Rig.rate (R : Rig I) := 4 * R.D ^ 2 * (1 + 8 * K I * R.B)

lemma Rig.rate_lower (R : Rig I) : 2 * R.D ≤ R.rate := by
  unfold Rig.rate
  rarith [sq_nonneg R.D * (@K_pos I _) * R.bound, R.dpos * R.one, R.dpos]

lemma Rig.one_le_rate (R : Rig I) : 1 ≤ R.rate := by
  rarith [R.rate_lower, R.one]

/-- Quantitative pointwise hypotheses. -/
structure Setting (R : Rig I) (A : Finset T) (h : ℝ) (m : ℕ) (L : ℝ)
    (c : X → C) (u : X → U) (z : X) : Prop extends Ready A h m R.B L c z where
  mem : (c z).a ∈ R.G
  coeff : ContDiffAt ℝ 1 c z
  field : ContDiffAt ℝ (m+2) u z

private lemma raw_scaled (g : Mat 4 4) (dg : MetricJet) (b : Fiber U) (J : Jt) (s : U)
    (N : ℝ) :
    N * rawbulk g dg b 0 J s =
      rawbulk g dg b 0 (N • J) s - (N^2 - N) * rawbulk g dg b 0 J 0 := by
  have h := rawbulk_smul g dg b 0 N J 0
  rw [smul_zero] at h
  rw [show s = 0 + s from (zero_add s).symm, rawbulk_add, rawbulk_add, h]
  have hp : (∑ i, g 0 i • (N • J).2 i) = N • ∑ i, g 0 i • J.2 i := by
    simp [smul_comm _ N, Finset.smul_sum]
  rw [hp, map_smul, smul_apply, smul_eq_mul]
  rarith

private lemma raw_le {g : Mat 4 4} {dg : MetricJet} (hg : g ∈ R.G) (hd : ‖dg‖ ≤ R.B)
    {N : ℝ} (hN : 1 ≤ N) (J : Jt) (s F : U) :
    N * |rawbulk g dg R.b 0 J s| ≤
      2 * R.D * (N ^ 2 * ‖J‖ ^ 2 + ‖s + F‖ ^ 2 + ‖F‖ ^ 2) := by
  have hn : 0 ≤ N := zero_le_one.trans hN
  have hb (j : Jt) (y : U) :
      |rawbulk g dg R.b 0 j y| ≤ R.D * (‖j‖ ^ 2 + ‖y‖ ^ 2) := by
    refine (R.bulk g hg dg hd j y).trans (mul_le_mul_of_nonneg_left ?_ R.dpos.le)
    rw [Prod.norm_def]
    rcases le_total ‖j‖ ‖y‖ with h|h
    · rw [max_eq_right h]; exact le_add_of_nonneg_left (sq_nonneg _)
    · rw [max_eq_left h]; exact le_add_of_nonneg_right (sq_nonneg _)
  have hj := hb (N • J) s
  rw [norm_smul, Real.norm_of_nonneg hn] at hj
  have hj' := hb J 0
  rw [norm_zero] at hj'
  rw [← abs_of_nonneg hn, ← abs_mul, abs_of_nonneg hn, raw_scaled]
  apply (abs_sub _ _).trans
  have hn' : 0 ≤ N ^ 2 - N := by rarith [hN * hn]
  rw [abs_mul, abs_of_nonneg hn']
  have ht : ‖s‖ ^ 2 ≤ 2 * (‖s + F‖ ^ 2 + ‖F‖ ^ 2) := by
    have has : ‖s‖ ≤ ‖s + F‖ + ‖F‖ := by simpa using norm_sub_le (s + F) F
    rarith [pow_le_pow_left₀ (norm_nonneg _) has 2, sq_nonneg (‖s + F‖ - ‖F‖)]
  rarith [hj, hj' * hn', R.dpos * hn * sq_nonneg ‖J‖, ht * R.dpos]

def force (A : Finset T) (h : ℝ) (m : ℕ) (f : X → U) (z : X) :=
  sumsq A h m (fun w => pds w f z)

lemma force_nonneg {f : X → U} : 0 ≤ force A h m f z := sumsq_nonneg

def current (R : Rig I) (A : Finset T) (h : ℝ) (m : ℕ)
    (c : X → C) (u : X → U) (z : X) : X :=
  ∑ w ∈ words A m, (h ^ w.length) ^ 2 • stress (c z).a R.b (j1 (pds w u) z)

private lemma currentDiv_sum' {ι : Type} (s : Finset ι) (J : ι → X → X)
    (hj : ∀ i ∈ s, DifferentiableAt ℝ (J i) z) :
    currentDiv (fun x => ∑ i ∈ s, J i x) z = ∑ i ∈ s, currentDiv (J i) z := by
  have h := currentDiv_sum (J := fun i : s => J i) (fun i => hj i i.prop)
  rw [← Finset.sum_coe_sort s (fun i => currentDiv (J i) z),
    show (fun x => ∑ i ∈ s, J i x) = fun x => ∑ i : s, J i x from
      funext fun x => (Finset.sum_coe_sort s (fun i => J i x)).symm]
  exact h

namespace Setting

variable (H : Setting R A h m L c u z)
include H

lemma cd_word {w : List T} (hw : w ∈ words A m) :
    ContDiffAt ℝ 2 (pds w u) z := by
  have := (mem_words.mp hw).1
  exact H.field.pds w (by norm_cast; omega)

lemma cd_energy : ContinuousAt (energy A h m u) z :=
  tendsto_finsetSum _ fun w hw => tendsto_const_nhds.mul
    ((j1_cd (m := 1) (H.cd_word hw) (by decide)).continuousAt.norm.pow 2)

private lemma cd_stress {w : List T} (hw : w ∈ words A m) :
    ContDiffAt ℝ 1 (fun x => stress (c x).a R.b (j1 (pds w u) x)) z :=
  contDiffAt_stress H.coeff.fst contDiffAt_const (j1_cd (H.cd_word hw) (by decide))

lemma cd_current : ContDiffAt ℝ 1 (current R A h m c u) z :=
  ContDiffAt.sum fun _ hw => contDiffAt_const.fun_smul (H.cd_stress hw)

lemma lower : energy A h m u z ≤ R.D * current R A h m c u z 0 := by
  rw [current, Finset.sum_apply, Finset.mul_sum]
  refine Finset.sum_le_sum fun w _ => ?_
  rw [Pi.smul_apply, smul_eq_mul, mul_left_comm R.D]
  exact mul_le_mul_of_nonneg_left (R.lower _ H.mem _) (sq_nonneg _)

lemma nonneg : 0 ≤ current R A h m c u z 0 :=
  nonneg_of_mul_nonneg_right (energy_nonneg.trans H.lower) R.dpos

lemma upper : ‖current R A h m c u z‖ ≤ R.D * energy A h m u z := by
  rw [current, energy, sumsq, Finset.mul_sum]
  refine (norm_sum_le ..).trans (Finset.sum_le_sum fun w _ => ?_)
  rw [norm_smul, Real.norm_of_nonneg (sq_nonneg _), mul_left_comm R.D]
  exact mul_le_mul_of_nonneg_left (R.upper _ H.mem _) (sq_nonneg _)

private lemma d_bound : ‖grad (fun x => (c x).a) z‖ ≤ R.B := by
  refine (pi_norm_le_iff_of_nonneg R.bound.le).mpr fun i => ?_
  unfold grad LC.a
  rw [pd_fst (H.coeff.differentiableAt (by decide))]
  exact (norm_fst_le _).trans (H.deriv i).value

variable [StressAPI]

lemma flux_nonpos (p : X →L[ℝ] ℝ)
    (hp : ∀ v, (waveCone (c z).a).causal v → p v ≤ 0) :
    p (current R A h m c u z) ≤ 0 := by
  rw [current, map_sum]
  apply Finset.sum_nonpos
  intro w _
  rw [map_smul, smul_eq_mul]
  exact mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _)
    (hp _ (StressAPI.causal (R.good _ H.mem) R.pos _))

private lemma div_eq :
    currentDiv (current R A h m c u) z =
      ∑ w ∈ words A m, (h ^ w.length) ^ 2 *
        rawbulk (c z).a (grad (fun x => (c x).a) z) R.b 0
          (j1 (pds w u) z) (wavePrincipal (c z).a (pds w u) z) := by
  unfold current
  rw [currentDiv_sum' _ _ (fun w hw => differentiableAt_const _ |>.fun_smul
    ((H.cd_stress hw).differentiableAt (by decide)))]
  refine Finset.sum_congr rfl fun w hw => ?_
  rw [currentDiv_smul (differentiableAt_const _)
    ((H.cd_stress hw).differentiableAt (by decide)), fderiv_fun_const,
    Pi.zero_apply, zero_apply, zero_add]
  have he := StressAPI.divergence H.coeff.fst (contDiffAt_const (c := R.b))
    (H.cd_word hw) (R.good _ H.mem) R.pos
  rw [grad_const] at he
  exact congrArg ((h ^ w.length) ^ 2 * ·) he

private lemma div_tree {N : ℝ} (hN : 1 ≤ N) :
    N * |currentDiv (current R A h m c u) z| ≤
      2 * R.D * (N ^ 2 * energy A h m u z +
        sumsq A h m (err c u z) + force A h m (residual c u) z) := by
  rw [H.div_eq]
  refine (mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs ..) (zero_le_one.trans hN)).trans ?_
  unfold energy force sumsq
  rw [Finset.mul_sum, Finset.mul_sum (a := N ^ 2),
    ← Finset.sum_add_distrib, ← Finset.sum_add_distrib, Finset.mul_sum]
  refine Finset.sum_le_sum fun w _ => ?_
  rw [abs_mul, abs_of_nonneg (sq_nonneg _)]
  unfold err
  rarith [raw_le H.mem H.d_bound hN (j1 (pds w u) z) (wavePrincipal (c z).a (pds w u) z)
    (pds w (residual c u) z) * sq_nonneg (h ^ w.length)]

/-- Divergence bound for the weighted stress sum. -/
theorem div_bound :
    |currentDiv (current R A h m c u) z| ≤
      R.rate * (m+1) * current R A h m c u z 0 +
        R.rate * force A h m (residual c u) z := by
  let N := (1 + 8 * K I * R.B) * (m+1)
  have hK : 0 < K I := K_pos
  have hB := R.bound
  have hN : 1 ≤ N := one_le_mul_of_one_le_of_one_le
    (le_add_of_nonneg_right (by positivity)) (le_add_of_nonneg_left (by positivity))
  have hE : sumsq A h m (err c u z) ≤ N ^ 2 * energy A h m u z :=
    (tree H.toReady H.field).trans (mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (by positivity)
        (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left zero_le_one) (by positivity)) _)
      energy_nonneg)
  have hf : 2 * R.D ≤ N * R.rate :=
    R.rate_lower.trans (le_mul_of_one_le_left (zero_le_one.trans R.one_le_rate) hN)
  have hr : R.rate * (m+1) = 4 * R.D ^ 2 * N := (mul_assoc ..)
  rw [hr]
  apply le_of_mul_le_mul_left _ (zero_lt_one.trans_le hN)
  have hf₀ : 0 ≤ force A h m (residual c u) z := force_nonneg
  rarith [H.div_tree hN, hE * R.dpos, H.lower * sq_nonneg N * R.dpos, hf * hf₀]

end Setting

/-! ## Integration on disks -/

open MeasureTheory _root_.Set
open Real (exp smoothTransition)

local notation "Y" => V 3

variable {a b s t p : ℝ}

/-- Barrier amplitude after duration `d`. -/
def Rig.amplitude (R : Rig I) (m : ℕ) (p d : ℝ) :=
  p * exp (R.rate * (m+1) * d)

/-- Wave energy assumptions on a disk. For the cutoff region
we allow either outflow or vanishing solution. -/
structure Window (R : Rig I) (A : Finset T) (h : ℝ) (m : ℕ) (L : ℝ)
    (c : X → C) (u : X → U) (s t a b p : ℝ) : Prop where
  small : 0 < a
  gap : a < b
  setting : ∀ r ∈ uIcc s t, ∀ x : Y, rad x ≤ b → Setting R A h m L c u (tx r x)
  edge : ∀ r ∈ uIcc s t, ∀ x : Y, rad x ∈ Icc a b →
    (s ≤ t ∧ ∀ v, (waveCone (c (tx r x)).a).causal v → 0 ≤ x ⬝ᵥ sp v)
    ∨ u =ᶠ[𝓝 (tx r x)] 0
  initial : ∀ x : Y, rad x ≤ b → energy A h m u (tx s x) ≤ p ^ 2
  source : ∀ r ∈ uIcc s t, ∀ x : Y, rad x ≤ b →
    force A h m (residual c u) (tx r x) ≤ (R.amplitude m p |r - s|) ^ 2

private def mask (a b : ℝ) (z : X) : ℝ :=
  smoothTransition ((b^2 - rad (sp z)^2)/(b^2-a^2))

private lemma mask_nonneg : 0 ≤ mask a b z := smoothTransition.nonneg _

private lemma mask_le : mask a b z ≤ 1 := smoothTransition.le_one _

private lemma mask_cd : ContDiff ℝ 1 (mask a b) :=
  (smoothTransition.contDiff (n := 1)).comp
    ((contDiff_const.sub (contDiff_sq_rad.comp contDiff_sp)).div_const _)

private lemma mask_deriv (hab : 0 < b^2-a^2) (v : X) (hv : 0 ≤ sp z ⬝ᵥ sp v) :
    fderiv ℝ (mask a b) z v ≤ 0 := by
  let f (x : ℝ) := smoothTransition ((b^2-x)/(b^2-a^2))
  have hf : ContDiff ℝ 1 f := (smoothTransition.contDiff (n := 1)).comp
    ((contDiff_const.sub contDiff_id).div_const _)
  have hfm : Antitone f := fun _ _ h => smoothTransition.monotone
    (div_le_div_of_nonneg_right (sub_le_sub_left h _) hab.le)
  have hr : DifferentiableAt ℝ (fun y => rad y ^ 2) (sp z) :=
    (contDiff_sq_rad (k := 1)).differentiable (by decide) _
  change fderiv ℝ (f ∘ ((fun y => rad y ^ 2) ∘ sp)) z v ≤ _
  rw [((hf.differentiable (by decide) _).hasDerivAt.comp_hasFDerivAt z
    (hr.hasFDerivAt.comp z (spCLM 3).hasFDerivAt)).fderiv, smul_apply,
    ContinuousLinearMap.comp_apply, fderiv_sq_rad, smul_eq_mul]
  exact mul_nonpos_of_nonpos_of_nonneg hfm.deriv_nonpos (mul_nonneg (by norm_num) hv)

lemma energy_vanish (hu : u =ᶠ[𝓝 z] 0) : energy A h m u z = 0 := by
  have he (w : List T) : j1 (pds w u) z = 0 :=
    Prod.ext (hu.pds_eq.trans pds_zero) (funext fun i =>
      (hu.pds_eq (l := i :: w)).trans pds_zero)
  simp [energy, sumsq, he]

def disk (b : ℝ) := {x : Y | rad x ≤ b}
def area (b : ℝ) := volume.real (disk b)
lemma area_nonneg : 0 ≤ area b := measureReal_nonneg

namespace Window

variable (H : Window R A h m L c u s t a b p) {r : ℝ} {x : Y}

/-- Localized current. -/
private def loc (_ : Window R A h m L c u s t a b p) (z : X) :=
  mask a b z • current R A h m c u z

include H

lemma large : 0 < b := H.small.trans H.gap

private lemma diff : 0 < b^2-a^2 := sub_pos.mpr (by gcongr; exact H.small.le; exact H.gap)

private lemma equals (hz : rad (sp z) ≤ a) : mask a b z = 1 :=
  smoothTransition.one_of_one_le ((one_le_div H.diff).mpr
    (sub_le_sub le_rfl (pow_le_pow_left₀ (rad_nonneg _) hz _)))

private lemma outside (hx : x ∉ disk b) : H.loc =ᶠ[𝓝 (tx r x)] fun _ => 0 := by
  have h : b < rad (sp (tx r x)) := by rw [sp_tx]; exact not_le.mp hx
  filter_upwards [((continuous_rad.comp (spCLM 3).continuous).continuousAt).eventually
    (lt_mem_nhds h)] with z hz
  have mz : mask a b z = 0 :=
    smoothTransition.zero_of_nonpos <| div_nonpos_of_nonpos_of_nonneg
      (sub_nonpos.mpr (pow_le_pow_left₀ H.large.le (le_of_lt hz) _)) H.diff.le
  rw [loc, mz, zero_smul]

private lemma slice (hr : r ∈ uIcc s t) : FluxSlice H.loc r (disk b) where
  smooth y := by
    by_cases hy : y ∈ disk b
    · exact mask_cd.contDiffAt.fun_smul (H.setting _ hr _ hy).cd_current
    · exact contDiffAt_const.congr_of_eventuallyEq (H.outside hy)
  bounded := ⟨_, isCompact_rad_le b, .of_forall fun _ _ hy => (H.outside hy).eq_of_nhds⟩
  compact := isCompact_rad_le b
  outside _ hy := H.outside hy
  nonneg y := by
    by_cases hy : y ∈ disk b
    · exact mul_nonneg mask_nonneg (H.setting _ hr _ hy).nonneg
    · rw [(H.outside hy).eq_of_nhds]; exact le_rfl

private lemma start :
    flux H.loc s ≤ area b * (R.D * p ^ 2) := by
  refine (H.slice left_mem_uIcc).cap fun y hy => ?_
  have h := H.setting s left_mem_uIcc y hy
  rw [loc, Pi.smul_apply, smul_eq_mul]
  exact (mul_le_of_le_one_left h.nonneg mask_le).trans <| (le_abs_self _).trans <|
    (norm_le_pi_norm _ 0).trans <| h.upper.trans <|
    mul_le_mul_of_nonneg_left (H.initial _ hy) R.dpos.le

variable [StressAPI]
variable {d : ℝ} (hd : |d| = 1) (he : s ≤ t → d = 1)

include he in
private lemma seam (hr : r ∈ uIcc s t) (hx : x ∈ disk b) :
    d * fderiv ℝ (mask a b) (tx r x) (current R A h m c u (tx r x)) ≤ 0 := by
  have hw := H.setting r hr x hx
  rcases lt_or_ge (rad x) a with hx'|hx'
  · have hlt : rad (sp (tx r x)) < a := by simpa using hx'
    have hj : mask a b =ᶠ[𝓝 (tx r x)] fun _ => 1 := by
      filter_upwards [((continuous_rad.comp (spCLM 3).continuous).continuousAt).eventually
        (gt_mem_nhds hlt)] with y hy
      exact H.equals (le_of_lt hy)
    rw [hj.fderiv_eq]
    simp
  rcases H.edge _ hr _ ⟨hx',hx⟩ with h|h
  · rw [he h.1, one_mul]
    exact hw.flux_nonpos _ (fun v hv => mask_deriv H.diff v (by rw [sp_tx]; exact h.2 v hv))
  · have e := hw.upper
    rw [energy_vanish h, mul_zero, norm_le_zero_iff] at e
    rw [e, map_zero, mul_zero]

include hd he in
private lemma bulk (hr : r ∈ uIcc s t) (hx : x ∈ disk b) :
    d * currentDiv H.loc (tx r x) + (-(R.rate * (m+1))) * H.loc (tx r x) 0 ≤
      R.rate * (R.amplitude m p |r-s|) ^ 2 := by
  have hw := H.setting r hr x hx
  unfold loc
  rw [currentDiv_smul (mask_cd.differentiable (by decide) _)
    (hw.cd_current.differentiableAt (by decide)), Pi.smul_apply, smul_eq_mul]
  have hi := le_abs_self (d * currentDiv (current R A h m c u) (tx r x))
  rw [abs_mul, hd, one_mul] at hi
  have m0 : 0 ≤ mask a b (tx r x) := mask_nonneg
  have m1 : mask a b (tx r x) ≤ 1 := mask_le
  have h0 := zero_le_one.trans R.one_le_rate
  rarith [H.seam he hr hx, (hi.trans hw.div_bound) * m0, H.source _ hr _ hx * h0 * m0,
    h0 * sq_nonneg (R.amplitude m p |r-s|) * m1]

omit H [StressAPI] in
private lemma along {g : ℝ → ℝ} {τ δ y : ℝ} {J : X → X}
    (hg : HasDerivAt g d τ) (h : FluxSlice J (g τ) (disk b))
    (hbulk : ∀ x ∈ disk b, d * currentDiv J (tx (g τ) x) + δ * J (tx (g τ) x) 0 ≤ y) :
    DampedAt δ (flux J ∘ g) τ (area b * y) := by
  obtain ⟨K',hc,hk⟩ := h.bounded
  obtain ⟨hJ,hD,dF⟩ := flux_deriv h.smooth hc hk
  refine ⟨_,dF.comp τ hg, ?_⟩
  have ho x (hx : x ∉ disk b) :
      d * currentDiv J (tx (g τ) x) + δ * J (tx (g τ) x) 0 = 0 := by
    rw [h.outside_div hx, h.outside_zero hx]
    simp
  rw [Function.comp_apply, flux, mul_comm _ d, ← integral_const_mul, ← integral_const_mul,
    ← integral_add (hD.const_mul d) (hJ.const_mul δ),
    ← setIntegral_eq_integral_of_forall_compl_eq_zero ho, area, ← smul_eq_mul, ← setIntegral_const]
  exact setIntegral_mono_on ((hD.const_mul d).add (hJ.const_mul δ)).integrableOn
    (continuousOn_const.integrableOn_compact h.compact) h.compact.measurableSet hbulk

omit H [StressAPI] in
private lemma orient (s t : ℝ) :
    ∃ d : ℝ, |d| = 1 ∧ (s ≤ t → d = 1) ∧ s + d * |t-s| = t ∧
      ∀ τ ∈ Icc 0 |t-s|, s + d * τ ∈ uIcc s t := by
  rcases le_or_gt s t with h|h
  · rw [abs_of_nonneg (sub_nonneg.mpr h), uIcc_of_le h]
    exact ⟨1,abs_one, fun _ => rfl, by rarith, fun τ ht =>
      ⟨by rarith [ht.1], by rarith [ht.2]⟩⟩
  · rw [abs_of_neg (sub_neg.mpr h), uIcc_of_ge h.le]
    exact ⟨-1,by simp, fun he => absurd he (not_le.mpr h), by rarith, fun τ ht =>
      ⟨by rarith [ht.2], by rarith [ht.1]⟩⟩

omit H [StressAPI] in
private lemma amp_deriv (τ : ℝ) :
    HasDerivAt (fun q => (R.amplitude m p q)^2)
      (2 * (R.rate * (m+1)) * (R.amplitude m p τ)^2) τ := by
  unfold Rig.amplitude
  have dh := ((((hasDerivAt_id' τ).const_mul (R.rate * (m+1))).exp).const_mul p).fun_pow 2
  convert! dh using 1
  norm_num
  rarith

private lemma finish :
    flux H.loc t ≤ area b * (R.D * (R.amplitude m p |t-s|)^2) := by
  obtain ⟨d,hd,he,hend,hmem⟩ := orient s t
  let g (q : ℝ) := s + d * q
  rw [show flux H.loc t = (flux H.loc ∘ g) |t-s| from congrArg (flux H.loc) hend.symm]
  refine DampedAt.compare (G := fun q => area b * (R.D * (R.amplitude m p q)^2))
    (δ := -(R.rate * (m+1))) (src := fun q => area b * (R.rate * (R.amplitude m p q)^2))
    (abs_nonneg _) ?_ ?_ ?_
  · intro q hq
    have hg : HasDerivAt g d q := by
      simpa only [mul_one] using ((hasDerivAt_id' q).const_mul d).const_add s
    refine along hg (H.slice (hmem q hq)) fun x hx => ?_
    simpa only [add_sub_cancel_left, abs_mul, hd, abs_of_nonneg hq.1, one_mul]
      using H.bulk hd he (hmem q hq) hx
  · intro q _
    refine ⟨_, ((amp_deriv q).const_mul _).const_mul _, ?_⟩
    have hk : 1 ≤ R.D * (m+1) :=
      one_le_mul_of_one_le_of_one_le R.one (le_add_of_nonneg_left (Nat.cast_nonneg m))
    rarith [hk * (zero_le_one.trans R.one_le_rate) * (area_nonneg (b := b)) *
      sq_nonneg (R.amplitude m p q)]
  · simpa [g, Rig.amplitude] using H.start

/-- Uniqueness, including on the boundary by continuity. -/
theorem vanish (hp : p = 0) (hx : rad x ≤ b) : u (tx t x) = 0 := by
  have he : flux H.loc t ≤ 0 := H.finish.trans (by simp [Rig.amplitude, hp])
  have hinter (y : Y) (hy : rad y < b) : u (tx t y) = 0 := by
    have hm : 0 < mask a b (tx t y) := by
      unfold mask
      rw [sp_tx]
      exact smoothTransition.pos_of_pos
        (div_pos (sub_pos.mpr (by gcongr; exact rad_nonneg _)) H.diff)
    have hz := (H.slice right_mem_uIcc).eq_zero he y
    rw [loc, Pi.smul_apply, smul_eq_mul, mul_eq_zero, or_iff_right hm.ne'] at hz
    have h := (energy_mono (Nat.zero_le m)).trans (H.setting _ right_mem_uIcc _ hy.le).lower
    rw [hz, mul_zero, energy_zero] at h
    exact congrArg Prod.fst (norm_eq_zero.mp (sq_eq_zero_iff.mp (h.antisymm (sq_nonneg _))))
  have huv := (H.setting t right_mem_uIcc x hx).field.continuousAt
  have hz : Tendsto (fun d : ℝ => tx t (d • x)) (𝓝[<] 1) (𝓝 (tx t x)) := by
    have ht : Continuous (fun d : ℝ => tx t (d • x)) :=
      continuous_const.tx (continuous_id'.smul continuous_const)
    simpa only [one_smul] using (ht.tendsto 1).mono_left
      (nhdsWithin_le_nhds (s := Iio 1))
  apply tendsto_nhds_unique (huv.tendsto.comp hz)
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [Ioo_mem_nhdsLT (show (0:ℝ) < 1 by norm_num)] with d hd
  refine (hinter (d • x) ?_).symm
  rw [rad_smul, abs_of_pos hd.1]
  rarith [hd.1 * hx, hd.2 * H.large]

private lemma integral_energy {Q : Set Y} (hc : IsCompact Q) (hq : Q ⊆ disk a) :
    (∫ y in Q, energy A h m u (tx t y))
      ≤ area b * (R.D ^ 2 * (R.amplitude m p |t-s|)^2) := by
  have hw (y : Y) (hy : y ∈ Q) := H.setting t right_mem_uIcc y
    (le_trans (hq hy) H.gap.le)
  have he : ContinuousOn (fun y => energy A h m u (tx t y)) Q :=
    fun y hy => ((hw y hy).cd_energy.comp
      (continuousAt_const.tx continuousAt_id)).continuousWithinAt
  calc
    _ ≤ R.D * flux H.loc t := by
      refine (H.slice right_mem_uIcc).lower hc.measurableSet R.dpos.le
        (he.integrableOn_compact hc) fun y hy => ?_
      rw [loc, H.equals (by rw [sp_tx]; exact hq hy), one_smul]
      exact (hw y hy).lower
    _ ≤ _ := by rarith [H.finish * R.dpos]

end Window

/-! ## Pointwise readings -/

variable {x : Y} {w : List T}

section
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : X → E}

lemma pds_slice {l : List (Fin 3)} (hf : ContDiffAt ℝ l.length f (tx t x)) :
    pds l (fun y => f (tx t y)) x = pds (l.map Fin.succ) f (tx t x) := by
  induction l using List.reverseRecOn generalizing f with
  | nil => rfl
  | append_singleton l i ih =>
    rw [List.length_append, List.length_singleton, Nat.cast_add, Nat.cast_one] at hf
    have hf1 : ContDiffAt ℝ 1 f (tx t x) := hf.of_le le_add_self
    have ht : ContinuousAt (tx t) x := continuousAt_const.tx continuousAt_id
    have he : pd i (fun y => f (tx t y)) =ᶠ[𝓝 x] fun y => pd i.succ f (tx t y) := by
      filter_upwards [ht.eventually (hf1.eventually (by decide))] with y hy
      exact pd_tx_right (hy.differentiableAt (by decide)) i
    rw [pds_append, pds_cons, pds_nil, he.pds_eq, List.map_append, pds_append]
    exact ih (hf.pd i.succ le_rfl)

lemma pds_j1 (hf : ContDiffAt ℝ (w.length+1) f z) :
    pds w (j1 f) z = j1 (pds w f) z := by
  unfold j1
  rw [pds_prodMk (hf.of_le le_self_add) (hf.grad le_rfl)]
  unfold grad
  rw [pds_pi (fun i => hf.pd i le_rfl)]
  simp only [pds_pd_comm hf]

lemma j1_tree_le (hw : w ∈ words A m) (hp : 0 < h) (hh : h ≤ 1) :
    ‖j1 (pds w f) z‖ ≤ (h ^ m)⁻¹ * √(energy A h m f z) := by
  rw [le_inv_mul_iff₀ (by positivity), Real.le_sqrt (by positivity) energy_nonneg, mul_pow]
  exact (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity)
    (pow_le_pow_of_le_one hp.le hh (mem_words.mp hw).1) _) (sq_nonneg _)).trans
      (le_sumsq (f := fun w => j1 (pds w f) z) hw)

end

private lemma Setting.slice_cost (H : Setting R A h (n+3) L c u (tx t x))
    (hw : w ∈ words A n) :
    let f := fun y => j1 (pds w u) (tx t y)
    ContDiffAt ℝ 3 f x ∧
      jnorm 3 f x ≤ 27 * (h ^ (n+3))⁻¹ * √(energy A h (n+3) u (tx t x)) := by
  intro f
  obtain ⟨hw,ha⟩ := mem_words.mp hw
  have hp : ContDiffAt ℝ 4 (pds w u) (tx t x) :=
    H.field.pds w (by norm_cast; omega)
  have hj := j1_cd (m := 3) hp (by decide)
  have hd : ContDiffAt ℝ 3 f x := hj.fun_comp x (contDiffAt_const.tx contDiffAt_id)
  refine ⟨hd, ?_⟩
  rw [mul_assoc, show (27:ℝ) = max 1 (Fintype.card (Fin 3) : ℝ) ^ 3 by norm_num]
  refine jnorm_le_of_pds hd fun l hl => ?_
  dsimp only [f]
  rw [pds_slice (hj.of_le (by exact_mod_cast hl)), pds_j1 (hp.of_le
    (by rw [List.length_map]; norm_cast; omega)), ← pds_append]
  refine j1_tree_le (mem_words.mpr ⟨by simp; omega, fun i hi => ?_⟩) H.pos H.le
  rcases List.mem_append.mp hi with hi|hi
  · obtain ⟨j,_,rfl⟩ := List.mem_map.mp hi
    exact H.alphabet _ j.succ_ne_zero
  · exact ha i hi

private lemma mean_estimate {F E : Y → ℝ} {q K' : ℝ} (hq : 0 < q) (hk : 0 ≤ K')
    {Q : Set Y} (hc : IsCompact Q) (hs : Q ⊆ disk b)
    (hf : ContinuousOn F Q) (he : ContinuousOn E Q) (hn : ∀ y, 0 ≤ E y)
    (hF : ∀ y ∈ Q, F y ≤ K' * √(E y)) (hE : (∫ y in Q, E y) ≤ area b * q ^ 2) :
    (∫ y in Q, F y) ≤ K' * (area b * q) := by
  rw [← mul_le_mul_iff_right₀ (show 0 < 2*q by positivity)]
  have hq2 : ContinuousOn (fun _ => q ^ 2) Q := continuousOn_const
  have hv : volume.real Q ≤ area b :=
    measureReal_mono hs (isCompact_rad_le b).measure_ne_top
  calc
    _ ≤ ∫ y in Q, K' * (E y + q ^ 2) := by
      rw [← integral_const_mul]
      refine setIntegral_mono_on ((continuousOn_const.mul hf).integrableOn_compact hc)
        ((continuousOn_const.mul (he.add hq2)).integrableOn_compact hc)
        hc.measurableSet (fun y hy => ?_)
      rarith [hF y hy * hq, sq_nonneg (√(E y) - q) * hk, Real.sq_sqrt (hn y) * K']
    _ ≤ _ := by
      rw [integral_const_mul, integral_add (he.integrableOn_compact hc)
        (hq2.integrableOn_compact hc), setIntegral_const, smul_eq_mul]
      rarith [hv * hk * sq_nonneg q, hE * hk]

/-- Read any derivative through order n (together with its
first jet). The energy is run at order n+3; we pay the scale factor
of those three extra derivatives. -/
theorem Window.read [StressAPI] (H : Window R A h (n+3) L c u s t a b p)
    (hp : 0 < p) (hw : w ∈ words A n) {δ : ℝ} (hd : 0 < δ) (hx : rad x + 2*δ ≤ a) :
    ‖j1 (pds w u) (tx t x)‖ ≤
      (δ⁻¹ + 1)^3 * (27 * (h^(n+3))⁻¹ *
        (area b * (R.D * R.amplitude (n+3) p |t-s|))) := by
  let x' : Y := fun i => x i + δ
  have hx' : x ∈ Icc x x' := left_mem_Icc.mpr fun i => le_add_of_nonneg_right hd.le
  have hs : Icc x x' ⊆ disk a := by
    intro y hy
    have hnorm : ‖y - x‖ ≤ δ := by
      refine (pi_norm_le_iff_of_nonneg hd.le).mpr fun i => ?_
      rw [Pi.sub_apply, Real.norm_of_nonneg (sub_nonneg.mpr (hy.1 i))]
      exact sub_le_iff_le_add'.mpr (hy.2 i)
    have hl : rad (y-x) ≤ 2*δ :=
      (rad_le _).trans (mul_le_mul (Real.sqrt_le_iff.mpr (by norm_num)) hnorm
        (norm_nonneg _) (by norm_num))
    show rad y ≤ a
    rarith [rad_sub_rad_le y x, hl, hx]
  have hs' : Icc x x' ⊆ disk b := fun _ hy => le_trans (hs hy) H.gap.le
  have hset (y : Y) (hy : y ∈ Icc x x') := H.setting t right_mem_uIcc y (hs' hy)
  let f := fun y => j1 (pds w u) (tx t y)
  have hc (y : Y) (hy : y ∈ Icc x x') : ContDiffAt ℝ 3 f y :=
    ((hset y hy).slice_cost hw).1
  have hcube := Cube.estimate (m := 0) hd (fun i => by simp [x']) differentiable_id
    (fun _ => by simp) (f := f) (by simpa using hc) hx'
  rw [jnorm_zero, Fintype.card_fin, Nat.zero_add] at hcube
  have hh := (hset x hx').pos
  have hq : 0 < R.D * R.amplitude (n+3) p |t-s| :=
    mul_pos R.dpos (mul_pos hp (Real.exp_pos _))
  refine hcube.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  apply mean_estimate (E := fun y => energy A h (n+3) u (tx t y))
    hq (by positivity) isCompact_Icc hs'
  · exact fun y hy => (hc y hy).continuousAt_jnorm.continuousWithinAt
  · exact fun y hy => ((hset y hy).cd_energy.comp
      (continuousAt_const.tx continuousAt_id)).continuousWithinAt
  · exact fun _ => energy_nonneg
  · exact fun y hy => ((hset y hy).slice_cost hw).2
  · rw [mul_pow]
    exact H.integral_energy isCompact_Icc hs

/-! ## Linear extension for the exact inverse

To obtain an everywhere defined linear solution operator, consider
the evaluation of solutions at a given point. It suffices to solve on
a disk determined by this point. When unique, evaluation is well-defined
on the subspace of solvable data; extend it algebraically and symmetrize
to respect conjugation.
-/

variable {f g u' : X → I → ℂ}

lemma j2_add (hu : ContDiffAt ℝ 2 u z) (hv : ContDiffAt ℝ 2 u' z) :
    j2 (u + u') z = j2 u z + j2 u' z := by
  refine Prod.ext (Prod.ext rfl (funext fun i => ?_)) (funext fun i => funext fun j => ?_)
  · exact pds_add (l := [i]) (hu.of_le (by norm_num)) (hv.of_le (by norm_num))
  · exact pds_add (l := [i,j]) (hu.of_le (by norm_num)) (hv.of_le (by norm_num))

lemma residual_add (hu : ContDiffAt ℝ 2 u z) (hv : ContDiffAt ℝ 2 u' z) :
    residual c (u + u') z = residual c u z + residual c u' z := by
  simp only [residual, j2_add hu hv, LC.resid_add]

lemma j2_clm (l : U →L[ℝ] U) (hu : ContDiffAt ℝ 2 u z) :
    j2 (fun y => l (u y)) z =
      ((l (j2 u z).1.1, fun i => l ((j2 u z).1.2 i)), fun i j => l ((j2 u z).2 i j)) := by
  refine Prod.ext (Prod.ext rfl (funext fun i => ?_)) (funext fun i => funext fun j => ?_)
  · exact pds_clm_comp (l := [i]) l (hu.of_le (by norm_num))
  · exact pds_clm_comp (l := [i,j]) l (hu.of_le (by norm_num))

lemma j2_smul (r : ℂ) (hu : ContDiffAt ℝ 2 u z) :
    j2 (r • u) z = r • j2 u z :=
  j2_clm (ContinuousLinearMap.lsmul ℝ ℂ r) hu

lemma residual_smul (r : ℂ) (hu : ContDiffAt ℝ 2 u z) :
    residual c (r • u) z = r • residual c u z := by
  rw [residual, j2_smul r hu, LC.resid_smul]
  rfl

lemma j2_star (hu : ContDiffAt ℝ 2 u z) : j2 (star u) z = star (j2 u z) :=
  j2_clm (starL' ℝ).toContinuousLinearMap hu

private lemma realMat_star (m : Matrix I I ℝ) (v : U) :
    m.map Complex.ofReal *ᵥ star v = star (m.map Complex.ofReal *ᵥ v) := by
  funext i
  simp [Matrix.mulVec, dotProduct]

lemma resid_star (l : C) (j : Jet2 U) :
    l.toComplex.resid (star j) = star (l.toComplex.resid j) := by
  simp only [LC.resid, boxJet, LC.lower, LC.b, LC.c, LC.toComplex,
    star_neg, star_add, star_sum, star_smul, star_trivial,
    Prod.fst_star, Prod.snd_star, Pi.star_apply, realMat_star]

lemma residual_star (hu : ContDiffAt ℝ 2 u z) :
    residual c (star u) z = star (residual c u z) := by
  rw [residual, j2_star hu, resid_star]; rfl

lemma j2_zero : j2 (0 : X → U) z = 0 := by
  simpa using j2_smul (u := (0 : X → U)) (z := z) 0 contDiffAt_const

lemma residual_zero : residual c 0 z = 0 := by
  simpa using residual_smul (c := c) (u := 0) (z := z) 0 contDiffAt_const

def Sol (c : X → C) (s t b : ℝ) (f u : X → U) : Prop :=
  ∀ r ∈ Icc s t, ∀ x : Y, rad x ≤ b →
    ContDiffAt ℝ 2 u (tx r x) ∧
    residual c u (tx r x) = f (tx r x) ∧
    (r = s → (j2 u (tx r x)).1 = 0)

namespace Sol

lemma zero : Sol c s t b 0 0 :=
  fun _ _ _ _ => ⟨contDiffAt_const, residual_zero, fun _ => congrArg Prod.fst j2_zero⟩

lemma add (h : Sol c s t b f u) (h' : Sol c s t b g u') :
    Sol c s t b (f+g) (u+u') := by
  intro r hr x hx
  obtain ⟨hu,he,hi⟩ := h r hr x hx
  obtain ⟨hu',he',hi'⟩ := h' r hr x hx
  exact ⟨hu.add hu', by rw [residual_add hu hu', he, he', Pi.add_apply],
    fun h => by rw [j2_add hu hu', Prod.fst_add, hi h, hi' h, add_zero]⟩

lemma smul (h : Sol c s t b f u) (p : ℂ) : Sol c s t b (p • f) (p • u) := by
  intro r hr x hx
  obtain ⟨hu,he,hi⟩ := h r hr x hx
  exact ⟨hu.const_smul p, by rw [residual_smul p hu, he, Pi.smul_apply],
    fun h => by rw [j2_smul p hu, Prod.smul_fst, hi h, smul_zero]⟩

lemma sub (h : Sol c s t b f u) (h' : Sol c s t b g u') :
    Sol c s t b (f-g) (u-u') := by
  simpa [sub_eq_add_neg] using h.add (h'.smul (-1))

lemma conj (h : Sol c s t b f u) : Sol c s t b (star f) (star u) := by
  intro r hr x hx
  obtain ⟨hu,he,hi⟩ := h r hr x hx
  exact ⟨(starL' ℝ).contDiff.contDiffAt.fun_comp _ hu, by rw [residual_star hu, he, Pi.star_apply],
    fun h => by rw [j2_star hu, Prod.fst_star, hi h, star_zero]⟩

end Sol

private def solvable (c : X → C) (s t b : ℝ) : Submodule ℂ (X → U) where
  carrier := {f | ∃ u, Sol c s t b f u}
  zero_mem' := ⟨_, Sol.zero⟩
  add_mem' := fun ⟨_,hu⟩ ⟨_,hv⟩ => ⟨_, Sol.add hu hv⟩
  smul_mem' := fun p _ ⟨_,hu⟩ => ⟨_, Sol.smul hu p⟩

private def reflect (l : (X → U) →ₗ[ℂ] U) : (X → U) →ₗ[ℂ] U where
  toFun f := star (l (star f))
  map_add' := by simp
  map_smul' := by simp [star_smul]

def UniqueValue (c : X → C) (s t b : ℝ) (z : X) : Prop :=
  ∀ u, Sol c s t b 0 u → u z = 0

private lemma exists_eval (hun : UniqueValue c s t b z) :
    ∃ l : (X → U) →ₗ[ℂ] U, (∀ f, star (l f) = l (star f)) ∧
      ∀ f u, Sol c s t b f u → l f = u z := by
  let S := solvable c s t b
  choose U' hU using show ∀ f : S, ∃ u, Sol c s t b f u from fun f => f.prop
  have unique (f : S) (u : X → U) (hu : Sol c s t b f u) : U' f z = u z := by
    have h := (hU f).sub hu
    rw [sub_self] at h
    exact sub_eq_zero.mp (hun _ h)
  let l' : S →ₗ[ℂ] U :=
    { toFun := fun f => U' f z
      map_add' := fun f g => unique (f + g) _ ((hU f).add (hU g))
      map_smul' := fun r f => unique (r • f) _ ((hU f).smul r) }
  obtain ⟨l,hl⟩ := l'.exists_extend
  have he (f u) (hu : Sol c s t b f u) : l f = u z :=
    (LinearMap.congr_fun hl (⟨f, u, hu⟩ : S)).trans (unique _ _ hu)
  refine ⟨(2:ℂ)⁻¹ • (l + reflect l), fun f => ?_, fun f u hu => ?_⟩
  · change star ((2:ℂ)⁻¹ • (l f + star (l (star f)))) =
      (2:ℂ)⁻¹ • (l (star f) + star (l (star (star f))))
    simp [star_smul, add_comm]
  · change (2:ℂ)⁻¹ • (l f + star (l (star f))) = _
    rw [he f _ hu, he _ _ hu.conj, Pi.star_apply, star_star,
      ← two_smul ℂ, inv_smul_smul₀ (by norm_num)]

/-- Minimal evaluation disk. -/
def baseDisk (z : X) := max (0.12:ℝ) (rad (sp z))

structure Response (c : X → C) (s : ℝ) (g : (X → U) →ₗ[ℂ] (X → U)) : Prop where
  conj (f : X → U) : star (g f) = g (star f)
  zero (f : X → U) (z : X) : z 0 ≤ s → g f z = 0
  eval (f u : X → U) (z : X) : s < z 0 → UniqueValue c s (z 0) (baseDisk z) z →
    Sol c s (z 0) (baseDisk z) f u → g f z = u z

lemma exists_response (c : X → C) (s : ℝ) : ∃ g, Response c s g := by
  have h (z : X) : ∃ l : (X → U) →ₗ[ℂ] U,
      (∀ f, star (l f) = l (star f)) ∧
      (z 0 ≤ s → l = 0) ∧
      (s < z 0 → UniqueValue c s (z 0) (baseDisk z) z →
        ∀ f u, Sol c s (z 0) (baseDisk z) f u → l f = u z) := by
    by_cases hz : s < z 0 ∧ UniqueValue c s (z 0) (baseDisk z) z
    · obtain ⟨l,hl,he⟩ := exists_eval hz.2
      exact ⟨l, hl, fun h => (not_le.mpr hz.1 h).elim, fun _ _ => he⟩
    · exact ⟨0, by simp, fun _ => rfl, fun h h' => (hz ⟨h,h'⟩).elim⟩
  choose l hl h0 he using h
  exact ⟨LinearMap.pi l, fun f => funext fun z => hl z f,
    fun f z hz => show l z f = 0 by rw [h0 z hz, LinearMap.zero_apply],
    fun f u z hz hu => he z hz hu f u⟩

/-- A basic level of coefficient control. -/
structure Fair (R : Rig I) (c : X → C) (z : X) : Prop where
  mem : (c z).a ∈ R.G
  coeff : ContDiffAt ℝ 1 c z
  normalized : ∀ᶠ y in 𝓝 z, (c y).a 0 0 = -1
  value : ‖c z‖ ≤ R.B
  deriv (i : T) : ‖pd i c z‖ ≤ R.B

lemma Fair.setting_zero (hc : Fair R c z) (hu : ContDiffAt ℝ 2 u z) :
    Setting R Finset.univ 1 0 1 c u z where
  alphabet _ _ := Finset.mem_univ _
  pos := zero_lt_one
  le := le_rfl
  loss := zero_lt_one
  bound := R.bound
  small := by norm_num
  cd := hc.coeff.of_le (by decide)
  normalized := hc.normalized
  value := hc.value
  deriv i w hw := by
    cases w with
    | nil => simpa using hc.deriv i
    | cons => simp at hw
  mem := hc.mem
  coeff := hc.coeff
  field := by simpa using hu

structure FairDisk (R : Rig I) (c : X → C) (s t a b : ℝ) : Prop where
  pos : 0 < a
  small : a < 0.12
  large : 0.12 ≤ b
  fair : ∀ r ∈ Icc s t, ∀ x : Y, rad x ≤ b → Fair R c (tx r x)
  out : ∀ r ∈ Icc s t, ∀ x : Y, rad x ∈ Icc a b →
    ∀ v, (Gate.waveCone (c (tx r x)).a).causal v → 0 ≤ x ⬝ᵥ sp v

lemma FairDisk.unique [Gate.StressAPI] (hc : FairDisk R c s t a b)
    (ht : z 0 ∈ Icc s t) (hz : rad (sp z) ≤ b) :
    UniqueValue c s (z 0) (baseDisk z) z := by
  have hb : baseDisk z ≤ b := max_le hc.large hz
  intro u hu
  have hw : Window R Finset.univ 1 0 1 c u s (z 0) a (baseDisk z) 0 := by
    refine ⟨hc.pos, hc.small.trans_le (le_max_left ..), ?_, ?_, ?_, ?_⟩
    · rw [uIcc_of_le ht.1]
      intro r hr x hx
      exact (hc.fair _ ⟨hr.1,hr.2.trans ht.2⟩ _ (hx.trans hb)).setting_zero (hu _ hr _ hx).1
    · rw [uIcc_of_le ht.1]
      intro r hr x hx
      exact .inl ⟨ht.1, hc.out _ ⟨hr.1,hr.2.trans ht.2⟩ _ ⟨hx.1,hx.2.trans hb⟩⟩
    · intro x hx
      have hj : j1 u (tx s x) = 0 := (hu _ (left_mem_Icc.mpr ht.1) _ hx).2.2 rfl
      rw [energy_zero, hj, norm_zero]
    · rw [uIcc_of_le ht.1]
      intro r hr x hx
      rw [force, sumsq_zero, pds_nil, (hu _ hr _ hx).2.1, Pi.zero_apply, norm_zero]
      simp [Rig.amplitude]
  simpa using hw.vanish rfl (x := sp z) (le_max_right ..)

lemma Response.agree [Gate.StressAPI] {G : (X → U) →ₗ[ℂ] (X → U)}
    (hg : Response c s G) (hc : FairDisk R c s t a b) (hu : Sol c s t b f u)
    (ht : z 0 ∈ Icc s t) (hz : rad (sp z) ≤ b) : G f z = u z := by
  rcases lt_or_eq_of_le ht.1 with h|h
  · exact hg.eval f u z h (hc.unique ht hz) (fun r hr x hx =>
      hu r ⟨hr.1,hr.2.trans ht.2⟩ x (hx.trans (max_le hc.large hz)))
  · rw [hg.zero f z h.ge]
    have he : u (tx (z 0) (sp z)) = 0 :=
      congrArg Prod.fst ((hu _ ht _ hz).2.2 h.symm)
    simpa using he.symm

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.Ch.Tree
