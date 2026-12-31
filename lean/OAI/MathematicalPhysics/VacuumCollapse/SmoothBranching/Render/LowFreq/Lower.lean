module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Render.LowFreq.API
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Render.SystemAPI
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Cyl.Masks
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Cyl.Basic
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManJNormOps
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Render.High.Window
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Render.BridgeAPI
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Render.CutHelpers
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.CubeOps
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.CubeSmooth
import Mathlib.Analysis.LocallyConvex.Separation

/-!
# The low-frequency prescription

Cf. Zb5 and V.C2.3–4. This file reduces the uniform prescription to *individual* frozen
tape stencils which work at the stationary reference points.

A stencil is required to act continuously in the product topology.
Being approximate is tested only on the center period. Thus this
property (slightly relaxed) persists on a neighborhood, by compactness
of a tape ball in the product topology and locality of the system.

On the compact family we blend good stencils via smooth cutoffs,
using finitely many scalar tests. To keep equivariance for
nonstationary backgrounds, apply a cutoff on the **input tape**:
each tape sample is modulated by its local cutoff. At a stationary
background this reduces to an ordinary convex combination. And the
accuracy extends again by compactness and locality, now to the
nonstationary backgrounds with slow pacing allowed in the prescription.

Then we construct those frozen stencils, using joint density and the
preliminary high-pass solves. As in the manuscript we use smoothness
of low-pass targets and twists. In this uniformly local version it helps
to have encodings by finitely many readings per cell (tapes), and to use
windowed discrete Fourier series on tapes to assemble the twisted responses.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Render.LowFreq

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

noncomputable section

open scoped VacuumCollapse.Extensions.Matrix FilterAll

open Cyl Ultra Set Filter
open scoped ContDiff Topology Matrix.Norms.Elementwise FastInstances FastInstances.Elementwise
sb_fix_matrix
open scoped ModuleShortcut SystemCache

section

/-!
# Preparing the low prescription

Some tools independent of the specific operator in the joint system:

* `Bank` API, including reading and writing a tape of finite width.
* `Frame`: decomposing a tape into finitely many twists with slowly varying
  amplitudes, and synthesizing outputs from mode-by-mode solutions.
* `Splice`: pasting controls with dyadic partition weights; uniform
  estimates as well as growth control. Also a way to vary the twist.
* Testing errors by local convergence on one period.
-/

variable {c : Mode}

theorem validLoc {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (s : ℝ) : (hLoc (n := 4) (E := E) s).Valid := loc_valid _

theorem validForceH {s : ℝ} : (forceH c s).Valid :=
  (validLoc _).prod (capG_valid (validLoc _))

theorem cap_all (f : Tensor) : Cap (-1) f := by
  intro x hx
  have hp := rad_pos_iff.mpr hx.1
  have hn : |x 0| ≤ rad x := (norm_le_pi_norm x 0).trans (norm_le_rad _)
  have hl : -1 ≤ lat x := by
    rw [lat, le_div_iff₀ hp, neg_one_mul]
    exact (abs_le.mp hn).1
  exact (hx.2.not_ge hl).elim

theorem bank_exists [Cap.HighAPI] (hα : IsCut c.α) (levels : Finset ℝ) :
    ∃ C > 0, ∀ ε > 0, ∃ b : Bank, b.Good c ∧ ∀ s ∈ levels,
      (forceH c s).op (forceH c s) b.filter C ∧
      (forceH c s).op (forceH c (s - 1)) (fun f => f - b.filter f) ε := by
  obtain ⟨C, hC, hc⟩ := Cap.HighAPI.screen (EAlg.Ten ℝ) (.inl rfl) levels
  obtain ⟨D, hD, hd⟩ := Cap.HighAPI.screen_cut (V 4) hα (levels.image (· - 1))
  refine ⟨max C D, by positivity, fun ε he => ?_⟩
  obtain ⟨P, hP, h₁⟩ := hc ε he
  obtain ⟨Q, hQ, h₂⟩ := hd ε he
  refine ⟨⟨P, Q⟩, ⟨hP, hQ⟩, fun s hs => ?_⟩
  specialize h₁ s hs
  specialize h₂ (s - 1) (Finset.mem_image_of_mem _ hs)
  constructor
  · refine ⟨by positivity, fun f r hf => ?_⟩
    have hr := validForceH.nonneg hf
    exact ⟨(validLoc _).mono (h₁ (cap_all f.1) hf.1).1
      (mul_le_mul_of_nonneg_right (le_max_left ..) hr),
      hQ.write_cap _, (validLoc _).mono (h₂ hf.2.1 hf.2.2).1
      (mul_le_mul_of_nonneg_right (le_max_right ..) hr)⟩
  · exact ⟨he.le, fun f r hf => ⟨(h₁ (cap_all f.1) hf.1).2,
      hf.2.1.sub (hQ.write_cap _), (h₂ hf.2.1 hf.2.2).2⟩⟩

/-! ## Tape -/

@[expose] public section

abbrev Tape (I : Type) := ℤ → I → ℝ

variable {I : Type}

def tape (I : Type) : Gauge (Tape I) :=
  Gauge.pi (fun _ => Gauge.pi (fun _ => Gauge.ofNorm))

theorem tape_valid : (tape I).Valid :=
  Gauge.pi_valid fun _ => Gauge.pi_valid fun _ => Gauge.ofNorm_valid

theorem tape_ball {x : Tape I} {r} : tape I x r ↔ 0 ≤ r ∧ ∀ n i, |x n i| ≤ r :=
  ⟨fun h => ⟨h.1, fun n => (h.2 n).2⟩, fun h => ⟨h.1, fun n => ⟨h.1, h.2 n⟩⟩⟩

theorem entry_le {x : Tape I} {r} (h : tape I x r) : ∀ n i, |x n i| ≤ r :=
  (tape_ball.mp h).2

def slide (n : ℤ) : Tape I →ₗ[ℝ] Tape I where
  toFun x i := x (i + n)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem slide_add (j k : ℤ) (x : Tape I) : slide (j + k) x = slide j (slide k x) :=
  funext fun n => congrArg x (add_assoc n j k).symm

theorem slide_bound {x : Tape I} {r} (h : tape I x r) (n : ℤ) : tape I (slide n x) r :=
  ⟨h.1, fun _ => h.2 _⟩

theorem extract_compact {X : Type} [TopologicalSpace X] {K : Set X}
    (hK : IsCompact K) {x : Hy X} (hx : Ev (x ∈ K)) :
    ∃ a ∈ K, Near (𝓝 a) x :=
  hK.ultrafilter_le_nhds (ultra.map @x) (le_principal_iff.mpr hx)

theorem tape_compact {r : ℝ} (hr : 0 ≤ r) : IsCompact {x | tape I x r} := by
  simp only [tape_ball, hr, true_and, abs_le]
  have hc : IsCompact {f : I → ℝ | ∀ i, f i ∈ Icc (-r) r} :=
    isCompact_pi_infinite fun _ => isCompact_Icc
  exact isCompact_pi_infinite (fun _ : ℤ => hc)

theorem tape_extract {x : Hy (Tape I)} {r : ℝ} (h : Ev (tape I x r)) :
    ∃ y, tape I y r ∧ Near (𝓝 y) x :=
  extract_compact (tape_compact (tape_valid.nonneg h.exists.choose_spec)) h

/-! ## Bank action -/

variable (b : Bank)

abbrev Bank.Chan := Fin b.stress.m ⊕ Fin b.div.m

def Bank.read : Force →ₗ[ℝ] Tape b.Chan where
  toFun f n := Sum.elim (b.stress.read f.1 n) (b.div.read f.2 n)
  map_add' f g := by
    funext n i
    simp only [Prod.fst_add, Prod.snd_add, map_add, Pi.add_apply]
    cases i <;> rfl
  map_smul' s f := by
    funext n i
    simp only [Prod.smul_fst, Prod.smul_snd, map_smul, Pi.smul_apply]
    cases i <;> rfl

def select {J : Type} (f : J → I) : Tape I →ₗ[ℝ] Tape J where
  toFun x n := x n ∘ f
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def Bank.write : Tape b.Chan →ₗ[ℝ] Force :=
  (b.stress.write ∘ₗ select Sum.inl).prod (b.div.write ∘ₗ select Sum.inr)

theorem Bank.filter_eq (f : Force) : b.filter f = b.write (b.read f) := rfl

variable {b} {r : ℝ}

theorem Bank.Good.read_scroll (hb : b.Good c) (f : Force) (n : ℤ) :
    b.read (scroll n f) = slide n (b.read f) := by
  funext j i
  cases i with
  | inl i => exact congrFun (congrFun (hb.stress.read_scroll n f.1) j) i
  | inr i => exact congrFun (congrFun (hb.div.read_scroll n f.2) j) i

theorem Bank.Good.write_slide (hb : b.Good c) (x) (n : ℤ) :
    b.write (slide n x) = scroll n (b.write x) :=
  Prod.ext (hb.stress.write_scroll n (select Sum.inl x)) (hb.div.write_scroll n (select Sum.inr x))

theorem Bank.Good.read_bound (hb : b.Good c) (s : ℝ) :
    ((forceH c s).op (tape b.Chan)).mem b.read := by
  obtain ⟨C, h₁⟩ := hb.stress.read_bound s
  obtain ⟨D, h₂⟩ := hb.div.read_bound (s - 1)
  have hp := h₁.1.trans (le_max_left C D)
  refine ⟨max C D, hp, fun f r hf => tape_ball.mpr
    ⟨mul_nonneg hp (validForceH.nonneg hf), fun n i => ?_⟩⟩
  cases i with
  | inl i =>
    have h : ‖b.stress.read f.1 n‖ ≤ C * r := (h₁.2 hf.1).2 n
    exact (norm_le_pi_norm _ i).trans (h.trans
      (mul_le_mul_of_nonneg_right (le_max_left ..) (validForceH.nonneg hf)))
  | inr i =>
    have h : ‖b.div.read f.2 n‖ ≤ D * r := (h₂.2 hf.2.2).2 n
    exact (norm_le_pi_norm _ i).trans (h.trans
      (mul_le_mul_of_nonneg_right (le_max_right ..) (validForceH.nonneg hf)))

theorem select_bound {J : Type} [Fintype J] (f : J → I)
    {x : Tape I} (h : tape I x r) :
    Gauge.pi (fun _ => Gauge.ofNorm) (select f x) r :=
  ⟨h.1, fun n => (pi_norm_le_iff_of_nonneg h.1).mpr fun i => entry_le h n (f i)⟩

theorem Bank.Good.write_bound (hb : b.Good c) (k : ℕ) :
    ((tape b.Chan).op (forceC c k)).mem b.write := by
  obtain ⟨C, h₁⟩ := hb.stress.write_bound k
  obtain ⟨D, h₂⟩ := hb.div.write_bound k
  exact ⟨max C D, h₁.1.trans (le_max_left ..), fun x _ hx =>
    ⟨(cdGauge_valid _).mono (h₁.2 (select_bound Sum.inl hx))
      (mul_le_mul_of_nonneg_right (le_max_left ..) hx.1),
      hb.div.write_cap _, (cdGauge_valid _).mono (h₂.2 (select_bound Sum.inr hx))
      (mul_le_mul_of_nonneg_right (le_max_right ..) hx.1)⟩⟩

theorem Bank.Good.filter_mem (hb : b.Good c) (s : ℝ) (k : ℕ) :
    ((forceH c s).op (forceC c k)).mem b.filter := by
  obtain ⟨_, h₁⟩ := hb.read_bound s
  obtain ⟨_, h₂⟩ := hb.write_bound k
  have h := Gauge.op_comp h₂ h₁
  exact ⟨_, h⟩

/-! ### Finite dependence -/

theorem cell {n : ℕ} {x : V n} (hx : x ≠ 0) :
    ∃ i : ℤ, x ∈ band (shift i) (shift (i + 1)) := by
  let y := ell x / Real.log 2
  have hp := Real.log_pos (by norm_num : (1 : ℝ) < 2)
  refine ⟨⌊y⌋, hx, (le_div_iff₀ hp).mp (Int.floor_le y), ?_⟩
  rw [shift, Int.cast_add, Int.cast_one]
  exact (div_le_iff₀ hp).mp (Int.lt_floor_add_one y).le

theorem shift_strict : StrictMono shift :=
  fun _ _ h => mul_lt_mul_of_pos_right (Int.cast_lt.mpr h) (Real.log_pos (by norm_num))

def core (p : ℕ) : Set (V 4) := band 0 (shift p)

theorem near_core {p : ℕ} {x} (hx : x ∈ core p) :
    ∀ᶠ y in 𝓝 x, ∃ i ∈ Icc (-1) (p : ℤ), y ∈ band (shift i) (shift (i + 1)) := by
  have lo : shift (-1) < ell x :=
    lt_of_lt_of_le ((shift_strict (by decide : (-1 : ℤ) < 0)).trans_eq shift_zero) hx.2.1
  have hi := hx.2.2.trans_lt (shift_strict (lt_add_one _))
  filter_upwards [eventually_ne_nhds hx.1,
    (contDiffAt_ell (m := 0) hx.1).continuousAt.eventually (Ioo_mem_nhds lo hi)]
    with y hy he
  obtain ⟨i, hi⟩ := cell hy
  have hl := shift_strict.lt_iff_lt.mp (he.1.trans_le hi.2.2)
  have hr := shift_strict.lt_iff_lt.mp (hi.2.1.trans_lt he.2)
  exact ⟨i, ⟨by omega, by omega⟩, hi⟩

theorem Bank.Good.write_local (hb : b.Good c) (p : ℕ) :
    ∃ width : ℕ, ∀ a a' : Tape b.Chan, (∀ i : ℤ, |i| ≤ width → a i = a' i) →
      ∀ x ∈ core p, (b.write a).1 =ᶠ[𝓝 x] (b.write a').1 ∧
        (b.write a).2 =ᶠ[𝓝 x] (b.write a').2 := by
  obtain ⟨M, h₁⟩ := hb.stress.write_local
  obtain ⟨N, h₂⟩ := hb.div.write_local
  refine ⟨p + 1 + M.toNat + N.toNat, fun a a' he x hx => ?_⟩
  constructor
  · filter_upwards [near_core hx] with y hy
    obtain ⟨i, ⟨hl, hr⟩, hy⟩ := hy
    refine h₁ i (select Sum.inl a) (select Sum.inl a') ?_ hy
    rintro j ⟨h₃, h₄⟩
    exact congrArg (· ∘ Sum.inl) (he j (by rw [abs_le]; omega))
  · filter_upwards [near_core hx] with y hy
    obtain ⟨i, ⟨hl, hr⟩, hy⟩ := hy
    refine h₂ i (select Sum.inr a) (select Sum.inr a') ?_ hy
    rintro j ⟨h₃, h₄⟩
    exact congrArg (· ∘ Sum.inr) (he j (by rw [abs_le]; omega))

theorem continuous_write_screen {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {α} {P : Cap.Screen E} (h : P.Good α) : Continuous P.write := by
  classical
  apply continuous_pi
  intro x
  by_cases hx : x = 0
  · subst x
    exact continuous_const.congr (fun a => (h.write_smooth a).at_zero.symm)
  obtain ⟨i, hi⟩ := cell hx
  obtain ⟨N, hN⟩ := h.write_local
  let s := Icc (i - N) (i + N)
  let extend : (s → Fin P.m → ℝ) →ₗ[ℝ] Tape (Fin P.m) := {
    toFun := fun a j => if hj : j ∈ s then a ⟨j, hj⟩ else 0
    map_add' := fun a b => funext fun j => by
      rw [Pi.add_apply]; split; exact rfl; exact (add_zero _).symm
    map_smul' := fun r a => funext fun j => by
      rw [Pi.smul_apply]; split; exact rfl; exact (smul_zero _).symm
  }
  have he := (P.write.comp extend).continuous_of_finiteDimensional
  have hr : Continuous (fun a : Tape (Fin P.m) => (fun j : s => a j)) :=
    continuous_pi fun _ => continuous_apply _
  apply ((continuous_apply x).comp (he.comp hr)).congr
  intro a
  refine hN i (extend (fun j => a j)) a (fun j hj => ?_) hi
  exact dite_eq_left hj

theorem continuous_select {J : Type} (f : J → I) : Continuous (select f) :=
  continuous_pi fun j => continuous_pi fun i => (continuous_apply (f i)).comp (continuous_apply j)

theorem Bank.Good.continuous_write (hb : b.Good c) : Continuous b.write :=
  ((continuous_write_screen hb.stress).comp (continuous_select Sum.inl)).prodMk
    ((continuous_write_screen hb.div).comp (continuous_select Sum.inr))

end

variable {I : Type} {r : ℝ}

/-! ## Slowly varying twist readings

Lift `High.Window` to a finite-width tape; one mode per channel and frequency,
with its own twist signal. The coefficients are linear functions of the tape.
-/

structure Frame (I J : Type) [Fintype J] (p width : ℕ) (δ : ℝ) where
  z : J → Circle
  signal : J → Fin 2 → Tape I
  unit j i : tape I (signal j i) 1
  twist j : Twisted (slide p) (z j) (signal j)
  coeff : J → ℤ → Tape I →ₗ[ℝ] ℂ
  cont j n : Continuous (coeff j n)
  shift j n x : coeff j n (slide p x) = (z j : ℂ) * coeff j (n + p) x
  recover x (m : ℤ) : |m| ≤ width →
    (∑ j, cscale (coeff j 0 x) (signal j) 0) m = x m
  K : ℝ
  K_pos : 0 < K
  bound {x} : tape I x 1 → ∀ n, 2 * ∑ j, ‖coeff j n x‖ ≤ K
  slow {x} : tape I x 1 → ∀ n, 2 * ∑ j, ‖coeff j n x - coeff j 0 x‖ ≤ δ * |(n : ℝ)|

/-- A single-channel signal. -/
def tone [DecidableEq I] (i : I) (z : Circle) (k : Fin 2) : Tape I :=
  fun n j => if i = j then cscaleMat ((z : ℂ) ^ n) k 0 else 0

theorem scale_tone [DecidableEq I] (i : I) (z : Circle) (a : ℂ) (k : Fin 2) (n) (j : I) :
    cscale a (tone i z) k n j =
      if i = j then cscaleMat (a * (z : ℂ) ^ n) k 0 else 0 := by
  rcases show k = 0 ∨ k = 1 from by omega with rfl | rfl
  · rw [cscale_fst, Pi.sub_apply, Pi.sub_apply]
    simp only [Pi.smul_apply, tone, smul_eq_mul]
    split
    · exact (Complex.mul_re ..).symm
    · simp
  · rw [cscale_snd, Pi.add_apply, Pi.add_apply]
    simp only [Pi.smul_apply, tone, smul_eq_mul]
    split
    · rw [add_comm]
      exact (Complex.mul_im ..).symm
    · simp

def lane (i : I) : Tape I →ₗ[ℝ] (ℤ → ℝ) where
  toFun x n := x n i
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem frame_exists (I : Type) [Fintype I] (p width : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ (J : Type) (_ : Fintype J), Nonempty (Frame I J p width δ) := by
  classical
  let N := 1 + 2 * (Fintype.card I : ℝ)
  have hN : 0 < N := by unfold N; positivity
  obtain ⟨W⟩ := High.Window.exists_window width (div_pos hδ hN)
  have count (f : I → ℝ) {r : ℝ} (hr : 0 ≤ r) (hf : ∀ i, f i ≤ r) :
      2 * ∑ i, f i ≤ N * r := by
    apply (mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun i _ => hf i)) (by norm_num)).trans
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_left zero_le_one) hr
  refine ⟨I × Fin W.N, inferInstance, ⟨{
    z := fun j => W.z j.2 ^ (p : ℤ)
    signal := fun j => tone j.1 (W.z j.2)
    unit := ?_
    twist := ?_
    coeff := fun j n => (W.a j.2 n).comp (lane j.1)
    cont := fun j n => (W.cont j.2 n).comp
      (continuous_pi fun m => (continuous_apply j.1).comp (continuous_apply m))
    shift := ?_
    recover := ?_
    K := N * W.K
    K_pos := mul_pos hN W.K_pos
    bound := ?_
    slow := ?_
  }⟩⟩
  · intro j k
    refine tape_ball.mpr ⟨zero_le_one, fun n i => ?_⟩
    rw [tone]
    split
    · exact (abs_cscaleMat_le ..).trans (by simp)
    · exact (abs_zero).trans_le zero_le_one
  · intro j k
    funext n i
    rw [scale_tone, Circle.coe_zpow, mul_comm, ← zpow_add₀ (W.z _).coe_ne_zero]
    rfl
  · intro j n x
    rw [Circle.coe_zpow]
    exact W.shift j.2 n p (lane j.1 x)
  · intro x m hm
    funext i
    rw [Finset.sum_apply, Finset.sum_apply, Fintype.sum_prod_type]
    simp only [scale_tone, LinearMap.comp_apply]
    rw [Finset.sum_eq_single i]
    · simp only [ite_true]
      change ∑ k, (W.a k 0 (lane i x) * (W.z k : ℂ) ^ m).re = _
      simp only [mul_comm (W.a _ _ _)]
      rw [← Complex.re_sum, W.recover _ _ _ (by rwa [sub_zero]), Complex.ofReal_re]
      rfl
    · exact fun j _ hj => Finset.sum_eq_zero (fun _ _ => ite_eq_right hj)
    · simp
  · intro x hx n
    rw [Fintype.sum_prod_type]
    exact count _ W.K_pos.le fun i => W.bound (lane i x) (fun m => entry_le hx m i) n
  · intro x hx n
    rw [Fintype.sum_prod_type, show δ * |(n : ℝ)| = N * (δ / N * |(n : ℝ)|) by
      rw [← mul_assoc, mul_div_cancel₀ _ hN.ne']]
    apply count _ (by positivity)
    intro i
    have h := W.slow (lane i x) (fun m => entry_le hx m i) n 0
    rw [Int.cast_zero, sub_zero] at h
    exact h

namespace Frame

variable {J E F : Type} [Fintype J] [AddCommGroup E] [Module ℝ E] [AddCommGroup F] [Module ℝ F]
variable {p width : ℕ} {δ : ℝ} (W : Frame I J p width δ)

/-- Assembly with the coefficients as of cell `n` (can be any cell).
The `v` are mode responses; the signal family itself is the case of the
identity response. -/
def mix (n : ℤ) (v : J → Fin 2 → E) : Tape I →ₗ[ℝ] E where
  toFun x := ∑ j, cscale (W.coeff j n x) (v j) 0
  map_add' _ _ := by simp only [map_add, cscale_add, Pi.add_apply, Finset.sum_add_distrib]
  map_smul' _ _ := by
    simp only [map_smul, Complex.real_smul, cscale_mul, cscale_real, Pi.smul_apply,
      ← Finset.smul_sum, RingHom.id_apply]

theorem mix_apply (n) (v : J → Fin 2 → E) (x) :
    W.mix n v x = ∑ j, cscale (W.coeff j n x) (v j) 0 := rfl

attribute [irreducible] mix

theorem coeff_local (j : J) (n : ℤ) :
    ∀ᶠ r : ℕ in atTop, ∀ x : Tape I, (∀ i : ℤ, |i| ≤ r → x i = 0) → W.coeff j n x = 0 := by
  suffices hex : ∃ r : ℕ, ∀ x : Tape I, (∀ i : ℤ, |i| ≤ r → x i = 0) → W.coeff j n x = 0 by
    obtain ⟨r,h⟩ := hex
    exact (eventually_ge_atTop r).mono fun _ hr x hx => h x fun i hi => hx i (by omega)
  by_contra! h
  choose x hx hne using h
  let y r := ‖W.coeff j n (x r)‖⁻¹ • x r
  have hy : Tendsto y atTop (𝓝 0) := by
    refine tendsto_pi_nhds.mpr fun i => tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop i.natAbs] with r hr
    change 0 = ‖W.coeff j n (x r)‖⁻¹ • x r i
    rw [hx r i (by rw [abs_le]; omega), smul_zero]
  have ht := (((W.cont j n).tendsto _).comp hy).norm
  rw [map_zero, norm_zero] at ht
  obtain ⟨r,hr⟩ := (ht.eventually (gt_mem_nhds zero_lt_one)).exists
  change ‖W.coeff j n (‖W.coeff j n (x r)‖⁻¹ • x r)‖ < 1 at hr
  rw [map_smul, norm_smul, Real.norm_of_nonneg (by positivity),
    inv_mul_cancel₀ (norm_ne_zero_iff.mpr (hne r))] at hr
  exact hr.false

theorem mix_local (n) (v : J → Fin 2 → E) :
    ∀ᶠ r : ℕ in atTop, ∀ x : Tape I, (∀ i : ℤ, |i| ≤ r → x i = 0) → W.mix n v x = 0 := by
  filter_upwards [eventually_all.mpr (fun j => W.coeff_local j n)] with r hr x hx
  rw [mix_apply]
  refine Finset.sum_eq_zero fun j _ => ?_
  rw [hr j x hx, cscale_zero, Pi.zero_apply]

theorem map_mix (L : E →ₗ[ℝ] F) (n) (v) (x) :
    L (W.mix n v x) = W.mix n (fun j i => L (v j i)) x := by
  simp only [mix_apply, map_sum, map_cscale]

theorem sub_mix (n) (u v : J → Fin 2 → E) (x) :
    W.mix n u x - W.mix n v x = W.mix n (u - v) x := by
  simp only [mix_apply, Pi.sub_apply, map_sub, Finset.sum_sub_distrib]

theorem mix_recover (x) {m : ℤ} (hm : |m| ≤ width) :
    W.mix 0 W.signal x m = x m := by rw [mix_apply]; exact W.recover _ _ hm

theorem mix_scroll [Dilate E] {v : J → Fin 2 → E} (h : ∀ j, LoopTwist p (W.z j) (v j))
    (n) (x) :
    W.mix n v (slide p x) = scroll p (W.mix (n + p) v x) := by
  rw [mix_apply, mix_apply, map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [W.shift, mul_comm, cscale_mul, map_cscale, funext (h j).eq]

theorem continuous_mix [TopologicalSpace E] [IsTopologicalAddGroup E] [ContinuousSMul ℝ E]
    (n) (v : J → Fin 2 → E) :
    Continuous (W.mix n v) := by
  rw [funext (W.mix_apply n v), continuous_iff_continuousAt]
  intro x
  unfold ContinuousAt
  exact tendsto_finsetSum _ fun j _ => tendsto_pi_nhds.mp
    (tendsto_cscale (v := v j) ((W.cont j n).tendsto x) tendsto_const_nhds) 0

variable {q : Gauge E}

theorem sum_scale (hq : q.Valid) (hr : 0 ≤ r)
    {v : J → Fin 2 → E} (hv : ∀ j i, q (v j i) r)
    {a : J → ℂ} {C} (ha : 2 * ∑ j, ‖a j‖ ≤ C) :
    q (∑ j, cscale (a j) (v j) 0) (C * r) := by
  apply hq.mono (hq.sum fun j _ => cscale_ball hq (hv j) (a j) 0)
  rw [← Finset.sum_mul, ← Finset.mul_sum]
  exact mul_le_mul_of_nonneg_right ha hr

theorem mix_bound (hq : q.Valid) (hr : 0 ≤ r)
    {v : J → Fin 2 → E} (hv : ∀ j i, q (v j i) r)
    {x} (hx : tape I x 1) (n) :
    q (W.mix n v x) (W.K * r) := by
  rw [mix_apply]
  exact sum_scale hq hr hv (W.bound hx n)

theorem mix_slow (hq : q.Valid) (hr : 0 ≤ r)
    {v : J → Fin 2 → E} (hv : ∀ j i, q (v j i) r)
    {x} (hx : tape I x 1) (n) :
    q (W.mix n v x - W.mix 0 v x) (δ * |(n : ℝ)| * r) := by
  have e (a b : ℂ) (u : Fin 2 → E) :
      cscale (a - b) u = cscale a u - cscale b u := by
    rw [eq_sub_iff_add_eq, ← cscale_add, sub_add_cancel]
  rw [mix_apply, mix_apply]
  simpa only [e, Pi.sub_apply, Finset.sum_sub_distrib] using sum_scale hq hr hv (W.slow hx n)

end Frame

/-! ## Splicing by dyadic partition

We paste a family of controls, selecting the n-th control in cell n
(with fixed finite overlap). For nearly constant families we also need
a linearly weighted growth bound; it is convenient to prove the two
bounds together.
-/

@[expose] public def MuteField {n : ℕ} {E : Type} [Zero E] (p : ℕ) (f : V n → E) : Prop :=
  ∀ x, x = 0 ∨ x ∈ band 0 (shift p) → f x = 0

@[expose] public def Mute (p : ℕ) (u : Ctrl) : Prop :=
  MuteField p u.1.1 ∧ MuteField p u.1.2 ∧ MuteField p u.2.1 ∧ MuteField p u.2.2

namespace Splice

variable {n k : ℕ} {x : V n}

def tilt (growth : Bool) (u : ℝ) : ℝ := if growth then 1 + |u| else 1

theorem tilt_nonneg (growth) (u) : 0 ≤ tilt growth u := by unfold tilt; split <;> positivity

def bump (x : V n) : ℝ := spotMask x ^ 2

theorem mask_bump : Mask (bump (n := n)) := by
  rw [show bump (n := n) = spotMask * spotMask from funext fun _ => sq _]
  exact mask_spotMask.mul_off fun _ _ => mask_spotMask.smooth.contDiffAt

def tile (j : ℤ) : V n → ℝ := recenter (-j) bump

theorem tile_bound (n k : ℕ) : ∃ C, 0 ≤ C ∧ ∀ j, CdBall k (tile (n := n) j) C := by
  have h := mask_bump (n := n)
  obtain ⟨C, hc⟩ := h.annular.cd_mem (l := k)
    (h.isCd.of_le (WithTop.coe_le_coe.mpr le_top))
  change CdBall k bump C at hc
  exact ⟨_, hc.nonneg, fun _ => hc.recenter _⟩

theorem tilt_overlap {i j : ℤ} (hx : x ∈ band (shift i) (shift (i + 1)))
    (hj : j ∈ Icc (i + 2) (i + 8)) (g) :
    tilt g j ≤ 12 * tilt g (ell x) := by
  unfold tilt
  split
  swap; · norm_num
  have hlo : -|ell x| ≤ shift j :=
    (neg_abs_le _).trans (hx.2.2.trans (shift_strict.monotone
      ((show i + 1 ≤ i + 2 by omega).trans hj.1)))
  have hhi : shift j ≤ |ell x| + shift 8 :=
    (shift_strict.monotone hj.2).trans ((shift_add ..).le.trans
      (add_le_add (hx.2.1.trans (le_abs_self _)) le_rfl))
  have hlog := Real.one_sub_inv_le_log_of_pos (by norm_num : (0 : ℝ) < 2)
  have hp := Real.log_pos (by norm_num : (1 : ℝ) < 2)
  have hab : |(j : ℝ)| ≤ 8 + 2 * |ell x| := by
    apply le_of_mul_le_mul_right _ hp
    rw [← abs_of_pos hp, ← abs_mul, abs_of_pos hp]
    apply le_trans (abs_le.mpr ⟨_, hhi⟩)
    · rw [add_mul, shift, Int.cast_ofNat, mul_right_comm 2, add_comm]
      exact add_le_add le_rfl (le_mul_of_one_le_left (abs_nonneg _) (by linarith only [hlog]))
    · exact (neg_le_neg (le_add_of_nonneg_right (shift_pos (by decide : (0 : ℤ) < 8)).le)).trans hlo
  linarith only [hab, abs_nonneg (ell x)]

theorem tile_overlap {i : ℤ} (hx : x ∈ band (shift i) (shift (i + 1))) :
    ∀ᶠ y in 𝓝 x, ∀ j, bump (dy (-j) y) ≠ 0 → j ∈ Icc (i + 2) (i + 8) := by
  have lo : shift (i - 1) < ell x := (shift_strict (by omega : i - 1 < i)).trans_le hx.2.1
  have hi : ell x < shift (i + 2) := hx.2.2.trans_lt (shift_strict (by omega : i + 1 < i + 2))
  filter_upwards [eventually_ne_nhds hx.1,
    (contDiffAt_ell (m := 0) hx.1).continuousAt.eventually (Ioo_mem_nhds lo hi)]
    with y hy he j hj
  have h := support_spotMask (show spotMask (dy (-j) y) ≠ 0 from
    fun hz => hj (by rw [bump, hz]; norm_num))
  obtain ⟨h₁, h₂⟩ := h.2
  rw [ell_dy hy, shift_neg, shift_neg, ← sub_eq_add_neg] at h₁ h₂
  constructor
  · rw [← shift_strict.le_iff_le, show i + 2 = i - 1 + 3 by omega, shift_add, ← le_sub_iff_add_le]
    exact he.1.le.trans (by rwa [sub_eq_neg_add, ← sub_le_iff_le_add])
  · rw [← shift_strict.le_iff_le, show i + 8 = i + 2 + 6 by omega, shift_add, ← sub_le_iff_le_add]
    apply le_trans _ he.2.le
    rwa [sub_eq_neg_add, ← le_sub_iff_add_le]

variable {E : Type}

def join [AddCommGroup E] [Module ℝ E] : (ℤ → V n → E) →ₗ[ℝ] (V n → E) :=
  patchSum bump ∘ₗ LinearMap.pi (fun j => (recenter j).comp (LinearMap.proj j))

theorem join_def [AddCommGroup E] [Module ℝ E] (u : ℤ → V n → E) :
    join u = patchSum bump (fun j => recenter j (u j)) := rfl

attribute [irreducible] join

section
variable [AddCommGroup E] [Module ℝ E]

theorem join_zero (u : ℤ → V n → E) : join u 0 = 0 := by
  rw [join_def, patchSum_at_zero mask_bump.annular]

theorem join_mute {p : ℕ} {u : ℤ → V n → E}
    (hu : ∀ i ∈ Icc 0 ((p : ℤ) + 8), u i = 0) : MuteField p (join u) := by
  rintro x (rfl|hx)
  · exact join_zero u
  obtain ⟨i, hi⟩ := cell hx.1
  have lo : 0 ≤ i + 1 :=
    shift_strict.le_iff_le.mp ((show shift 0 ≤ ell x by rw [shift_zero]; exact hx.2.1).trans hi.2.2)
  have hi' : i ≤ p := shift_strict.le_iff_le.mp (hi.2.1.trans hx.2.2)
  rw [join_def, patchSum_apply]
  refine Finset.sum_eq_zero fun j _ => ?_
  rw [patch_apply, recenter_apply, dy_dy_neg]
  by_cases hj : bump (dy (-j) x) = 0
  · rw [hj, zero_smul]
  obtain ⟨h₁,h₂⟩ := (tile_overlap hi).self_of_nhds j hj
  rw [hu j ⟨by omega, by omega⟩, Pi.zero_apply, smul_zero]

theorem join_scroll (u : ℤ → V n → E) (i) :
    scroll i (join u) = join (fun j => scroll i (u (j + i))) := by
  change recenter i _ = _
  rw [join_def, recenter_patchSum mask_bump.annular, join_def]
  refine congrArg (patchSum _) (funext fun j => funext fun x => ?_)
  change recenter (j + i) (u (j + i)) x = recenter j (recenter i (u (j + i))) x
  rw [recenter_apply, recenter_apply, recenter_apply, ← dy_add, add_comm]

theorem join_const {f : V n → E} (h : f 0 = 0) : join (fun _ => f) = f := by
  funext x
  by_cases hx : x = 0
  · rw [hx, join_zero, h]
  rw [join_def, patchSum_finsum mask_bump.annular]
  simp only [patch_apply, recenter_apply, dy_dy_neg, bump, ← finsum_smul,
    spot_partition hx, one_smul]

theorem continuous_join [TopologicalSpace E] [IsTopologicalAddGroup E] [ContinuousSMul ℝ E] :
    Continuous (join (n := n) (E := E)) := by
  apply continuous_pi
  intro x
  simp only [join_def, patchSum_apply, patch_apply, recenter_apply, dy_dy_neg]
  exact continuous_finsetSum _ fun j _ =>
    continuous_const.smul ((continuous_apply x).comp (continuous_apply j))

/-- Local boundedness of the pasted field, also for inputs of linear growth.
Assume only a gauge bound for multiplying by each tile. -/
theorem join_local {q : Gauge (V n → E)} (hq : q.Valid) {C : ℝ} (hC : 0 ≤ C)
    (ht : ∀ j, ∀ ⦃f a⦄, q f a → q (tile (n := n) j • f) (C * a))
    {g} {u : ℤ → V n → E} (hr : 0 ≤ r)
    (hu : ∀ j, q (u j) (r * tilt g j))
    (hx : x ≠ 0) :
    ∃ f, join u =ᶠ[𝓝 x] f ∧ q f (7 * (C * 12) * r * tilt g (ell x)) := by
  obtain ⟨i, hi⟩ := cell hx
  let s := Finset.Icc (i + 2) (i + 8)
  refine ⟨∑ j ∈ s, tile (n := n) j • u j, ?_, ?_⟩
  · filter_upwards [tile_overlap hi] with y hy
    rw [join_def, patchSum_eq mask_bump.annular _
      (t := s) (fun j h => Finset.mem_Icc.mpr (hy j h)), Finset.sum_apply]
    exact Finset.sum_congr rfl fun _ _ => by
      rw [patch_apply, recenter_apply, dy_dy_neg]; rfl
  · have hc : s.card = 7 := by unfold s; rw [Int.card_Icc]; omega
    have hb (j) (hj : j ∈ s) : q (tile (n := n) j • u j) (C * (r * (12 * tilt g (ell x)))) :=
      hq.mono (ht j (hu j)) (mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (tilt_overlap hi (Finset.mem_Icc.mp hj) g) hr) hC)
    refine hq.mono (hq.sum hb) ?_
    rw [Finset.sum_const, hc, nsmul_eq_mul, Nat.cast_ofNat]
    exact le_of_eq (by simp only [mul_assoc, mul_left_comm r 12])

end

open Gas

theorem phase_lift {f : V n → ℝ} (h : CdBall k f r) :
    PhaseBall 0 k (fun x _ => f x) r := by
  refine ⟨⟨funext fun _ => h.1.at_zero, fun x p => by rw [pow_zero, one_mul],
    fun hx => (h.1.contDiffAt hx).comp _ contDiffAt_fst⟩, h.nonneg, ?_⟩
  intro x p hx
  let L := ContinuousLinearMap.fst ℝ (V n) (V 3)
  have hL : ‖L‖ ≤ 1 := L.opNorm_le_bound zero_le_one fun y => by
    rw [one_mul]; exact le_max_left _ _
  let F := fun y => f (rad x • y)
  apply le_trans (jnorm_comp_clm L
    (show ContDiffAt ℝ k F (L (dir x, p)) from h.1.unit hx))
  rw [max_eq_left hL, one_pow, one_mul]
  exact h.bound hx

variable [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem cnorm_congr {f g : V n → E} (he : f =ᶠ[𝓝 x] g) : cnorm k f x = cnorm k g x :=
  jnorm_congr (he.comp_tendsto (show Tendsto (rad x • ·) (𝓝 (dir x)) (𝓝 x) by
    simpa only [Pi.smul_apply, id_eq, rad_smul_dir] using!
      (continuous_id (X := V n) |>.const_smul (rad x)).tendsto (dir x)))

theorem pnorm_congr {f g : Phase n} (he : f =ᶠ[𝓝 x] g) (p) :
    pnorm k f x p = pnorm k g x p := by
  have hc : Tendsto (fun y : V n × V 3 => rad x • y.1) (𝓝 (dir x, p)) (𝓝 x) := by
    simpa only [Pi.smul_apply, id_eq, rad_smul_dir] using!
      (continuous_fst.const_smul (rad x)).tendsto (dir x, p)
  apply jnorm_congr
  filter_upwards [he.comp_tendsto hc] with y hy using congrFun hy _

def loss (k : ℕ) (C : ℝ) : ℝ := 7 * (2 ^ k * C * 12)

variable {g : Bool} {C : ℝ}

theorem join_cd (ht : ∀ j, CdBall k (tile (n := n) j) C)
    {u : ℤ → V n → E} (hr : 0 ≤ r)
    (hu : ∀ j, CdBall k (u j) (r * tilt g j)) :
    IsCd k (join u) ∧
      ∀ x, x ≠ 0 → cnorm k (join u) x ≤ loss k C * r * tilt g (ell x) := by
  have aux {x : V n} (hx : x ≠ 0) :
      ∃ f, join u =ᶠ[𝓝 x] f ∧ CdBall k f (loss k C * r * tilt g (ell x)) :=
    join_local (cdGauge_valid _) (mul_nonneg (pow_nonneg (by norm_num) _) (ht 0).nonneg)
      (fun j _ _ hf => (ht j).smul hf) hr hu hx
  refine ⟨⟨join_zero u, ?_⟩, ?_⟩
  · intro x hx
    obtain ⟨f, he, hf⟩ := aux hx
    exact (hf.1.contDiffAt hx).congr_of_eventuallyEq he
  · intro x hx
    obtain ⟨f, he, hf⟩ := aux hx
    exact (cnorm_congr he).le.trans (hf.bound hx)

theorem join_phase (ht : ∀ j, CdBall k (tile (n := n) j) C)
    {u : ℤ → Phase n} (hr : 0 ≤ r)
    (hu : ∀ j, PhaseBall 1 k (u j) (r * tilt g j)) :
    IsPhase 1 k (join u) ∧
      ∀ x, x ≠ 0 → ∀ p, pnorm k (join u) x p ≤ loss k C * r * tilt g (ell x) := by
  have aux {x : V n} (hx : x ≠ 0) :
      ∃ f, join u =ᶠ[𝓝 x] f ∧ PhaseBall 1 k f (loss k C * r * tilt g (ell x)) :=
    join_local phaseGauge_valid (mul_nonneg (pow_nonneg (by norm_num) _) (ht 0).nonneg)
      (fun j _ _ hf => (phase_lift (ht j)).mul (l' := 1) hf) hr hu hx
  refine ⟨⟨join_zero u, ?_, ?_⟩, ?_⟩
  · intro x
    by_cases hx : x = 0
    · rw [hx, join_zero]; exact Profile.zero
    obtain ⟨f, he, hf⟩ := aux hx
    rw [he.self_of_nhds]
    exact hf.1.profile _
  · intro x p hx
    obtain ⟨f, he, hf⟩ := aux hx
    apply (hf.1.contDiffAt hx).congr_of_eventuallyEq
    filter_upwards [he.comp_tendsto (continuous_fst.tendsto (x, p))] with y hy using congrFun hy _
  · intro x hx p
    obtain ⟨f, he, hf⟩ := aux hx
    exact (pnorm_congr he p).le.trans (hf.bound hx)

theorem join_cap {α : ℝ} {u : ℤ → V 4 → E} (h : ∀ j, Cap α (u j)) : Cap α (join u) := by
  intro x hx
  rw [join_def, patchSum_apply]
  exact Finset.sum_eq_zero fun j _ => by
    rw [patch_apply, recenter_apply, dy_dy_neg, h j x hx, smul_zero]

def paste : (ℤ → Ctrl) →ₗ[ℝ] Ctrl where
  toFun u := ((join (fun j => (u j).1.1), join (fun j => (u j).1.2)),
    join (fun j => (u j).2.1), join (fun j => (u j).2.2))
  map_add' u v := by
    apply Prod.ext <;> apply Prod.ext <;>
      simp only [Prod.fst_add, Prod.snd_add] <;> rw [← map_add] <;> rfl
  map_smul' a u := by
    apply Prod.ext <;> apply Prod.ext <;>
      simp only [Prod.smul_fst, Prod.smul_snd] <;> rw [← map_smul] <;> rfl

theorem continuous_paste : Continuous paste :=
  ((continuous_join.comp (continuous_pi fun j => (continuous_apply j).fst.fst)).prodMk
    (continuous_join.comp (continuous_pi fun j => (continuous_apply j).fst.snd))).prodMk
  ((continuous_join.comp (continuous_pi fun j => (continuous_apply j).snd.fst)).prodMk
    (continuous_join.comp (continuous_pi fun j => (continuous_apply j).snd.snd)))

theorem scroll_paste (u) (i) :
    scroll i (paste u) = paste (fun n => scroll i (u (n + i))) :=
  Prod.ext (Prod.ext (join_scroll (fun j => (u j).1.1) i) (join_scroll (fun j => (u j).1.2) i))
    (Prod.ext (join_scroll (fun j => (u j).2.1) i) (join_scroll (fun j => (u j).2.2) i))

theorem paste_mute {p : ℕ} {u : ℤ → Ctrl}
    (hu : ∀ i ∈ Icc 0 ((p : ℤ) + 8), u i = 0) : Mute p (paste u) :=
  ⟨join_mute (u := fun j => (u j).1.1) (fun i hi => by rw [hu i hi]; rfl),
   join_mute (u := fun j => (u j).1.2) (fun i hi => by rw [hu i hi]; rfl),
   join_mute (u := fun j => (u j).2.1) (fun i hi => by rw [hu i hi]; rfl),
   join_mute (u := fun j => (u j).2.2) (fun i hi => by rw [hu i hi]; rfl)⟩

theorem paste_const {v} (hv : (ctrlC c k).mem v) : paste (fun _ => v) = v := by
  obtain ⟨r, ⟨h₁, -, h₂⟩, ⟨-, h₃⟩, h₄⟩ := hv
  exact Prod.ext (Prod.ext (join_const h₁.1.at_zero) (join_const h₂.1.at_zero))
    (Prod.ext (join_const h₃.1.at_zero) (join_const h₄.1.at_zero))

theorem tile_bound₂ (k : ℕ) :
    ∃ C > 0, (∀ j, CdBall k (tile (n := 3) j) C) ∧ (∀ j, CdBall k (tile (n := 4) j) C) := by
  obtain ⟨A, hA, a⟩ := tile_bound 3 k
  obtain ⟨B, hB, b⟩ := tile_bound 4 k
  exact ⟨A + B + 1, by positivity, fun j => (a j).mono (by linarith),
    fun j => (b j).mono (by linarith)⟩

theorem paste_bound (c : Mode) (k : ℕ) :
    ∃ D > 0, ∀ ⦃u : ℤ → Ctrl⦄ ⦃r⦄, (∀ j, ctrlC c k (u j) r) →
      ctrlC c k (paste u) (D * r) := by
  obtain ⟨C, hC, h₃, h₄⟩ := tile_bound₂ k
  have hD : 0 < loss k C := by unfold loss; positivity
  refine ⟨_, hD, ?_⟩
  intro u r hu
  have hr : 0 ≤ r := (hu 0).1.1.2
  have h j : ctrlC c k (u j) (r * tilt false j) := by simpa [tilt] using hu j
  have hp := mul_nonneg hD.le hr
  have hm := join_cd h₄ hr (fun j => (h j).1.1)
  have hl := join_phase h₃ hr (fun j => (h j).1.2.2)
  have hs := join_cd h₄ hr (fun j => (h j).2.1.2)
  have hv := join_cd h₄ hr (fun j => (h j).2.2)
  simp only [tilt, Bool.false_eq_true, ↓reduceIte, mul_one] at hm hl hs hv
  refine ⟨⟨⟨hm.1, hp, fun hx => hm.2 _ hx⟩, ?_, hl.1, hp, fun hx => hl.2 _ hx _⟩,
    ⟨join_cap (fun j => (hu j).2.1.1), hs.1, hp, fun hx => hs.2 _ hx⟩,
    hv.1, hp, fun hx => hv.2 _ hx⟩
  intro hc
  change join (fun j => (u j).1.2) = 0
  exact (congrArg join (funext fun j => (hu j).1.2.1 hc)).trans (map_zero join)

theorem paste_growth (c : Mode) (k : ℕ) :
    ∃ D > 0, ∀ ⦃u : ℤ → Ctrl⦄ ⦃r⦄, 0 ≤ r →
      (∀ j, ctrlC c k (u j) (r * (1 + |(j : ℝ)|))) →
      LogCtrl k (paste u) (D * r) := by
  obtain ⟨C, hC, h₃, h₄⟩ := tile_bound₂ k
  refine ⟨loss k C, by unfold loss; positivity, ?_⟩
  intro u r hr h
  change ∀ j, ctrlC c k (u j) (r * tilt true j) at h
  exact ⟨(join_cd h₄ hr (fun j => (h j).1.1)).2,
    fun x p hx => (join_phase h₃ hr (fun j => (h j).1.2.2)).2 x hx p,
    (join_cd h₄ hr (fun j => (h j).2.1.2)).2,
    (join_cd h₄ hr (fun j => (h j).2.2)).2⟩

attribute [irreducible] paste

end Splice

open Splice

/-! ### Varying the twist -/

theorem block_add {p : ℕ} (hp : 0 < p) (j : ℤ) :
    (j + p) / p = j / p + 1 := by
  rw [Int.add_ediv_of_dvd_right (dvd_refl _), Int.ediv_self]
  exact_mod_cast hp.ne'

/-- Turn a control at twist `z` into one at `z'` by pasting:
in cell j rotate it by the relative twist to the power j/p. -/
def retwist (p : ℕ) (z z' : Circle) (v : Fin 2 → Ctrl) (i : Fin 2) : Ctrl :=
  paste (fun j => cscale (↑((z' / z) ^ (j / p))) v i)

variable {p k : ℕ} {z z' : Circle} {v : Fin 2 → Ctrl}

theorem retwist_twist (hp : 0 < p) (h : LoopTwist p z v) :
    LoopTwist p z' (retwist p z z' v) := by
  intro i
  unfold retwist
  rw [scroll_paste, ← map_cscale]
  refine congrArg paste (funext fun j => ?_)
  rw [map_cscale, funext h.eq, cscale_eval, ← cscale_mul, ← cscale_mul,
    ← Circle.coe_mul, ← Circle.coe_mul, block_add hp, zpow_add,
    zpow_one, mul_assoc, div_mul_cancel, mul_comm]

theorem finite_bound {E : Type} [AddCommGroup E] [Module ℝ E]
    {q : Gauge E} (hq : q.Valid) {ι : Type} [Finite ι]
    {f : ι → E} (h : ∀ i, q.mem (f i)) :
    ∃ R > 0, ∀ i, q (f i) R := by
  choose C hC using h
  obtain ⟨R, hR⟩ := (finite_range C).bddAbove
  exact ⟨max R 1, zero_lt_one.trans_le (le_max_right ..),
    fun i => hq.mono (hC i) ((hR (mem_range_self i)).trans (le_max_left ..))⟩

theorem retwist_bound (p : ℕ) (z) (h : ∀ i, (ctrlC c k).mem (v i)) :
    ∃ C, ∀ z' i, ctrlC c k (retwist p z z' v i) C := by
  obtain ⟨R, _, hR⟩ := finite_bound ctrlC_solid.valid h
  obtain ⟨D, _, hd⟩ := paste_bound c k
  refine ⟨D * (2 * R), fun z' i => hd (fun j => ?_)⟩
  have b := cscale_ball ctrlC_solid.valid hR ↑((z' / z) ^ (j / p)) i
  rwa [Circle.norm_coe, mul_one] at b

theorem tendsto_retwist (p : ℕ) (z) (h : ∀ i, (ctrlC c k).mem (v i)) (i) :
    Tendsto (fun z' => retwist p z z' v i) (𝓝 z) (𝓝 (v i)) := by
  rw [← paste_const (h i)]
  apply (continuous_paste.tendsto _).comp
  apply tendsto_pi_nhds.mpr
  intro j
  have ht : Tendsto (fun z' : Circle => (↑((z' / z) ^ (j / p)) : ℂ)) (𝓝 z) (𝓝 1) := by
    have hc : Continuous (fun z' : Circle => (↑((z' / z) ^ (j / p)) : ℂ)) :=
      continuous_subtype_val.comp ((continuous_id.div' continuous_const).zpow _)
    simpa only [div_self', one_zpow, Circle.coe_one] using hc.tendsto z
  have hv := tendsto_pi_nhds.mp (tendsto_cscale (v := v) ht tendsto_const_nhds) i
  rw [cscale_one] at hv
  exact hv

/-! ## Checking errors in a core band -/

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

@[expose] public section

def centerCd (p k : ℕ) : Gauge (V 4 → E) :=
  ⟨fun f r => IsCd k f ∧ 0 ≤ r ∧ ∀ x ∈ core p, cnorm k f x ≤ r⟩

theorem centerCd_valid : (centerCd (E := E) p k).Valid where
  nonneg _ _ h := h.2.1
  mono _ _ _ h le := ⟨h.1, h.2.1.trans le, fun _ hx => (h.2.2 _ hx).trans le⟩
  closed _ _ h := ⟨(h _ (lt_add_one _)).1,
    le_of_forall_gt_imp_ge_of_dense (fun _ he => (h _ he).2.1),
    fun _ hx => le_of_forall_gt_imp_ge_of_dense fun _ he => (h _ he).2.2 _ hx⟩
  zero := ⟨.zero, le_rfl, fun _ _ => cnorm_zero_fun.le⟩
  add _ _ _ _ hf hg := ⟨hf.1.add hg.1, add_nonneg hf.2.1 hg.2.1, fun _ hx =>
    (cnorm_add hf.1 hg.1 hx.1).trans (add_le_add (hf.2.2 _ hx) (hg.2.2 _ hx))⟩
  smul a _ _ h := ⟨h.1.const_smul a, mul_nonneg (abs_nonneg _) h.2.1, fun _ hx =>
    (cnorm_const_smul a h.1 hx.1).le.trans
      (mul_le_mul_of_nonneg_left (h.2.2 _ hx) (abs_nonneg _))⟩

theorem centerCd_of_cd {f : V 4 → E} (h : CdBall k f r) : centerCd p k f r :=
  ⟨h.1, h.nonneg, fun _ hx => h.bound hx.1⟩

theorem cd_of_centerCd (hp : 0 < p) {f : V 4 → E}
    (h : ∀ i : ℤ, centerCd p k (recenter (i * p) f) r) : CdBall k f r := by
  have hf : centerCd p k f r := by
    simpa using h 0
  refine cdBall_of_band (a := 0) (Int.natCast_pos.mpr hp) hf.1.at_zero hf.2.1 ?_
  rw [zero_add]
  exact fun i _ hx => ⟨(h i).1.contDiffAt hx.1, (h i).2.2 _ hx⟩

theorem cd_twist (hp : 0 < p) {f : Fin 2 → V 4 → E} (ht : Twists p z f)
    (h : ∀ i, centerCd p k (f i) r) (i) : CdBall k (f i) (2 * r) := by
  apply cd_of_centerCd hp
  intro j
  rw [ht.int_mul j i]
  simpa using cscale_ball centerCd_valid h ↑(z ^ j) i

/-- Like ordinary `forceC`, but measure the size only in the core band. -/
def center (c : Mode) (p k : ℕ) : Gauge Force :=
  (centerCd p k).prod (capG c.α (centerCd p k))

theorem center_valid : (center c p k).Valid :=
  centerCd_valid.prod (capG_valid centerCd_valid)

theorem center_of_force {f : Force} (h : forceC c k f r) : center c p k f r :=
  ⟨centerCd_of_cd h.1, h.2.1, centerCd_of_cd h.2.2⟩

theorem force_of_center (hp : 0 < p) {f : Force}
    (h : ∀ i : ℤ, center c p k (scroll (i * p) f) r) : forceC c k f r := by
  have hf : center c p k f r := by simpa using h 0
  exact ⟨cd_of_centerCd hp (fun i => (h i).1), hf.2.1, cd_of_centerCd hp (fun i => (h i).2.2)⟩

theorem force_twist (hp : 0 < p) {f : Fin 2 → Force} (ht : LoopTwist p z f)
    (h : ∀ i, center c p k (f i) r) (i) : forceC c k (f i) (2 * r) :=
  ⟨cd_twist hp ht.fst (fun i => (h i).1) i, (h i).2.1,
    cd_twist hp ht.snd (fun i => (h i).2.2) i⟩

theorem centerCd_transfer [FiniteDimensional ℝ E] {r' C : ℝ}
    {f : Hy (V 4 → E)} {v : V 4 → E}
    (hf : Ev (CdBall (k + 1) f C)) (hn : Near (𝓝 v) f)
    (hv : centerCd p k v r) (h : r < r') :
    Ev (centerCd p k f r') := by
  have hc : Ev (∀ x ∈ core p, cnorm k f x ≤ r') := by
    refine ev_forall.mpr fun x => ev_imp.mpr fun hx => ?_
    obtain ⟨a, ha, hn'⟩ := extract_compact (isCompact_band _ _) hx
    have ht := cd_ascoli hn.tendsto hf
    exact (tendsto_cnorm ha.1 hn'.tendsto (ht a ha.1)).eventually_le_const
      ((hv.2.2 _ ha).trans_lt h)
  exact (hf.and hc).mono (fun hh =>
    ⟨(hh.1.lower (Nat.le_succ _)).1, hv.2.1.trans h.le, hh.2⟩)

theorem center_transfer {f : Hy Force} {v : Force} {r' : ℝ}
    (hf : f ≲g[forceC c (k + 1)] 1) (hn : Near (𝓝 v) f)
    (hv : center c p k v r) (h : r < r') :
    Ev (center c p k f r') := by
  obtain ⟨C, _, hb⟩ := forceC_solid.valid.evValid.bound_one.mp hf
  have h₁ : Ev (centerCd p k f.1 r') := centerCd_transfer (hb.mono fun h => h.1)
    (hn.map continuous_fst.continuousAt) hv.1 h
  have h₂ : Ev (centerCd p k f.2 r') := centerCd_transfer (hb.mono fun h => h.2.2)
    (hn.map continuous_snd.continuousAt) hv.2.2 h
  filter_upwards [h₁, h₂, hb] with _ h₁ h₂ hb using ⟨h₁, hb.2.1, h₂⟩

end

end

variable {c : Mode} {I : Type}

/-! ## Bounds on varying operators -/

variable {E F G : Type} [AddCommGroup E] [Module ℝ E] [AddCommGroup F] [Module ℝ F]
  [AddCommGroup G] [Module ℝ G]

structure Tame (c : Mode) (p : Gauge E) (q : Gauge F) (R : Data → E →ₗ[ℝ] F) : Prop where
  src : p.Valid
  tgt : q.Valid
  bound : ∃ C > 0, ∀ d, p.op q (R d) C
  lip : ∃ C > 0, ∀ ⦃d d' : Data⦄ ⦃δ⦄, dataC c 0 (d - d') δ → p.op q (R d - R d') (C * δ)
  boxes (n : ℕ) (M : ℝ) :
    ∃ C > 0, ∀ ⦃b : Box⦄, b.axes.card ≤ n → ∀ ⦃d : Cu Data⦄, (dataC c 0).box b d M →
      ∀ ⦃x : Cu E⦄ ⦃r : ℝ⦄, p.box b x r → q.box b (R d x) (C * r)

namespace Tame

variable {p : Gauge E} {q : Gauge F} {w : Gauge G}
  {R S : Data → E →ₗ[ℝ] F} {T : Data → F →ₗ[ℝ] G}

theorem const (hp : p.Valid) (hq : q.Valid) {L : E →ₗ[ℝ] F} (h : (p.op q).mem L) :
    Tame c p q (fun _ => L) := by
  obtain ⟨C, hC⟩ := h
  have B := (hp.op hq).mono hC (le_max_left C 1)
  refine ⟨hp, hq, ⟨_, by positivity, fun _ => B⟩, ⟨1, by norm_num, ?_⟩, ?_⟩
  · intro _ _ _ hd; rw [sub_self, one_mul]
    exact (hp.op hq).zero_of_nonneg (dataC_solid.valid.nonneg hd)
  · exact fun _ _ => ⟨_, by positivity, fun _ _ _ _ _ _ hx =>
      Gauge.box_map hx L fun _ h => B.2 h⟩

theorem sub (h : Tame c p q R) (s : Tame c p q S) : Tame c p q (R - S) where
  src := h.src
  tgt := h.tgt
  bound :=
    let ⟨_, hC, hb⟩ := h.bound
    let ⟨_, hD, hd⟩ := s.bound
    ⟨_, add_pos hC hD, fun d => (h.src.op h.tgt).sub (hb d) (hd d)⟩
  lip := by
    obtain ⟨_, hC, hb⟩ := h.lip
    obtain ⟨_, hD, hd⟩ := s.lip
    refine ⟨_, add_pos hC hD, fun d d' δ e => ?_⟩
    change p.op q ((⇑(R d) - ⇑(S d)) - (⇑(R d') - ⇑(S d'))) _
    rw [sub_sub_sub_comm, add_mul]
    exact (h.src.op h.tgt).sub (hb e) (hd e)
  boxes n M := by
    obtain ⟨_, hC, hb⟩ := h.boxes n M
    obtain ⟨_, hD, hd⟩ := s.boxes n M
    refine ⟨_, add_pos hC hD, fun b i d e x r hx => ?_⟩
    rw [add_mul]
    exact (h.tgt.box b).sub (hb i e hx) (hd i e hx)

theorem comp (t : Tame c q w T) (h : Tame c p q R) : Tame c p w (fun d => T d ∘ₗ R d) where
  src := h.src
  tgt := t.tgt
  bound :=
    let ⟨_, ht, dt⟩ := t.bound
    let ⟨_, hr, dr⟩ := h.bound
    ⟨_, mul_pos ht hr, fun d => (Gauge.op_comp (dt d) (dr d) : _)⟩
  lip := by
    obtain ⟨A, ha, ba⟩ := t.bound
    obtain ⟨B, hb, bb⟩ := h.bound
    obtain ⟨X, hx, bx⟩ := t.lip
    obtain ⟨Y, hy, by'⟩ := h.lip
    refine ⟨A * Y + X * B, by positivity, fun d d' δ e => ?_⟩
    rw [show (A * Y + X * B) * δ = A * (Y * δ) + (X * δ) * B by ring]
    convert (h.src.op t.tgt).add (Gauge.op_comp (ba d) (by' e))
      (Gauge.op_comp (bx e) (bb d')) using 1
    funext x
    simp only [Pi.add_apply, Pi.sub_apply, LinearMap.comp_apply, Function.comp_apply, map_sub]
    abel
  boxes n M := by
    obtain ⟨_, ht, dt⟩ := t.boxes n M
    obtain ⟨_, hr, dr⟩ := h.boxes n M
    refine ⟨_, mul_pos ht hr, fun b i d e x r hx => ?_⟩
    rw [mul_assoc]
    exact dt i e (dr i e hx)

end Tame

/-! ## Tape modulation by smooth weights -/

def cue (p : ℕ) (j : ℤ) : ℤ := (j / p) * p

def modulate (I : Type) (p : ℕ) (w : Data → ℝ) (d : Data) : Tape I →ₗ[ℝ] Tape I where
  toFun x n i := w (scroll (cue p n) d) * x n i
  map_add' _ _ := funext fun _ => funext fun _ => mul_add ..
  map_smul' a _ := funext fun _ => funext fun _ => mul_left_comm _ a _

variable {p k : ℕ} {w w' : Data → ℝ}

theorem modulate_shift (hp : 0 < p) (d : Data) (x : Tape I) :
    modulate I p w (scroll p d) (slide p x) = slide p (modulate I p w d x) := by
  funext n i
  change w (scroll _ _) * x _ _ = w (scroll _ _) * _
  rw [← scroll_add]
  simp only [cue, block_add hp, add_mul, one_mul]

theorem modulate_station {d : Data} (h : Loops p d) (x : Tape I) :
    modulate I p w d x = w d • x := by
  funext n i
  change w (scroll (_ * p) d) * _ = _
  rw [h.scroll_mul]
  rfl

structure Weight (c : Mode) (w : Data → ℝ) : Prop where
  cont : Continuous w
  range : ∀ d, w d ∈ Icc 0 1
  tame (I : Type) (p : ℕ) : Tame c (tape I) (tape I) (modulate I p w)

theorem Weight.one (c : Mode) : Weight c (fun _ => 1) where
  cont := continuous_const
  range _ := ⟨zero_le_one, le_rfl⟩
  tame I p := by
    rw [show modulate I p (fun _ => 1) = fun _ => LinearMap.id by
      funext d; exact LinearMap.ext fun _ => funext fun _ => funext fun _ => one_mul _]
    exact .const tape_valid tape_valid ⟨1, zero_le_one, fun _ _ h => by rwa [one_mul]⟩

theorem Weight.mul (h : Weight c w) (g : Weight c w') : Weight c (w * w') where
  cont := h.cont.mul g.cont
  range d := ⟨mul_nonneg (h.range d).1 (g.range d).1,
    (mul_le_of_le_one_left (g.range d).1 (h.range d).2).trans (g.range d).2⟩
  tame I p := by
    rw [show modulate I p (w * w') = fun d => modulate I p w d ∘ₗ modulate I p w' d by
      funext d; exact LinearMap.ext fun _ => funext fun _ => funext fun _ => mul_assoc ..]
    exact (h.tame I p).comp (g.tame I p)

theorem tester_bound (c : Mode) (L : Data →L[ℝ] ℝ) :
    ∃ C > 0, (dataC c 0).op Gauge.ofNorm L C := by
  have hs := dataC_solid (c := c) (k := 0)
  have hn : ∀ᶠ d in 𝓝 (0 : Data), ‖L d‖ ≤ 1 :=
    L.continuous.norm.continuousAt.eventually (ge_mem_nhds (by simp))
  obtain ⟨δ, hδ, b⟩ := (hs.valid.around_basis 0).eventually_iff.mp (hn.filter_mono (hs.fine _))
  refine ⟨δ⁻¹, inv_pos.mpr hδ, Gauge.op_of_unit hs.valid Gauge.ofNorm_valid
    (fun _ _ _ => L.map_smul ..) fun d hd => ?_⟩
  change ‖L d‖ ≤ _
  rw [← one_div, le_div_iff₀' hδ]
  simpa only [map_smul, norm_smul, Real.norm_eq_abs, abs_of_pos hδ] using
    b (x := δ • d) (by simpa [abs_of_pos hδ] using hs.valid.smul δ hd)

theorem smooth_bound {u : ℝ → ℝ} (h : ContDiff ℝ ∞ u) (hs : HasCompactSupport u)
    (n : ℕ) (R : ℝ) :
    ∃ C > 0, ∀ (b : Box), b.dim ≤ n → ∀ x : Cu ℝ, b.N x ≤ R → b.N (u x) ≤ C := by
  have inf (i : ℕ) : (i : ℕ∞ω) ≤ ∞ := WithTop.coe_le_coe.mpr (le_top (α := ℕ∞))
  choose M hM using fun j => (hs.iteratedFDeriv (𝕜 := ℝ) j).exists_bound_of_continuous
    (h.continuous_iteratedFDeriv (inf _))
  have m (j) := (norm_nonneg _).trans (hM j 0)
  refine ⟨max (∑ j ∈ Finset.range (n + 1), M j * R ^ j / j.factorial) 1,
    by positivity, fun b hb x hx => ?_⟩
  have t := (b.osc_le_N x).trans hx
  have p := b.osc_nonneg x
  have : 0 ≤ R := p.trans t
  refine (b.N_le_of_contDiffOn (M := M) (convex_univ) uniqueDiffOn_univ
    (h.of_le (inf _)).contDiffOn
    (fun j _ x _ => by simpa only [iteratedFDerivWithin_univ] using hM j x)
    (fun _ _ => mem_univ _)).trans (le_max_of_le_left ?_)
  refine le_trans ?_ (Finset.sum_le_sum_of_subset_of_nonneg
    (Finset.range_mono (Nat.succ_le_succ hb)) (fun j _ _ => by have := m j; positivity))
  exact Finset.sum_le_sum fun j _ => by have := m j; gcongr

theorem Weight.of_test (c : Mode) (L : Data →L[ℝ] ℝ)
    {u : ℝ → ℝ} (h : ContDiff ℝ ∞ u) (hs : HasCompactSupport u) (hr : ∀ x, u x ∈ Icc 0 1) :
    Weight c (fun d => u (L d)) where
  cont := h.continuous.comp L.continuous
  range _ := hr _
  tame I p := by
    have hd := dataC_solid (c := c) (k := 0)
    obtain ⟨C, hC, b⟩ := tester_bound c L
    refine ⟨tape_valid, tape_valid, ?_, ?_, ?_⟩
    · refine ⟨1, one_pos, fun d => ⟨zero_le_one, fun x r hx => ?_⟩⟩
      rw [one_mul]
      refine tape_ball.mpr ⟨tape_valid.nonneg hx, fun j i => ?_⟩
      change |u _ * x j i| ≤ r
      rw [abs_mul, abs_of_nonneg (hr _).1]
      exact (mul_le_of_le_one_left (abs_nonneg _) (hr _).2).trans (entry_le hx j i)
    · obtain ⟨D, bD⟩ := ContDiff.lipschitzWith_of_hasCompactSupport hs h (by simp)
      refine ⟨(D + 1 : ℝ) * C, by positivity, fun d d' δ he => ?_⟩
      have hδ := hd.valid.nonneg he
      have nn : 0 ≤ (D + 1 : ℝ) * C * δ := by positivity
      refine ⟨nn, fun x r hx => tape_ball.mpr
        ⟨mul_nonneg nn (tape_valid.nonneg hx), fun j i => ?_⟩⟩
      change |u _ * _ - u _ * _| ≤ _
      rw [← sub_mul, abs_mul]
      refine mul_le_mul ((bD.norm_sub_le _ _).trans ?_) (entry_le hx j i) (abs_nonneg _) nn
      rw [mul_assoc, ← map_sub, ← map_sub]
      exact mul_le_mul (le_add_of_nonneg_right zero_le_one) (b.2 (hd.scroll _ he))
        (norm_nonneg _) (by positivity)
    · intro n M
      obtain ⟨B, hB, e⟩ := smooth_bound h hs n (2 ^ n * (C * M))
      refine ⟨B * 2 ^ n, by positivity, fun g hg d dd x r hx => ?_⟩
      have nr := (tape_valid.box g).nonneg hx
      have nM := (hd.valid.box g).nonneg dd
      have pow : (2 : ℝ) ^ g.dim ≤ 2 ^ n := pow_le_pow_right₀ (by norm_num) hg
      rw [mul_assoc]
      refine Gauge.box_pi_iff.mpr ⟨by positivity, fun j =>
        Gauge.box_pi_iff.mpr ⟨by positivity, fun i => Gauge.box_of_N ?_⟩⟩
      have ht := (Gauge.box_pi_iff.mp ((Gauge.box_pi_iff.mp hx).2 j)).2 i
      refine (g.N_mul_le (u (L (scroll (cue p j) d))) (x j i)).trans
        (mul_le_mul (e _ hg _ ?_) ((Gauge.N_of_box ht).trans (by gcongr)) (g.N_nonneg _) hB.le)
      have hh : Gauge.ofNorm.box g (L (scroll (cue p j) d)) (C * M) :=
        Gauge.box_map dd (L.toLinearMap ∘ₗ scroll _) fun _ hy => b.2 (hd.scroll _ hy)
      exact (Gauge.N_of_box hh).trans (by gcongr)

theorem exists_weight (c : Mode) {K : Set Data} (h : IsCompact K)
    {d : Data} (hd : d ∉ K) :
    ∃ w, Weight c w ∧ (∀ᶠ y in 𝓝 d, w y = 1) ∧ ∀ x ∈ K, w x = 0 := by
  refine h.induction_on ?_ ?_ ?_ ?_
  · exact ⟨_, Weight.one c, .of_forall fun _ => rfl, fun _ e => e.elim⟩
  · rintro _ _ s ⟨w, b, f, g⟩; exact ⟨_, b, f, fun _ hx => g _ (s hx)⟩
  · rintro _ _ ⟨w, b, f, g⟩ ⟨v, b', f', g'⟩
    refine ⟨_, b.mul b', ?_, ?_⟩
    · filter_upwards [f, f'] with x hx hx'
      rw [Pi.mul_apply, hx, hx', mul_one]
    · rintro x (hx|hx)
      · rw [Pi.mul_apply, g x hx, zero_mul]
      · rw [Pi.mul_apply, g' x hx, mul_zero]
  · intro x hx
    obtain ⟨L, hL⟩ := geometric_hahn_banach_point_point (show x ≠ d from ne_of_mem_of_not_mem hx hd)
    obtain ⟨r, hr, hr'⟩ := exists_between (dist_pos.mpr hL.ne)
    let f : ContDiffBump (L d) := ⟨r / 2, r, half_pos hr, half_lt_self hr⟩
    refine ⟨{y | r ≤ dist (L y) (L d)}, ?_, _,
      Weight.of_test c L f.contDiff f.hasCompactSupport (fun _ => ⟨f.nonneg, f.le_one⟩),
      L.continuous.continuousAt.eventually f.eventuallyEq_one,
      fun y hy => f.zero_of_le_dist hy⟩
    exact mem_nhdsWithin_of_mem_nhds
      ((L.continuous.dist continuous_const).continuousAt (le_mem_nhds hr'))

/-! ## The linear family

Here we record the properties of the system needed in this proof,
including for the stationary stencils later. For convenience work
with linear extensions; they must give the actual operator on
sufficiently regular controls.
-/

/-- Order for testing the final operator error. -/
@[expose] public def test : ℕ := 50 + baseLevel

/-- Order for controlling mode solutions: as delivered by `HighPass`. -/
@[expose] public def cost : ℕ := 150 + baseLevel

/-- Plenty of regularity for locality tests. -/
@[expose] public def plenty : ℕ := 260 + baseLevel

structure Law (c : Mode) (p k : ℕ) (K : Set Data) (L : Data → Ctrl →ₗ[ℝ] Force) : Prop
    extends Setup c p k K where
  agrees {d : Hy Data} : NearData c p k K d →
    Ev (∀ u, (ctrlC c cost).mem u → L d u = linOp d u)
  shiftL {d : Hy Data} : NearData c p k K d → ∀ j : Hy ℤ,
    Ev (∀ u, (ctrlC c cost).mem u →
      scroll (j * p) (L d u) = L (scroll (j * p) d) (scroll (j * p) u))
  transfer {d : Hy Data} {d₀ : Data} {u : Hy Ctrl} {u₀ : Ctrl} :
    NearData c p k K d → d₀ ∈ K → Near (𝓝 d₀) d →
    (u ≲g[ctrlC c plenty] 1) → (ctrlC c plenty).mem u₀ → Near (𝓝 u₀) u →
    (L d u ≲g[forceC c (middle + 1)] 1) ∧ Near (𝓝 (L d₀ u₀)) (L d u)
  growth {d} : d ∈ K → ∃ D > 0, ∀ u r, 0 ≤ r → (ctrlC c cost).mem u →
    LogCtrl cost u r → center c p test (L d u) (D * r)

/-! ## Stencils and tests -/

abbrev Response (I : Type) := Data → Tape I →ₗ[ℝ] Ctrl

structure Stencil (c : Mode) (p : ℕ) (R : Response I) : Prop where
  cont : Continuous fun v : Data × Tape I => R v.1 v.2
  shift (d x) : R (scroll p d) (slide p x) = scroll p (R d x)
  tame (m : ℕ) : Tame c (tape I) (ctrlC c m) R

namespace Stencil

variable {R S : Response I}

theorem const {T : Tape I →ₗ[ℝ] Ctrl} (h : Continuous T)
    (hs : ∀ x, T (slide p x) = scroll p (T x))
    (hb : ∀ m, ((tape I).op (ctrlC c m)).mem T) :
    Stencil c p (fun _ => T) where
  cont := h.comp continuous_snd
  shift _ := hs
  tame m := .const tape_valid ctrlC_solid.valid (hb m)

theorem zero : Stencil c p (0 : Response I) :=
  const continuous_const (fun _ => (map_zero _).symm)
    (fun _ => (tape_valid.op ctrlC_solid.valid).zero_mem)

theorem sub (h : Stencil c p R) (s : Stencil c p S) : Stencil c p (R - S) where
  cont := h.cont.sub s.cont
  shift d x := by simp only [Pi.sub_apply, LinearMap.sub_apply, h.shift, s.shift, map_sub]
  tame m := (h.tame m).sub (s.tame m)

theorem glue (hp : 0 < p) (h : Stencil c p R) (s : Stencil c p S) (hw : Weight c w) :
    ∃ T, Stencil c p T ∧ ∀ d, Loops p d → ∀ x,
      T d x = w d • R d x + (1 - w d) • S d x := by
  have m : Continuous (fun v : Data × Tape I => modulate I p w v.1 v.2) :=
    continuous_pi fun n => continuous_pi fun i =>
      ((hw.cont.comp ((dataC_solid (k := 0) (c := c)).continuous_scroll (cue p n))).comp
        continuous_fst).mul
        ((continuous_apply i).comp ((continuous_apply n).comp continuous_snd))
  have a := s.sub h
  have t : Stencil c p (fun d => (S - R) d ∘ₗ modulate I p w d) := by
    refine ⟨a.cont.comp (continuous_fst.prodMk m), ?_, fun n => (a.tame n).comp (hw.tame I p)⟩
    intro d x
    rw [LinearMap.comp_apply, modulate_shift hp, a.shift, LinearMap.comp_apply]
  refine ⟨_, s.sub t, fun d hd x => ?_⟩
  simp only [Pi.sub_apply, LinearMap.sub_apply, LinearMap.comp_apply, modulate_station hd,
    map_smul, sub_smul, one_smul, smul_sub]
  abel

theorem shift_many (h : Stencil c p R) (d x) (j : ℤ) :
    R (scroll (j * p) d) (slide (j * p) x) = scroll (j * p) (R d x) := by
  induction j using Int.induction_on with
  | zero =>
    have hz : slide 0 x = x := funext fun n => congrArg x (add_zero n)
    rw [zero_mul, hz, scroll_zero, scroll_zero]
  | succ _ ih =>
    rw [add_comm _ 1, add_mul, one_mul, slide_add, scroll_add, h.shift, ih, scroll_add]
  | pred i ih =>
    apply_fun scroll (p : ℤ)
    · have e : (p : ℤ) + (-i - 1) * p = -i * (p : ℤ) := by ring
      rw [← h.shift, ← scroll_add, ← slide_add, ← scroll_add, e, ih]
    · exact Function.LeftInverse.injective (scroll_neg_scroll _)

end Stencil

def Pass (c : Mode) (p : ℕ) (b : Bank) (L : Data → Ctrl →ₗ[ℝ] Force) (ε : ℝ)
    (R : Response b.Chan) (d : Data) : Prop :=
  ∀ x, tape b.Chan x 1 → center c p test (b.write x - L d (R d x)) ε

variable {K : Set Data} {b : Bank} {L : Data → Ctrl →ₗ[ℝ] Force}
  {R S : Response b.Chan} {ε ε' : ℝ}

theorem Pass.convex {T : Response b.Chan} {d : Data} {a : ℝ} (ha : a ∈ Icc 0 1)
    (ht : ∀ x, T d x = a • R d x + (1 - a) • S d x)
    (h : a ≠ 0 → Pass c p b L ε R d)
    (g : a ≠ 1 → Pass c p b L ε S d) : Pass c p b L ε T d := by
  intro x hx
  rw [ht]
  by_cases h0 : a = 0
  · rw [h0, zero_smul, sub_zero, one_smul, zero_add]
    exact g (by simp [h0]) x hx
  by_cases h1 : a = 1
  · rw [h1, sub_self, zero_smul, one_smul, add_zero]
    exact h h0 x hx
  rw [map_add, map_smul, map_smul]
  convert center_valid.add (center_valid.smul a (h h0 x hx))
    (center_valid.smul (1 - a) (g h1 x hx)) using 1
  · simp only [smul_sub, sub_smul, one_smul]; abel
  · rw [abs_of_nonneg ha.1, abs_of_nonneg (sub_nonneg.mpr ha.2)]; ring

namespace Law

variable (h : Law c p k K L)
include h

theorem pass_near (hb : b.Good c) (hR : Stencil c p R) (he : ε < ε')
    {d₀} (hd₀ : d₀ ∈ K) (h₀ : Pass c p b L ε R d₀)
    {d : Hy Data} (hd : NearData c p k K d) (hn : Near (𝓝 d₀) d) :
    Ev (Pass c p b L ε' R d) := by
  unfold Pass
  refine ev_forall.mpr fun x => ev_imp.mpr fun hx => ?_
  obtain ⟨x₀, hx₀, ht⟩ := tape_extract hx
  obtain ⟨C, _, hc⟩ := (hR.tame plenty).bound
  have hc' : R d x ≲g[ctrlC c plenty] 1 :=
    ⟨C * 1, filter_all _ => (hc _).2 ¡hx, Budget.base.of_bound (.const _)⟩
  obtain ⟨gl, nl⟩ := h.transfer hd hd₀ hn hc' ⟨_, (hc _).2 hx₀⟩
    (hR.cont.continuousAt.tendsto.comp (hn.tendsto.prodMk_nhds ht))
  obtain ⟨D, hd'⟩ := hb.write_bound (middle + 1)
  have gb : b.write x ≲g[forceC c (middle + 1)] 1 :=
    ⟨D * 1, filter_all _ => hd'.2 ¡hx, Budget.base.of_bound (.const _)⟩
  have le : test + 1 ≤ middle + 1 := by unfold test middle; omega
  exact center_transfer ((forceC_drop le).gbound (forceC_solid.valid.evValid.sub gb gl))
    ((ht.map hb.continuous_write.continuousAt).sub nl) (h₀ x₀ hx₀) he

theorem raw_compact : IsCompact K := by
  refine isCompact_iff_ultrafilter_le_nhds.mpr fun u hu => ?_
  obtain ⟨d, hd, t⟩ := h.compact.lim (f := id) (le_principal_iff.mp hu)
  exact ⟨d, hd, tendsto_id'.mp (dataC_solid.tendsto t)⟩

theorem raw_closure {S : Set Data} {d₀} (hs : S ⊆ K) (h₀ : d₀ ∈ closure S) :
    ∃ d : Hy Data, Ev (d ∈ S) ∧ Near (𝓝 d₀) d := by
  obtain ⟨u, hu, ht⟩ := mem_closure_iff_ultrafilter.mp h₀
  obtain ⟨d₁, _, t⟩ := h.compact.lim (u := u) (f := id) (mem_of_superset hu hs)
  obtain rfl := tendsto_nhds_unique (tendsto_id'.mpr ht) (dataC_solid.tendsto t)
  let r : Hy ℝ := 1 / (UIdx.index + 1)
  have hr : Near (𝓝 0) r :=
    tendsto_one_div_add_atTop_nhds_zero_nat.comp (tendsto_atTop.mpr ev_index)
  have he : Ev (∃ d ∈ S, dataC c (baseReg c k) (d - d₀) r) :=
    .of_forall ((Eventually.and hu (t r (by unfold r; positivity))).exists)
  obtain ⟨d, hd⟩ := ev_exists.mp he
  obtain ⟨hd, td⟩ := ev_and.mp hd
  refine ⟨d, hd, (dataC_solid (c := c) (k := baseReg c k)).tendsto fun ε hε => ?_⟩
  exact filter_all _ => dataC_solid.valid.mono ¡td ¡(hr.tendsto.eventually_le_const hε)

theorem pass_weight (hb : b.Good c) (hR : Stencil c p R) (he : ε < ε')
    {d₀} (hd₀ : d₀ ∈ K) (h₀ : Pass c p b L ε R d₀) :
    ∃ w, Weight c w ∧ (∀ᶠ y in 𝓝 d₀, w y = 1) ∧
      ∀ d ∈ K, w d ≠ 0 → Pass c p b L ε' R d := by
  let S := {d | d ∈ K ∧ ¬ Pass c p b L ε' R d}
  have hs : S ⊆ K := fun _ e => e.1
  have hn : d₀ ∉ closure S := by
    intro he'
    obtain ⟨d, hd, ht⟩ := h.raw_closure hs he'
    have eq := h.pass_near hb hR he hd₀ h₀ (h.toSetup.near (hd.mono (fun h => h.1))) ht
    obtain ⟨_, i, j⟩ := (hd.and eq).exists
    exact i.2 j
  have hk := h.raw_compact
  obtain ⟨w, a, f, g⟩ := exists_weight c
    (hk.of_isClosed_subset isClosed_closure (closure_minimal hs hk.isClosed)) hn
  exact ⟨w, a, f, fun d hd he =>
    Classical.byContradiction fun h => he (g d (subset_closure ⟨hd, h⟩))⟩

/-- Blend good responses for the whole stationary family at once. -/
theorem blend (hb : b.Good c) (he : ε < ε')
    (h₀ : ∀ d ∈ K, ∃ R, Stencil c p R ∧ Pass c p b L ε R d) :
    ∃ R, Stencil c p R ∧ ∀ d ∈ K, Pass c p b L ε' R d := by
  let P (U : Set Data) := ∀ (S : Response b.Chan), Stencil c p S →
    ∃ T, Stencil c p T ∧ ∀ d ∈ K,
      d ∈ U ∨ Pass c p b L ε' S d → Pass c p b L ε' T d
  suffices P K by
    obtain ⟨T, t, f⟩ := this 0 .zero
    exact ⟨T, t, fun d hd => f d hd (.inl hd)⟩
  refine h.raw_compact.induction_on ?_ ?_ ?_ ?_
  · exact fun S s => ⟨S, s, fun _ _ e => e.resolve_left (notMem_empty _)⟩
  · intro _ _ sub a S s
    obtain ⟨T, t, f⟩ := a S s
    exact ⟨T, t, fun d hd e => f d hd (e.imp_left fun h => sub h)⟩
  · intro _ _ a b S s
    obtain ⟨T, t, f⟩ := a S s
    obtain ⟨R, r, g⟩ := b T t
    refine ⟨R, r, fun d hd e => g d hd ?_⟩
    rcases e with (e|e)|e
    · exact .inr (f _ hd (.inl e))
    · exact .inl e
    · exact .inr (f _ hd (.inr e))
  · intro d hd
    obtain ⟨R, r, f⟩ := h₀ d hd
    obtain ⟨w, g, u, v⟩ := h.pass_weight hb r he hd f
    refine ⟨{y | w y = 1}, mem_nhdsWithin_of_mem_nhds u, fun S s => ?_⟩
    obtain ⟨T, t, i⟩ := Stencil.glue h.hp r s g
    exact ⟨T, t, fun y hy e =>
      Pass.convex (g.range y) (i y (h.loops hy)) (v y hy) (fun h => e.resolve_left h)⟩

/-- Center-period tests at the stations imply global success with pacing allowed. -/
theorem pace (hb : b.Good c) (hR : Stencil c p R) (he : ε < ε')
    (h₀ : ∀ d ∈ K, Pass c p b L ε R d)
    {d : Hy Data} (hd : NearData c p k K d) :
    Ev ((tape b.Chan).op (forceC c test) (⇑(b.write - L d ∘ₗ R d)) ε') := by
  have aux : Ev (∀ x, tape b.Chan x 1 → ∀ j : ℤ,
      center c p test (scroll (j * p) (b.write x - L d (R d x))) ε') := by
    refine ev_forall.mpr fun x => ev_imp.mpr fun hx => ev_forall.mpr fun j => ?_
    have nh := hd.scroll j
    obtain ⟨a, ha, hn⟩ := nh.here
    have pa := h.pass_near hb hR he ha (h₀ _ ha) nh hn
    obtain ⟨_, _, hb'⟩ := (hR.tame cost).bound
    filter_upwards [h.shiftL hd j, hx, pa] with _ hs hx hp'
    rw [map_sub, hs _ ⟨_, (hb' _).2 hx⟩, ← hR.shift_many, ← hb.write_slide]
    exact hp' _ (slide_bound hx _)
  filter_upwards [aux] with _ ha
  exact Gauge.op_of_unit (f := ⇑(b.write - L d ∘ₗ R d)) tape_valid forceC_solid.valid
    (fun a x _ => map_smul _ a x) (fun x hx => force_of_center h.hp (ha x hx))

theorem prescribe (hb : b.Good c) (s : ℝ) (he : 0 < ε)
    (h₀ : ∀ δ > 0, ∀ d ∈ K, ∃ R, Stencil c p R ∧ Pass c p b L δ R d) :
    ∃ R, Prescription c p k K b s ε R := by
  have hr : Tame c (forceH c s) (tape b.Chan) (fun _ => b.read) :=
    .const validForceH tape_valid (hb.read_bound s)
  obtain ⟨C, hC, hb'⟩ := hr.bound
  obtain ⟨δ, hδ, hd⟩ := exists_between (div_pos he hC)
  obtain ⟨R, hR, e⟩ := h.blend hb (half_lt_self hδ) (h₀ _ (half_pos hδ))
  have t := fun m => (hR.tame m).comp hr
  refine ⟨fun d => R d ∘ₗ b.read, ?_, fun m => (t m).bound, fun m => (t m).lip,
    fun m => (t m).boxes, ?_⟩
  · intro d f
    rw [LinearMap.comp_apply, LinearMap.comp_apply, hb.read_scroll, hR.shift]
  intro d hn
  obtain ⟨_, _, a⟩ := (t cost).bound
  filter_upwards [h.agrees hn, h.pace hb hR hd e hn] with _ ha hg f hf
  rw [← ha _ ⟨_, (a _).2 hf⟩]
  have hx := (hb' d).2 hf
  rw [mul_one] at hx
  have hy := hg.2 hx
  rw [div_mul_cancel₀ _ hC.ne'] at hy
  exact hy

end Law

/-- Frozen stencil with finite range. -/
public structure Reel (c : Mode) (p : ℕ) (T : Tape I →ₗ[ℝ] Ctrl) : Prop where
  cont : Continuous T
  shift : ∀ x, T (slide p x) = scroll p (T x)
  bound : ∀ m, ((tape I).op (ctrlC c m)).mem T
  mute : ∃ r : ℕ, ∀ x : Tape I, (∀ i : ℤ, |i| ≤ r → x i = 0) → Mute p (T x)

theorem Reel.stencil {T : Tape I →ₗ[ℝ] Ctrl} (h : Reel c p T) :
    Stencil c p (fun _ => T) :=
  Stencil.const h.cont h.shift h.bound

public theorem Reel.shift_many {T : Tape I →ₗ[ℝ] Ctrl} (h : Reel c p T)
    (x : Tape I) (j : ℤ) :
    T (slide (j * p) x) = scroll (j * p) (T x) :=
  h.stencil.shift_many 0 x j

/-- Properties needed at one station to get a frozen stencil. We use
a linear extension of the operator off the class of regular controls. -/
public structure Station (c : Mode) (p : ℕ) (op : Ctrl → Force)
    (A : Ctrl →ₗ[ℝ] Force) : Prop where
  hp : 0 < p
  hα : IsCut c.α
  trueL {u} : (ctrlC c cost).mem u → A u = op u
  slides {u} : (ctrlC c cost).mem u → A (scroll p u) = scroll p (A u)
  transfer {u : Hy Ctrl} {u₀ : Ctrl} :
    (u ≲g[ctrlC c plenty] 1) → (ctrlC c plenty).mem u₀ → Near (𝓝 u₀) u →
    (A u ≲g[forceC c (middle + 1)] 1) ∧ Near (𝓝 (A u₀)) (A u)
  dense : ∀ (z : Circle) (f : Fin 2 → Force), LoopTwist p z f →
    (∀ i m, (forceC c m).mem (f i)) →
    ∀ ε > (0 : ℝ), ∃ x : Fin 2 → Ctrl, LoopTwist p z x ∧
      (∀ i m, (ctrlC c m).mem (x i)) ∧
      ∀ i, forceC c (200 + baseLevel) (op (x i) - f i) ε
  growth : ∃ D > 0, ∀ u r, 0 ≤ r → (ctrlC c cost).mem u →
    LogCtrl cost u r → center c p test (A u) (D * r)

/-! ## Solving at a twist

Fix a stationary `d`. At each twist we improve joint density to a
quantitative solve. It suffices to approximate a smooth bounded forcing
arbitrarily well, with a fixed bound on the control in a suitable order.
We work in `forceH` at the middle order.

* For the low-pass part of a forcing we can already approximate to a
  *fixed* small tolerance, with bounded cost, by joint density and
  compactness, including compactness in twist. Here use the low pass chosen
  by the preliminary high-pass solve.
* Adding that high-pass solve we get a contraction on the full problem.
  Iterate.
-/

def Reaches (c : Mode) (p : ℕ) (A : Ctrl →ₗ[ℝ] Force) (z : Circle)
    (f : Fin 2 → Force) (C ε : ℝ) : Prop :=
  ∃ u, LoopTwist p z u ∧ (∀ i, ctrlC c cost (u i) C) ∧
    ∀ i, forceH c middle (f i - A (u i)) ε

variable {z : Circle} {A : Ctrl →ₗ[ℝ] Force} {f : Fin 2 → Force} {C : ℝ}

theorem Reaches.mono (h : Reaches c p A z f C ε) {D} (hle : C ≤ D) (he : ε ≤ ε') :
    Reaches c p A z f D ε' :=
  let ⟨u, t, g, e⟩ := h
  ⟨u, t, fun i => ctrlC_solid.valid.mono (g i) hle, fun i => validForceH.mono (e i) he⟩

theorem scale_reaches
    (h : ∀ g, LoopTwist p z g → (∀ i, forceH c middle (g i) 1) → Reaches c p A z g C ε)
    {r : ℝ} (hr : 0 < r) (t : LoopTwist p z f) (hf : ∀ i, forceH c middle (f i) r) :
    Reaches c p A z f (r * C) (r * ε) := by
  have g i : forceH c middle (r⁻¹ • f i) 1 := by
    simpa only [abs_inv, abs_of_pos hr, inv_mul_cancel₀ hr.ne'] using validForceH.smul r⁻¹ (hf i)
  obtain ⟨u, tu, a, b⟩ := h _ (t.smul r⁻¹) g
  refine ⟨_, tu.smul r, fun i => ?_, fun i => ?_⟩
  · simpa only [abs_of_pos hr, Pi.smul_apply] using ctrlC_solid.valid.smul r (a i)
  · simpa only [abs_of_pos hr, Pi.smul_apply, smul_sub, smul_inv_smul₀ hr.ne', map_smul] using
      validForceH.smul r (b i)

theorem Law.station (h : Law c p k K L) {d : Data} (hd : d ∈ K) :
    Station c p (linOp d) (L d) := by
  have hn := h.toSetup.near (ev_const.mpr hd)
  refine ⟨h.hp, h.hα, fun hu => (ev_const.mp (h.agrees hn)) _ hu, ?_,
    h.transfer hn hd tendsto_const_nhds, h.dense hd, h.growth hd⟩
  intro u hu
  have hs := ev_const.mp (h.shiftL hn 1)
  rw [one_mul, show scroll p d = d from h.loops hd] at hs
  exact (hs u hu).symm

namespace Station

variable {op : Ctrl → Force} (h : Station c p op A)
include h

theorem twistL {u} (tu : LoopTwist p z u) (hu : ∀ i, (ctrlC c cost).mem (u i)) :
    LoopTwist p z (fun i => A (u i)) :=
  tu.map _ (fun i => h.slides (hu i))

theorem iterate (hp : 0 < C)
    (step : ∀ f, LoopTwist p z f → (∀ i, forceH c middle (f i) 1) →
      Reaches c p A z f C (1 / 2))
    {r : ℝ} (hr : 0 < r) (t : LoopTwist p z f) (hf : ∀ i, forceH c middle (f i) r)
    (he : 0 < ε) : Reaches c p A z f (r * (2 * C)) ε := by
  suffices aux : ∀ n : ℕ, ∀ g, LoopTwist p z g → (∀ i, forceH c middle (g i) 1) →
      Reaches c p A z g (2 * C) ((1 / 2) ^ n) by
    obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one (div_pos he hr) (show (1 : ℝ) / 2 < 1 by norm_num)
    exact (scale_reaches (aux n) hr t hf).mono le_rfl ((lt_div_iff₀' hr).mp hn).le
  intro n
  induction n with
  | zero =>
    intro _ t' hf'
    rw [pow_zero]
    exact (step _ t' hf').mono (by linarith) (by norm_num)
  | succ n ih =>
    intro g tg hg
    obtain ⟨u, tu, a, e⟩ := step _ tg hg
    have ts := tg.sub (h.twistL tu (fun i => ⟨_, a i⟩))
    obtain ⟨v, tv, b, s⟩ := scale_reaches ih (by norm_num) ts e
    refine ⟨_, tu.add tv, fun i => ctrlC_solid.valid.mono
      (ctrlC_solid.valid.add (a i) (b i)) (by linarith), fun i => ?_⟩
    rw [pow_succ', Pi.add_apply, map_add, ← sub_sub]
    exact s i

omit h in
theorem twist_limit {z : Hy Circle} {z₀ : Circle} {f : Hy (Fin 2 → Force)}
    {f₀ : Fin 2 → Force} (hz : Near (𝓝 z₀) z) (hf : ∀ i, Near (𝓝 (f₀ i)) (f i))
    (ht : Ev (LoopTwist p z f)) : LoopTwist p z₀ f₀ := by
  have hf' : Near (𝓝 f₀) f := tendsto_pi_nhds.mpr hf
  intro i
  have hs := (forceC_solid (c := vacMode 0) (k := 0)).continuous_scroll (p : ℤ)
  refine tendsto_nhds_unique ((hs.tendsto _).comp (hf i)) ?_
  exact (tendsto_pi_nhds.mp (tendsto_cscale (continuous_subtype_val.tendsto _ |>.comp hz)
      hf'.tendsto) i).congr' (ht.mono fun t => (t i).symm)

variable [SpaceHAPI]

omit h in
theorem mid_drop (c : Mode) : Drop (forceC c middle) (forceH c middle) := by
  refine drop_forceC_H ?_ le_rfl
  exact_mod_cast show 5 ≤ middle by unfold middle; omega

theorem low_near (he : 0 < ε) {z : Hy Circle} {f : Hy (Fin 2 → Force)}
    {f₀ : Fin 2 → Force} (hf : ∀ i, Near (𝓝 (f₀ i)) (f i)) (ht : Ev (LoopTwist p z f))
    (hm : ∀ i m, (forceC c m).mem (f₀ i)) (hb : ∀ i, f i ≲g[forceC c (middle + 1)] 1) :
    ∃ B : ℝ, Ev (Reaches c p A z f B ε) := by
  obtain ⟨z₀, _, hz⟩ := extract_compact isCompact_univ (x := z) (.of_forall (mem_univ _))
  obtain ⟨D, hD, bD⟩ := (mid_drop c).bound
  obtain ⟨X, hX, bX⟩ := (forceC_drop (c := c)
    (show middle ≤ 200 + baseLevel by unfold middle; omega)).bound
  let δ := (ε / D) / 2
  have hδ : 0 < δ := by unfold δ; positivity
  obtain ⟨u, tu, mu, eu⟩ := h.dense z₀ f₀ (twist_limit hz hf ht) hm _ (div_pos (half_pos hδ) hX)
  have e₀ (i) : center c p middle (f₀ i - A (u i)) (δ / 2) := by
    have ee := bX _ _ (eu i)
    rw [mul_div_cancel₀ _ hX.ne'] at ee
    rw [h.trueL (mu i cost), ← neg_sub]
    exact center_of_force (forceC_solid.valid.neg ee)
  let v : Hy (Fin 2 → Ctrl) := retwist p z₀ z u
  obtain ⟨B, hB⟩ := retwist_bound p z₀ (fun i => mu i cost)
  obtain ⟨Y, hY⟩ := retwist_bound p z₀ (fun i => mu i plenty)
  have ec : Ev (∀ i, center c p middle (f i - A (v i)) δ) := by
    refine eventually_all.mpr fun i => ?_
    have vn : Near (𝓝 (u i)) (v i) :=
      (tendsto_retwist p z₀ (fun j => mu j cost) i).comp hz
    have vb : v i ≲g[ctrlC c plenty] 1 :=
      ⟨Y, .of_forall (hY z i), Budget.base.of_bound (.const _)⟩
    obtain ⟨b, n⟩ := h.transfer vb (mu i plenty) vn
    exact center_transfer (forceC_solid.valid.evValid.sub (hb i) b)
      ((hf i).tendsto.sub n) (e₀ i) (half_lt_self hδ)
  refine ⟨B, ?_⟩
  filter_upwards [ec, ht] with _ ec ht
  have tv : LoopTwist p z v := retwist_twist h.hp tu
  have tt := ht.sub (h.twistL tv (fun i => ⟨_, hB z i⟩))
  refine ⟨v, tv, hB z, fun i => ?_⟩
  have e := bD _ _ (force_twist h.hp tt ec i)
  rw [show 2 * δ = ε / D by unfold δ; ring, mul_div_cancel₀ _ hD.ne'] at e
  exact e

theorem low_uniform (hb : b.Good c) (he : 0 < ε) :
    ∃ B > 0, ∀ z f, LoopTwist p z f → (∀ i, forceH c middle (f i) 1) →
      Reaches c p A z (fun i => b.filter (f i)) B ε := by
  let N : Hy ℝ := UIdx.index
  have hN (r : ℝ) : Ev (r < N) :=
    let ⟨n, hn⟩ := exists_nat_gt r
    filter_all _ => hn.trans_le (Nat.cast_le.mpr ¡(ev_index n))
  suffices hg : Ev (∀ z f, LoopTwist p z f → (∀ i, forceH c middle (f i) 1) →
      Reaches c p A z (fun i => b.filter (f i)) N ε) from
    ev_const.mp (filter_all _ => ⟨N, ¡(hN 0), ¡hg⟩)
  refine ev_forall.mpr fun z => ev_forall.mpr fun f => ev_imp.mpr fun tf =>
    ev_imp.mpr fun hf => ?_
  obtain ⟨D, hD⟩ := hb.read_bound middle
  choose x a n using fun i => tape_extract (filter_all _ => hD.2 ((¡hf) i))
  have fn (i) : Near (𝓝 (b.write (x i))) (b.filter (f i)) :=
    (n i).map hb.continuous_write.continuousAt
  have tm : Ev (LoopTwist p z (fun i => b.filter (f i))) :=
    tf.mono fun t => t.map b.filter (fun _ => (hb.scroll_filter ..).symm)
  have fm i m : (forceC c m).mem (b.write (x i)) :=
    let ⟨_, g⟩ := hb.write_bound m
    ⟨_, g.2 (a i)⟩
  obtain ⟨C, g⟩ := hb.filter_mem middle (middle + 1)
  obtain ⟨B, hB⟩ := h.low_near he (f := fun i => b.filter (f i))
    (f₀ := fun i => b.write (x i)) fn tm fm (fun i =>
    ⟨C * 1, filter_all _ => g.2 ((¡hf) i), Budget.base.of_bound (.const _)⟩)
  exact filter_all _ => (¡hB).mono (¡(hN B)).le le_rfl

theorem contraction (hp : PassFor c p op) :
    ∃ C > 0, ∀ z f, LoopTwist p z f → (∀ i, forceH c middle (f i) 1) →
      Reaches c p A z f C (1 / 2) := by
  obtain ⟨b, Q, hb, s, ⟨D, hD⟩, e⟩ := hp
  obtain ⟨B, hB, t⟩ := h.low_uniform hb (show (0 : ℝ) < 1 / 8 by norm_num)
  refine ⟨D * 1 + B, add_pos_of_nonneg_of_pos (mul_nonneg hD.1 zero_le_one) hB, fun z f tf hf => ?_⟩
  obtain ⟨v, tv, a, bv⟩ := t z f tf hf
  refine ⟨_, (tf.map Q (fun _ => s _)).add tv,
    fun i => ctrlC_solid.valid.add (hD.2 (hf i)) (a i), fun i => ?_⟩
  rw [Pi.add_apply, map_add, h.trueL ⟨_, hD.2 (hf i)⟩]
  convert validForceH.mono (validForceH.add (e (hf i)) (bv i)) (show _ ≤ 1 / 2 by norm_num) using 1
  abel

open Splice

omit h [SpaceHAPI] in
theorem growth_of_bound {m : ℕ} {u} (hu : ctrlC c m u C) : LogCtrl m u C := by
  have b (t : ℝ) : C ≤ C * (1 + |t|) :=
    le_mul_of_one_le_right (ctrlC_solid.valid.nonneg hu)
      (le_add_of_nonneg_right (abs_nonneg _))
  exact ⟨fun _ e => (hu.1.1.3 e).trans (b _),
    fun _ _ e => (hu.1.2.2.3 e).trans (b _),
    fun _ e => (hu.2.1.2.3 e).trans (b _),
    fun _ e => (hu.2.2.3 e).trans (b _)⟩

theorem solve_mode (hp : PassFor c p op) (hb : b.Good c) :
    ∃ B > 0, ∀ z x, Twisted (slide p) z x → (∀ i, tape b.Chan (x i) 1) →
      ∀ η > 0, ∃ v, LoopTwist p z v ∧ (∀ i m, (ctrlC c m).mem (v i)) ∧
        (∀ i, ctrlC c cost (v i) B) ∧
        ∀ i, center c p test (b.write (x i) - A (v i)) η := by
  obtain ⟨X, hX, bX⟩ := (mid_drop c).bound
  obtain ⟨W, hW⟩ := hb.write_bound middle
  let r := X * (W * 1) + 1
  have hr : 0 < r := by have := hW.1; unfold r; positivity
  obtain ⟨C, hC, s⟩ := h.contraction hp
  refine ⟨1 + r * (2 * C), by positivity, fun z x tx hx η he => ?_⟩
  have tf : LoopTwist p z (fun i => b.write (x i)) :=
    Twisted.map tx _ (fun i => (hb.write_slide _ _).symm)
  have bf i : forceH c middle (b.write (x i)) r :=
    validForceH.mono (bX _ _ (hW.2 (hx i))) (le_add_of_nonneg_right zero_le_one)
  have hl : (test : ℝ) + 5 ≤ middle := by
    exact_mod_cast show test + 5 ≤ middle by unfold test middle; omega
  obtain ⟨D, hD, bD⟩ := (drop_forceH_C (c := c) hl).bound
  obtain ⟨u, tu, bu, eu⟩ := h.iterate hC (s z) hr tf bf (div_pos (half_pos he) hD)
  obtain ⟨G, hG, bG⟩ := h.growth
  let δ := min 1 (η / 2 / G)
  have hδ : 0 < δ := by unfold δ; positivity
  obtain ⟨v, tv, mv, bv⟩ := (twistApprox_ctrl_cut h.hα h.hp z).approx tu (fun i => ⟨_, bu i⟩) hδ
  refine ⟨v, tv, mv, fun i => ?_, fun i => ?_⟩
  · rw [← sub_add_cancel (v i) (u i)]
    exact ctrlC_solid.valid.add (ctrlC_solid.valid.mono (bv i) (min_le_left ..)) (bu i)
  · have t := bD _ _ (eu i)
    rw [mul_div_cancel₀ _ hD.ne'] at t
    have g := bG _ _ hδ.le ⟨_, bv i⟩ (growth_of_bound (bv i))
    rw [map_sub] at g
    have g' := center_valid.mono g ((le_div_iff₀' hG).mp (min_le_right ..))
    have a := center_valid.sub (center_of_force t) g'
    rwa [sub_sub_sub_cancel_right, add_halves] at a

/-! ## Building the stencil at a station

Use a finite window of frequencies to recover an arbitrary input tape
exactly in the required band. Mix twisted solutions at these frequencies.
Window coefficients (one collection per cell) can vary as slowly as
desired, so the cost of pasting is low, by the growth estimate and the
mode bound **independent** of window size and tolerance.
-/

omit h [SpaceHAPI] in
theorem width (p : ℕ) (hb : b.Good c) :
    ∃ n : ℕ, ∀ x y : Tape b.Chan, (tape b.Chan).mem x → (tape b.Chan).mem y →
      (∀ i : ℤ, |i| ≤ n → x i = y i) → center c p test (b.write x - b.write y) 0 := by
  obtain ⟨n, f⟩ := hb.write_local p
  obtain ⟨_, a⟩ := hb.write_bound test
  refine ⟨n, ?_⟩
  rintro x y ⟨_, hx⟩ ⟨_, hy⟩ e
  have g := forceC_solid.valid.sub (a.2 hx) (a.2 hy)
  refine ⟨⟨g.1.1, le_rfl, fun z hz => ?_⟩, g.2.1, g.2.2.1, le_rfl, fun z hz => ?_⟩
  · have t : (b.write x - b.write y).1 =ᶠ[𝓝 z] 0 :=
      (f x y e z hz).1.mono fun _ => sub_eq_zero.mpr
    exact ((Splice.cnorm_congr t).trans cnorm_zero_fun).le
  · have t : (b.write x - b.write y).2 =ᶠ[𝓝 z] 0 :=
      (f x y e z hz).2.mono fun _ => sub_eq_zero.mpr
    exact ((Splice.cnorm_congr t).trans cnorm_zero_fun).le

omit h [SpaceHAPI] in
theorem build {J : Type} [Fintype J] {n : ℕ} {δ}
    (W : Frame I J p n δ) (v : J → Fin 2 → Ctrl)
    (tv : ∀ j, LoopTwist p (W.z j) (v j))
    (mv : ∀ j i m, (ctrlC c m).mem (v j i)) :
    ∃ T, Reel c p T ∧ ∀ x, T x = paste (fun n => W.mix n v x) := by
  let T := paste ∘ₗ LinearMap.pi fun n => W.mix n v
  refine ⟨T, ⟨?_, ?_, ?_, ?_⟩, fun _ => rfl⟩
  · exact continuous_paste.comp (continuous_pi (fun n => W.continuous_mix n v))
  · intro x
    change paste (fun n => W.mix n v _) = scroll _ (paste (fun n => W.mix n v _))
    rw [scroll_paste]
    exact congrArg paste (funext fun n => W.mix_scroll tv n x)
  · intro m
    obtain ⟨D, _, a⟩ := paste_bound c m
    obtain ⟨B, hB, g⟩ := finite_bound ctrlC_solid.valid
      (f := fun t : J × Fin 2 => v t.1 t.2) (fun t => mv t.1 t.2 m)
    exact ⟨_, Gauge.op_of_unit tape_valid ctrlC_solid.valid
      (fun _ _ _ => map_smul T _ _) fun x hx =>
      a (W.mix_bound ctrlC_solid.valid hB.le (v := v) (fun j i => g (j, i)) hx)⟩
  · let S := Icc (0:ℤ) ((p : ℤ) + 8)
    obtain ⟨r,hr⟩ := (eventually_all.mpr (fun n : S => W.mix_local n v)).exists
    exact ⟨r, fun x hx => paste_mute fun n hn => hr ⟨n, hn⟩ x hx⟩

public theorem frozen (hp : PassFor c p op) (hb : b.Good c) (he : 0 < ε) :
    ∃ T, Reel c p T ∧
      ∀ x, tape b.Chan x 1 → center c p test (b.write x - A (T x)) ε := by
  obtain ⟨n, hn⟩ := width p hb
  obtain ⟨B, hB, s⟩ := h.solve_mode hp hb
  obtain ⟨G, hG, bG⟩ := h.growth
  obtain ⟨D, hD, bD⟩ := paste_growth c cost
  let δ := ε / 2 / G / D / B
  have hδ : 0 < δ := by unfold δ; positivity
  obtain ⟨J, _, W⟩ := frame_exists b.Chan p n hδ
  obtain ⟨W⟩ := W
  have hη := div_pos (half_pos he) W.K_pos
  choose v tv mv bv ev using fun j => s _ _ (W.twist j) (W.unit j) _ hη
  obtain ⟨R, r, eq⟩ := build W v tv mv
  refine ⟨R, r, fun x hx => ?_⟩

  let y := W.mix 0 W.signal x
  have my : (tape b.Chan).mem y :=
    ⟨_, W.mix_bound tape_valid zero_le_one W.unit hx 0⟩
  have a := hn x y ⟨_, hx⟩ my (fun _ g => (W.mix_recover x g).symm)
  have e : center c p test (b.write y - A (W.mix 0 v x)) (ε / 2) := by
    unfold y
    rw [W.map_mix, W.map_mix, W.sub_mix]
    conv => rhs; rw [← mul_div_cancel₀ (ε / 2) W.K_pos.ne']
    exact W.mix_bound center_valid hη.le ev hx 0

  -- Cost of pasting. Compare with using only the mix centered on cell zero.
  have m : (ctrlC c cost).mem (W.mix 0 v x) :=
    ⟨_, W.mix_bound ctrlC_solid.valid hB.le bv hx 0⟩
  have q := bD (mul_nonneg hδ.le hB.le) (u := fun j => W.mix j v x - W.mix 0 v x)
    (fun j => ctrlC_solid.valid.mono (W.mix_slow ctrlC_solid.valid hB.le bv hx j)
      (by
        rw [mul_right_comm]
        exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_left zero_le_one) (by positivity)))
  have eq' : paste (fun j => W.mix j v x - W.mix 0 v x) = R x - W.mix 0 v x :=
    (map_sub paste (fun j => W.mix j v x) (fun _ => W.mix 0 v x)).trans (by
      rw [eq, paste_const m])
  rw [eq'] at q
  have m' : (ctrlC c cost).mem (R x) :=
    let ⟨_, g⟩ := r.bound cost
    ⟨_, g.2 hx⟩
  have g := bG _ _ (by positivity) (ctrlC_solid.valid.sub_mem m' m) q
  have cancel : G * (D * (δ * B)) = ε / 2 := by
    rw [show δ * B = ε / 2 / G / D by exact div_mul_cancel₀ _ hB.ne',
      mul_div_cancel₀ _ hD.ne', mul_div_cancel₀ _ hG.ne']
  rw [map_sub, cancel] at g
  have total := center_valid.add a (center_valid.sub e g)
  rwa [sub_sub_sub_cancel_right, sub_add_sub_cancel, add_halves, zero_add] at total

end Station

theorem Law.solve [SpaceHAPI] (h : Law c p k K L) (hf : ∀ d ∈ K, HighPass c p d)
    (hb : b.Good c) (s : ℝ) (he : 0 < ε) :
    ∃ R, Prescription c p k K b s ε R := by
  refine h.prescribe hb s he (fun _ hδ d hd => ?_)
  obtain ⟨_,r,he⟩ := (h.station hd).frozen (hf d hd) hb hδ
  exact ⟨_,r.stencil,he⟩

/-! ## Apply this to the joint system -/

theorem lower_log {m n : ℕ} (h : m ≤ n) {u : Ctrl} {r}
    (hu : LogCtrl n u r) : LogCtrl m u r where
  metric x hx := (cnorm_mono h).trans (hu.metric x hx)
  launch x y hx := (Gas.pnorm_mono h).trans (hu.launch x y hx)
  stress x hx := (cnorm_mono h).trans (hu.stress x hx)
  gauge x hx := (cnorm_mono h).trans (hu.gauge x hx)

theorem log_center {m : ℕ} {f : Force} (p : ℕ) {r} (hr : 0 ≤ r)
    (hf : (forceC c m).mem f) (hg : LogForce m f r) :
    center c p m f ((1 + |shift p|) * r) := by
  rw [mul_comm]
  have hp : 0 ≤ r * (1 + |shift p|) := by positivity
  have b {x} (hx : x ∈ core p) : r * (1 + |ell x|) ≤ r * (1 + |shift p|) := by
    rw [abs_of_nonneg hx.2.1]
    exact mul_le_mul_of_nonneg_left
      (add_le_add le_rfl (hx.2.2.trans (le_abs_self _))) hr
  obtain ⟨_, h₁, hc, h₂⟩ := hf
  exact ⟨⟨h₁.1, hp, fun x hx => (hg.first x hx.1).trans (b hx)⟩, hc,
    h₂.1, hp, fun x hx => (hg.second x hx.1).trans (b hx)⟩

theorem exists_law [SystemAPI] [Damping.TransferAPI] [Gas.StabilityAPI]
    (h : Setup c p k K) : ∃ L, Law c p k K L := by
  choose! L eq using fun d (ht : Tune c d) => ht.linOp_linear.extension
  have dw := ctrlC_drop (c := c) (show 8 ≤ cost by unfold cost; omega)
  refine ⟨L, h, fun hd => (h.tune_near hd).mono fun ht _ hu => eq _ ht (dw.mem hu),
    ?_, ?_, ?_⟩
  · intro d hd j
    filter_upwards [h.tune_near hd, h.tune_near (hd.scroll j)] with _ ht ht'
    intro u hu
    obtain ⟨_, hm⟩ := dw.mem hu
    rw [eq _ ht ⟨_, hm⟩, eq _ ht' ⟨_, ctrlC_solid.scroll _ hm⟩,
      ht.linOp_scroll ⟨_, hm⟩]
  · intro d d₀ u u₀ hd hd₀ hn hu hu₀ hnu
    have dw' := ctrlC_drop (c := c) (show 8 ≤ plenty by unfold plenty; omega)
    have m : Matched (forceC c (240 + baseLevel)) (L d u) (L d₀ u₀) := by
      refine (h.linOp_local hd (h.near (ev_const.mpr hd₀)) ?_
        (.of_near ctrlC_solid.valid hu hu₀ hnu)).congr ?_
          (ev_const.mpr (eq _ (h.tune_station hd₀) (dw'.mem hu₀)).symm)
      · simpa only [sub_self, Near] using hn.tendsto.sub (tendsto_const_nhds (x := d₀))
      · filter_upwards [h.tune_near hd, hu.mem] with _ ht hm using (eq _ ht (dw'.mem hm)).symm
    exact ⟨(forceC_drop (by unfold middle; omega)).gbound m.left, m.constant⟩
  · intro d hd
    obtain ⟨C, hC, bC⟩ := SystemAPI.lin_growth h
    refine ⟨(1 + |shift p|) * C, by positivity, fun u r hr hu hg => ?_⟩
    rw [eq _ (h.tune_station hd) (dw.mem hu), mul_assoc]
    have hl : 100 + baseLevel ≤ cost := by unfold cost; omega
    have hm := (ctrlC_drop hl).mem hu
    exact log_center p (mul_nonneg hC.le hr) ((h.linOp_station hd).mem hm)
      (bC hd hm (lower_log hl hg))

public theorem makeLowAPI [Cap.HighAPI] [SpaceHAPI] [SystemAPI]
    [Damping.TransferAPI] [Gas.StabilityAPI] : LowAPI where
  bank := bank_exists
  filter_bound := Bank.Good.filter_mem
  low := by
    intro c p k K h hf b hb s ε he
    obtain ⟨_, hL⟩ := exists_law h
    exact hL.solve hf hb s he

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.Render.LowFreq.makeLowAPI

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Render.LowFreq
