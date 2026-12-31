module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.StabSeamModeDefs
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Generic.SenseSP
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Generic.Sense.Defs
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Generic.Sky
public import Mathlib.Analysis.Analytic.IteratedFDeriv
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.LinearAlgebra.Matrix.Trace

/-!
# Algebra for sensing

The two main deductions here are:

* `safe_generic`: a reduction to sampling tests regular in the comoving
  label. We must rule out an accidental formula for the squared norm of a
  transported principal symbol, on *all* samples, with finitely many
  shared nuisance parameters.
* `Clash.zero`: if on a cap the contributions to sensing cancel against a
  fixed jet functional for every pair of probes (abstracted in terms of
  oscillatory signals), the word must vanish. Above order zero, uses
  safety as above, and at order zero just a triple test.

Cf4–6. We also isolate decomposition of the words into twists.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Generic

set_option autoImplicit false
@[expose] public section
noncomputable section

section
namespace Sense

open Filter Set
open scoped Topology ContDiff Matrix Matrix.Norms.Elementwise

/-! ## Cutting singular zeros (Cf4 sampling) -/

section

open scoped FastInstances FastInstances.Normed
variable {A W : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
  [NormedAddCommGroup W] [NormedSpace ℝ W]
  {f : A × W → ℝ} {x : A × W}

/-- Differentiate in sample space only. -/
def cutD (f : A × W → ℝ) (n : ℕ) (v : W) (x : A × W) : ℝ :=
  iteratedFDeriv ℝ n f x (fun _ => (0, v))

lemma cutD_analyticAt (h : AnalyticAt ℝ f x) (n : ℕ) (v : W) :
    AnalyticAt ℝ (cutD f n v) x :=
  let e := ContinuousMultilinearMap.apply ℝ (fun _ : Fin n => A × W) ℝ (fun _ => (0, v))
  (e.contDiff.contDiffAt.comp x
    ((h.contDiffAt (n := ω)).iteratedFDeriv_right le_top)).analyticAt

lemma cutD_next (h : AnalyticAt ℝ f x) (n : ℕ) (v : W) :
    cutD f (n + 1) v x = fderiv ℝ (cutD f n v) x (0, v) := by
  let e := ContinuousMultilinearMap.apply ℝ (fun _ : Fin n => A × W) ℝ (fun _ => (0, v))
  have hc : ContDiffAt ℝ ω (iteratedFDeriv ℝ n f) x :=
    (h.contDiffAt (n := ω)).iteratedFDeriv_right le_top
  change iteratedFDeriv ℝ _ f x _ = fderiv ℝ (e ∘ iteratedFDeriv ℝ n f) x (0, v)
  rw [iteratedFDeriv_succ_apply_left,
    (e.hasFDerivAt.comp x (hc.differentiableAt (by simp)).hasFDerivAt).fderiv]
  rfl

/-- At a zero of an analytic function nontrivial in sample space, at least one test
in a fixed countable family has a *regular* zero in sample space. -/
theorem exists_cutD {d : ℕ → W} (hd : DenseRange d) {a : A} {w : W}
    (h : AnalyticAt ℝ f (a, w)) (hz : f (a, w) = 0)
    (hng : ¬ ∀ᶠ z in 𝓝 w, f (a, z) = 0) :
    ∃ n m : ℕ, cutD f n (d m) (a, w) = 0 ∧
      fderiv ℝ (cutD f n (d m)) (a, w) (0, d m) ≠ 0 := by
  by_contra! h'
  have hcut (m n) : cutD f n (d m) (a, w) = 0 := by
    induction n with
    | zero => simpa [cutD] using hz
    | succ n ih =>
      rw [cutD_next h]
      exact h' n m ih
  obtain ⟨p, r, hp⟩ := h
  have hpz (n) (v : W) : (p n) (fun _ => (0, v)) = 0 := by
    refine hd.induction_on v ?_ ?_
    · exact isClosed_eq (by fun_prop) continuous_const
    · intro m
      have hz' := hcut m n
      rw [cutD, hp.iteratedFDeriv_eq_sum_of_completeSpace] at hz'
      simpa [nsmul_eq_mul] using hz'
  apply hng
  have ht : Tendsto (fun z => ((0 : A), z - w)) (𝓝 w) (𝓝 0) := by
    simpa only [sub_self, Prod.mk_zero_zero] using
      (show Continuous (fun z => ((0 : A), z - w)) from by fun_prop).tendsto w
  filter_upwards [ht.eventually (Metric.eball_mem_nhds 0 hp.r_pos)] with z hz
  simpa [hpz] using (hp.hasSum hz).tsum_eq.symm

open TopologicalSpace

/-- Reduce simultaneous avoidance of analytic equations at samples `w i`, allowing
nuisance parameters `a`, to avoidance at regular zeros only. No global analyticity needed. -/
theorem avoid_analytic {X ι : Type*} [Finite ι] {l : Filter X} [CountableInterFilter l]
    [SeparableSpace W] {P : Type*} (π : ι → P → A)
    (good : X → P → (ι → W) → Prop)
    (reg : ∀ f : ι → A × W → ℝ, ∀ᶠ x in l, ∀ a w, good x a w →
      ¬ ∀ i, AnalyticAt ℝ (f i) (π i a, w i) ∧ f i (π i a, w i) = 0 ∧
        ∃ v, fderiv ℝ (f i) (π i a, w i) (0, v) ≠ 0)
    (f : ι → A × W → ℝ) :
    ∀ᶠ x in l, ∀ a w, good x a w →
      ¬ ∀ i, AnalyticAt ℝ (f i) (π i a, w i) ∧ f i (π i a, w i) = 0 ∧
        ¬ ∀ᶠ z in 𝓝 (w i), f i (π i a, z) = 0 := by
  filter_upwards [eventually_countable_forall.2 fun n : ι → ℕ =>
    eventually_countable_forall.2 fun m : ι → ℕ =>
      reg (fun i => cutD (f i) (n i) (denseSeq W (m i)))] with x hx
  intro a w hg hf
  choose n m hz hn using fun i =>
    exists_cutD (denseRange_denseSeq W) (hf i).1 (hf i).2.1 (hf i).2.2
  exact hx n m a w hg fun i => ⟨cutD_analyticAt (hf i).1 _ _, hz i, _, hn i⟩

end

/-! ## Orthogonal conjugation of real symbols -/

def hsq (B : M2) : ℝ := (Bᵀ * B).trace

lemma hsq_transpose (B : M2) : hsq Bᵀ = hsq B := by
  unfold hsq
  rw [Matrix.transpose_transpose, Matrix.trace_mul_comm]

lemma hsq_sum (B : M2) : hsq B = ∑ j, ∑ i, B i j ^ 2 := by
  simp [hsq, Matrix.trace, Matrix.mul_apply, pow_two]

lemma hsq_smul (c : ℝ) (B : M2) : hsq (c • B) = c ^ 2 * hsq B := by
  rw [hsq, Matrix.transpose_smul, smul_mul_assoc, mul_smul_comm, smul_smul,
    Matrix.trace_smul, smul_eq_mul, hsq, pow_two]

lemma zero_of_hsq_zero {B : M2} (h : hsq B = 0) : B = 0 := by
  rw [hsq_sum] at h
  ext i j
  have hj := (Finset.sum_eq_zero_iff_of_nonneg (by intros; positivity)).mp h j
    (Finset.mem_univ _)
  exact sq_eq_zero_iff.mp ((Finset.sum_eq_zero_iff_of_nonneg
    (fun _ _ => sq_nonneg _)).mp hj i (Finset.mem_univ _))

lemma hsq_analyticAt (B : M2) : AnalyticAt ℝ hsq B := by
  apply ContDiffAt.analyticAt
  simp_rw [show hsq = _ from funext hsq_sum]
  fun_prop

end Sense
end

section

open Sense
open scoped Matrix

namespace Stretch

variable {T U : M2}

lemma inv_spec (h : Stretch T) :
    T⁻¹ * T = 1 ∧ ∃ d : ℝ, 0 < d ∧ T⁻¹ = d • Tᵀ := by
  obtain ⟨c, hc, h⟩ := h
  have ih : (c⁻¹ • Tᵀ) * T = 1 := by
    rw [smul_mul_assoc, h, inv_smul_smul₀ hc.ne']
  rw [Matrix.inv_eq_left_inv ih]
  exact ⟨ih, c⁻¹, inv_pos.mpr hc, rfl⟩

lemma inv_mul (h : Stretch T) : T⁻¹ * T = 1 := h.inv_spec.1

lemma mul_inv (h : Stretch T) : T * T⁻¹ = 1 := mul_eq_one_comm.mp h.inv_mul

lemma mul (h : Stretch T) (g : Stretch U) : Stretch (T * U) := by
  obtain ⟨c, hc, h⟩ := h
  obtain ⟨d, hd, g⟩ := g
  refine ⟨_, mul_pos hc hd, ?_⟩
  rw [Matrix.transpose_mul, mul_assoc, ← mul_assoc Tᵀ, h,
    smul_mul_assoc, one_mul, mul_smul_comm, g, smul_smul]

lemma inv (h : Stretch T) : Stretch T⁻¹ := by
  obtain ⟨d, hd, e⟩ := h.inv_spec.2
  refine ⟨d, hd, ?_⟩
  nth_rw 1 [e]
  rw [Matrix.transpose_smul, Matrix.transpose_transpose, smul_mul_assoc, h.mul_inv]

lemma trace_send (h : Stretch T) (B) : (send T B).trace = B.trace := by
  rw [send, Matrix.trace_mul_cycle, h.inv_mul, one_mul]

lemma transpose_send (h : Stretch T) (B) : (send T B)ᵀ = send T Bᵀ := by
  obtain ⟨d, -, e⟩ := h.inv_spec.2
  unfold send
  rw [e, Matrix.transpose_mul, Matrix.transpose_smul, Matrix.transpose_transpose,
    Matrix.transpose_mul, smul_mul_assoc, mul_smul_comm, mul_assoc]

lemma send_mul (h : Stretch T) (B C) : send T (B * C) = send T B * send T C := by
  unfold send
  rw [mul_assoc (T * B), ← mul_assoc _ _ T⁻¹,
    ← mul_assoc T⁻¹ T, h.inv_mul, one_mul]
  simp only [mul_assoc]

lemma hsq_send (h : Stretch T) (B) : hsq (send T B) = hsq B := by
  unfold hsq
  rw [h.transpose_send, ← h.send_mul, h.trace_send]

/-- Matrix tag relation implies a scalar sample relation independent even of both
transmissions. -/
lemma hsq_eq (h : Stretch T) (g : Stretch U) {B C : M2} {s b : ℝ}
    (htag : (send T B)ᵀ + s • send U C = b • 1) :
    hsq B = hsq (b • 1 - s • C) := by
  rw [← h.hsq_send B, ← hsq_transpose, eq_sub_of_add_eq htag,
    ← g.hsq_send (b • 1 - s • C)]
  congr 1
  unfold send
  rw [mul_sub, sub_mul, mul_smul_comm, mul_one, smul_mul_assoc, g.mul_inv,
    mul_smul_comm, smul_mul_assoc]

end Stretch

lemma Stretch.hsq_eq_of_trace {T U : M2} (h : Stretch T) (g : Stretch U)
    {B C : M2} {s b : ℝ} (hB : B.trace = 0) (hC : C.trace = 0)
    (htag : (send T B)ᵀ + s • send U C = b • 1) :
    hsq B = hsq ((0 : ℝ) • (1 : M2) - s • C) := by
  have ht := congrArg Matrix.trace htag
  simp [h.trace_send, g.trace_send, hB, hC] at ht
  subst b
  exact h.hsq_eq g htag

end

namespace Sense
open scoped VacuumCollapse.Extensions.Matrix

open Filter Set
open scoped Topology ContDiff Matrix Matrix.Norms.Elementwise

private lemma pair_sum_zero {E : Type*} [AddCommGroup E] [Module ℝ E]
    (f : Fin 3 → E) (hf : ∀ i j, i < j → f i + f j = 0) : f 0 = 0 := by
  have h12 : f 1 = f 2 := add_left_cancel
    ((hf 0 1 (by decide)).trans (hf 0 2 (by decide)).symm)
  have h := hf 1 2 (by decide)
  rw [h12, ← two_smul ℝ, smul_eq_zero] at h
  simpa [h.resolve_left (by norm_num)] using hf 0 2 (by decide)

/-- Three pair tests force a symmetric tracefree tag to vanish. Transmissions at a ray
must be the same for both tests involving that ray. -/
lemma zero_of_stf_tags (T : Fin 3 → M2) (h : ∀ i, Stretch (T i))
    {B : M2} (ht : B.trace = 0) (hs : Bᵀ = B)
    (htag : ∀ i j, i < j → stf ℝ ((send (T i) B)ᵀ + send (T j) B) = 0) :
    B = 0 := by
  simp only [map_add, stf_transpose] at htag
  have e := pair_sum_zero (fun i => stf ℝ (send (T i) B)) htag
  rw [stf_apply, (h _).transpose_send, hs, (h _).trace_send, ht,
    zero_smul, sub_zero, ← two_smul ℝ, smul_eq_zero] at e
  apply zero_of_hsq_zero
  rw [← (h 0).hsq_send, e.resolve_left (by norm_num)]
  simp [hsq]

/-! ## Symbols -/

open Weyl
sb_fix_matrix
open scoped FastInstances FastInstances.Normed FastInstances.Elementwise

local notation "RayData" => V 3 × V 3
local notation "Word₂" => WOp (Fin 2) (Fin 2)

private lemma mon_symbol_smul (m : Mono) (x ξ : V 3) {c : ℝ} (hc : 0 < c) :
    m.symbol x (c • ξ) = c ^ m.order * m.symbol x ξ := by
  unfold Mono.symbol Mono.dEval Mono.order
  simp only [Pi.smul_apply, smul_eq_mul, mul_zpow, Finset.prod_mul_distrib]
  rw [mul_left_comm]
  congr 1
  simp only [Fin.sum_univ_succ, Fin.prod_univ_succ, Finset.univ_eq_empty,
    Finset.sum_empty, Finset.prod_empty, mul_one, add_zero, zpow_add₀ hc.ne']

private lemma mon_symbol_cd (m : Mono) {w : RayData} (hw : w.2 0 ≠ 0) :
    ContDiffAt ℝ ω (fun z : RayData => m.symbol z.1 z.2) w := by
  unfold Mono.symbol Mono.dEval Multi.eval
  refine (contDiffAt_prod (fun i _ => ?_)).mul (contDiffAt_prod ?_)
  · fun_prop
  · intro i _
    cases h : m.d i with
    | ofNat n => simpa using (by fun_prop :
        ContDiffAt ℝ ω (fun z : RayData => z.2 i ^ n) w)
    | negSucc n =>
      have ei : i = 0 := by
        by_contra e
        have := m.valid i e
        omega
      subst i
      have hn := pow_ne_zero (n + 1) hw
      simpa using (by fun_prop :
        ContDiffAt ℝ ω (fun z : RayData => (z.2 0 ^ (n + 1))⁻¹) w)

/-- A nonzero positive-order homogeneous word has nonconstant squared symbol norm
on every open set. -/
lemma symbol_hsq_nonconstant {W : Word₂} {r : ℕ} (hr : r ≠ 0)
    (hw : W.On (fun m => m.order = r)) (hn : W ≠ 0)
    {w : RayData} (hw' : w.2 0 ≠ 0) (d : ℝ) :
    ¬ ∀ᶠ z in 𝓝 w, hsq (W.symbol z.1 z.2) = d := by
  intro h
  have ht : Tendsto (fun c : ℝ => (w.1, c • w.2)) (𝓝[>] 1) (𝓝 w) := by
    simpa [ContinuousWithinAt] using
      (show Continuous (fun c : ℝ => (w.1, c • w.2)) from by fun_prop)
      |>.continuousAt.continuousWithinAt (x := 1) (s := Ioi (1 : ℝ))
  obtain ⟨c, hc, hc'⟩ := ((ht.eventually h).and self_mem_nhdsWithin).exists
  change 1 < c at hc'
  have e : W.symbol w.1 (c • w.2) = c ^ r • W.symbol w.1 w.2 := by
    rw [WOp.symbol_eq, WOp.symbol_eq, Finset.smul_sum]
    apply Finset.sum_congr rfl
    intro m hm
    rw [mon_symbol_smul _ _ _ (one_pos.trans hc'), hw _ (WOp.mem_support.mp hm),
      zpow_natCast, mul_smul]
  rw [e, hsq_smul, h.self_of_nhds] at hc
  have hd : d = 0 := by
    by_contra! hz
    have hg : 1 < (c ^ r) ^ 2 :=
      one_lt_pow₀ (one_lt_pow₀ hc' hr) (by decide)
    exact hg.ne' (mul_right_cancel₀ hz (hc.trans (one_mul d).symm))
  apply hn
  apply WOp.ext_symbol (x := w.1) hw'
  exact h.mono fun z hz => by
    rw [WOp.symbol_zero]
    exact zero_of_hsq_zero (hz.trans hd)

/-- Flat coordinates for a bounded word, also used as nuisance parameters. -/
abbrev Box (d : ℕ) := Mono.box d → M2

namespace Box

def read (d : ℕ) : Word₂ →ₗ[ℝ] Box d := LinearMap.pi fun m => WOp.coeffₗ m.val

def make (d : ℕ) : Box d →ₗ[ℝ] Word₂ :=
  ∑ m : Mono.box d, (WOp.singleₗ m.val).comp (LinearMap.proj m)

variable {d : ℕ}

lemma make_eq (a : Box d) :
    make d a = ∑ m : Mono.box d, WOp.single m.val (a m) := by simp [make]

lemma make_read {W : Word₂} (h : W.depth ≤ d) : make d (read d W) = W := by
  rw [make_eq]
  have e := WOp.sum_box h
  rw [← Finset.sum_attach] at e
  exact e

lemma symbol_cd {p : Box d × RayData} (hp : p.2.2 0 ≠ 0) :
    ContDiffAt ℝ ω (fun p : Box d × RayData => (make d p.1).symbol p.2.1 p.2.2) p := by
  simp_rw [make_eq, WOp.symbol_sum, WOp.symbol_single]
  apply ContDiffAt.sum
  intro m _
  exact ((mon_symbol_cd m.val hp).comp p contDiffAt_snd).smul
    ((contDiff_apply _ _ m).contDiffAt.comp p contDiffAt_fst)

lemma make_depth (d : ℕ) (a : Box d) : (make d a).depth ≤ d := by
  rw [make_eq, WOp.depth_le]
  exact WOp.on_sum fun m _ => WOp.on_single (Mono.mem_box.mp m.2)

lemma finrank (d : ℕ) : Module.finrank ℝ (Box d) = 4 * (Mono.box d).card := by
  simp [Box, M2, Module.finrank_pi_fintype, Module.finrank_matrix]
  exact Nat.mul_comm _ _

end Box

/-! ## Resonance relation -/

abbrev Seats := Finset (Multiset (Fin 3))
abbrev Weights (S : Seats) := S → ℝ

section
variable {S : Seats}

def resonance (r : ℕ) (w : Weights S) (L : V 3 →L[ℝ] ℝ) (x : V 3) : ℝ :=
  if r = 1 then 0 else -jetSym S w (r+1) x / L x

private lemma resonance_cd (r : ℕ) {p : Weights S × (V 3 →L[ℝ] ℝ) × V 3}
    (hp : p.2.1 p.2.2 ≠ 0) :
    ContDiffAt ℝ ω (fun z => resonance r z.1 z.2.1 z.2.2) p := by
  unfold resonance
  split
  · exact contDiffAt_const
  · refine ContDiffAt.fun_div ?_ ?_ hp
    · exact (((jetSym_contDiff S _).comp (contDiff_fst.prodMk contDiff_snd.snd))
        |>.neg).contDiffAt
    · exact contDiffAt_snd.fst.clm_apply contDiffAt_snd.snd

end

/-- Shared nuisance parameters for a family of resonance relations:
word and reference symbol matrix (at fixed reference probe direction),
transverse mark polynomial and sensing direction functional,
and the matrix taking spatial probe covectors to phase gradients, with
reference covector. -/
abbrev Palette (d : ℕ) (S : Seats) :=
  (Box d × M2) ×
  (Weights S × (V 3 →L[ℝ] ℝ)) ×
  (V 3 →L[ℝ] V 3) × V 3

namespace Palette

variable {d : ℕ} {S : Seats} (a : Palette d S)

abbrev word := a.1.1
abbrev ref := a.1.2
abbrev w := a.2.1.1
abbrev L := a.2.1.2

def grad (q : V 3) := a.2.2.1 (q - a.2.2.2)

private def prediction (r : ℕ) (q : V 3) : ℝ :=
  hsq (resonance r a.w a.L (a.grad q) • 1 - ((-1 : ℝ)^r) • a.ref)

private def err (r : ℕ) (y : (Palette d S × V 3) × RayData) : ℝ :=
  hsq ((Box.make d y.1.1.word).symbol y.2.1 y.2.2) - y.1.1.prediction r y.1.2

private lemma grad_cd :
    ContDiff ℝ ω (fun z : Palette d S × V 3 => z.1.grad z.2) :=
  contDiff_fst.snd.snd.fst.clm_apply (contDiff_snd.sub contDiff_fst.snd.snd.snd)

private lemma prediction_cd (r : ℕ) {y : Palette d S × V 3}
    (hy : y.1.L (y.1.grad y.2) ≠ 0) :
    ContDiffAt ℝ ω (fun z => z.1.prediction r z.2) y := by
  let f := fun z : Palette d S × V 3 => (z.1.w, z.1.L, z.1.grad z.2)
  have hf : ContDiff ℝ ω f := contDiff_fst.snd.fst.fst.prodMk
    (contDiff_fst.snd.fst.snd.prodMk grad_cd)
  have h : ContDiffAt ℝ ω (fun z : Palette d S × V 3 =>
      resonance r z.1.w z.1.L (z.1.grad z.2) • (1 : M2) - ((-1 : ℝ)^r) • z.1.ref) y :=
    (((resonance_cd (p := f y) r hy).comp y hf.contDiffAt).smul contDiffAt_const).sub
      (contDiffAt_const.fun_smul contDiffAt_fst.fst.snd)
  exact (hsq_analyticAt _).contDiffAt.comp y h

private lemma err_analyticAt (r : ℕ) {y : (Palette d S × V 3) × RayData}
    (hy : y.1.1.L (y.1.1.grad y.1.2) ≠ 0) (hz : y.2.2 0 ≠ 0) :
    AnalyticAt ℝ (err r) y := by
  let f := fun z : (Palette d S × V 3) × RayData => (z.1.1.word, z.2)
  have hf : ContDiff ℝ ω f := contDiff_fst.fst.fst.fst.prodMk contDiff_snd
  exact (((hsq_analyticAt _).contDiffAt.comp y
    ((Box.symbol_cd (p := f y) hz).comp y hf.contDiffAt)).sub
      ((prediction_cd (y := y.1) r hy).comp y contDiffAt_fst)).analyticAt

end Palette

/-- The sampling condition needed to rule out positive-order tags.
`q i` are probe spatial covectors, `z i` their comoving labels. There
are no shared nuisance parameters predicting all principal symbol norms. -/
def Safe (d : ℕ) (S : Seats) {ι : Type*} (q : ι → V 3) (z : ι → RayData) : Prop :=
  ∀ (r : ℕ), r ≠ 0 →
  ∀ W : Word₂, W.depth ≤ d → W.On (fun m => m.order = r) → W ≠ 0 →
  ∀ (B : M2) (w : Weights S) (L : V 3 →L[ℝ] ℝ) (A : V 3 →L[ℝ] V 3) (p : V 3),
  ¬ ∀ i, L (A (q i - p)) ≠ 0 ∧ (z i).2 0 ≠ 0 ∧
    hsq (W.symbol (z i).1 (z i).2) =
    hsq (resonance r w L (A (q i - p)) • 1 - ((-1 : ℝ)^r) • B)

/-- Regular sample equation with nonzero tested derivative in sample phase space. -/
def RegularZero {A : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
    (f : (A × V 3) × RayData → ℝ) (a : A) (q : V 3) (z : RayData) : Prop :=
  AnalyticAt ℝ f ((a, q), z) ∧ f ((a, q), z) = 0 ∧
  ∃ v : RayData, fderiv ℝ f ((a, q), z) (0, v) ≠ 0

theorem safe_generic {X ι : Type*} [Finite ι] {l : Filter X} [CountableInterFilter l]
    (d : ℕ) (S : Seats) (samples : X → (ι → V 3) → (ι → RayData) → Prop)
    (reg : ∀ f : ι → (Palette d S × V 3) × RayData → ℝ, ∀ᶠ x in l,
      ∀ a q z, samples x q z → ¬ ∀ i, RegularZero (f i) a (q i) (z i)) :
    ∀ᶠ x in l, ∀ q z, samples x q z → Safe d S q z := by
  let π (i : ι) (p : Palette d S × (ι → V 3)) := (p.1, p.2 i)
  filter_upwards [eventually_countable_forall.2 fun r : ℕ =>
    avoid_analytic π (fun x p z => samples x p.2 z)
      (fun f => (reg f).mono fun _ h p z => h p.1 p.2 z) (fun _ => Palette.err r)] with x hx
  intro q z hs r hr W hd hw hn B w L A p h
  let a : Palette d S :=
    ((Box.read d W, B), (w, L), A, p)
  apply hx r (a, q) z hs
  intro i
  have hi := h i
  have e (z : RayData) :
      Palette.err r (π i (a, q), z) = hsq (W.symbol z.1 z.2) - a.prediction r (q i) := by
    change hsq ((Box.make d (Box.read d W)).symbol z.1 z.2) - _ = _
    rw [Box.make_read hd]
  refine ⟨Palette.err_analyticAt r hi.1 hi.2.1, ?_, ?_⟩
  · rw [e, sub_eq_zero]; exact hi.2.2
  · simp_rw [e, sub_eq_zero]
    exact symbol_hsq_nonconstant hr hw hn hi.2.1 (a.prediction r (q i))

/-! ## Principal part -/

def topOrder (W : Word) : ℕ :=
  W.support.sup fun m => m.order.toNat

def principal (W : Word) : Word :=
  WOp.cut (fun m => m.order = topOrder W) W

lemma principal_depth (W : Word) : (principal W).depth ≤ W.depth :=
  WOp.depth_cut ..

lemma principal_on (W : Word) : (principal W).On (fun m => m.order = topOrder W) :=
  WOp.on_cut _ _

lemma on_topOrder (W : Word) : W.On (fun m => m.order ≤ topOrder W) := by
  intro m hm
  exact_mod_cast Int.toNat_le.mp (Finset.le_sup (f := fun m : Mono => m.order.toNat)
    (WOp.mem_support.mpr hm))

namespace ProperWord

variable {W : Word}

lemma nonneg (h : ProperWord W) : W.On (fun m => 0 ≤ m.order) := by
  intro m hm
  rcases h.1 _ hm with rfl | hle
  · simp [Mono.order]
  · omega

lemma principal_ne (h : ProperWord W) (hn : W ≠ 0) : principal W ≠ 0 := by
  have hne : W.support.Nonempty := by
    by_contra! he
    exact hn (by simpa [he] using W.sum_support.symm)
  obtain ⟨m, hm, ht⟩ := Finset.exists_mem_eq_sup _ hne (fun m : Mono => m.order.toNat)
  have hc := WOp.mem_support.mp hm
  have he : m.order = topOrder W := by rw [topOrder, ht, Int.toNat_of_nonneg (h.nonneg _ hc)]
  intro hz
  have := congrArg (fun X : Word => X.coeff m) hz
  simp [principal, WOp.coeff_cut, he, hc] at this

lemma order_zero (h : ProperWord W) (hr : topOrder W = 0) :
    W = WOp.single 0 (W.coeff 0) := by
  ext m : 1
  by_cases hm : 0 = m
  · simp [hm]
  simp only [WOp.coeff_single, ite_eq_right hm]
  by_contra! he
  have ht := on_topOrder W m he
  have := (h.1 m he).resolve_left (Ne.symm hm)
  omega

lemma order_zero_symbol (h : ProperWord W) (hr : topOrder W = 0) (x ξ : V 3) :
    (principal W).symbol x ξ = W.coeff 0 := by
  have hw : W.On (fun m => m.order = topOrder W) := by
    intro m he
    have := on_topOrder W m he
    have := h.nonneg _ he
    omega
  rw [principal, hw.cut_eq]
  nth_rw 1 [h.order_zero hr]
  simp [WOp.symbol_single, Mono.symbol, Mono.dEval, Multi.eval]

lemma trace_symbol (h : ProperWord W) (hr : topOrder W = 1) (x ξ : V 3) :
    ((principal W).symbol x ξ).trace = 0 := by
  rw [WOp.symbol_eq, Matrix.trace_sum]
  refine Finset.sum_eq_zero (fun m _ => ?_)
  rw [Matrix.trace_smul, principal, WOp.coeff_cut]
  split
  next hx => rw [h.2.1 m (by omega), smul_zero]
  · simp

end ProperWord

/-! ## Clash of resonances

The probing mechanism supplies a common positive frequency factor
(any, not known in advance) for a menu of resonant responses. We only
need polarization-consistency at any one scale for a *finite* menu:
three rays suffice here.
-/

structure Clash where
  lateral : V 3
  W : Word
  S : Seats
  w : Weights S
  m : ℕ
  label : V 3 → RayData
  A : V 3 →L[ℝ] V 3

namespace Clash

variable (c : Clash)

def probeL : V 3 →L[ℝ] ℝ := LinearMap.toContinuousLinearMap
  { toFun := fun w => c.lateral ⬝ᵥ w
    map_add' := fun _ _ => dotProduct_add ..
    map_smul' := fun _ _ => dotProduct_smul .. }

lemma probeL_apply (w) : c.probeL w = c.lateral ⬝ᵥ w := rfl

abbrev r := topOrder c.W

def tag (q : V 3) : M2 :=
  (principal c.W).symbol (c.label q).1 (c.label q).2

def beat (q q' : V 3) (T U : M2) : Prop :=
  ∃ l : Spark (V 3),
    l.Glow c.m c.r 0 ((send T (c.tag q))ᵀ + (-1 : ℝ)^c.r • send U (c.tag q')) ∧
    l.gradient = c.A (q - q') ∧ l.Dull c.r c.lateral c.S c.w

structure Full (U : Set (V 3)) : Prop where
  proper : ProperWord c.W
  two : 2 ≤ c.m
  enough : ∀ s : c.S, s.val.card ≤ c.m
  nonzero : c.lateral ≠ 0
  onto : Function.Surjective c.A
  all (Q : Finset (V 3)) : (Q : Set (V 3)) ⊆ U →
    ∃ (d : ℝ) (T : V 3 → M2), 0 < d ∧ (∀ q ∈ Q, Stretch (T q)) ∧
      ∀ q ∈ Q, ∀ q' ∈ Q, q ≠ q' → c.beat (d • q) (d • q') (T q) (T q')

open Bichar

/-- Full on a cap normalized by a given rate. -/
def Cap : Prop :=
  ∃ (G : Mat 4 4) (p : V 3) (U : Set (V 3)),
    Sliced G ∧ p ≠ 0 ∧ (interior U).Nonempty ∧ c.Full (sky G p '' U)

lemma jetSym_smul (n : ℕ) (x : V 3) (d : ℝ) :
    jetSym c.S c.w n (d • x) = d^n * jetSym c.S c.w n x := by
  unfold jetSym
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl (fun _ _ => ?_)
  split
  · subst n
    rw [Taylor.powMon_smul, mul_left_comm]
  · simp

variable {c} {V' : Set (V 3)}

/-- A term of higher degree in the jet functional would be detected
without even looking at the tag. -/
lemma Full.high_vanish (h : c.Full V') (n : ℕ)
    (hn : max (c.r+1) 2 < n)
    (hle : ∀ s, c.w s ≠ 0 → s.val.card ≤ n)
    {q q'} (hq : q ∈ V') (hq' : q' ∈ V') :
    jetSym c.S c.w n (c.A (q - q')) = 0 := by
  classical
  by_cases he : q = q'
  · simpa [he, zero_pow (by omega : n ≠ 0)] using c.jetSym_smul n 0 0
  obtain ⟨d, T, hd, _, hh⟩ := h.all {q, q'} (by simp [Set.insert_subset_iff, hq, hq'])
  obtain ⟨l, hl, he', hs⟩ := hh q (by simp) q' (by simp) he
  have lead := hl.leading h.two hs n (by omega) (by omega)
    (fun s hw => ⟨hle s hw, h.enough _⟩)
  rw [ite_eq_right (by omega), ite_eq_right (by omega), add_zero, add_zero, he',
    ← smul_sub, map_smul, jetSym_smul] at lead
  simpa [hd.ne'] using lead

lemma Cap.le (h : c.Cap) : ∀ s, c.w s ≠ 0 → s.val.card ≤ max (c.r+1) 2 := by
  classical
  obtain ⟨G, p, U, hg, hp, hu, h⟩ := h
  intro s hs
  obtain ⟨u, huw, hum⟩ := Finset.exists_max_image
    (Finset.univ.filter (fun s => c.w s ≠ 0))
    (fun s => s.val.card) ⟨s, by simpa⟩
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at huw hum
  refine (hum _ hs).trans ?_
  by_contra! hn
  obtain ⟨d, hd⟩ := interior_sky_diff hg hp hu hu
  refine huw (jetSym_ext (d := u.val.card) (x := c.A d) ?_ u rfl)
  apply ((c.A.isOpenMap h.onto).nhds_le d)
  rw [mem_map]
  filter_upwards [mem_interior_iff_mem_nhds.mp hd]
  rintro _ ⟨x, hx, y, hy, -, -, rfl⟩
  exact h.high_vanish _ hn hum (mem_image_of_mem _ hx) (mem_image_of_mem _ hy)

lemma Full.detector (h : c.Full V') : c.probeL.comp c.A ≠ 0 := by
  intro e
  apply h.nonzero
  refine funext fun i => ?_
  obtain ⟨z, hz⟩ := h.onto (Pi.single i 1)
  simpa [hz,probeL_apply] using DFunLike.congr_fun e z

private lemma slope (l : Spark (V 3)) :
    c.probeL l.gradient = l.grad (0, c.lateral) := by
  let L := (fderiv ℝ l.phase 0).comp (ContinuousLinearMap.inr ℝ ℝ (V 3))
  have h : ∑ i, c.lateral i • Pi.single i 1 = c.lateral := by
    ext i; simp [Pi.single_apply]
  exact (show ∑ i, c.lateral i • L (Pi.single i 1) = L c.lateral by simp_rw [← map_smul, ← map_sum, h])

/-- Direction selection utility. On any patch, normalized probe coordinates
can avoid finitely many levels of a nonzero linear functional. We need
thickness of such choices as in `interior_sky_avoid`. -/
lemma avoid_levels {G : Mat 4 4} {p} {U} (hg : Sliced G) (hp : p ≠ 0)
    (hu : (interior U).Nonempty) {L : V 3 →L[ℝ] ℝ} (hl : L ≠ 0) (s : Finset ℝ) :
    (interior {x | x ∈ U ∧ 0 < skyRate G p x ∧ L (sky G p x) ∉ s}).Nonempty := by
  induction s using Finset.induction with
  | empty => simpa using interior_skyRate_pos hg hp hu
  | @insert b s _ ih =>
    refine (interior_sky_avoid hg hp hl b ih).mono (interior_mono ?_)
    rintro x ⟨⟨hx, hp, hs⟩, _, hb⟩
    exact ⟨hx, hp, by simp [hb, hs]⟩

private lemma choose_many {U : Set (V 3)} {f : V 3 → ℝ}
    (hf : ∀ s : Finset ℝ, ∃ q ∈ U, f q ∉ s)
    (n : ℕ) : ∃ q : Fin n → V 3, (∀ i, q i ∈ U) ∧ Function.Injective (f ∘ q) := by
  induction n with
  | zero => exact ⟨Fin.elim0, fun i => Fin.elim0 i, fun {i} => Fin.elim0 i⟩
  | succ n ih =>
    obtain ⟨q, hq, h⟩ := ih
    obtain ⟨x, hx, he⟩ := hf (Finset.univ.image (f ∘ q))
    refine ⟨Fin.cons x q, Fin.cases (by simpa) (by simpa), ?_⟩
    simp only [Finset.mem_image, Finset.mem_univ, true_and, Function.comp_apply,
      not_exists] at he
    intro i j
    cases i using Fin.cases <;> cases j using Fin.cases
    · simp
    · exact fun he' => False.elim (he _ he'.symm)
    · exact fun he' => False.elim (he _ he')
    · exact fun he' => congrArg Fin.succ (h he')

/-- At order zero: a constant symmetric tracefree matrix. -/
lemma Cap.zero (h : c.Cap) (hr : c.r = 0) : c.W = 0 := by
  classical
  have hle : ∀ s, c.w s ≠ 0 → s.val.card ≤ 2 := by simpa [hr] using h.le
  obtain ⟨G, p, U, hg, hp, hu, h⟩ := h
  let L := c.probeL.comp c.A
  obtain ⟨q, hq, hi⟩ := choose_many (U := sky G p '' U) (f := L) (fun s => by
    obtain ⟨x, hx⟩ := avoid_levels hg hp hu h.detector s
    obtain ⟨hx, _, hs⟩ := interior_subset hx
    exact ⟨_, mem_image_of_mem _ hx, hs⟩) 3
  obtain ⟨d, T, hd, hT, he⟩ := h.all (Finset.univ.image q)
    (by simpa [range_subset_iff] using hq)
  suffices hz : c.W.coeff 0 = 0 by rw [h.proper.order_zero hr, hz]; simp
  refine zero_of_stf_tags (T ∘ q) (fun i => hT _ (by simp))
    (h.proper.2.1 0 (by simp [Mono.order])) h.proper.2.2 ?_
  intro i j hij
  have hij' : L (q i) ≠ L (q j) := fun e => hij.ne (hi e)
  obtain ⟨l, hl, hg', hs⟩ := he (q i) (by simp) (q j) (by simp) (fun e => hij' (congrArg L e))
  rw [hr] at hl hs
  simp only [pow_zero, one_smul, tag, h.proper.order_zero_symbol hr] at hl
  refine hl.stf_zero h.two hs ?_ hle
  rw [← slope, hg', ← smul_sub]
  change L _ ≠ 0
  rw [map_smul, map_sub]
  exact smul_ne_zero hd.ne' (sub_ne_zero.mpr hij')

private lemma extract {A B : M2} {x y : ℝ} (hx : x ≠ 0)
    (h : y • B + x • A = 0) : A = (-y / x) • B := by
  apply smul_right_injective _ hx
  dsimp only
  rw [smul_smul, mul_div_cancel₀ _ hx, neg_smul]
  exact eq_neg_of_add_eq_zero_right h

lemma Cap.relation (h : c.Cap) (hr : c.r ≠ 0)
    {q p : V 3} (hv : c.probeL (c.A (q - p)) ≠ 0)
    {T U} (ht : Stretch T) (hu : Stretch U)
    (hb : c.beat q p T U) :
    hsq (c.tag q) =
    hsq (resonance c.r c.w c.probeL (c.A (q - p)) • 1 - ((-1 : ℝ)^c.r) • c.tag p) := by
  have hle := h.le
  obtain ⟨_, _, _, _, _, _, h⟩ := h
  obtain ⟨l, hl, hg, hs⟩ := hb
  rw [max_eq_left (by omega)] at hle
  have lead := hl.leading h.two hs (c.r + 1) le_rfl (by omega)
    (fun s hw => ⟨hle s hw, h.enough _⟩)
  rw [ite_eq_left rfl, ← slope, hg] at lead
  unfold resonance
  split
  next e =>
    exact ht.hsq_eq_of_trace hu (h.proper.trace_symbol e ..)
      (h.proper.trace_symbol e ..) (extract hv lead)
  next e =>
    rw [ite_eq_right (by omega), add_zero] at lead
    exact ht.hsq_eq hu (extract hv lead)

/-- Putting together the responses to arbitrary pairs and to a finite
palette of safe samples. Safety is needed after a (common) rescaling. -/
theorem zero {G : Mat 4 4} {p} {U} (hg : Sliced G) (hp : p ≠ 0)
    (hu : (interior U).Nonempty) (h : c.Full (sky G p '' U))
    {n : ℕ} (hn : c.W.depth ≤ n)
    {ι : Type*} [Fintype ι] {q : ι → V 3} (hq : ∀ i, q i ∈ sky G p '' U)
    (hz : ∀ d : ℝ, 0 < d → ∀ i, (c.label (d • q i)).2 0 ≠ 0)
    (hs : ∀ d : ℝ, 0 < d → Safe n c.S (fun i => d • q i) (fun i => c.label (d • q i))) :
    c.W = 0 := by
  classical
  have hc : c.Cap := ⟨_, _, _, hg, hp, hu, h⟩
  by_contra! hw
  have hr : c.r ≠ 0 := fun e => hw (hc.zero e)
  let L := c.probeL.comp c.A
  obtain ⟨x, hx⟩ := avoid_levels hg hp hu h.detector (Finset.univ.image (L ∘ q))
  obtain ⟨hx, _, hx'⟩ := interior_subset hx
  let x' := sky G p x
  have hxq (i) : L (q i) ≠ L x' :=
    fun e => hx' (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, e⟩)
  obtain ⟨d, T, hd, hT, he⟩ := h.all (insert x' (Finset.univ.image q)) (by
    simpa [insert_subset_iff, range_subset_iff, hq] using (mem_image_of_mem (sky G p) hx))
  apply hs d hd c.r hr (principal c.W) ((principal_depth _).trans hn)
    (principal_on _) (h.proper.principal_ne hw)
    (c.tag (d • x')) c.w c.probeL c.A (d • x')
  intro i
  have hv : c.probeL (c.A (d • q i - d • x')) ≠ 0 := by
    change L _ ≠ 0
    rw [← smul_sub, map_smul, map_sub]
    exact smul_ne_zero hd.ne' (sub_ne_zero.mpr (hxq i))
  exact ⟨hv, hz d hd i, hc.relation hr hv (hT (q i) (by simp))
    (hT x' (by simp)) (he _ (by simp) _ (by simp) (fun e => hxq i (congrArg L e)))⟩

end Clash

/-! ## Decomposition into twists

A monomial has two rotation types: scalar/skew and symmetric tracefree.
They yield complex twists by the scale factor and by the scale factor
times a doubled spin respectively. Such decomposition lets us use
twisted responses in the probing construction without requiring a
holomorphic dependence proof.
-/

open Stab

variable {θ : Turf}

def lit (τ : Take θ) (m : Mono) : Prop :=
  1000 * m.depth < θ.B ∧ 0 ≤ m.order ∧ m.gain τ.rates.weight ≤ θ.α ^ 9

def echo (v : Voice) (n : ℤ) : Word := v.word (v.z ^ n)

structure Arrangement (τ : Take θ) (W : Word) (c : Choir) : Prop where
  ok : c.OK τ
  order : c.r = topOrder W
  notes (n : ℤ) : ∑ i, echo (c.voice i) n = τ.score W n

namespace Arrangement

variable {τ : Take θ} {W : Word} {c : Choir}

private lemma drive (τ : Take θ) (v : Voice) :
    v.drive τ 1 = τ.wordDrive (echo v) := by
  rw [Voice.drive, Drive.wind_apply, Take.wordDrive_apply]
  exact congrArg Drive.signal <| funext fun i => by rw [one_mul]; rfl

lemma mode [Tracks] (h : Arrangement τ W c) (σ : Take θ)
    (hP : σ.P = τ.P) (hr : σ.rates = τ.rates) :
    c.metric σ = σ.mode W := by
  have he : ∑ i, echo (c.voice i) = σ.score W := by
    funext n
    rw [Finset.sum_apply, h.notes, Take.score_apply, Take.score_apply, hr, hP]
  rw [Choir.metric, Take.mode_apply, Choir.song]
  simp only [Voice.song_apply, drive, ← map_sum, he]

private lemma single_tag (v : Voice) (r : ℕ) (x ξ : V 3) :
    v.symbol r x ξ 1 =
    (WOp.cut (fun m => m.order = r) (echo v 0)).symbol x ξ := by
  rw [Voice.symbol, echo, zpow_zero, Voice.word_apply, WOp.cut, WOp.map_single]
  split <;> simp_all [WOp.symbol_single]

lemma symbol (h : Arrangement τ W c) (x ξ : V 3) :
    c.symbol x ξ = (principal W).symbol x ξ := by
  simp only [Choir.symbol, single_tag, ← WOp.symbol_sum, ← map_sum,
    h.order, h.notes, Take.score_apply, principal]
  simp

end Arrangement

section
open Rotate

private lemma split_complex (A : M2) :
    ∃ C B, J * C = C * J ∧ J * B = -(B * J) ∧ A = C + B := by
  let B := (2 : ℝ)⁻¹ • (A + J * A * J)
  have he : J * (J * A * J) = -(A * J) := by
    rw [← mul_assoc, ← mul_assoc, J_mul_J, neg_mul, one_mul, neg_mul]
  have hf : (J * A * J) * J = -(J * A) := by
    rw [mul_assoc, J_mul_J, mul_neg, mul_one]
  refine ⟨(2 : ℝ)⁻¹ • (A - J * A * J), B, ?_, ?_, ?_⟩
  · rw [mul_smul_comm, smul_mul_assoc, mul_sub, sub_mul, he, hf,
      sub_neg_eq_add, sub_neg_eq_add, add_comm]
  · rw [show B = _ • _ from rfl, mul_smul_comm, smul_mul_assoc, mul_add, add_mul,
      he, hf, ← smul_neg, neg_add_rev, neg_neg]
  · rw [show B = _ • _ from rfl, ← smul_add,
      add_comm A (J * A * J), ← add_assoc, sub_add_cancel, ← two_smul ℝ]
    simp

private lemma spin (C B : M2) (hc : J * C = C * J) (hb : J * B = -(B * J)) (x : ℝ) :
    R x * (C + B) * R (-x) = C + R (2*x) * B := by
  have e : R x * C = C * R x := by simp [R, add_mul, mul_add, hc]
  have f : B * R (-x) = R x * B := by simp [R, add_mul, mul_add, hb]
  rw [mul_add, add_mul, e, mul_assoc, R_mul_neg, mul_one, mul_assoc, f, ← mul_assoc,
    ← R_add, two_mul]

private lemma pair_pow (B : M2) (u v : ℝ) (n : ℤ) :
    Cx.pair B (-(J * B)) (Complex.exp ⟨u, v⟩ ^ n) =
      Real.exp (n*u) • (R (n*v) * B) := by
  rw [← Complex.exp_int_mul, Cx.pair_apply, Complex.exp_re, Complex.exp_im]
  simp [R, add_mul, smul_add, smul_smul]

variable (τ : Take θ) (hr : τ.rates.Valid θ.a)
include hr

private lemma moved (m : Mono) (A : M2) (n : ℤ) :
    let u := -m.gain τ.rates.weight * τ.rates.κ * τ.P
    let x := 2 * τ.rates.ω * (n * τ.P)
    τ.score (WOp.single m A) n =
      WOp.single m (Real.exp (n*u) • (R x * A * R (-x))) := by
  have e : τ.rates.κ • τ.rates.weight = τ.rates.speed :=
    funext hr.κ_mul_weight
  intro u x
  refine WOp.ext (fun m' => ?_)
  rw [Take.score_apply, Frame.Rates.coeff_move, WOp.coeff_single, WOp.coeff_single]
  split
  · subst m'
    change Real.exp (-m.gain ((n * τ.P) • τ.rates.speed)) • _ = _
    have ht : -m.gain ((n * τ.P) • τ.rates.speed) = n*u := by
      rw [← e, smul_smul, Mono.smul_gain]
      dsimp only [u]
      ring
    rw [ht, Frame.Rates.rot, Frame.Rates.rot, mul_neg]
  · simp

private lemma two_voices {m r} (A : M2) (hl : lit τ m) (ho : m.order ≤ (r : ℕ)) :
    ∃ v : Fin 2 → Voice, (∀ i, (v i).OK τ r) ∧
      ∀ n, ∑ i, echo (v i) n = τ.score (WOp.single m A) n := by
  let ν := -m.gain τ.rates.weight
  let u := ν * τ.rates.κ * τ.P
  let x := 2 * (2 * τ.rates.ω * τ.P)
  let v (B : M2) (f : ℝ) : Voice :=
    ⟨Complex.exp ⟨u, f⟩, ν, m, Cx.pair B (-(J * B))⟩
  have ok (B f) : (v B f).OK τ r := by
    refine ⟨Complex.norm_exp _, neg_le_neg hl.2.2, ?_, hl.1, hl.2.1, ho⟩
    have hd : (m.depth : ℝ) * 1000 < θ.B := by rw [mul_comm]; exact_mod_cast hl.1
    exact ((neg_le_abs _).trans (hr.abs_gain_le _)).trans
      ((lt_div_iff₀ (by norm_num)).mpr hd).le
  obtain ⟨C, B, hc, hb, rfl⟩ := split_complex A
  refine ⟨![v C 0, v B x], ?_, fun n => ?_⟩
  · intro i
    fin_cases i <;> exact ok _ _
  rw [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_zero]
  simp only [echo, Voice.word_apply, v, pair_pow, mul_zero, R_zero, one_mul]
  rw [moved τ hr, spin C B hc hb, ← WOp.singleₗ_apply,
    ← WOp.singleₗ_apply, ← map_add, ← smul_add,
    show n*x = 2 * (2 * τ.rates.ω * (n * τ.P)) by dsimp only [x]; ring]
  rfl

theorem exists_arrangement {W : Word} (hw : W.On (lit τ)) :
    ∃ c : Choir, Arrangement τ W c := by
  choose v ok hv using fun (m : W.support) =>
    two_voices τ hr (W.coeff m.val) (hw m.val (WOp.mem_support.mp m.2))
      (on_topOrder W m.val (WOp.mem_support.mp m.2))
  let e := (Fintype.equivFin (W.support × Fin 2)).symm
  refine ⟨⟨topOrder W, _, fun i => v (e i).1 (e i).2⟩, (fun _ => ok _ _), rfl, fun n => ?_⟩
  have hs : ∑ m : W.support, WOp.single m.val (W.coeff m.val) = W := by
    have h := W.sum_support
    rw [← Finset.sum_attach] at h
    exact h
  refine (e.sum_comp (fun i => echo (v i.1 i.2) n)).trans ?_
  rw [Fintype.sum_prod_type]
  simp only [hv, ← Finset.sum_apply, ← map_sum, hs]

end

end Sense

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Generic
