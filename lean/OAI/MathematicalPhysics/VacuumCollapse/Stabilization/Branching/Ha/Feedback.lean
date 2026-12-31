module

public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Ha.StabPBFeedback
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Green.API
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Ha.StabWorkshopStateAPI
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.StabRegAPI

import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Ground
import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Ha.Lag
import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Ha.StabPBInfill
import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.StabRegUltra
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.RealArith
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Micro.FourierTorBall
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManCoordsTX
import Mathlib.Analysis.Normed.Module.HahnBanach
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Ha.Feedback

open scoped Names

open_stabilization_methods

/-!
# Stabilizing feedback: proof (Ha3)

We add finitely many channels to a wave machine. These channels
read from solutions (smooth pairing) in the first half of the period,
and actuate (add force) in the second half. We choose them to suppress
slow ancient solutions. Both criteria stay entirely with actual
solutions in the classical regime.

1. **Algebra.** Two stabilization criteria for modifying a monodromy
   by finite-rank feedback. Split off a finite-dimensional slow part,
   and make the modified operator strictly stable at the given rate.
   Use one ideal factor in the rank-ones and then approximation;
   this retains a triangularity property at the ideal stage.
2. **Preparing.** Time cutoffs and transition forces, compatible
   with preexisting delay. Then set up (`Session`) the state-space
   splitting at the two regularity levels, and read/send operations.
3. **Operating.** Verify the modified period recurrence on any
   ancient solution. So the algebraic criteria really suffice.
4. **Realizability.** We show the criteria hold via probing and
   propagation. Switch a mode on using a cutoff, then approximate
   the transition force using tests ending in a desired subspace.
   The approximation uses low energy, allowing for chopping on a
   null set. For shrinking (`Dump`), exterior tests have nilpotent
   effect, and we use ideal readings. For expansion (`Clear`),
   slow modes are already constrained by propagation, and we
   instead use ideal actuators.

Compared to Ha3: one argument covers the two lemmas' stabilization
needs. We use open halves rather than shorter reading/actuation intervals.
Even with preexisting delayed terms this still gives a sum of rank-one
corrections. The operator topology for stabilization varies by case:
high norm in shrinking, low norm in expansion; this lets us use only
the low norm to approximate with actuators, yet compactness to prove
norm approximation by sensors in shrinking. And we avoid passing
to an adjoint evolution for shrinking: the cutoff argument uses
nilpotence on exterior force tests and a.e. approximation directly.
We take the geometry/density hypotheses as inputs here, e.g. in
place of using L² density directly we ask for uniform approximation
of continuous compact tests on an open set.
-/

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

noncomputable section

open scoped Extensions.Matrix
open SmoothBranching SmoothBranching.Ha

/-!
# A pair of finite-rank feedback stabilization criteria

Functional-analytic part of Ha3. An evolution `A` on a real normed
space has a splitting `P`, with P finite-rank, and (after a possible
rescaling by a factor r) decaying powers on the complement. We add
finite-rank corrections made up of prescribed "read" and "send" factors,
i.e. rank-ones made from continuous linear forms and vectors.
The conclusions are strict stability after finitely many channels.
See `Split.shrink` and `Split.expand` for the two criteria.

The shrinking criterion admits a useful variant. The approximation
of idealized sensors in operator norm can follow from a compactness
hypothesis on the unit ball, in a topology making P and the sensors
continuous; see `ideal_of_compact`. We do not assume completeness
or reflexivity, nor appeal to an adjoint evolution.
-/

section

open ContinuousLinearMap Filter Set Metric

/-- Algebraic core of both sensor arguments. Separation tests membership
in a finite-dimensional space of restricted functionals. -/
theorem represent {K F G ι : Type*} [Field K]
    [AddCommGroup F] [Module K F] [AddCommGroup G] [Module K G]
    (sense : ι → G) (res : G →ₗ[K] Module.Dual K F) (f : Module.Dual K F)
    (hfin : Finite ι ∨ FiniteDimensional K F)
    (h : ∀ x, (∀ i, res (sense i) x = 0) → f x = 0) :
    ∃ g ∈ Submodule.span K (range sense), ∀ x, res g x = f x := by
  let W := (Submodule.span K (range sense)).map res
  have : FiniteDimensional K W := by
    rcases hfin with hfin | hfin
    · have := FiniteDimensional.span_of_finite K (finite_range sense)
      unfold W
      infer_instance
    · infer_instance
  have : f ∈ W := by
    rw [← Subspace.dualCoannihilator_dualAnnihilator_eq (W := W),
      Submodule.mem_dualAnnihilator]
    intro x hx
    exact h x fun i => (Submodule.mem_dualCoannihilator x).mp hx (res (sense i))
      ⟨_, Submodule.subset_span (mem_range_self i), rfl⟩
  obtain ⟨g, hg, rfl⟩ := this
  exact ⟨g, hg, fun _ => rfl⟩

open scoped Topology SmoothBranching.FastInstances SmoothBranching.FastInstances.Normed

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {ι κ : Type*}

/-- Strict stability of `B` after multiplication by a factor r,
tested by contraction of some power. -/
def Stable (r : ℝ) (B : E →L[ℝ] E) : Prop :=
  ∃ n : ℕ, ‖(r • B) ^ n‖ < 1

/-- A finite family of channels can stabilize the operator. -/
def Tunable (r : ℝ) (A : E →L[ℝ] E) (sense : ι → E →L[ℝ] ℝ) (send : κ → E) : Prop :=
  ∃ (n : ℕ) (i : Fin n → ι) (j : Fin n → κ),
    Stable r (A - ∑ k, (sense (i k)).smulRight (send (j k)))

/-- A projection containing all the unstable modes. -/
structure Split (r : ℝ) (A P : E →L[ℝ] E) : Prop where
  finite : FiniteDimensional ℝ P.range
  idem : P * P = P
  commute : A * P = P * A
  decay : Tendsto (fun n : ℕ => r ^ n • (A ^ n * (1 - P))) atTop (𝓝 0)

/-- Readouts can approximate all ideal sensors through P. -/
def Ideal (P : E →L[ℝ] E) (sense : ι → E →L[ℝ] ℝ) : Prop :=
  ∀ g : E →L[ℝ] ℝ, (∀ x, g (P x) = g x) →
    g ∈ closure (Submodule.span ℝ (range sense) : Set (E →L[ℝ] ℝ))

variable {r : ℝ} {A P B : E →L[ℝ] E} {sense : ι → E →L[ℝ] ℝ} {send : κ → E}

/-! ## Stability and triangular comparison -/

theorem Stable.zero (h : Stable r B)
    {x : ℕ → E} (he : ∀ n, (r • B) (x (n + 1)) = x n)
    (hb : ∃ C, ∀ n, ‖x n‖ ≤ C) (k : ℕ) :
    x k = 0 := by
  have it (m n : ℕ) : ((r • B) ^ m) (x (n + m)) = x n := by
    induction m with
    | zero => rw [pow_zero]; rfl
    | succ m ih => rw [pow_succ, mul_apply_eq_comp, ← Nat.add_assoc, he, ih]
  have hbd : BddAbove (range fun n => ‖x n‖) := by
    obtain ⟨C, hc⟩ := hb
    exact ⟨C, forall_mem_range.mpr hc⟩
  let c := ⨆ n, ‖x n‖
  by_contra hk
  have hc : 0 < c := (norm_pos_iff.mpr hk).trans_le (le_ciSup hbd k)
  obtain ⟨m, hm⟩ := h
  apply not_le.mpr (mul_lt_of_lt_one_left hc hm)
  apply ciSup_le
  intro n
  rw [← it m n]
  exact le_opNorm_of_le _ (le_ciSup hbd _)

theorem isOpen_stable : IsOpen {B : E →L[ℝ] E | Stable r B} := by
  unfold Stable
  rw [ofPred_exists]
  refine isOpen_iUnion fun n => isOpen_lt ?_ continuous_const
  exact ((continuous_const_smul (T := E →L[ℝ] E) r).pow n).norm

theorem triangular {R : Type*} [NormedRing R] [NormedAlgebra ℝ R] {x y : R}
    (hd : Tendsto (fun n : ℕ => r ^ n • x ^ n) atTop (𝓝 0))
    (h : y * y = x * y ∨ y * y = y * x) :
    ∃ n : ℕ, ‖(r • y) ^ n‖ < 1 := by
  suffices hp : Tendsto (fun n : ℕ => (r • y) ^ n) atTop (𝓝 0) by
    exact (hp.norm.eventually (gt_mem_nhds (by simp))).exists
  refine (tendsto_add_atTop_iff_nat 1).mp ?_
  rcases h with h | h
  · have it (n : ℕ) : y ^ (n + 1) = x ^ n * y := by
      induction n with
      | zero => simp
      | succ n ih =>
        rw [pow_succ, ih, mul_assoc, h, ← mul_assoc, ← pow_succ]
    simpa only [smul_pow, it, smul_mul_smul_comm, ← pow_succ, zero_mul] using
      hd.mul_const (r • y)
  · have it (n : ℕ) : y ^ (n + 1) = y * x ^ n := by
      induction n with
      | zero => simp
      | succ n ih =>
        rw [pow_succ', ih, ← mul_assoc, h, mul_assoc, ← pow_succ']
    simpa only [smul_pow, it, smul_mul_smul_comm, ← pow_succ', mul_zero] using
      hd.const_mul (r • y)

theorem Split.triangle (h : Split r A P)
    (hb : B * B = A * (1 - P) * B ∨ B * B = B * (A * (1 - P))) :
    Stable r B := by
  refine triangular ?_ hb
  have hi : IsIdempotentElem P := h.idem
  have hc : Commute A (1 - P) := (Commute.one_right _).sub_right h.commute
  apply h.decay.congr'
  filter_upwards [eventually_gt_atTop 0] with n hn
  rw [hc.mul_pow, hi.one_sub.pow_eq hn.ne']

theorem Split.left (h : Split r A P) {K : E →L[ℝ] E}
    (hthrough : K * P = K) (hkill : P * K = P * A) :
    Stable r (A - K) := by
  let B := A - K
  have hp : P * B = 0 := by rw [show B = A - K from rfl, mul_sub, hkill, sub_self]
  have hk : K * B = 0 := by rw [← hthrough, mul_assoc, hp, mul_zero]
  apply h.triangle
  left
  change (A - K) * B = A * (1 - P) * B
  rw [sub_mul, hk, sub_zero, mul_assoc, sub_mul, hp, sub_zero, one_mul]

theorem Split.right (h : Split r A P) {K : E →L[ℝ] E}
    (hthrough : P * K = K) (hkill : K * P = A * P) :
    Stable r (A - K) := by
  let B := A - K
  have hp : B * P = 0 := by rw [show B = A - K from rfl, sub_mul, hkill, sub_self]
  have hk : B * K = 0 := by rw [← hthrough, ← mul_assoc, hp, zero_mul]
  apply h.triangle
  right
  change B * (A - K) = B * (A * (1 - P))
  rw [mul_sub, hk, sub_zero, mul_sub A, mul_one, h.commute, mul_sub,
    ← mul_assoc, hp, zero_mul, sub_zero]

/-! ## Passing to closed spans -/

theorem apply_mem {u : ι → E} {x : E} {V : Submodule ℝ F}
    (T : E →L[ℝ] F) (hx : x ∈ (Submodule.span ℝ (range u)).topologicalClosure)
    (h : ∀ i, T (u i) ∈ V.topologicalClosure) :
    T x ∈ V.topologicalClosure := by
  refine Submodule.topologicalClosure_minimal _ (t := V.topologicalClosure.comap T.toLinearMap) ?_
    (V.isClosed_topologicalClosure.preimage T.continuous) hx
  exact Submodule.span_le.mpr (by rintro _ ⟨i, rfl⟩; exact h i)

def gains (sense : ι → E →L[ℝ] ℝ) (send : κ → E) :
    Submodule ℝ (E →L[ℝ] E) :=
  Submodule.span ℝ (range fun p : ι × κ => (sense p.1).smulRight (send p.2))

theorem gain_mem {g : E →L[ℝ] ℝ} {x : E}
    (hg : g ∈ (Submodule.span ℝ (range sense)).topologicalClosure)
    (hx : x ∈ (Submodule.span ℝ (range send)).topologicalClosure) :
    g.smulRight x ∈ (gains sense send).topologicalClosure :=
  apply_mem (smulRightL ℝ E E g) hx fun j =>
    apply_mem ((smulRightL ℝ E E).flip (send j)) hg fun i =>
      Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨(i, j), rfl⟩)

theorem finite_sum {u : ι → E} (hu : ∀ (a : ℝ) i, a • u i ∈ range u)
    {x : E} (hx : x ∈ Submodule.span ℝ (range u)) :
    ∃ (n : ℕ) (f : Fin n → ι), ∑ i, u (f i) = x := by
  obtain ⟨c, rfl⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp hx
  let e := (Fintype.equivFin c.support).symm
  choose f hf using fun i => hu (c i) i
  refine ⟨_, fun i => f (e i), ?_⟩
  simp only [hf]
  exact (e.sum_comp fun i => c i • u i).trans (Finset.sum_attach c.support (fun i => c i • u i))

theorem tunable (send_smul : ∀ (a : ℝ) j, a • send j ∈ range send)
    {K : E →L[ℝ] E} (hK : K ∈ (gains sense send).topologicalClosure)
    (hs : Stable r (A - K)) :
    Tunable r A sense send := by
  have ho : IsOpen {L | Stable r (A - L)} :=
    isOpen_stable.preimage (continuous_const.sub continuous_id')
  obtain ⟨L, hs, hL⟩ := mem_closure_iff.mp hK _ ho hs
  change L ∈ gains sense send at hL
  obtain ⟨n, p, rfl⟩ := finite_sum (by
    rintro a ⟨i, j⟩
    obtain ⟨k, hk⟩ := send_smul a j
    exact ⟨(i, k), (congrArg (smulRightL ℝ E E (sense i)) hk).trans (map_smul ..)⟩) hL
  exact ⟨n, fun k => (p k).1, fun k => (p k).2, hs⟩

/-! ## Separation and ideal sensors -/

theorem realize (sense : ι → E →L[ℝ] ℝ) (u : F →ₗ[ℝ] E) (f : Module.Dual ℝ F)
    (hfin : Finite ι ∨ FiniteDimensional ℝ F)
    (h : ∀ x, (∀ i, sense i (u x) = 0) → f x = 0) :
    ∃ g ∈ Submodule.span ℝ (range sense), ∀ x, g (u x) = f x := by
  exact represent sense (u.dualMap.comp (coeLM ℝ)) f hfin h

theorem near_sensor (sense : ι → E →L[ℝ] ℝ) [Finite ι] {g : E →L[ℝ] ℝ}
    {δ : ℝ} (hδ : 0 ≤ δ)
    (h : ∀ x, ‖x‖ = 1 → (∀ i, sense i x = 0) → ‖g x‖ ≤ δ) :
    ∃ f ∈ Submodule.span ℝ (range sense), dist g f ≤ δ := by
  let N := ⨅ i, (sense i).ker
  have hn (x : E) : x ∈ N ↔ ∀ i, sense i x = 0 := Submodule.mem_iInf _
  obtain ⟨a, ha, e⟩ := exists_extension_norm_eq N (g.comp N.subtypeL)
  refine ⟨g - a, ?_, ?_⟩
  · obtain ⟨f, hf, he⟩ := realize sense LinearMap.id (g - a).toLinearMap
      (.inl inferInstance) fun x hx =>
        sub_eq_zero.mpr (ha ⟨x, (hn x).mpr hx⟩).symm
    exact (show f = g - a from ext he) ▸ hf
  · rw [dist_eq_norm, sub_sub_cancel, e]
    exact opNorm_le_of_unit_norm hδ fun x hx => h x hx ((hn x).mp x.property)

/-- Sensor separation on a compactly parametrized ball makes every
sensor through P approximable in norm. It is sufficient to continuously
parametrize P and the readings; full continuity of the parametrization
is *not* required. -/
theorem ideal_of_compact {X : Type*} [TopologicalSpace X] {K : Set X}
    (b : X → E) (hK : IsCompact K)
    (hb : ∀ x : E, ‖x‖ = 1 → x ∈ b '' K)
    (hP : Continuous fun t => P (b t))
    (hs : ∀ i, Continuous fun t => sense i (b t))
    (h : ∀ x, (∀ i, sense i x = 0) → P x = 0) :
    Ideal P sense := by
  intro g hg
  refine Metric.mem_closure_iff.mpr fun ε hε => ?_
  obtain ⟨δ, hδ, hδε⟩ := exists_between hε
  let Z := {t | δ ≤ ‖g (P (b t))‖}
  have hZ : IsClosed Z := isClosed_le continuous_const (g.continuous.comp hP).norm
  obtain ⟨s, hs⟩ := (hK.inter_right hZ).elim_finite_subcover
    (fun i => {t | sense i (b t) ≠ 0}) (fun i => isOpen_ne_fun (hs i) continuous_const)
    (fun t ht => mem_iUnion.mpr (by
      by_contra! hno
      have : δ ≤ ‖g (P (b t))‖ := ht.2
      rw [h _ (fun i => not_not.mp (hno i)), map_zero, norm_zero] at this
      exact hδ.not_ge this))
  have hz (x : E) (hx : ‖x‖ = 1) (he : ∀ i : s, sense i x = 0) : ‖g x‖ ≤ δ := by
    obtain ⟨t, ht, rfl⟩ := hb x hx
    rw [← hg]
    by_contra! hδ
    obtain ⟨i, hi, hne⟩ := mem_iUnion₂.mp (hs ⟨ht, hδ.le⟩)
    exact hne (he ⟨i, hi⟩)
  obtain ⟨f, hf, hd⟩ := near_sensor (fun i : s => sense i) hδ.le hz
  exact ⟨f, Submodule.span_mono (range_comp_subset_range _ _) hf, hd.trans_lt hδε⟩

/-! ## The two criteria -/

namespace Split

theorem fix (h : Split r A P) {x : E} (hx : x ∈ P.range) : P x = x := by
  obtain ⟨y, rfl⟩ := hx
  exact DFunLike.congr_fun h.idem y

/-- Decompose PA through its two ideal factors. -/
theorem frame (h : Split r A P) :
    ∃ (n : ℕ) (g : Fin n → E →L[ℝ] ℝ) (y : Fin n → E),
      (∀ i x, g i (P x) = g i x) ∧ (∀ i, P (y i) = y i) ∧
      ∀ x, (∑ i, g i x • y i) = P (A x) := by
  have := h.finite
  let b := Module.finBasis ℝ P.range
  let p : E →L[ℝ] P.range := P.rangeRestrict.comp A
  have hp (x) : p (P x) = p x := by
    apply Subtype.ext
    change P (A (P x)) = P (A x)
    rw [show A (P x) = P (A x) from DFunLike.congr_fun h.commute x]
    exact DFunLike.congr_fun h.idem (A x)
  refine ⟨_, fun i => (b.coord i).toContinuousLinearMap.comp p, fun i => b i,
    fun i x => congrArg (b.coord i) (hp x), fun i => h.fix (b i).property, fun x => ?_⟩
  have e := congrArg P.range.subtype (b.sum_repr (p x))
  rw [map_sum] at e
  exact e

theorem candidate {n : ℕ} {g : Fin n → E →L[ℝ] ℝ} {y : Fin n → E}
    (hg : ∀ i, g i ∈ (Submodule.span ℝ (range sense)).topologicalClosure)
    (hy : ∀ i, y i ∈ (Submodule.span ℝ (range send)).topologicalClosure) :
    ∃ K ∈ (gains sense send).topologicalClosure, ∀ x, K x = ∑ i, g i x • y i :=
  ⟨∑ i, (g i).smulRight (y i), Submodule.sum_mem _ (fun i _ => gain_mem (hg i) (hy i)),
    fun _ => sum_apply ..⟩

/-- Shrinking criterion: approximability of ideal sensors,
spanning of finite-dimensional projected outputs. -/
theorem shrink (h : Split r A P)
    (send_smul : ∀ (a : ℝ) j, a • send j ∈ range send)
    (detect : Ideal P sense)
    (output : ∀ x, P x = x → x ∈ Submodule.span ℝ (P '' range send)) :
    Tunable r A sense send := by
  obtain ⟨n, g, y, hg, hy, e⟩ := h.frame
  have lift (i) : ∃ z ∈ Submodule.span ℝ (range send), P z = y i := by
    change y i ∈ (Submodule.span ℝ (range send)).map P.toLinearMap
    rw [Submodule.map_span]
    exact output _ (hy i)
  choose z hz hp using lift
  obtain ⟨K, hK, eK⟩ := candidate (fun i => detect _ (hg i))
    (fun i => Submodule.le_topologicalClosure _ (hz i))
  refine tunable send_smul hK (h.left (ext fun x => ?_) (ext fun x => ?_))
  · simp only [mul_apply_eq_comp, eK, hg]
  · simp only [mul_apply_eq_comp, eK, map_sum, map_smul, hp, e]

/-- Thus approximation in the projected space suffices in `shrink`. -/
theorem closed (h : Split r A P) (s : Set E) :
    IsClosed (Submodule.span ℝ (P '' s) : Set E) := by
  have := h.finite
  have hle : Submodule.span ℝ (P '' s) ≤ P.range :=
    Submodule.span_le.mpr (image_subset_range P s)
  have := Submodule.finiteDimensional_of_le hle
  exact Submodule.closed_of_finiteDimensional _

/-- Expanding criterion: separation on the finite-dimensional part,
approximability of ideal outputs. -/
theorem expand (h : Split r A P)
    (send_smul : ∀ (a : ℝ) j, a • send j ∈ range send)
    (detect : ∀ x, P x = x → (∀ i, sense i x = 0) → x = 0)
    (output : ∀ x, P x = x → x ∈ (Submodule.span ℝ (range send)).topologicalClosure) :
    Tunable r A sense send := by
  obtain ⟨n, g, y, hg, hy, e⟩ := h.frame
  have lift (i) : ∃ f ∈ Submodule.span ℝ (range sense), ∀ x, f (P x) = g i x := by
    let res := (g i).toLinearMap.comp P.range.subtype
    obtain ⟨f, hf, ef⟩ := realize sense P.range.subtype res (.inr h.finite) fun x hx =>
      (congrArg (g i) (detect _ (h.fix x.property) hx)).trans (map_zero _)
    exact ⟨f, hf, fun x => (ef ⟨P x, _, rfl⟩).trans (hg _ _)⟩
  choose f hf ef using lift
  obtain ⟨K, hK, eK⟩ := candidate (fun i => Submodule.le_topologicalClosure _ (hf i))
    (fun i => output _ (hy i))
  refine tunable send_smul hK (h.right (ext fun x => ?_) ?_)
  · simp only [mul_apply_eq_comp, eK, map_sum, map_smul, hy]
  · rw [h.commute]
    exact ext fun x => by simp only [mul_apply_eq_comp, eK, ef, e]

end Split

end

/-!
# Time cutoffs and the transition force

Given a free evolution, we can turn it on by a force localized to
the transition region. To avoid differentiating, define the
transition force directly by a commutator. For the local wave
equation, localization in time is automatic. For preexisting
delays, use a rise after their actuation, so the cutoff commutes
with them on the period slab.
-/

open Branching.Ground SmoothBranching.Ground Branching.Micro SmoothBranching.Micro Branching.WJ SmoothBranching.WJ Set Filter
open Real (exp)
open scoped Topology ContDiff Matrix.Norms.Elementwise
open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Normed SmoothBranching.FastInstances.Elementwise FastGround

sb_fix_matrix

section

/-! ## Temporal masks -/

section

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {T : Set ℝ} {k : ℕ} {χ : ℝ → ℝ} {u : Ground E} {t : ℝ} {c : Shop}

def mask (χ : ℝ → ℝ) (u : Ground E) : Ground E :=
  fun t => χ t • u t

theorem mask_class (h : ContDiff ℝ ∞ χ) (hu : u.Class k T) :
    (mask χ u).Class k T :=
  fun t ht x =>
    ((h.of_le (by exact_mod_cast (le_top : (k : ℕ∞) ≤ ⊤))).comp
      (contDiff_apply ℝ ℝ (0 : Fin 4))).contDiffAt.smul (hu t ht x)

theorem mask_dt (h : ContDiff ℝ ∞ χ) (hu : u.Class 1 T) (ht : t ∈ T) :
    (mask χ u).dt t = χ t • u.dt t + deriv χ t • u t :=
  funext fun x =>
    ((h.differentiable (by simp) t).hasDerivAt.smul (hu.hasDerivAt ht x)).deriv

theorem mask_fits [FiniteDimensional ℝ E]
    (h : ContDiff ℝ ∞ χ) (hu : u.Class 1 T) (hf : c.FitsOn T u) :
    c.FitsOn T (mask χ u) := by
  intro t ht
  rw [mask_dt h hu ht]
  obtain ⟨h₁, h₂⟩ := hf t ht
  exact ⟨h₁.smul _, (h₂.smul _).add (h₁.smul _)⟩

theorem mask_wave {s : ℝ} (hT : IsCompact T) (h : ContDiff ℝ ∞ χ)
    (hw : (Wave s T).mem u) : (Wave s T).mem (mask χ u) := by
  obtain ⟨A, hw⟩ := hw
  obtain ⟨M, hM⟩ := hT.exists_bound_of_continuousOn
    ((h.continuous.abs.add (h.continuous_deriv (by simp)).abs).continuousOn)
  refine ⟨max 0 (M*A), le_max_left .., mask_class h hw.smooth, fun t ht => ?_⟩
  have h0 : Phase.gauge s (0, u t) A :=
    ⟨(torGauge_valid _).mono (torGauge_valid _).zero hw.nonneg,
      TorBall.wmono (hw.pair t ht).1 (Phase.sob_mono (sub_le_self _ zero_le_one))⟩
  have e : (mask χ u).pair t = χ t • u.pair t + deriv χ t • (0, u t) :=
    Prod.ext (by simp [Ground.pair, mask]) (mask_dt h hw.smooth ht)
  rw [e]
  refine Phase.gauge_valid.mono (Phase.gauge_valid.add
    (Phase.gauge_valid.smul _ (hw.pair t ht)) (Phase.gauge_valid.smul _ h0)) ?_
  rw [← add_mul]
  exact le_max_of_le_right
    (mul_le_mul_of_nonneg_right ((le_abs_self _).trans (hM t ht)) hw.nonneg)

theorem mask_pair {a : ℝ} (h : χ =ᶠ[𝓝 t] fun _ => a) :
    (mask χ u).pair t = a • u.pair t := by
  have he (x) : (fun s => mask χ u s x) =ᶠ[𝓝 t] (fun s => a • u s x) :=
    h.mono fun s hs => by simp [mask, hs]
  refine Prod.ext (funext fun x => (he x).self_of_nhds) (funext fun x => ?_)
  exact (he x).deriv_eq.trans (deriv_const_smul_field ..)

end

variable {I : Type} [Fintype I]
  {l : Ground (LC I ℝ)} {u : Ground (I → ℝ)} {P : ℝ}
  {T : Set ℝ} {χ : ℝ → ℝ}

/-! ## Transition force -/

/-- Force used to switch a homogeneous state on via the mask,
provided the transition avoids interaction with the old delays. -/
def transition (l : Ground (LC I ℝ)) (χ : ℝ → ℝ) (u : Ground (I → ℝ)) :
    Ground (I → ℝ) :=
  WaveChoice.actual.op l (mask χ u) - mask χ (WaveChoice.actual.op l u)

theorem transition_zero {z : V 4}
    (he : (mask χ u).uncurry =ᶠ[𝓝 z] (χ (z 0) • u).uncurry) :
    (transition l χ u).uncurry z = 0 := by
  apply sub_eq_zero.mpr
  have e : (mask χ u).j2.uncurry z = (χ (z 0) • u).j2.uncurry z := by
    rw [uncurry_j2, uncurry_j2]
    exact WJ.j2_congr he
  change WaveChoice.actual.op l (mask χ u) _ _ =
    (χ (z 0) • WaveChoice.actual.op l u) (z 0) (sp z)
  rw [← WaveChoice.op_smul, WaveChoice.op_actual, WaveChoice.op_actual]
  exact congrArg _ e

theorem transition_zero_of_zero {z : V 4} (hu : u.uncurry =ᶠ[𝓝 z] 0) :
    (transition l χ u).uncurry z = 0 := by
  apply transition_zero
  filter_upwards [hu] with y hy
  change χ (y 0) • u.uncurry y = χ (z 0) • u.uncurry y
  rw [hy]
  simp

theorem transition_const {t a : ℝ} (h : χ =ᶠ[𝓝 t] fun _ => a) :
    transition l χ u t = 0 := by
  ext x : 1
  rw [← Ground.uncurry_tx (transition l χ u)]
  apply transition_zero
  filter_upwards [(continuous_apply (0 : Fin 4)).continuousAt (x := tx t x) h] with y hy
  change χ (y 0) • u.uncurry y = χ t • u.uncurry y
  rw [hy, h.self_of_nhds]

theorem actual_class {k : ℕ}
    (hl : l.Class k T) (hu : u.Class (k+2) T) :
    (WaveChoice.actual.op l u).Class k T := by
  have e : (WaveChoice.actual.op l u).uncurry =
      fun z => (l.uncurry z).resid (u.j2.uncurry z) :=
    funext fun z => WaveChoice.op_actual l u (z 0) (sp z)
  rw [Class, e]
  exact fun t ht x => (LC.resid_cd (I := I) (K := ℝ) (n := k)).contDiffAt.comp
    (f := fun z => (l.uncurry z, u.j2.uncurry z)) _
    ((hl t ht x).prodMk (hu.j2 t ht x))

theorem actual_per (hT : Span T) (hl : l.Per T) (hu : u.Per T) (hc : u.Class 2 T) :
    (WaveChoice.actual.op l u).Per T := by
  intro t ht x i
  rw [WaveChoice.op_actual, WaveChoice.op_actual, hl _ ht x i, hu.j2 hc hT _ ht x i]

/-- A mask switching on in time set T and not interacting with a preexisting delay d. -/
structure Rise (P : ℝ) (d : Delay I) (T : Set ℝ) (χ : ℝ → ℝ) : Prop where
  sub : T ⊆ Ioo 0 P
  smooth : ContDiff ℝ ∞ χ
  outside : ∀ t, t ∉ T → ∃ a, χ =ᶠ[𝓝 t] fun _ => a
  start : χ =ᶠ[𝓝 0] fun _ => 0
  stop : χ =ᶠ[𝓝 P] fun _ => 1
  compat (u : Ground (I → ℝ)) : u.Class 1 (Icc 0 P) →
    EqOn (d.act (mask χ u)) (mask χ (d.act u)) (Icc 0 P)

variable {d : Delay I}

theorem Rise.zero_outside (r : Rise P d T χ) {t : ℝ} (ht : t ∉ T) :
    transition l χ u t = 0 :=
  transition_const (r.outside t ht).choose_spec

theorem Rise.profile (r : Rise P d T χ) (hp : 0 < P) {k : ℕ}
    (hl : Profile k l)
    (hc : u.Class (k+2) (Ioo 0 P)) (hu : u.Per (Ioo 0 P)) :
    Profile k (transition l χ u) := by
  constructor
  · have h : l.Class k (Ioo 0 P) := fun _ _ _ => hl.cd.contDiffAt
    have he : (transition l χ u).Class k (Ioo 0 P) :=
      (actual_class h (mask_class r.smooth hc)).sub (mask_class r.smooth (actual_class h hc))
    refine contDiff_iff_contDiffAt.mpr fun z => ?_
    by_cases hz : z 0 ∈ T
    · exact he.at (r.sub hz)
    obtain ⟨a, ha⟩ := r.outside _ hz
    apply (contDiffAt_const (c := 0)).congr_of_eventuallyEq
    filter_upwards [(continuous_apply 0).continuousAt (x := z) ha.eventually_nhds] with y hy
    exact congrFun (transition_const hy) _
  · intro t
    by_cases ht : t ∈ T
    · have hc' : u.Class 2 (Ioo 0 P) := hc.of_le (Nat.le_add_left ..)
      have hm : (mask χ u).Per (Ioo 0 P) := fun s hs => (hu s hs).map (χ s • ·)
      have h : l.Per (Ioo 0 P) := fun t _ => hl.per t
      exact (actual_per (.Ioo hp) h hm (mask_class r.smooth hc') _ (r.sub ht)).sub
        ((actual_per (.Ioo hp) h hu hc' _ (r.sub ht)).map (χ t • ·))
    · rw [r.zero_outside ht]
      exact TPer.zero

/-! ## Reading window -/

theorem reading_agree {v : Ground (I → ℝ)} (hp : 0 < P) (hd : d.span = P)
    (hu : u.Class 1 (Icc 0 P)) (hv : v.Class 1 (Icc 0 P))
    (he : EqOn u v (Icc 0 (P/2))) (i) :
    d.readings u 0 i = d.readings v 0 i := by
  have hsub := Icc_subset_Icc (le_refl (0:ℝ)) (half_le_self hp.le)
  have hj := (hu.mono hsub).j1_congr (hv.mono hsub) (.Icc (half_pos hp)) he
  apply sample_congr
  intro t ht x _
  simp only [first, hd, Int.cast_zero, zero_mul, zero_add] at ht
  rw [hj ht]

theorem late_active {E : Type} [Zero E] {s : Ground E} {pad : ℝ}
    (hp : 0 < P) (hs : Late P pad s) (hp' : 0 < pad) {t : ℝ} (ht : t ∈ Icc 0 P)
    {x : V 3} (hn : s t x ≠ 0) :
    slabNo P t = 0 ∧ P/2 < t ∧ t ≤ P - pad := by
  rcases ht.2.lt_or_eq with hlt | rfl
  · have e : slabNo P t = 0 := (slabNo_eq_iff hp).mpr (by simpa using And.intro ht.1 hlt)
    have h := hs t x hn
    simp only [e, Int.cast_zero, zero_mul, sub_zero] at h
    exact ⟨e, (lt_add_of_pos_right _ hp').trans_le h.1, h.2⟩
  · have h := hs.lt hp' hn
    simp [slabNo, hp.ne'] at h
    exact (not_lt_of_ge (half_pos hp).le h).elim

theorem rise_any (hd : d.span = P)
    {a b : ℝ} (hab : a < b)
    (ht : Icc a b ⊆ T) (hsub : T ⊆ Ioo 0 P)
    (hold : ∀ i < d.count, ∀ t ∈ Icc 0 P, ∀ x, d.sender i t x ≠ 0 →
      slabNo P t = 0 ∧ P/2 < t ∧ t ≤ a) :
    ∃ χ, Rise P d T χ := by
  let χ := fun t => Real.smoothTransition ((t-a)/(b-a))
  have hχ : ContDiff ℝ ∞ χ :=
    Real.smoothTransition.contDiff.comp ((contDiff_id.sub contDiff_const).div_const _)
  have h0 t (ht : t ≤ a) : χ t = 0 :=
    Real.smoothTransition.zero_of_nonpos
      (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr ht) (sub_nonneg.mpr hab.le))
  have hl t (ht : t < a) : χ =ᶠ[𝓝 t] fun _ => 0 :=
    (eventually_lt_nhds ht).mono (fun _ hs => h0 _ hs.le)
  have hr t (ht : b < t) : χ =ᶠ[𝓝 t] fun _ => 1 :=
    (eventually_gt_nhds ht).mono fun _ hs => Real.smoothTransition.one_of_one_le
      ((one_le_div (sub_pos.mpr hab)).mpr (sub_le_sub_right hs.le _))
  have ha := hsub (ht (left_mem_Icc.mpr hab.le))
  have hb := hsub (ht (right_mem_Icc.mpr hab.le))
  refine ⟨χ, hsub, hχ, (fun t h => ?_), hl _ ha.1, hr _ hb.2, (fun u hu t ht => funext fun x => ?_)⟩
  · rcases lt_or_ge t a with h' | h'
    · exact ⟨_, hl _ h'⟩
    · exact ⟨_, hr _ (lt_of_not_ge fun ht' => h (ht ⟨h', ht'⟩))⟩
  · change _ = χ t • d.act u t x
    rw [Delay.act, Delay.act, push, push, Finset.smul_sum]
    refine Finset.sum_congr rfl fun i hi => ?_
    by_cases hn : d.sender i t x = 0
    · simp [hn]
    obtain ⟨e, he, hle⟩ := hold i (Finset.mem_range.mp hi) _ ht x hn
    have hz : d.readings (mask χ u) 0 i = d.readings 0 0 i :=
      reading_agree (ha.1.trans ha.2) hd (mask_class hχ hu) Class.zero
        (fun s hs => by rw [mask, h0 _ ((hs.2.trans he.le).trans hle), zero_smul]; rfl) i
    rw [hd, e, h0 _ hle, zero_smul, hz]
    have hjet : (0 : Ground (I → ℝ)).j1 = 0 := by simpa using Ground.j1_smul 0 u
    simp [Delay.readings, hjet, Delay.dot, sample]

theorem rise_first (hd : d.span = P) (hp : 0 < P) (h : d.count = 0) :
    ∃ χ, Rise P d (Ioo 0 (P/2)) χ := by
  obtain ⟨a, ha, ha'⟩ := exists_between (half_pos hp)
  obtain ⟨b, hab, hb⟩ := exists_between ha'
  exact rise_any hd hab (Icc_subset_Ioo ha hb)
    (Ioo_subset_Ioo le_rfl (half_le_self hp.le))
    (fun _ hi => (Nat.not_lt_zero _ (hi.trans_eq h)).elim)

theorem rise_last (hd : d.span = P) (hp : 0 < P)
    (h : d.count ≠ 0 → ∃ pad > 0, d.Timed pad) :
    ∃ χ, Rise P d (Ioo (P/2) P) χ := by
  have : ∃ pad > 0, ∀ i < d.count, Late P pad (d.sender i) := by
    by_cases hn : d.count = 0
    · exact ⟨_, hp, fun _ hi => (Nat.not_lt_zero _ (hi.trans_eq hn)).elim⟩
    obtain ⟨pad, hpad, timed⟩ := h hn
    exact ⟨_, hpad, fun i _ => hd ▸ timed.sender i⟩
  obtain ⟨pad, hpad, hl⟩ := this
  obtain ⟨a, ha, ha'⟩ := exists_between (max_lt (half_lt_self hp) (sub_lt_self P hpad))
  obtain ⟨b, hab, hb⟩ := exists_between ha'
  refine rise_any hd hab (Icc_subset_Ioo (max_lt_iff.mp ha).1 hb)
    (Ioo_subset_Ioo (half_pos hp).le le_rfl) ?_
  intro i hi t ht x hn
  obtain ⟨e, ht, hle⟩ := late_active hp (hl i hi) hpad ht hn
  exact ⟨e, ht, hle.trans (max_lt_iff.mp ha).2.le⟩

end

/-!
# The state-space splitting for feedback

Use level 32 throughout, for *actual* Cauchy data and solutions.
Equip this space alternatively with the level 32 or level 1 norm;
in particular neither a low-regularity solution nor completion is
needed. The slow projection is bounded from the low to high space.

The shrinking argument eliminates slow modes by constructing a stable
system at high regularity, using compact embedding. The expanding argument
uses the low norm throughout, to admit approximation of ideal actuators.
-/

variable {I : Type} [Fintype I] [DecidableEq I]

/-- Choice of spectral gap. -/
structure Cut (l : Machine I) (c : Shop) (P α : ℝ) where
  base : ℝ
  β : ℝ
  M : ℝ
  lower : base < β
  upper : β < α
  spectrum : l.Spectrum c P base
  split : Green.Split (c.state 32 0) (c.state 32 0) (l.monoMap c P) (β * P) M

theorem Board.has_cut [StabilityAPI] [Green.Dichotomy]
    {l : Machine I} {c : Shop} {P α : ℝ} {Ω : Set (V 4)}
    (h : Board l c P α Ω) : Nonempty (Cut l c P α) := by
  obtain ⟨b, hb, h1, h2, h3⟩ := h.cold
  have hp := h.post.stationary.pos
  have hs := StabilityAPI.spectrum h.post h.accepts h1 h2 h3
  obtain ⟨u, v, hu, huv, hv, hg, -⟩ :=
    hs.clean.gaps le_rfl (mul_lt_mul_of_pos_right hb hp)
  obtain ⟨M, hm⟩ := hs.clean.split hu hg
  exact ⟨⟨b, u/P, M, (lt_div_iff₀ hp).mpr hu, (div_lt_iff₀ hp).mpr (huv.trans hv), hs,
    by rwa [div_mul_cancel₀ _ hp.ne']⟩⟩

/-- Setup for a run of the tuning argument. -/
structure Session (I : Type) [Fintype I] [DecidableEq I] where
  l : Machine I
  c : Shop
  P : ℝ
  α : ℝ
  Ω : Set (V 4)
  R : Set (Ground (Jet1 (I → ℝ)))
  S : Set (Ground (I → ℝ))
  board : Board l c P α Ω
  listen : Listen P Ω R
  play : Play P Ω S
  cut : Cut l c P α

inductive Tone | low | high
open Tone

def Tone.level : Tone → ℝ
  | low => 1
  | high => 32

theorem Tone.one (t : Tone) : 1 ≤ t.level := by cases t <;> norm_num [level]
theorem Tone.top (t : Tone) : t.level ≤ 32 := by cases t <;> norm_num [level]

theorem base_le : (20:ℝ) ≤ 32 := by norm_num

namespace Session

variable (s : Session I) (t : Tone)

abbrev window := Icc 0 s.P

theorem stat : s.l.Stationary s.c s.P := s.board.post.stationary

theorem pos : 0 < s.P := s.stat.pos
theorem good : s.c.Good := s.stat.basic.shop

theorem ready {T} : s.l.Ready s.c Machine.threshold T := s.stat.basic.mono (subset_univ _)

theorem can {T} : s.l.Can s.c 32 T := s.ready.can (.inl (by norm_num [Machine.threshold]))

theorem left : 0 ∈ s.window := left_mem_Icc.mpr s.pos.le
theorem right : s.P ∈ s.window := right_mem_Icc.mpr s.pos.le

theorem cost [RunAPI] : ∃ C, s.l.Estimate s.c t.level 0 s.P C :=
  (s.can.of_le t.top).estimate s.pos Machine.aligned_zero t.one

abbrev state := s.c.state (E := I → ℝ) 32 0

-- A named predicate also keeps the two spaces definitionally well separated.

structure MixedBall (x : Phase (I → ℝ)) (r : ℝ) : Prop where
  mem : s.state.mem x
  ball : Phase.gauge t.level x r

def mixed : Gauge (Phase (I → ℝ)) := ⟨s.MixedBall t⟩

theorem valid : (s.mixed t).Valid := by
  have e : s.mixed t = (Phase.gauge t.level).pullOn s.state.mem id :=
    Gauge.ext (fun _ _ => ⟨fun h => ⟨h.1, h.2⟩, fun h => ⟨h.1, h.2⟩⟩)
  rw [e]
  exact Phase.gauge_valid.pullOn Shop.state_valid.zero_mem (fun _ _ => Shop.state_valid.add_mem)
    (fun a _ => Shop.state_valid.smul_mem a) (fun _ _ _ _ => rfl) (fun _ _ _ => rfl)

/-- Phase space; tone selects which norm. -/
def Bus := (s.valid t).Space

def boardAt (x) (hx : s.state.mem x) : s.Bus t :=
  ⟨x, by obtain ⟨_, h⟩ := hx; exact ⟨_, ⟨_, h⟩, Phase.gauge_of_le h.2 t.top⟩⟩

namespace Bus

variable {s t}

def val (x : s.Bus t) : Phase (I → ℝ) := x.1

theorem mem (x : s.Bus t) : s.state.mem x.val := (s.valid t).self x.2 |>.1

theorem mem20 (x : s.Bus t) : (s.c.state 20 0).mem x.val :=
  Shop.state_mem_of_le x.mem base_le

@[ext] theorem ext {x y : s.Bus t} (h : x.val = y.val) : x = y := Subtype.ext h

def retune (x : s.Bus t) (u) : s.Bus u := s.boardAt _ _ x.mem

variable [StateAPI]

instance : NormedAddCommGroup (s.Bus t) :=
  (s.valid t).normed fun _ h => StateAPI.phase_separated h.2

instance : NormedSpace ℝ (s.Bus t) := Gauge.Valid.Space.instNormedSpaceReal

def wire : s.Bus t →ₗ[ℝ] Phase (I → ℝ) := (s.valid t).dom.subtype

theorem ball (x : s.Bus t) : Phase.gauge t.level x.val ‖x‖ := ((s.valid t).self x.2).2

theorem bound {x : s.Bus t} {a : ℝ} (h : Phase.gauge t.level x.val a) : ‖x‖ ≤ a :=
  (s.valid t).norm_le ⟨x.mem, h⟩

end Bus

abbrev A₀ := s.l.monoMap s.c s.P

abbrev slow := Green.Past s.state s.A₀ (s.cut.β * s.P)
abbrev π₀ := Green.proj s.state s.A₀ (s.cut.β * s.P)
abbrev factor := exp (-(s.α * s.P))

variable [StateAPI]

theorem compact : IsCompact {x : s.Bus low | s.state x.val 1} := by
  have hc : (s.c.state 1 0).Compact {x | s.state x 1} :=
    StateAPI.state_compact s.good base_le (by norm_num)
  have hk : (s.mixed low).Compact {x | s.state x 1} := by
    rw [← image_id (s := {x | s.state x 1})]
    refine hc.image (fun x hx => (s.boardAt low x ⟨_, hx⟩).2) ?_
    intro x hx ε he
    exact ⟨ε, he, fun y hy h => ⟨Shop.state_valid.sub_mem ⟨_, hy⟩ ⟨_, hx⟩, h.2⟩⟩
  exact ((s.valid low).compact_iff.mp hk).2

def connect (u) (L : Module.End ℝ (Phase (I → ℝ)))
    (h : ∀ x : s.Bus t, s.state.mem (L x.val))
    (hb : ∃ C, ∀ x : s.Bus t, Phase.gauge u.level (L x.val) (C * ‖x‖)) :
    s.Bus t →L[ℝ] s.Bus u :=
  LinearMap.mkContinuousOfExistsBound {
    toFun x := s.boardAt _ _ (h x)
    map_add' x y := Bus.ext (map_add L x.val y.val)
    map_smul' a x := Bus.ext (map_smul L a x.val) }
    (hb.imp fun _ h x => Bus.bound (h x))

/-- Slow projection from either tone to either tone. -/
def proj (u) : s.Bus t →L[ℝ] s.Bus u :=
  s.connect t u s.π₀
    (fun _ => s.cut.split.higher (s.cut.split.projects.mem _))
    ((s.cut.spectrum.projection s.cut.lower s.cut.split.gap).imp fun _ h x =>
      Phase.gauge_of_le (h x.mem (Phase.gauge_of_le x.ball t.one)).2 u.top)

theorem proj_val {t u} (x : s.Bus t) : (s.proj t u x).val = s.π₀ x.val := rfl

theorem fix_iff (x : s.Bus t) : s.proj t t x = x ↔ x.val ∈ s.slow :=
  ⟨fun h => h ▸ s.cut.split.projects.mem _, fun hx => Bus.ext (s.cut.split.projects.fixes hx)⟩

variable [RunAPI]

/-- Monodromy, in either tone. -/
def A : s.Bus t →L[ℝ] s.Bus t :=
  s.connect t t s.A₀
    (fun x => by
      rw [state, ← s.stat.end_state]
      exact s.can.cycle_mem s.pos Machine.aligned_zero base_le x.mem)
    ((s.cost t).imp fun _ h x => s.stat.map_bound h x.mem20 x.ball)

theorem A_val {t} (x : s.Bus t) : (s.A t x).val = s.A₀ x.val := rfl

theorem A_pow {t} (n : ℕ) (x : s.Bus t) : ((s.A t ^ n) x).val = (s.A₀ ^ n) x.val := by
  induction n with
  | zero => rw [pow_zero, pow_zero]; rfl
  | succ n ih => rw [pow_succ', pow_succ', mul_apply_eq_comp, A_val, ih]; rfl

theorem power_est : ∃ K, ∀ (n : ℕ) (x : s.Bus t), ‖x‖ ≤ 1 →
    ‖(s.A t ^ n) (x - s.proj t t x)‖ ≤ K * exp (s.cut.β * s.P) ^ n := by
  cases t with
  | high =>
    refine ⟨s.cut.M, fun n x hx => Bus.bound ?_⟩
    have hb : s.state x.val 1 :=
      ⟨(Shop.state_mem.mp x.mem).1, Phase.gauge_valid.mono x.ball hx⟩
    have h := (s.cut.split.stable_bound hb n).2
    rw [mul_one, Green.weight, Int.cast_natCast, Real.exp_nat_mul] at h
    rw [A_pow]
    exact h
  | low =>
    obtain ⟨C, hc⟩ := s.cut.spectrum.stable s.cut.lower s.cut.split.gap
    let Q := 1 - s.proj low low
    refine ⟨C * ‖Q‖, fun n x hx => Bus.bound ?_⟩
    have hq : ‖Q x‖ ≤ ‖Q‖ := by simpa using Q.le_opNorm_of_le hx
    rw [A_pow, mul_right_comm, ← Real.exp_nat_mul, mul_left_comm (n : ℝ)]
    exact hc n (s.cut.split.stable x.mem) (Phase.gauge_valid.mono (Q x).ball hq)

theorem split : Split s.factor (s.A t) (s.proj t t) where
  idem := ContinuousLinearMap.ext fun _ =>
    (s.fix_iff t _).mpr (s.cut.split.projects.mem _)
  commute := ContinuousLinearMap.ext fun x => Bus.ext (s.cut.split.comm x.mem).symm
  finite := by
    have : FiniteDimensional ℝ s.slow := s.cut.split.fd
    let f : (s.proj t t).range →ₗ[ℝ] s.slow := Bus.wire.restrict
      (by rintro _ ⟨x, rfl⟩; exact s.cut.split.projects.mem _)
    exact FiniteDimensional.of_injective f
      (fun _ _ e => Subtype.ext (Bus.ext (congrArg (fun z : s.slow => z.val) e)))
  decay := by
    obtain ⟨K, hk⟩ := s.power_est t
    have hr : 0 < s.factor := Real.exp_pos _
    have ht : Tendsto (fun n : ℕ => K * (s.factor * exp (s.cut.β * s.P)) ^ n) atTop (𝓝 0) := by
      rw [factor, ← Real.exp_add, add_comm]
      have he := Real.exp_lt_one_iff.mpr (neg_add_neg_iff_lt.mpr
        (mul_lt_mul_of_pos_right s.cut.upper s.pos))
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (Real.exp_pos _).le he).const_mul K
    refine squeeze_zero_norm (fun n => ?_) ht
    rw [norm_smul, Real.norm_of_nonneg (pow_nonneg hr.le n), mul_pow, mul_left_comm K]
    exact mul_le_mul_of_nonneg_left
      (ContinuousLinearMap.opNorm_le_of_unit_norm
        ((norm_nonneg _).trans (hk n 0 (by simp)))
        (fun x hx => hk n x hx.le))
      (pow_nonneg hr.le _)

variable {t}

theorem predecessor {x : s.Bus t} (hx : s.proj t t x = x) :
    ∃ y : s.Bus t, y.val ∈ s.slow ∧ s.A t y = x := by
  obtain ⟨y, hy, e⟩ := s.cut.split.bij.surjOn ((s.fix_iff _ _).mp hx)
  exact ⟨s.boardAt _ y (s.cut.split.higher hy), hy, Bus.ext e⟩

theorem proj_cancel {u} {x : s.Bus t} (h : s.proj t u (s.A t x) = 0) :
    s.proj t u x = 0 := by
  apply Bus.ext
  change s.π₀ x.val = 0
  refine s.cut.split.bij.injOn (s.cut.split.projects.mem _) (s.slow.zero_mem) ?_
  rw [← s.cut.split.comm x.mem, map_zero]
  exact congrArg Bus.val h

theorem kill {x : s.Bus t} {n : ℕ} (h : (s.A₀ ^ n) x.val = 0) (u) :
    s.proj t u x = 0 := by
  induction n generalizing x with
  | zero =>
    rw [pow_zero] at h
    rw [show x = 0 from Bus.ext h, map_zero]
  | succ n ih =>
    rw [pow_succ] at h
    exact s.proj_cancel (ih h)

end Session

/-! ## Transmitting, receiving -/

namespace Console
open SmoothBranching.Extensions

lemma feed [RegAPI] {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {k : ℕ} {z} (hz : 0 < z) {w : Ground E}
    (h : Profile (k+1) w) {a : ℝ} (ha : a ≤ k) :
    (WS a 0 (Icc 0 z)).mem w := by
  have hc : w.Class (k+1) (Icc 0 z) := fun _ _ _ => by
    simpa using h.cd.contDiffAt
  have hp : w.Per (Icc 0 z) := fun t _ => h.per t
  obtain ⟨_,b⟩ := hc.mem_iso_compact hp (.Icc hz) isCompact_Icc
  obtain ⟨_,_,e⟩ := Rg_ws (E := E) k
  exact ⟨_, WS_of_le (e (Iso_rg b le_rfl) hp) ha le_rfl⟩

omit [DecidableEq I]

lemma force [RegAPI] (c : Shop) {P a : ℝ} (hp : 0 < P) {k : ℕ}
    {w : Ground (I → ℝ)} (hk : a ≤ k) (hw : Profile (k + 1) w) :
    (c.erase.force a (Icc 0 P)).mem w := by
  obtain ⟨_,b⟩ := feed hp hw ((sub_le_self _ zero_le_one).trans hk)
  refine ⟨_, fun _ _ => Shop.safe_erase, Continuous.continuousOn (continuous_pi fun x => ?_), b⟩
  exact (hw.cd.continuous.comp (continuous_id.tx continuous_const)).congr
    (fun t => uncurry_tx _ t x)

lemma read [RegAPI] (d : Delay I) (hp : 0 < d.span) (i)
    (h : Profile 100 (d.sensor i)) :
    ∃ C, ∀ {w A}, Wave 1 (Icc 0 d.span) w A →
      d.readingL 0 i w = d.readings w 0 i ∧ |d.readingL 0 i w| ≤ C * A := by
  obtain ⟨B,b⟩ := feed (k := 0) hp (h.of_le (by decide)) (a := 0) (by simp)
  obtain ⟨K,_,hk⟩ := Lag.bounds I
  refine ⟨K * (d.span/2) * B, fun {w A} hw => ?_⟩
  have hs : first d.span 0 ⊆ Icc 0 d.span := by
    simp only [first, Int.cast_zero, zero_mul, zero_add]
    exact Icc_subset_Icc le_rfl (half_le_self hp.le)
  have g := Wave_mono hw hs
  rw [Lag.readingL_eq h.cd.continuous.continuousOn g.smooth]
  exact ⟨rfl, hk.reading hp g (WS_mono b hs) h.cd.continuous.continuousOn⟩

lemma shift {d : Delay I} {p}
    (hp : 0 < d.span) (h : d.Periodic p) (w) :
    d.act (Ground.advance p w) = Ground.advance p (d.act w) :=
  funext fun t => by
    simpa only [h.advance] using! Lag.act_advance (fun _ => hp) h.aligned w t

end Console

namespace Session

variable (s : Session I) (t : Tone)

/-- Forcing contribution to the terminal state. -/
def kick : Ground (I → ℝ) →ₗ[ℝ] Phase (I → ℝ) :=
  Ground.trace s.P ∘ₗ s.l.solve s.c 0 s.P ∘ₗ LinearMap.inr ℝ _ _

theorem end_kick [RunAPI] {f u}
    (h : s.l.Sol s.c 32 s.window f u) (hz : u.pair 0 = 0) :
    u.pair s.P = s.kick f :=
  s.ready.trace_solve s.pos Machine.aligned_zero (h.of_le base_le) hz s.right

theorem kick_mem [RunAPI] {f} (hf : (s.c.force 32 s.window).mem f) :
    s.state.mem (s.kick f) := by
  obtain ⟨h, e⟩ := s.can.solve s.pos Machine.aligned_zero base_le Shop.state_valid.zero_mem hf
  rw [← s.end_kick h e, state, ← s.stat.end_state]
  exact h.pair_mem s.right

theorem force [RegAPI] {P : ℝ} {f} (hp : 0 < P)
    (h : Profile 100 f) (hs : ∀ t, s.c.Safe t (f t)) :
    (s.c.force (E := I → ℝ) 32 (Icc 0 P)).mem f :=
  (Console.force s.c hp (k := 99) (a := 32) (by norm_num) h).imp fun _ h =>
    Shop.force_of_safe h (fun t _ => hs t)

theorem safe {f} (h : f ∈ s.S) (t) : s.c.Safe t (f t) := by
  intro x hx
  by_contra hn
  obtain ⟨n, hh⟩ := footprint_touch (s.play.profile _ h).per hn
  have hz := s.board.sub (s.play.support _ h hh)
  obtain ⟨_, he⟩ := s.good.inner t
  apply hz.2
  rw [sp_tx, ← s.board.inner t]
  exact (he.torOpen.shift ..).mpr hx

/-- Single-channel output. -/
def send [RunAPI] [RegAPI] (f : s.S) : s.Bus t :=
  s.boardAt _ _ (s.kick_mem (s.force s.pos (s.play.profile _ f.property) (s.safe f.property)))

theorem send_smul [RunAPI] [RegAPI] [StateAPI] (a : ℝ) (f : s.S) :
    a • s.send t f ∈ range (s.send t) :=
  ⟨⟨_, s.play.smul a _ f.property⟩, Bus.ext (map_smul s.kick a f.val)⟩

variable [StateAPI]

/-- Free response throughout the slab. -/
def song : s.Bus t →ₗ[ℝ] Ground (I → ℝ) :=
  s.l.solve s.c 0 s.P ∘ₗ LinearMap.inl ℝ _ _ ∘ₗ Bus.wire

variable {t} [RunAPI]

theorem start_song (x : s.Bus t) :
    s.l.Sol s.c 32 s.window 0 (s.song t x) ∧ (s.song t x).pair 0 = x.val :=
  s.can.solve s.pos Machine.aligned_zero base_le x.mem Shop.force_valid.zero_mem

theorem end_song (x : s.Bus t) :
    (s.song t x).pair s.P = (s.A t x).val :=
  s.ready.eq_cycle s.pos Machine.aligned_zero ((s.start_song x).1.of_le base_le)
    (s.start_song x).2

theorem song_per (x : s.Bus t) : (s.song t x).Per s.window := by
  obtain ⟨_, h⟩ := (s.start_song x).1.wave
  exact fun _ ht => (h.pair _ ht).1.per

theorem song_boot (x : s.Bus t) : (s.song t x).Class 23 (Ioo 0 s.P) :=
  s.board.boot _ (s.start_song x).1

theorem song_wave : ∃ C, ∀ x : s.Bus t, Wave 1 s.window (s.song t x) (C * ‖x‖) := by
  obtain ⟨C, hc⟩ := s.cost low
  refine ⟨C, fun x => ?_⟩
  obtain ⟨h, e⟩ := s.start_song x
  exact hc.hom (h.of_le base_le) (e.symm ▸ Phase.gauge_of_le x.ball t.one)

def dummy (r : s.R) : Delay I := ⟨s.P, 0, fun _ => r.1, 0⟩

variable [RegAPI]

/-- Single-channel sensor, reading the free response. -/
def sense (t) (r : s.R) : s.Bus t →L[ℝ] ℝ :=
  ((s.dummy r).readingL 0 0 ∘ₗ s.song t).mkContinuousOfExistsBound (by
    obtain ⟨C, hc⟩ := s.song_wave (t := t)
    obtain ⟨B, hb⟩ := Console.read (s.dummy r) s.pos 0 (s.listen.profile _ r.2)
    exact ⟨B*C, fun x => by rw [mul_assoc]; exact (hb (hc x)).2⟩)

theorem sense_eq (x : s.Bus t) (r : s.R) :
    s.sense t r x = (s.dummy r).readings (s.song t x) 0 0 :=
  ((Console.read (s.dummy r) s.pos 0 (s.listen.profile _ r.2)).choose_spec
    (s.song_wave.choose_spec x)).1

theorem song_zero (x : s.Bus t) (h : ∀ r, s.sense t r x = 0) :
    ∀ z ∈ s.Ω, z 0 ∈ Ioo 0 (s.P/2) → (s.song t x).uncurry z = 0 :=
  s.listen.detect _ (s.start_song x).1.smooth (s.song_per x) (s.song_boot x)
    (fun r hr => (s.sense_eq x ⟨r, hr⟩).symm.trans (h _))

theorem ideal
    (h : ∀ x : s.Bus high, (∀ r, s.sense high r x = 0) → s.proj high high x = 0) :
    Ideal (s.proj high high) (s.sense high) :=
  ideal_of_compact (fun x => x.retune high) s.compact
    (fun x hx => ⟨x.retune low, ⟨(Shop.state_mem.mp x.mem).1, hx ▸ x.ball⟩, Bus.ext rfl⟩)
    (s.proj low high).continuous (fun i => (s.sense low i).continuous) h

/-- The feedback criteria will choose channels stably in one of the norms. -/
def Works (t : Tone) : Prop := Tunable s.factor (s.A t) (s.sense t) (s.send t)

end Session

/-! # Effect of the feedback

On each slab the extra feedback is entirely determined by reading
the *free* solution. Thus the slab propagator is modified by an
explicit finite sum of rank-one operators. Our criteria on this
operator will give strict stability in one of the norms; this
already implies the absence of slow ancient trajectories (which
are assumed controlled in the high norm).
-/

namespace Session
open scoped SmoothBranching.RealArith

variable (s : Session I)

/-- Deliverable for either geometry. -/
def Result : Prop :=
  ∃ d : Delay I, d.span = s.P ∧
    (∀ i < d.count, d.sensor i ∈ s.R ∧ d.sender i ∈ s.S) ∧
    (∀ i ≥ d.count, d.sensor i = 0 ∧ d.sender i = 0) ∧
    Suppress s.l s.c s.α d

/-! ## Feedback channels -/

structure Patch where
  n : ℕ
  r : Fin n → s.R
  f : Fin n → s.S

namespace Patch

variable {s} (p : Patch s)

def delay : Delay I :=
  { span := s.P
    count := p.n
    sensor i := if h : i < p.n then p.r ⟨i, h⟩ else 0
    sender i := if h : i < p.n then p.f ⟨i, h⟩ else 0 }

theorem channels (i : Fin p.n) :
    p.delay.sensor i = p.r i ∧ p.delay.sender i = p.f i :=
  ⟨dite_eq_left i.2, dite_eq_left i.2⟩

theorem mem (i) (hi : i < p.delay.count) :
    p.delay.sensor i ∈ s.R ∧ p.delay.sender i ∈ s.S := by
  change i < p.n at hi
  simp only [delay, hi, dite_true]
  exact ⟨Subtype.property _, Subtype.property _⟩

theorem periodic : p.delay.Periodic s.P :=
  ⟨fun _ => ⟨1, by rw [Int.cast_one, one_mul]; rfl⟩,
    fun i hi => s.listen.periodic _ (p.mem i hi).1,
    fun i hi => s.play.periodic _ (p.mem i hi).2⟩

variable {w : Ground (I → ℝ)} {a : ℝ}

theorem active (i : Fin p.n) (ha : a ∈ s.window) {x}
    (hn : (p.f i).val a x ≠ 0) :
    slabNo p.delay.span a = 0 ∧ s.P/2 < a := by
  obtain ⟨_, hp, h⟩ := s.play.late _ (p.f i).2
  obtain ⟨e, ha, -⟩ := late_active s.pos h hp ha hn
  exact ⟨e, ha⟩

theorem act (ha : a ∈ s.window) :
    p.delay.act w a = (∑ i, p.delay.readings w 0 i.val • (p.f i).val) a := by
  funext x
  rw [Delay.act, push, Finset.sum_range, Finset.sum_apply, Finset.sum_apply]
  refine Finset.sum_congr rfl fun (i : Fin p.n) _ => ?_
  rw [(p.channels i).2, Pi.smul_apply, Pi.smul_apply]
  by_cases hn : (p.f i).val a x = 0
  · simp [hn]
  rw [(p.active i ha hn).1]

abbrev Plays (p : Patch s) (w : Ground (I → ℝ)) :=
  s.l.Sol s.c 32 s.window (-p.delay.act w) w

theorem first (h : p.Plays w) :
    s.l.Sol s.c 32 (Icc 0 (s.P/2)) 0 w := by
  have hs := Icc_subset_Icc (le_refl (0 : ℝ)) (half_le_self s.pos.le)
  refine (h.mono hs).congr_force fun a ha x _ => ?_
  change -(p.delay.act w a x) = 0
  rw [p.act (hs ha), Finset.sum_apply, Finset.sum_apply, neg_eq_zero]
  refine Finset.sum_eq_zero fun i _ => ?_
  have hz : (p.f i).val a x = 0 :=
    not_not.mp fun hn => (p.active i (hs ha) hn).2.not_ge ha.2
  rw [Pi.smul_apply, Pi.smul_apply, hz, smul_zero]

variable [StateAPI] [RunAPI] [RegAPI] {t : Tone} {x : s.Bus t}

/-- Identify the patched feedback source in terms of free readings. -/
theorem plays_eq (h : p.Plays w) (hx : w.pair 0 = x.val) :
    s.l.Sol s.c 32 s.window (-(∑ i, s.sense t (p.r i) x • (p.f i).val)) w := by
  obtain ⟨hu, e⟩ := s.start_song x
  have he := (s.ready.runs (half_pos s.pos) Machine.aligned_zero).unique ((p.first h).of_le base_le)
    ((hu.of_le base_le).mono (Icc_subset_Icc le_rfl (half_le_self s.pos.le))) (hx.trans e.symm)
  refine h.congr_force fun a ha => ?_
  rw [Pi.neg_apply, p.act ha, Pi.neg_apply]
  have hr (i : Fin p.n) : p.delay.readings w 0 i = s.sense t (p.r i) x := by
    rw [reading_agree s.pos (d := p.delay) rfl h.class_one hu.class_one he,
      s.sense_eq, Delay.readings, (p.channels i).1]
    rfl
  simp only [hr]
  exact fun _ _ => rfl

def cycle (t : Tone) : s.Bus t →L[ℝ] s.Bus t :=
  s.A t - ∑ i, (s.sense t (p.r i)).smulRight (s.send t (p.f i))

theorem step (h : p.Plays w) (hx : w.pair 0 = x.val) :
    w.pair s.P = (p.cycle t x).val := by
  rw [s.ready.endpoint s.pos Machine.aligned_zero ((p.plays_eq h hx).of_le base_le) hx]
  change s.A₀ x.val + s.kick (- ∑ i, s.sense t (p.r i) x • (p.f i).val) =
    Bus.wire (p.cycle t x)
  rw [cycle, map_neg, map_sum, ← sub_eq_add_neg, sub_apply,
    sum_apply, map_sub, map_sum]
  simp only [ContinuousLinearMap.smulRight_apply, map_smul]
  rfl

theorem silent (h : p.Plays w) (hz : w.pair 0 = 0) :
    EqOn w 0 s.window := by
  have h := p.plays_eq h (x := (0 : s.Bus high)) hz
  simp only [map_zero, zero_smul, Finset.sum_const_zero, neg_zero] at h
  exact (s.ready.runs s.pos Machine.aligned_zero).unique (h.of_le base_le)
    Machine.Sol.zero (hz.trans (pair_zero _).symm)

end Patch

/-! ## Ancient trajectories -/

theorem rewind {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {α P : ℝ} {L : E →L[ℝ] E}
    (h : Stable (exp (-(α * P))) L)
    {x : ℕ → E} (step : ∀ n, L (x (n+1)) = x n)
    {b : ℕ → ℝ} (hb : ∀ n, P + b (n+1) = b n)
    {C : ℝ} (hc : ∀ n, ‖x n‖ ≤ C * exp (α * b n)) (k : ℕ) :
    x k = 0 := by
  have he : exp (-(α * b k)) • x k = 0 := by
    refine h.zero (x := fun n => exp (-(α * b n)) • x n) (fun n => ?_) ⟨C, fun n => ?_⟩ k
    · rw [smul_apply, map_smul, step, smul_smul, ← Real.exp_add, ← neg_add, ← mul_add, hb]
    · rw [norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_neg]
      exact (inv_mul_le_iff₀ (Real.exp_pos _)).mpr ((hc n).trans_eq (mul_comm ..))
  exact (smul_eq_zero.mp he).resolve_left (Real.exp_ne_zero _)

def mark (n : ℕ) := ((-(n : ℤ) : ℤ) : ℝ) * s.P

theorem mark_succ (n) : s.P + s.mark (n+1) = s.mark n := by
  unfold mark; push_cast
  ring

theorem mark_le (n) : s.mark n ≤ 0 :=
  mul_nonpos_of_nonpos_of_nonneg (by simp) s.pos.le

theorem mark_cover {a : ℝ} (ha : a ≤ 0) : ∃ n, a - s.mark (n+1) ∈ s.window := by
  let n := ⌊-a / s.P⌋₊
  have hlo : n * s.P ≤ -a :=
    (le_div_iff₀ s.pos).mp (Nat.floor_le (div_nonneg (neg_nonneg.mpr ha) s.pos.le))
  have hhi : -a < (n+1 : ℝ) * s.P :=
    (div_lt_iff₀ s.pos).mp (Nat.lt_floor_add_one _)
  refine ⟨n, ?_⟩
  unfold mark; push_cast
  exact ⟨by rarith [hhi], by rarith [hlo]⟩

namespace Patch

variable {s} (p : Patch s)
  [RunAPI] [RegAPI]

omit [RegAPI] in
theorem shift {w : Ground (I → ℝ)}
    (hc : w.Class 2 (Iic 0)) (hf : s.c.FitsOn (Iic 0) w)
    (he : ∀ t ≤ 0, ∀ x ∈ s.c.out, s.l.raw w t x + p.delay.act w t x = 0)
    {B : ℝ} (hb : ∀ t ≤ 0, Phase.gauge 32 (w.pair t) (B * exp (s.α * t))) (n : ℕ) :
    p.Plays (advance (s.mark (n+1)) w) := by
  let T := Icc (s.mark (n+1)) (s.mark n)
  have hs : T ⊆ Iic 0 := fun _ ha => ha.2.trans (s.mark_le n)
  have hc' := hc.mono hs
  obtain ⟨M, hM⟩ := (show IsCompact T from isCompact_Icc).exists_bound_of_continuousOn
    (f := fun a => B * exp (s.α * a))
    ((continuous_const.mul (continuous_const.mul continuous_id').rexp).continuousOn)
  have h : s.l.Sol s.c 32 T (-p.delay.act w) w := by
    refine ⟨⟨_, le_max_left 0 M, hc'.of_le (by decide), fun a ha =>
      Phase.gauge_valid.mono (hb a (hs ha))
        (le_max_of_le_right ((le_abs_self _).trans (hM a ha)))⟩, hf.mono hs, hc', ?_⟩
    intro a ha x hx
    rw [s.ready.op_eq (Delay.window_Icc (s.stat.aligned _)) hc' ha]
    exact eq_neg_of_add_eq_zero_left (he a (hs ha) x hx)
  have hm : MapsTo (· + s.mark (n+1)) s.window T := by
    simpa only [zero_add, s.mark_succ] using Machine.shiftMaps 0 s.P (s.mark (n+1))
  rw [Plays, mark, Console.shift s.pos (p.periodic.int_mul _)]
  exact h.advance_period s.ready (s.stat.periodic.int_mul _) (s.stat.periodic_shop.int_mul _)
    hm (Delay.window_Icc Machine.aligned_zero)

theorem suppress [StateAPI] {t : Tone} (h : Stable s.factor (p.cycle t)) :
    Suppress s.l s.c s.α p.delay := by
  rintro w hc hf he ⟨B, hb⟩
  have plays := p.shift hc hf he hb
  have mem (n) : s.state.mem (w.pair (s.mark n)) := by
    rw [state, ← s.stat.end_state, ← s.mark_succ, ← pair_advance]
    exact (plays n).pair_mem s.right
  let x n := s.boardAt t _ (mem n)
  have hx (n) : (advance (s.mark n) w).pair 0 = (x n).val := by
    rw [pair_advance, zero_add]
    rfl
  have step (n) : p.cycle t (x (n+1)) = x n := by
    apply Bus.ext
    rw [← p.step (plays n) (hx _), pair_advance, s.mark_succ]
    rfl
  have hz := rewind h step s.mark_succ
    (fun n => Bus.bound (Phase.gauge_of_le (hb _ (s.mark_le n)) t.top))
  intro a ha
  obtain ⟨n, ha⟩ := s.mark_cover ha
  simp only [hz] at hx
  have e := p.silent (plays n) (hx (n+1)) ha
  change w (_ + _) = 0 at e
  rwa [sub_add_cancel] at e

end Patch

variable [StateAPI] [RunAPI] [RegAPI]

theorem result {t} (h : s.Works t) : s.Result := by
  obtain ⟨n, r, f, h⟩ := h
  let p : Patch s := ⟨n, r, f⟩
  refine ⟨p.delay, rfl, p.mem, fun i hi => ?_, p.suppress (t := t) h⟩
  exact ⟨dite_eq_right hi.not_gt, dite_eq_right hi.not_gt⟩

end Session

/-! # Realizability

## Switching on a mode

For the send criteria, we ask what can be attained in one slab
from zero initial data with a palette of forces. Take a free mode
and reproduce its terminal state using a transition force. We test
membership of this state in a subspace closed in low norm. Thus we
can replace the force by approximants (using `infill`), splitting up
the membership test: one criterion inside Ω and one outside.
Likewise for the shrinking sensor criterion, testing membership
in the stable subspace. These interior/exterior arguments boil down
to which points can possibly be reached and which force localizations
can have an enduring effect.
-/

namespace Session

variable (s : Session I) [RunAPI]
  {T : Set ℝ} {χ : ℝ → ℝ} {u f : Ground (I → ℝ)}

theorem op (hu : u.Class 2 s.window) {a} (ha : a ∈ s.window) (x) :
    s.l.op u a x = WaveChoice.actual.op s.l.lc u a x + s.l.delay.act u a x := by
  rw [s.ready.op_eq (Delay.window_Icc Machine.aligned_zero) hu ha,
    Machine.raw, s.board.post.bare.1, s.board.post.bare.2, He.Damp.op_off, add_zero]
  rfl

theorem switch (r : Rise s.P s.l.delay T χ)
    (h : s.l.Sol s.c 32 s.window 0 u) :
    s.kick (transition s.l.lc χ u) = u.pair s.P := by
  have hc := mask_class r.smooth h.smooth
  have hv : s.l.Sol s.c 32 s.window (transition s.l.lc χ u) (mask χ u) := by
    refine ⟨mask_wave isCompact_Icc r.smooth h.wave,
      mask_fits r.smooth h.class_one h.fits, hc, fun a ha x hx => ?_⟩
    have e := h.eqn a ha hx
    rw [s.op h.smooth ha] at e
    rw [s.op hc ha, r.compat _ h.class_one ha]
    change _ + χ a • s.l.delay.act u a x =
      _ - χ a • WaveChoice.actual.op s.l.lc u a x
    rw [eq_neg_of_add_eq_zero_left e, smul_neg, sub_neg_eq_add]
  rw [← s.end_kick hv (by rw [mask_pair r.start, zero_smul]), mask_pair r.stop, one_smul]

variable [RegAPI]

open MeasureTheory in
/-- Control the terminal state contribution in low norm by the force
size. We do not assume the contribution is itself high regularity here. -/
theorem dial : ∃ C, ∀ {f}, Profile 21 f →
    Phase.gauge 1 (s.kick f) (C * volumeLevel s.P f) := by
  have hc : s.l.Can s.c.erase 1 s.window := s.can.erase.of_le low.top
  obtain ⟨C, he⟩ := hc.estimate s.pos Machine.aligned_zero le_rfl
  refine ⟨C, fun {f} hf => ?_⟩
  have h := Console.force s.c s.pos (k := 20) (a := 20) (by norm_num) hf
  obtain ⟨hu, e⟩ := hc.ready.solve s.pos Machine.aligned_zero Shop.state_valid.zero_mem h
  have hg := he hu (by rw [e]; exact Phase.gauge_valid.zero) (by norm_num; exact h)
    (continuous_loud hf.cd.continuous).continuousOn (fun a _ => by
      rw [sub_self, sob_zero]
      refine torBall_of_integral (hf.per a) (continuous_slice hf.cd.continuous a)
        (Real.sqrt_nonneg _) ?_
      rw [← ((hf.per a).map (fun x => ‖x‖ ^ 2)).integral_closedBall 0]
      exact (Real.sq_sqrt (setIntegral_nonneg isCompact_cube.measurableSet
        (fun _ _ => sq_nonneg _))).ge)
  rw [zero_add, intervalIntegral.integral_of_le s.pos.le,
    ← integral_Icc_eq_integral_Ioc] at hg
  have hy := hg.pair _ s.right
  rw [← hu.class_one.trace_eq s.right] at hy
  exact hy

end Session

namespace Session

variable (s : Session I) [StateAPI]
  {N : Submodule ℝ (s.Bus low)}
  {T : Set ℝ} {χ : ℝ → ℝ} {t : Tone}

/-- Tests whose response lies in the desired submodule. -/
def bank (s : Session I) (N : Submodule ℝ (s.Bus low)) : Set (Ground (I → ℝ)) :=
  {g | Profile 100 g ∧ ∃ y ∈ N, s.kick g = y.val}

abbrev acceptsTests (s : Session I) (N : Submodule ℝ (s.Bus low)) (U) :=
  Tests s.P U (s.bank N)

theorem accepts {U} {G} (h : Tests s.P U G) (h' : G ⊆ s.bank N) :
    s.acceptsTests N U :=
  ⟨h.isOpen, fun _ hg => hg.1.cd.continuous, fun f hf hc hu ε he =>
    (h.approx f hf hc hu ε he).imp fun _ hg => ⟨h' hg.1, hg.2⟩⟩

theorem accepts_empty : s.acceptsTests N ∅ :=
  s.accepts Tests.empty (by
    rintro _ rfl
    exact ⟨Profile.zero, _, N.zero_mem, map_zero _⟩)

variable [RunAPI] [RegAPI]

theorem pass {f} {y : s.Bus low} (hc : IsClosed (N : Set (s.Bus low)))
    (hf : Profile 21 f) (he : s.kick f = y.val)
    {g g' : ℕ → Ground (I → ℝ)} (hg : ∀ n, g n ∈ s.bank N) (hg' : ∀ n, g' n ∈ s.bank N)
    (ht : Tendsto (fun n => volumeLevel s.P (f - (g n + g' n))) atTop (𝓝 0)) :
    y ∈ N := by
  choose x hx ex using fun n => (hg n).2
  choose x' hx' ex' using fun n => (hg' n).2
  obtain ⟨C, hd⟩ := s.dial
  suffices Tendsto (fun n => x n + x' n) atTop (𝓝 y) from
    hc.mem_of_tendsto this (.of_forall fun n => N.add_mem (hx n) (hx' n))
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have ht := ht.const_mul C
  rw [mul_zero] at ht
  refine squeeze_zero (fun _ => norm_nonneg _) (fun n => ?_) ht
  rw [norm_sub_rev]
  have h : (21 : ℕ∞) ≤ 100 := by exact_mod_cast (show (21:ℕ) ≤ 100 by decide)
  have h1 := (hg n).1.of_le h
  have h2 := (hg' n).1.of_le h
  have h3 : Profile 21 (f - (g n + g' n)) :=
    ⟨hf.cd.sub (h1.cd.add h2.cd), fun a => (hf.per a).sub ((h1.per a).add (h2.per a))⟩
  have hb := hd h3
  rw [map_sub, map_add, he, ex, ex'] at hb
  exact Bus.bound hb

/-- Exterior test criterion. Needed only on the slab interior
and where the underlying song can have an effect. -/
def Exterior (s : Session I) (N : Submodule ℝ (s.Bus low)) {t} (x : s.Bus t) : Prop :=
  ∀ f, Profile 100 f →
    (∀ z ∈ footprint f,
      z ∉ closure s.Ω ∧ ‖sp z‖ < 1/2 ∧ z 0 ∈ Ioo 0 s.P ∧
        ¬ ((s.song t x).uncurry =ᶠ[𝓝 z] 0)) →
    ∃ y ∈ N, s.kick f = y.val

theorem switch_mem (hc : IsClosed (N : Set (s.Bus low))) {x : s.Bus t}
    (hout : s.Exterior N x) (r : Rise s.P s.l.delay T χ)
    {U} (hi : s.acceptsTests N U) (hu : U ⊆ s.Ω)
    (hint : ∀ z ∈ s.Ω, z 0 ∈ T → ¬ ((s.song t x).uncurry =ᶠ[𝓝 z] 0) → z ∈ U) :
    (s.A t x).retune low ∈ N := by
  let f := transition s.l.lc χ (s.song t x)
  have hf : Profile 21 f := r.profile s.pos (k := 21)
    (s.board.profile.of_le (by exact_mod_cast (show (21:ℕ) ≤ 100 by decide)))
    (s.song_boot x) (fun a ha => s.song_per x a (Ioo_subset_Icc_self ha))
  have he : s.kick f = ((s.A t x).retune low).val :=
    (s.switch r (s.start_song x).1).trans (s.end_song x)
  let W := (closure s.Ω)ᶜ ∩ {z | ‖sp z‖ < 1/2} ∩ {z | f.uncurry z ≠ 0}
  have hW : IsOpen W :=
    (isClosed_closure.isOpen_compl.inter (isOpen_lt continuous_sp.norm continuous_const)).inter
      (isOpen_ne_fun hf.cd.continuous continuous_const)
  have htime {z} (h : f.uncurry z ≠ 0) : z 0 ∈ T :=
    not_not.mp (fun hz => h (congrFun (r.zero_outside hz) _))
  have heff {z} (h : f.uncurry z ≠ 0) : ¬ ((s.song t x).uncurry =ᶠ[𝓝 z] 0) :=
    mt transition_zero_of_zero h
  have ho : s.acceptsTests N W :=
    s.accepts (Tests.probes hW (fun _ hz => hz.1.2)) (by
      rintro g ⟨hg, hs⟩
      refine ⟨hg, hout g hg (fun z hz => ?_)⟩
      obtain ⟨⟨hz, hb⟩, hn⟩ := hs hz
      exact ⟨hz, hb, r.sub (htime hn), heff hn⟩)
  have hd : Disjoint U W :=
    disjoint_left.mpr fun _ hz hw => hw.1.1 (subset_closure (hu hz))
  obtain ⟨g, g', hg, hg', ht⟩ := infill hi ho hd s.board.null hf.cd.continuous (by
    intro z hz hb _ hn
    by_cases ha : z ∈ closure s.Ω
    · exact .inl (hint z (interior_subset (not_not.mp (fun h => hz ⟨ha, h⟩)))
        (htime hn) (heff hn))
    · exact .inr ⟨⟨ha, hb⟩, hn⟩)
  exact s.pass hc hf he hg hg' ht

/-- Apply in the second half (send criteria). -/
theorem switch_send (hc : IsClosed (N : Set (s.Bus low))) {x : s.Bus t}
    (hout : s.Exterior N x) (h : ∀ f, s.send low f ∈ N) :
    (s.A t x).retune low ∈ N := by
  let T := Ioo (s.P/2) s.P
  obtain ⟨_, hr⟩ := s.stat.basic
  obtain ⟨χ, r⟩ := rise_last s.board.span s.pos (fun hn => (hr.delay.schedule hn).2)
  have hi : Tests s.P (s.Ω ∩ {z | z 0 ∈ T}) s.S := by
    refine ⟨s.board.isOpen.inter (isOpen_Ioo.preimage (continuous_apply _)),
      fun f hf => (s.play.profile _ hf).cd.continuous, fun f hf hc hs ε he => ?_⟩
    obtain ⟨g, hg, h⟩ := s.play.dense f hf hc hs ε he
    exact ⟨g, hg, fun z hz => h z hz.1 hz.2⟩
  exact s.switch_mem hc hout r (s.accepts hi
    (fun f hf => ⟨s.play.profile _ hf, _, h ⟨f, hf⟩, rfl⟩))
    inter_subset_left (fun _ hz ht _ => ⟨hz, ht⟩)

end Session

namespace Session

variable (s : Session I) [RunAPI]

theorem iterate {i j : ℤ} (hij : i < j) {a b : ℝ} (ha : a = i * s.P) (hb : b = j * s.P)
    {w} (hw : s.l.Sol s.c 32 (Icc a b) 0 w) {x} (hx : w.pair a = x) :
    w.pair b = (s.A₀ ^ (j - i).toNat) x := by
  subst a b x
  have h := mul_lt_mul_of_pos_right (Int.cast_lt.mpr hij) s.pos
  have h20 := hw.of_le base_le
  have hm := h20.pair_mem (left_mem_Icc.mpr h.le)
  rw [s.stat.seam_state] at hm
  exact (s.ready.eq_cycle h (s.stat.aligned i) h20 rfl).trans (s.stat.cycle_many hm hij)

/-! ## Shrinking geometry

Smooth exterior probes have nilpotent response by `Dump`.
So we can test membership in any closed subspace containing the
stable subspace (also closed even at low tone). We do so twice:

* If all sensors read zero, our solution vanishes on Ω in the first half.
  Thus it can be switched on using exterior probes alone (up to
  approximation). Hence it is in the stable subspace. This is enough
  to approximate any sensor through the slow projection in dual norm
  at high tone, using compactness.
* Testing the sum of the stable subspace and the attainable outputs,
  we can reproduce terminals of free solutions by a rise in the second half.
  Hence we can attain any slow projection.
-/

variable [StateAPI] [RegAPI]

theorem dump_exterior (h : Dump s.l s.c s.P s.Ω)
    {N : Submodule ℝ (s.Bus low)} (hn : (s.proj low high).ker ≤ N)
    (x : s.Bus high) : s.Exterior N x := by
  intro f hf hs
  have ht (a) (ha : a ∉ Ioo 0 s.P) : f a = 0 := hf.quiet
    (fun z hz e => ha (e ▸ (hs z hz).2.2.1))
  have hsafe (a) : s.c.Safe a (f a) := by
    intro z hz
    rw [s.board.inner, h.inner] at hz
    exact hz.elim
  obtain ⟨n, h1, hk⟩ := h.kill f hf ht (disjoint_left.mpr fun z hz => (hs z hz).1)
  let y := s.boardAt low _ (s.kick_mem (s.force s.pos hf hsafe))
  refine ⟨y, hn ?_, rfl⟩
  have hp : s.P ≤ n * s.P :=
    le_mul_of_one_le_left s.pos.le (by exact_mod_cast h1.le)
  have hb := s.pos.trans_le hp
  obtain ⟨w, hw, hz⟩ : ∃ w, s.l.Sol s.c 32 (Icc 0 (n * s.P)) f w ∧ w.pair 0 = 0 :=
    ⟨_, s.can.solve hb Machine.aligned_zero base_le Shop.state_valid.zero_mem
      (s.force hb hf hsafe)⟩
  have hy : w.pair s.P = y.val :=
    s.end_kick (hw.mono (Icc_subset_Icc_right hp)) hz
  have htail : s.l.Sol s.c 32 (Icc s.P (n * s.P)) 0 w :=
    (hw.mono (Icc_subset_Icc_left s.pos.le)).congr_force fun a ha z _ =>
      congrFun (ht a (fun ht => ht.2.not_ge ha.1)) z
  have he := s.iterate (show (1:ℤ) < n by exact_mod_cast h1) (by simp) (by simp) htail hy
  exact s.kill (he.symm.trans (hk w hw hz)) high

theorem dump (h : Dump s.l s.c s.P s.Ω) : s.Works high := by
  let L := s.proj low high
  let P := s.proj high high
  refine (s.split high).shrink (s.send_smul high) (s.ideal ?_) ?_
  · intro x hx
    apply s.proj_cancel
    obtain ⟨χ, r⟩ := rise_first s.board.span s.pos h.count
    suffices (s.A high x).retune low ∈ L.ker from this
    refine s.switch_mem L.isClosed_ker (s.dump_exterior h le_rfl x)
      r s.accepts_empty (empty_subset _) (fun z hz ht hn => ?_)
    apply (hn _).elim
    filter_upwards [s.board.isOpen.mem_nhds hz,
      (continuous_apply 0).continuousAt (isOpen_Ioo.mem_nhds ht)] with z hz ht
    exact s.song_zero x hx z hz ht
  · intro y hy
    obtain ⟨x, -, rfl⟩ := s.predecessor hy
    rw [← hy]
    let N := Submodule.span ℝ (P '' range (s.send high))
    suffices (s.A high x).retune low ∈ N.comap L.toLinearMap from this
    refine s.switch_send (((s.split high).closed _).preimage L.continuous)
      (s.dump_exterior h ?_ x) (fun f => ?_)
    · intro z hz
      change L z ∈ N
      rw [show L z = 0 from hz]; exact N.zero_mem
    · show P (s.send high f) ∈ N
      exact Submodule.subset_span (mem_image_of_mem _ (mem_range_self f))

end Session

/-! ## Expanding geometry

Given slow data we can always prepend more slabs, so by `Clear` the
corresponding solution vanishes off the closure of Ω through the
chamber. Thus, using such solutions to reproduce terminal states,
we only need exterior probes *outside* the chamber, which have
zero effect. Hence we can attain (up to approximation in low tone)
any point in the slow subspace.

Sensor separation on the slow subspace also follows. This does
not require the switching argument: if all sensors read zero,
the solution vanishes throughout the chamber in the first half
and we conclude at initial time.
-/

namespace Session

variable (s : Session I) [StateAPI] [RunAPI] {x : s.Bus low}

/-- Slow data in the slab can be realized with arbitrarily many preceding periods. -/
theorem history (hx : x.val ∈ s.slow) {n : ℕ} (hn : 0 < n) :
    ∃ w, s.l.Sol s.c 32 (Icc (-(n * s.P)) s.P) 0 w ∧ EqOn w (s.song low x) s.window := by
  let i := -(n : ℤ)
  have hi : i < (0:ℤ) := neg_lt_zero.mpr (Int.natCast_pos.mpr hn)
  obtain ⟨y, hy, e⟩ := (s.cut.split.bij.iterate (0 - i).toNat).surjOn hx
  have hy : (s.c.state 32 (i * s.P)).mem y := by
    rw [s.stat.seam_state]
    exact s.cut.split.higher hy
  have ha : i * s.P < (0:ℝ) := mul_neg_of_neg_of_pos (by exact_mod_cast hi) s.pos
  obtain ⟨hw, e0⟩ := s.can.solve (ha.trans s.pos) (s.stat.aligned i)
    base_le hy Shop.force_valid.zero_mem
  have he := s.iterate hi rfl (by simp)
    (hw.mono (Icc_subset_Icc_right s.pos.le)) e0
  rw [Module.End.pow_apply] at he
  rw [show -(n * s.P) = i * s.P by simp [i]]
  exact ⟨_, hw, s.ready.eq_solve s.pos Machine.aligned_zero
    ((hw.of_le base_le).mono (Icc_subset_Icc_left ha.le)) (he.trans e)⟩

theorem off (h : Clear s.l s.c s.P s.Ω) (hx : x.val ∈ s.slow)
    {z : V 4} (ht : z 0 ∈ Ioo 0 s.P) (hz : sp z ∈ s.c.out)
    (hc : ‖sp z‖ ≤ 1/2) (ho : z ∉ closure s.Ω) :
    (s.song low x).uncurry z = 0 := by
  have hw := Ioo_subset_Icc_self ht
  by_cases hi : sp z ∈ s.c.inner 0
  · exact ((s.start_song x).1.fits _ hw).1.2 _ (by rwa [s.board.inner])
  have hs : sp z ∈ stage s.c :=
    ⟨⟨by rwa [cube, Metric.mem_closedBall, dist_zero_right], subset_closure hz⟩, hi⟩
  obtain ⟨n, hn, e⟩ := h z ht hs ho
  obtain ⟨w, h, he⟩ := s.history hx hn
  exact (congrFun (he hw) (sp z)).symm.trans (e w h)

theorem clear_exterior (h : Clear s.l s.c s.P s.Ω) (hx : x.val ∈ s.slow) (N) :
    s.Exterior N x := by
  intro f hf hs
  have hout := s.good.out.torOpen
  have hav {z} (hz : z ∈ footprint f) : sp z ∉ s.c.out := by
    intro ho
    obtain ⟨he, hb, ht, hn⟩ := hs z hz
    apply hn
    filter_upwards [isClosed_closure.isOpen_compl.mem_nhds he,
      continuous_sp.norm.continuousAt (gt_mem_nhds hb),
      (continuous_apply 0).continuousAt (isOpen_Ioo.mem_nhds ht),
      continuous_sp.continuousAt (hout.isOpen.mem_nhds ho)] with y he hb ht ho
    exact s.off h hx ht ho (le_of_lt hb) he
  have hz : s.l.Sol s.c 32 s.window f 0 := by
    refine Machine.Sol.zero.congr_force fun a _ y hy => Eq.symm ?_
    by_contra hn
    obtain ⟨n, he⟩ := footprint_touch hf.per hn
    apply hav he
    rw [sp_tx]
    exact (hout.shift ..).mpr hy
  exact ⟨_, N.zero_mem, (s.end_kick hz (pair_zero _)).symm.trans (pair_zero _)⟩

theorem left_zero (h : ∀ a ∈ Ioo 0 (s.P/2), EqOn (s.song low x a) 0 s.c.out) :
    x = 0 := by
  obtain ⟨hu, e⟩ := s.start_song x
  have hz (y) (hy : y ∈ s.c.out) :
      s.song low x 0 y = 0 ∧ (s.song low x).dt 0 y = 0 := by
    have hf : ∃ᶠ a in 𝓝[≠] 0, s.song low x a y = 0 := by
      refine Frequently.filter_mono (Eventually.frequently ?_) (nhdsGT_le_nhdsNE _)
      filter_upwards [Ioo_mem_nhdsGT (half_pos s.pos)] with a ha using h a ha hy
    have hd := hu.class_one.hasDerivAt s.left y
    exact ⟨tendsto_nhds_unique_of_frequently_eq
        (hd.continuousAt.mono_left nhdsWithin_le_nhds) tendsto_const_nhds hf,
      not_not.mp (fun hn => hf (hd.eventually_ne hn))⟩
  apply Bus.ext
  change x.val = 0
  rw [← Shop.cutPair_of_state x.mem, ← map_zero (s.c.cutPair (E := I → ℝ))]
  apply (StateAPI.cut_congr s.good (Shop.state_mem.mp x.mem20).2
    Phase.gauge_valid.zero_mem).mpr
  rw [← e]
  exact ⟨fun y hy => (hz y hy).1, fun y hy => (hz y hy).2⟩

variable [RegAPI]

theorem clear_zero (h : Clear s.l s.c s.P s.Ω) (hx : x.val ∈ s.slow)
    (hs : ∀ r, s.sense low r x = 0) : x = 0 := by
  have hi := Ioo_subset_Ioo (le_refl (0:ℝ)) (half_le_self s.pos.le)
  have hz (z : V 4) (ht : z 0 ∈ Ioo 0 (s.P/2)) (hz : sp z ∈ s.c.out)
      (hc : ‖sp z‖ ≤ 1/2) : (s.song low x).uncurry z = 0 := by
    by_cases ho : z ∈ closure s.Ω
    · have ht' : ∀ᶠ y in 𝓝 z, y 0 ∈ Ioo 0 (s.P/2) :=
        (continuous_apply 0).continuousAt (isOpen_Ioo.mem_nhds ht)
      exact tendsto_nhds_unique_of_frequently_eq ((s.song_boot x).at (hi ht)).continuousAt
        tendsto_const_nhds
        (((mem_closure_iff_frequently.mp ho).and_eventually ht').mono
          (fun y hy => s.song_zero x hs y hy.1 hy.2))
    exact s.off h hx (hi ht) hz hc ho
  refine s.left_zero (fun a ha y hy => ?_)
  obtain ⟨n, hn⟩ := exists_norm_add_grid_le y
  rw [← s.song_per x a (Ioo_subset_Icc_self (hi ha)) y n, ← uncurry_tx (s.song low x)]
  refine hz _ ha ?_ ?_
  · rw [sp_tx]; exact (s.good.out.torOpen.shift ..).mpr hy
  · rwa [sp_tx]

theorem clear (h : Clear s.l s.c s.P s.Ω) : s.Works low := by
  refine (s.split low).expand (s.send_smul low)
    (fun x hx => s.clear_zero h ((s.fix_iff _ _).mp hx)) ?_
  intro y hy
  obtain ⟨x, hx, rfl⟩ := s.predecessor hy
  exact s.switch_send (Submodule.isClosed_topologicalClosure _) (s.clear_exterior h hx _)
    (fun f => Submodule.le_topologicalClosure _ (Submodule.subset_span (mem_range_self f)))

end Session

/-! ## Collecting the tuning theorem -/

public theorem feedback [RunAPI] [StateAPI] [RegAPI] [StabilityAPI] [Green.Dichotomy] :
    FeedbackAPI where
  tune {I} _ _ {_ _ _ _ _ _ _} h hg hr hs := by
    obtain ⟨c⟩ := h.has_cut
    let s : Session I := ⟨_, _, _, _, _, _, _, h, hr, hs, c⟩
    change s.Result
    rcases hg with hd | hc
    · exact s.result (s.dump hd)
    · exact s.result (s.clear hc)

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] Stabilization.Branching.Ha.Feedback.feedback

end

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Ha.Feedback
