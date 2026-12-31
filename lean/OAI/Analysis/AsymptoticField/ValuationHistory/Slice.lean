module

public import OAI.Analysis.AsymptoticField.ValuationHistory.Definition
public import OAI.Analysis.AsymptoticField.DirectionalJets
import OAI.Analysis.AsymptoticField.JetScale

/-!
# Slice jets and histories

Test spatial jets of an NI family of histories by evaluating at arbitrary
hypertimes (`MCad.regularOn_of_slices`, `MCad.cjet_of_slices`).
More generally one can test by any family of CLMs which controls the norm.

Proof of `Slice.test_regularOn`. The domain has uniform thickness, and
all readings (via the testing CLMs) are regular with uniform jet bounds.
We show regularity of the original map as follows:

* Lift the first directional derivatives of the readings to NI maps:
  lift approximately by taking difference quotients, with uniform
  approximation thanks to quadratic remainders, then use closedness
  (completeness + NI stability).
* The lifts do give a full derivative: bundle them into a CLM, testing
  linearity, boundedness and differentiability all on readings
  (`Slice.Good.first`; works even when the domain is infinite-dimensional).
* Each first directional derivative now meets the same hypotheses,
  again with a uniform jet bound (`Slice.Good.step`). So by induction
  all directional words yield NI differentiable maps. This suffices by
  finite dimensionality of the domain.

Once regularity is known, any more delicate jet bound simply follows
from corresponding bounds for all the readings (`Slice.test_cjet`).
-/

open scoped OAI.Analysis.AsymptoticField.Hyperfinite OAI.Analysis.NormEstimates

namespace OAI.Analysis.AsymptoticField

@[expose] public noncomputable section

namespace ValuationHistory

open Set Metric Filter
open scoped Topology

namespace Slice

private theorem sop {X : Type} [PseudoMetricSpace X] {s : Set X} {r : ℝ}
    (hs : ∀ x ∈ s, ball x r ⊆ s) (hr : 0 < r) : IsOpen s :=
  Metric.isOpen_iff.mpr fun _ hx => ⟨_, hr, hs _ hx⟩

end Slice

variable [Scale]
variable {X Y Z : Type} {X₀ Y₀ Z₀ : ℕ → Type}
variable [Model X X₀] [Model Y Y₀] [Model Z Z₀]
variable [NormedAddCommGroup X] [NormedSpace 𝓡 X] [ModelVectorSpace X X₀]
variable [NormedAddCommGroup Y] [NormedSpace 𝓡 Y] [ModelVectorSpace Y Y₀]
variable [NormedAddCommGroup Z] [NormedSpace 𝓡 Z] [ModelVectorSpace Z Z₀]
variable {s : Set X} {R r C : ℝ} {f : X → Z} {ι : Type*} {L : ι → Z →L[𝓡] Y}

namespace Slice

-- Closedness: uniform approximation on readings suffices for NI lifting.
omit [NormedAddCommGroup X] [NormedSpace 𝓡 X] [ModelVectorSpace X X₀] in
private theorem ni_lift
    (hL : ∀ {z : Z} {a : ℝ}, (∀ i, ‖L i z‖ ≤ a) → ‖z‖ ≤ a)
    {g : ι → X → Y}
    (ha : ∀ ε > 0, ∃ f : X → Z, NearlyInternalOn f s ∧ ∀ x ∈ s, ∀ i, dist (L i (f x)) (g i x) ≤ ε) :
    ∃ f : X → Z, NearlyInternalOn f s ∧ ∀ x ∈ s, ∀ i, L i (f x) = g i x := by
  obtain ⟨a, _, apos, at0⟩ := exists_seq_strictAnti_tendsto (0 : ℝ)
  choose F hF he using fun n => ha (a n) (apos n)
  have hc : UniformCauchySeqOn F atTop s := by
    refine Metric.uniformCauchySeqOn_iff.mpr fun ε hε => ?_
    obtain ⟨n, hn⟩ := eventually_atTop.mp (at0.eventually (gt_mem_nhds (half_pos hε)))
    refine ⟨n, fun m hm l hl x hx => ?_⟩
    have : dist (F m x) (F l x) ≤ a m + a l := by
      rw [dist_eq_norm]
      apply hL
      intro i
      rw [map_sub, ← dist_eq_norm]
      exact (dist_triangle_right _ _ _).trans (add_le_add (he _ x hx i) (he _ x hx i))
    exact this.trans_lt ((add_lt_add (hn m hm) (hn l hl)).trans_eq (add_halves _))
  have : CompleteSpace Z := ModelVectorSpace.complete
  let f x := limUnder atTop fun n => F n x
  have ht : TendstoUniformlyOn F f atTop s :=
    hc.tendstoUniformlyOn_of_tendsto fun _ hx => (hc.cauchySeq hx).tendsto_limUnder
  refine ⟨f, niOn_of_tendstoUniformlyOn hF ht, fun x hx i => ?_⟩
  apply dist_le_zero.mp
  exact le_of_tendsto_of_tendsto' ((((L i).continuous.tendsto _).comp
    (ht.tendsto_at hx)).dist tendsto_const_nhds) at0 fun n => he n x hx i

/-- NI family with regularity and uniform jet bounds seen in observations via L. -/
structure Good (L : ι → Z →L[𝓡] Y) (s : Set X) (R C : ℝ) (f : X → Z) : Prop where
  ni : NearlyInternalOn f s
  reg i : RegularOn (fun x => L i (f x)) s
  jetNorm i : ∀ x ∈ s, JetBound (closedBall 0 R) (fun x => L i (f x)) x C

section
variable (hL : ∀ {z : Z} {a : ℝ}, (∀ i, ‖L i z‖ ≤ a) → ‖z‖ ≤ a)
variable (hs : ∀ x ∈ s, ball x r ⊆ s) (hr : 0 < r) (hR : 0 < R)

include hs hr hR in
omit [ModelVectorSpace Z Z₀] in
private theorem Good.err (h : Good L s R C f) {x v : X} (hx : x ∈ s) (hv : ‖v‖ < r) (i : ι) :
    ‖L i (f (x + v)) - L i (f x) -
      fderiv 𝓡 (fun y => L i (f y)) x v‖ ≤ (C / R / R) * ‖v‖ ^ 2 := by
  rw [← dirDerivWithin_univ]
  have seg (t) (ht : t ∈ uIcc (0 : 𝓡) 1) : x + t • v ∈ s := by
    apply hs x hx
    rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul]
    exact (mul_le_of_le_one_left (norm_nonneg _) (by simpa using dc_norm_step ht)).trans_lt hv
  exact (h.reg i).quadratic_one (sop hs hr) seg fun t ht =>
    (((h.jetNorm i _ (seg t ht)).dirDerivWithin_ball hR v).dirDerivWithin_ball hR v).norm.trans_eq
      (by ring)

include hs hr hR hL

private theorem Good.lift (h : Good L s R C f) (v : X) :
    ∃ g : X → Z, NearlyInternalOn g s ∧ ∀ x ∈ s, ∀ i,
      L i (g x) = fderiv 𝓡 (fun y => L i (f y)) x v := by
  refine ni_lift hL fun ε he => ?_
  have small (k : ℝ) {R} (hR : 0 < R) : ∀ᶠ t : 𝓡 in 𝓝[≠] 0, k * ‖t‖ < R :=
    eventually_nhdsWithin_of_eventually_nhds
      ((continuousAt_const.mul continuousAt_id.norm).eventually_lt continuousAt_const (by simpa))
  obtain ⟨t, ht, hv, he⟩ := (eventually_mem_nhdsWithin.and
    ((small ‖v‖ hr).and (small (C / R / R * ‖v‖ ^ 2) he))).exists
  change t ≠ 0 at ht
  rw [mul_comm, ← norm_smul] at hv
  refine ⟨fun x => t⁻¹ • (f (x + t • v) - f x), ?_, fun x hx i => ?_⟩
  · refine (NearlyInternalOn.const _).smul
      ((h.ni.comp (NearlyInternalOn.id.add (NearlyInternalOn.const _)) fun x hx =>
      hs x hx ?_).sub h.ni)
    simpa [mem_ball, dist_eq_norm]
  · rw [map_smul, map_sub, dist_eq_norm]
    apply le_of_mul_le_mul_left _ (norm_pos_iff.mpr ht)
    rw [← norm_smul, smul_sub, smul_inv_smul₀ ht, ← map_smul]
    refine (h.err hs hr hR hx hv i).trans ?_
    rw [norm_smul, mul_pow, mul_comm (‖t‖ ^ 2), ← mul_assoc, sq ‖t‖,
      ← mul_assoc, mul_comm]
    exact mul_le_mul_of_nonneg_left he.le (norm_nonneg _)

/-- First-order test outputs, including the quadratic remainder. -/
structure First (L : ι → Z →L[𝓡] Y) (r R C : ℝ) (f : X → Z) (x : X) : Prop where
  diff : DifferentiableAt 𝓡 f x
  read v i : L i (fderiv 𝓡 f x v) = fderiv 𝓡 (fun y => L i (f y)) x v
  bound v : ‖fderiv 𝓡 f x v‖ ≤ C / R * ‖v‖
  taylor {y} : ‖y - x‖ < r →
    ‖f y - f x - fderiv 𝓡 f x (y - x)‖ ≤ C / R / R * ‖y - x‖ ^ 2

/-- Differentiability and estimates, also with input not finite-dimensional. -/
theorem Good.first (h : Good L s R C f) {x} (hx : x ∈ s) : First L r R C f x := by
  choose g _ hg using h.lift hL hs hr hR
  have ext {a b : Z} (he : ∀ i, L i a = L i b) : a = b := by
    rw [← sub_eq_zero, ← norm_le_zero_iff]
    exact hL (by simp [he])
  let d : X →ₗ[𝓡] Z := {
    toFun := fun v => g v x
    map_add' := fun a b => ext (by simp [hg _ x hx])
    map_smul' := fun a b => ext (by simp [hg _ x hx])
  }
  have hb (v) : ‖d v‖ ≤ (C / R) * ‖v‖ := by
    apply hL
    intro i
    change ‖L i (g v x)‖ ≤ _
    rw [hg _ _ hx, ← dirDerivWithin_univ, mul_comm]
    exact ((h.jetNorm i x hx).dirDerivWithin_ball hR v).norm
  let D := d.mkContinuous _ hb
  have ht {y} (hy : ‖y - x‖ < r) : ‖f y - f x - D (y - x)‖ ≤ C / R / R * ‖y - x‖ ^ 2 := by
    apply hL
    intro i
    rw [map_sub, map_sub]
    change ‖_ - L i (g (y - x) x)‖ ≤ _
    rw [hg _ _ hx]
    simpa only [add_sub_cancel] using h.err hs hr hR hx hy i
  suffices hd : HasFDerivAt f D x by
    refine ⟨hd.differentiableAt, fun v i => ?_, fun v => ?_, fun hy => ?_⟩
    · rw [hd.fderiv]; exact hg v x hx i
    · rw [hd.fderiv]; exact hb v
    · rw [hd.fderiv]; exact ht hy
  rw [hasFDerivAt_iff_isLittleO]
  refine Asymptotics.IsBigO.trans_isLittleO (.of_bound (C / R / R) ?_)
    (Asymptotics.isLittleO_pow_sub_sub x one_lt_two)
  filter_upwards [ball_mem_nhds x hr] with y hy
  rw [mem_ball, dist_eq_norm] at hy
  simpa using ht hy

/-- The observations condition differentiates as well. -/
theorem Good.step (h : Good L s R C f) (v : X) :
    Good L s R (‖v‖ * (C / R)) (dirDerivWithin s v f) := by
  have op := sop hs hr
  have eq i {x} (hx : x ∈ s) :
      L i (dirDerivWithin s v f x) = fderiv 𝓡 (fun y => L i (f y)) x v := by
    rw [dirDerivWithin, fderivWithin_of_mem_nhds (op.mem_nhds hx)]
    exact (h.first hL hs hr hR hx).read v i
  refine ⟨?_, fun i => ((h.reg i).cd op.uniqueDiffOn v).congr fun x hx => ?_,
    fun i x hx => ((h.jetNorm i x hx).dirDerivWithin_ball hR v).congr ?_⟩
  · obtain ⟨g, ng, hg⟩ := h.lift hL hs hr hR v
    refine ng.congr fun x hx => ?_
    rw [← sub_eq_zero, ← norm_le_zero_iff]
    exact hL fun i => by rw [map_sub, eq i hx, hg x hx i, sub_self, norm_zero]
  · rw [eq i hx, dirDerivWithin, fderivWithin_of_mem_nhds (op.mem_nhds hx)]
  · filter_upwards [op.mem_nhds hx] with y hy
    rw [eq i hy, dirDerivWithin_univ]

private theorem Good.all (h : Good L s R C f) (vs : List X) :
    ∃ B, Good L s R B (cds s vs f) := by
  induction vs with
  | nil => exact ⟨C, h⟩
  | cons v vs ih =>
    obtain ⟨B, H⟩ := ih
    exact ⟨_, H.step hL hs hr hR v⟩

theorem test_regularOn [FiniteDimensional 𝓡 X] (hn : NearlyInternalOn f s)
    (hg : ∀ i, RegularOn (fun x => L i (f x)) s)
    (hj : ∀ i, ∀ x ∈ s, JetBound (closedBall 0 R) (fun x => L i (f x)) x C) :
    RegularOn f s := by
  refine (regularOn_iff_cds (sop hs hr).uniqueDiffOn).mpr fun vs => ?_
  obtain ⟨B, h⟩ := Good.all hL hs hr hR ⟨hn, hg, hj⟩ vs
  exact ⟨h.ni, fun x hx => (h.first hL hs hr hR hx).diff.differentiableWithinAt⟩

end

omit [ModelVectorSpace X X₀] [ModelVectorSpace Y Y₀] [ModelVectorSpace Z Z₀] in
theorem test_cjet (hL : ∀ {z : Z} {a : ℝ}, (∀ i, ‖L i z‖ ≤ a) → ‖z‖ ≤ a)
    {P : Set X} {x : X} (hf : RegularAt f x)
    (hj : ∀ i, JetBound P (fun x => L i (f x)) x C) : JetBound P f x C :=
  ⟨hf, fun vs hvs => hL fun i => by
    rw [← hf.cdr.cds_clm (L i)]
    exact (hj i).bound vs hvs⟩

end Slice

namespace MCad

variable [∀ i, NormedAddCommGroup (Y₀ i)] [∀ i, NormedSpace ℝ (Y₀ i)]
variable [ModelNorm Y Y₀]

omit [ModelVectorSpace Y Y₀]

/-- Test regularity with uniform jet bounds by time evaluations. -/
theorem regularOn_of_slices [FiniteDimensional 𝓡 X] {g : X → MCad Y}
    (hs : ∀ x ∈ s, ball x r ⊆ s) (hr : 0 < r) (hR : 0 < R) (hn : NearlyInternalOn g s)
    (hg : ∀ t, RegularOn (fun x => g x t) s)
    (hj : ∀ t, ∀ x ∈ s, JetBound (closedBall 0 R) (fun x => g x t) x C) :
    RegularOn g s :=
  Slice.test_regularOn (L := eval) (fun h => norm_le h) hs hr hR hn hg hj

omit [ModelVectorSpace X X₀] in
/-- Test jet bounds by time evaluations. -/
theorem cjet_of_slices {g : X → MCad Y}
    {P : Set X} {x : X} (hg : RegularAt g x)
    (hj : ∀ t, JetBound P (fun x => g x t) x C) : JetBound P g x C :=
  Slice.test_cjet (L := eval) (fun h => norm_le h) hg hj

end MCad

end ValuationHistory

end

end OAI.Analysis.AsymptoticField
