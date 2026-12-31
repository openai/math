module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fredholm
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcFastAdditive
import Mathlib.Analysis.Convex.PartitionOfUnity
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.WaveSpectralFixedPoint
import Mathlib.Topology.EMetricSpace.Paracompact
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# Compact and Fredholm arguments in rendering

Two abstract steps in our version of [V] G4–G5: a Schauder fixed point
criterion adapted to convex mixtures (controls need not stay bounded); a
method of transferring controlled surjectivity between two Fredholm systems,
using equality of indices.
-/

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Render

set_option autoImplicit false

open Filter Function
open scoped Topology Accelerate FastAdditive

section
variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup H] [NormedSpace ℝ H]

/-- A rendering compact equation can have a very large control space. If from
each input in a ball in a weaker space we can choose controls mapping strictly into a
sufficiently small *strong* ball, Schauder applies. No a priori cost bound on
the chosen controls is needed. -/
theorem rendering_fixed {P : Type*} (ι : H →L[ℝ] E) (hι : IsCompactOperator ι)
    {δ : ℝ} (hδ : 0 < δ) (f : E → P → H)
    (hc : ∀ p, ContinuousOn (fun x => f x p) (Metric.closedBall 0 δ))
    (hv : ∀ x, ‖x‖ ≤ δ → Convex ℝ (Set.range (f x)))
    (hs : ∀ x, ‖x‖ ≤ δ → ∃ p, ‖f x p‖ < δ / (‖ι‖ + 1)) :
    ∃ x, ‖x‖ ≤ δ ∧ ∃ p, ‖f x p‖ ≤ δ ∧ ι (f x p) = x := by
  let B := Metric.closedBall (0 : E) δ
  let r := δ / (‖ι‖ + 1)
  let U := Metric.ball (0 : H) r
  have b {x : E} : x ∈ B ↔ ‖x‖ ≤ δ := mem_closedBall_zero_iff
  let s (x : B) := Set.range (f x) ∩ U
  have hvs (x) : Convex ℝ (s x) := (hv _ (b.mp x.2)).inter (convex_ball _ _)
  -- Local selections with constant control give a global selection
  -- by a partition of unity.
  obtain ⟨g, hg⟩ := exists_continuous_forall_mem_convex_of_local hvs fun x => by
    obtain ⟨p, hp⟩ := hs _ (b.mp x.2)
    have hU : U ∈ 𝓝 (f x p) := Metric.isOpen_ball.mem_nhds (mem_ball_zero_iff.mpr hp)
    exact ⟨_, (hc p).domRestrict.continuousAt hU, _, (hc p).domRestrict.continuousOn,
      fun y hy => ⟨⟨p, rfl⟩, hy⟩⟩
  -- Compose with compact inclusion (and extend arbitrarily for the API).
  let g' : E → E := Function.extend Subtype.val (fun x => ι (g x)) (fun _ => 0)
  have hg' (x : B) : g' x = ι (g x) := Subtype.val_injective.extend_apply ..
  have cg : ContinuousOn g' B :=
    continuousOn_iff_continuous_domRestrict.mpr ((ι.continuous.comp g.continuous).congr
      (fun x => (hg' x).symm))
  have im : g' '' B ⊆ ι '' U := by
    rintro _ ⟨x, hx, rfl⟩
    exact ⟨_, (hg ⟨x, hx⟩).2, (hg' _).symm⟩
  have maps : Set.MapsTo g' B B := by
    intro x hx
    obtain ⟨z, hz, he⟩ := im (Set.mem_image_of_mem g' hx)
    rw [← he, b]
    exact (ι.le_of_opNorm_le (le_add_of_nonneg_right zero_le_one) _).trans
      ((lt_div_iff₀' (by positivity)).mp (mem_ball_zero_iff.mp hz)).le
  obtain ⟨x, hx, h⟩ := schauder ⟨0, Metric.mem_closedBall_self hδ.le⟩ Metric.isClosed_closedBall
    (convex_closedBall _ _) maps cg
    ((hι.isCompact_closure_image_ball r).of_isClosed_subset isClosed_closure (closure_mono im))
  obtain ⟨p, hp⟩ := (hg ⟨x, hx⟩).1
  have ht : f x p ∈ U := hp.symm ▸ (hg ⟨x, hx⟩).2
  rw [mem_ball_zero_iff] at ht
  have hr : r ≤ δ := div_le_self hδ.le (le_add_of_nonneg_left (norm_nonneg _))
  exact ⟨x, b.mp hx, p, ht.le.trans hr, (congrArg ι hp).trans ((hg' _).symm.trans h)⟩

end

section
variable {E F E' F' P : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup E'] [NormedSpace ℝ E'] [NormedAddCommGroup F'] [NormedSpace ℝ F']
    [AddCommGroup P] [Module ℝ P]
    {A : E →L[ℝ] F} {A' : E' →L[ℝ] F'} {i : ℤ}

/-- The control columns B span the cokernel of A. -/
def Controls (A : E →L[ℝ] F) (B : P →ₗ[ℝ] F) : Prop :=
  (A.range.mkQ ∘ₗ B).range = ⊤

namespace Controls
variable {B : P →ₗ[ℝ] F} {B' : P →ₗ[ℝ] F'}

/-- A hitting criterion on the unit sphere. -/
theorem of_hits (hA : Fredholm A i)
    (hd : ∀ y, ‖y‖ = 1 → ∃ x p, ‖y - (A x - B p)‖ < 1 / 2) :
    Controls A B := by
  let : IsClosed (A.range : Set F) := hA.closed
  let := hA.finite_quot
  let D := A.range.mkQ ∘ₗ B
  let W := D.range.comap A.range.mkQ
  have hw : IsClosed (W : Set F) :=
    D.range.closed_of_finiteDimensional.preimage A.range.continuous_mkQ
  have hw' : ∀ y, y ∈ W := by
    by_contra! h
    obtain ⟨y, -, hy, hf⟩ := riesz_lemma_of_lt_one hw h (show (1 : ℝ) / 2 < 1 by norm_num)
    obtain ⟨x, p, hp⟩ := hd y hy
    refine (hf _ ?_).not_gt hp
    have h0 : A.range.mkQ (A x) = 0 := (Submodule.Quotient.mk_eq_zero _).mpr ⟨x, rfl⟩
    refine ⟨-p, ?_⟩
    rw [map_sub, h0, zero_sub, map_neg]; rfl
  apply top_unique
  intro y _
  obtain ⟨x, rfl⟩ := A.range.mkQ_surjective y
  exact hw' x

variable (h : Controls A B)
include h

private theorem cokernel :
    ∃ s : F ⧸ A.range →ₗ[ℝ] P, ∀ q, A.range.mkQ (B (s q)) = q :=
  let ⟨s, hs⟩ := (A.range.mkQ ∘ₗ B).exists_rightInverse_of_surjective h
  ⟨s, fun q => LinearMap.congr_fun hs q⟩

/-- Two Fredholm counts. Compare (uncontrolled) kernels by dimension.
Compare controlled equations *homogeneously*, for the same controls, with no
linearity requirement. Together this transfers controlled surjectivity (given equal index).

Proof: pick any linear section s from the cokernel of A to the control
space. By `hc`, `B' ∘ s` maps injectively into the cokernel of A'. But
by `hk` and index equality, this second cokernel can't have larger
dimension than the first. -/
theorem transfer (hA : Fredholm A i) (hA' : Fredholm A' i)
    (hk : Module.finrank ℝ A'.ker ≤ Module.finrank ℝ A.ker)
    (hc : ∀ x' p, A' x' = B' p → ∃ x, A x = B p) :
    ∀ y, ∃ x p, A' x - B' p = y := by
  obtain ⟨s, hs⟩ := h.cokernel
  let D := A'.range.mkQ ∘ₗ B' ∘ₗ s
  have hD : Injective D := by
    rw [injective_iff_map_eq_zero]
    intro q hq
    obtain ⟨x, hx⟩ := (Submodule.Quotient.mk_eq_zero A'.range).mp
      (show A'.range.mkQ (B' (s q)) = 0 from hq)
    rw [← hs q]
    exact (Submodule.Quotient.mk_eq_zero _).mpr (hc x (s q) hx)
  let := hA.finite_quot
  let := hA'.finite_quot
  have hS : Surjective D := by
    refine (LinearMap.injective_iff_surjective_of_finrank_eq_finrank ?_).mp hD
    have h2 := LinearMap.finrank_le_finrank_of_injective hD
    have h3 := hA.index
    have h4 := hA'.index
    omega
  intro y
  obtain ⟨q, hq⟩ := hS (-A'.range.mkQ y)
  have he : A'.range.mkQ (B' (s q) + y) = 0 := by
    rw [map_add]
    exact eq_neg_iff_add_eq_zero.mp hq
  obtain ⟨x, hx⟩ := (Submodule.Quotient.mk_eq_zero _).mp he
  exact ⟨x, s q, sub_eq_of_eq_add' hx⟩

/-- Apply control transfer, witnessing the kernel dimension comparison
by a linear graph. Here `he` compares controlled equations; for control zero
it ensures our graph G, projecting injectively to ker A, covers ker A'. -/
theorem transfer_graph (hA : Fredholm A i) (hA' : Fredholm A' i) (g : E → E' → Prop)
    (hz : g 0 0)
    (ha : ∀ a b c d, g a c → g b d → g (a+b) (c+d))
    (hs : ∀ a b (r : ℝ), g a b → g (r • a) (r • b))
    (hu : ∀ a b c, g a b → g a c → b = c)
    (he : ∀ b p, A' b = B' p → ∃ a, A a = B p ∧ (p = 0 → g a b)) (y : F') :
    ∃ x p, A' x - B' p = y := by
  let := hA.finite_ker
  let := hA'.finite_ker
  let G : Submodule ℝ (A.ker × A'.ker) := {
    carrier := {x | g x.1 x.2}
    zero_mem' := hz
    add_mem' := fun hx hy => ha _ _ _ _ hx hy
    smul_mem' := fun r _ hx => hs _ _ r hx }
  refine h.transfer hA hA' ?_ ?_ y
  · have h₁ : Function.Surjective ((LinearMap.snd ..).comp G.subtype) := by
      rintro ⟨b, hb⟩
      obtain ⟨a, e, hg⟩ := he b 0 (hb.trans (map_zero _).symm)
      exact ⟨⟨(⟨a, e.trans (map_zero _)⟩, ⟨b, hb⟩), hg rfl⟩, rfl⟩
    have h₂ : Function.Injective ((LinearMap.fst ..).comp G.subtype) := by
      rintro ⟨⟨a, b⟩, h⟩ ⟨⟨a', c⟩, h'⟩ (rfl : a = a')
      obtain rfl : b = c := Subtype.ext (hu a b c h h')
      rfl
    exact (LinearMap.finrank_le_finrank_of_surjective h₁).trans
      (LinearMap.finrank_le_finrank_of_injective h₂)
  · intro b p hp
    obtain ⟨a, e, _⟩ := he b p hp
    exact ⟨a, e⟩

/-- Right inverse modulo controls; no topology needed on controls. -/
theorem solve [CompleteSpace E] [CompleteSpace F] (hA : Fredholm A i) :
    ∃ M : F →L[ℝ] E, ∀ y, ∃ p, A (M y) - B p = y := by
  obtain ⟨s, hs⟩ := h.cokernel
  let : IsClosed (A.range : Set F) := hA.closed
  let := hA.finite_quot
  obtain ⟨V, hV, -⟩ := hA.parametrix
  let q : F →L[ℝ] _ := ⟨A.range.mkQ, A.range.continuous_mkQ⟩
  -- Project into the range along the (finite-dimensional) image of B ∘ s,
  -- then apply the parametrix.
  refine ⟨V.comp (1 - (B.comp s).toContinuousLinearMap.comp q),
    fun y => ⟨-s (q y), ?_⟩⟩
  have e : A.range.mkQ (y - B (s (q y))) = 0 := by
    rw [map_sub]
    exact sub_eq_zero.mpr (hs _).symm
  obtain ⟨x, hx⟩ := (Submodule.Quotient.mk_eq_zero A.range).mp e
  rw [map_neg, sub_neg_eq_add, ← eq_sub_iff_add_eq]
  change A (V (y - B (s (q y)))) = _
  rw [← hx]
  exact DFunLike.congr_fun hV x

end Controls
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Render
