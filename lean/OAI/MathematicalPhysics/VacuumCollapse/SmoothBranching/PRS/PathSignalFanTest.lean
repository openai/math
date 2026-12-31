module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Shard.API
public import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension

/-!
# Smooth test operations

For kernel testing in PRS III.D. Includes induction via partitions of unity,
and volume identities for `tx`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS

set_option autoImplicit false

public section

noncomputable section

section
namespace Shard.Test

open Filter Set
open scoped ContDiff Topology

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
variable {S T : Set E} {f g : E → F}

lemma mono (h : Test S f) (hST : S ⊆ T) : Test T f :=
  ⟨h.cd, h.compact, h.supp.trans hST⟩

lemma univ (h : Test S f) : Test Set.univ f := h.mono (subset_univ _)

lemma inter (h : Test S f) (e : tsupport f ⊆ T) : Test (S ∩ T) f :=
  ⟨h.cd, h.compact, subset_inter h.supp e⟩

lemma zero : Test S (0 : E → F) :=
  ⟨contDiff_const, .zero, by rw [tsupport_zero]; exact empty_subset _⟩

lemma add (hf : Test S f) (hg : Test S g) : Test S (f + g) :=
  ⟨hf.cd.add hg.cd, hf.compact.add hg.compact,
    (tsupport_add f g).trans (union_subset hf.supp hg.supp)⟩

lemma sub (hf : Test S f) (hg : Test S g) : Test S (f - g) :=
  ⟨hf.cd.sub hg.cd, hf.compact.sub hg.compact,
    (tsupport_sub f g).trans (union_subset hf.supp hg.supp)⟩

lemma smul_left' (hf : Test S f) {a : E → ℝ}
    (ha : ∀ x ∈ tsupport f, ContDiffAt ℝ ∞ a x) : Test S (a • f) := by
  refine ⟨contDiff_iff_contDiffAt.mpr fun x => ?_, hf.compact.smul_left,
    (tsupport_smul_subset_right a f).trans hf.supp⟩
  by_cases hx : x ∈ tsupport f
  · exact (ha x hx).smul hf.cd.contDiffAt
  · refine contDiffAt_const (c := 0) |>.congr_of_eventuallyEq ?_
    filter_upwards [notMem_tsupport_iff_eventuallyEq.mp hx] with y hy
    change a y • f y = 0
    rw [hy, Pi.zero_apply, smul_zero]

lemma smul_left (hf : Test S f) {a : E → ℝ} (ha : ContDiff ℝ ∞ a) :
    Test S (a • f) :=
  hf.smul_left' fun _ _ => ha.contDiffAt

lemma empty (hf : Test S f) (h : S ⊆ ∅) : f = 0 :=
  funext fun _ => of_not_not fun he => h (hf.supp (subset_tsupport f he))

variable [FiniteDimensional ℝ E]

/-- To prove an additive property of tests, it suffices to prove it locally.
No openness required for `S`. -/
lemma induction (hf : Test S f) (P : (E → F) → Prop)
    (h0 : P 0)
    (ha : ∀ f g, Test S f → Test S g → P f → P g → P (f + g))
    (hl : ∀ x ∈ S, ∃ U ∈ 𝓝 x, ∀ f, Test (S ∩ U) f → P f) :
    P f := by
  -- Increase coverage: if P true on tests in T \ D, then true on tests in T.
  let covered (T : Set E) := ∀ f, Test T f → P f
  have mono' {R T} (h : R ⊆ T) (hc : covered T) : covered R :=
    fun g hg => hc g (hg.mono h)
  have step : ∀ T, T ⊆ S → covered (T \ tsupport f) → covered T := by
    refine IsCompact.induction_on hf.compact ?_ ?_ ?_ ?_
    · intro T _
      rw [sdiff_empty]; exact id
    · intro D R hDR ih T hT hc
      exact ih T hT (mono' (sdiff_subset_sdiff_right hDR) hc)
    · intro D R hD hR T hT hc
      rw [← sdiff_sdiff] at hc
      exact hD T hT (hR _ (sdiff_subset.trans hT) hc)
    · intro x hx
      obtain ⟨U, hU, cover⟩ := hl x (hf.supp hx)
      obtain ⟨r, hr, hsub⟩ := Metric.nhds_basis_closedBall.mem_iff.mp hU
      let b : ContDiffBump x := ⟨r / 2, r, half_pos hr, half_lt_self hr⟩
      refine ⟨Metric.ball x b.rIn,
        mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds x b.rIn_pos), ?_⟩
      intro T hT hc g hg
      -- Split off a test around x to leave one supported away from x.
      let k := (b : E → ℝ) • g
      have hk : Test T k := hg.smul_left b.contDiff
      have hs : tsupport k ⊆ U :=
        (tsupport_smul_subset_left b g).trans (by rw [b.tsupport_eq]; exact hsub)
      rw [← sub_add_cancel g k]
      refine ha _ _ ((hg.sub hk).mono hT) (hk.mono hT)
        (hc _ ((hg.sub hk).inter ?_)) (cover k ((hk.mono hT).inter hs))
      intro y hy he
      suffices y ∉ tsupport (g - k) from this hy
      apply notMem_tsupport_iff_eventuallyEq.mpr
      filter_upwards [b.eventuallyEq_one_of_mem_ball he] with z hz
      change g z - b z • g z = 0
      rw [hz, Pi.one_apply, one_smul, sub_self]
  refine step (tsupport f) hf.supp ?_ f ⟨hf.cd, hf.compact, Subset.rfl⟩
  rw [Set.sdiff_self]
  intro g hg
  rw [hg.empty Subset.rfl]
  exact h0

end Shard.Test
end

/-! ## Spacetime volume -/

open MeasureTheory

lemma tx_volume_symm (n : ℕ) : MeasurePreserving (txCLE n).symm := by
  have e : ((txCLE n).symm : V (n + 1) → ℝ × V n) =
      MeasurableEquiv.piFinSuccAbove (fun _ => ℝ) 0 := by
    ext x i
    · rfl
    · change x i.succ = x ((0 : Fin (n + 1)).succAbove i)
      rw [Fin.succAbove_zero]
  rw [e]
  exact volume_preserving_piFinSuccAbove _ _

lemma tx_volume (n : ℕ) : MeasurePreserving (txCLE n) :=
  MeasurePreserving.symm
    (txCLE n).symm.toHomeomorph.toMeasurableEquiv (tx_volume_symm n)

variable {n : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

lemma integral_tx (f : V (n + 1) → E) :
    (∫ x, f x) = ∫ p : ℝ × V n, f (tx p.1 p.2) :=
  ((tx_volume n).integral_comp (txCLE n).toHomeomorph.measurableEmbedding f).symm

lemma integral_tx_left {f : V (n + 1) → E} (hf : Integrable f) :
    (∫ x, f x) = ∫ t, ∫ x, f (tx t x) :=
  (integral_tx f).trans (integral_prod _ ((tx_volume n).integrable_comp_of_integrable hf))

lemma integral_tx_right {f : V (n + 1) → E} (hf : Integrable f) :
    (∫ x, f x) = ∫ x, ∫ t, f (tx t x) :=
  (integral_tx f).trans (integral_prod_symm _ ((tx_volume n).integrable_comp_of_integrable hf))

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS
