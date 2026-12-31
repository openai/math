module

public import OAI.LieTheory.Langlands.Ops
import OAI.NumberTheory.Langlands.CompactLieBasic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.ContDiff.Comp

/-!
# Smooth germs
-/

@[expose] public section

noncomputable section

open scoped ContDiff
open Filter Topology

namespace OAI.LieTheory.Langlands

open NumberTheory.Langlands

variable {G H : Type*} [Group G] [TopologicalSpace G] [Group H] [TopologicalSpace H]
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
variable {n m : WithTop ℕ∞}

open LieAlg

variable [IsMatrixLie G]
variable {g : G} {f k : G → E}

lemma map_nhds_coord (g : G) :
    Filter.map (fun X => g * exp X) (𝓝 0) = 𝓝 g := by
  rw [show (fun X => g * exp X) = (fun a => g * a) ∘ exp from rfl,
    ← Filter.map_map, map_nhds_exp, map_mul_left_nhds_one]

lemma tendsto_coord (g : G) : Tendsto (fun X => g * exp X) (𝓝 0) (𝓝 g) :=
  (map_nhds_coord g).le

lemma IsCAt.congr_of_eventuallyEq (h : IsCAt n f g) (he : k =ᶠ[𝓝 g] f) : IsCAt n k g :=
  ContDiffAt.congr_of_eventuallyEq h ((tendsto_coord g).eventually he)

/-- Smoothness at finite (or analytic) order persists to a neighborhood. -/
lemma IsCAt.eventually (h : IsCAt n f g) (hn : n ≠ ∞) :
    ∀ᶠ a in 𝓝 g, IsCAt n f a := by
  rw [← map_nhds_coord g, eventually_map]
  have hb : ContDiffAt ℝ n (fun z : LieAlg G × LieAlg G =>
      f (g * exp z.1 * exp z.2)) (0, 0) :=
    IsCAt.comp_plotAt (f := f) (by simpa only [exp_zero, mul_one])
      (((plotAt_coord g _).comp contDiffAt_fst).mul (plotAt_exp.comp contDiffAt_snd))
  filter_upwards [(tendsto_id.prodMk_nhds tendsto_const_nhds).eventually
    (hb.eventually hn)] with X hX
  exact hX.comp (0 : LieAlg G) (contDiffAt_const.prodMk contDiffAt_id)

lemma isCAt_log : IsCAt n log (1 : G) := by
  refine contDiffAt_id.congr_of_eventuallyEq ?_
  filter_upwards [eventually_log_exp (G := G)] with X hX
  rw [one_mul, hX, id_eq]

lemma PlotAt.eventually {p : E → G} {x : E} (h : PlotAt n p x) (hn : n ≠ ∞) :
    ∀ᶠ y in 𝓝 x, PlotAt n p y := by
  obtain ⟨u, _, hu, he⟩ := h.exists_rep
  filter_upwards [hu.eventually hn, eventually_eventually_nhds.mpr he] with y hu' he'
  exact ((plotAt_const _).mul (plotAt_exp.comp hu')).congr_of_eventuallyEq he'

lemma isC_zero : IsC 0 f ↔ Continuous f :=
  ⟨fun h => h.continuous,
   fun h _ => contDiff_zero.mpr (h.comp (continuous_const.mul continuous_exp))⟩

omit [IsMatrixLie G]
lemma isC_infty : IsC ∞ f ↔ ∀ i : ℕ, IsC i f := by
  simp only [IsC, contDiff_infty]
  exact forall_comm

lemma isCAt_infty : IsCAt ∞ f g ↔ ∀ i : ℕ, IsCAt i f g :=
  contDiffAt_infty

end OAI.LieTheory.Langlands
