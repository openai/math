module

public import OAI.LieTheory.Langlands.Local
public import OAI.LieTheory.Langlands.Deriv
import OAI.NumberTheory.Langlands.CompactLieBasic
import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension
import Mathlib.Analysis.Calculus.ContDiff.Comp

/-!
# Smoothness criterion via left derivatives

In particular `smooth_of_family`: a tower of functions on a Lie group
realizing successive left derivatives implies smoothness.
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

/-- Derivative of a plot in the left-invariant trivialization. -/
def plotD (p : E → G) (x : E) : E →L[ℝ] LieAlg G :=
  fderiv ℝ (fun y => log ((p x)⁻¹ * p y)) x

variable [IsMatrixLie G]
variable {p : E → G} {f : G → F} {x : E}

lemma PlotAt.plotD (hp : PlotAt n p x) (hmn : m + 1 ≤ n) :
    ContDiffAt ℝ m (Langlands.plotD p) x := by
  refine ContDiffAt.fderiv (f := fun x y => log ((p x)⁻¹ * p y))
    ?_ contDiffAt_id hmn
  exact IsCAt.comp_plotAt (f := log)
    (by simpa only [id_eq, inv_mul_cancel] using (isCAt_log (n := n) (G := G)))
    ((hp.comp contDiffAt_fst).inv.mul (hp.comp contDiffAt_snd))

lemma PlotAt.hasFDerivAt_comp (hp : PlotAt n p x) (hn : n ≠ 0)
    {L : LieAlg G →L[ℝ] F} (hf : HasFDerivAt (fun X => f (p x * exp X)) L 0) :
    HasFDerivAt (fun y => f (p y)) (L.comp (Langlands.plotD p x)) x := by
  have h : HasFDerivAt (fun X => f (p x * exp X)) L (log ((p x)⁻¹ * p x)) := by
    rwa [inv_mul_cancel, log_one]
  refine (h.comp x (hp.2.differentiableAt hn).hasFDerivAt).congr_of_eventuallyEq ?_
  have ht : Tendsto (fun y => (p x)⁻¹ * p y) (𝓝 x) (𝓝 1) := by
    simpa only [ContinuousAt, inv_mul_cancel] using hp.1.const_mul (p x)⁻¹
  filter_upwards [ht.eventually eventually_exp_log] with y hy
  rw [Function.comp_apply, hy, mul_inv_cancel_left]

lemma isCAt_succ {n : ℕ} {g : G} {L : G → LieAlg G →L[ℝ] F} (hL : IsCAt n L g)
    (h : ∀ᶠ a in 𝓝 g, HasFDerivAt (fun X => f (a * exp X)) (L a) 0) :
    IsCAt (n + 1) f g := by
  let p X := g * exp X
  have hp (X) : PlotAt ω p X := plotAt_coord ..
  refine contDiffAt_succ_iff_hasFDerivAt.mpr ⟨fun X => (L (p X)).comp (plotD p X), ?_, ?_⟩
  · exact ⟨_, (tendsto_coord g).eventually h, fun X hX =>
      (hp X).hasFDerivAt_comp (by simp) hX⟩
  · exact ContDiffAt.clm_comp hL ((hp 0).plotD le_top)

lemma isC_succ {n : ℕ} {L : G → LieAlg G →L[ℝ] F} (hL : IsC n L)
    (h : ∀ g, HasFDerivAt (fun X => f (g * exp X)) (L g) 0) :
    IsC (n + 1) f :=
  isC_iff_isCAt.mpr fun g => isCAt_succ (hL.isCAt g) (Eventually.of_forall h)

omit [IsMatrixLie G] in
lemma isC_clm_apply [FiniteDimensional ℝ E] {L : G → E →L[ℝ] F} :
    IsC n L ↔ ∀ x, IsC n (fun g => L g x) := by
  simp only [IsC, contDiff_clm_apply_iff]
  exact forall_comm

lemma smooth_of_family (f : List (LieAlg G) → G → F)
    (h : ∀ xs g, ∃ L : LieAlg G →L[ℝ] F, HasFDerivAt (fun X => f xs (g * exp X)) L 0 ∧
      ∀ X, L X = f (X :: xs) g) :
    Smooth (f []) := by
  choose L hd he using h
  suffices ∀ i : ℕ, ∀ xs, IsC i (f xs) from isC_infty.mpr fun i => this i []
  intro i
  induction i with
  | zero =>
    intro xs
    rw [Nat.cast_zero, isC_zero]
    refine continuous_iff_continuousAt.mpr fun g => ?_
    rw [ContinuousAt, ← map_nhds_coord g, tendsto_map'_iff]
    simpa only [ContinuousAt, exp_zero, mul_one, Function.comp_def] using (hd xs g).continuousAt
  | succ i ih =>
    intro xs
    rw [Nat.cast_succ]
    refine isC_succ (isC_clm_apply.mpr fun X => ?_) (hd xs)
    simp only [he]
    exact ih _

end OAI.LieTheory.Langlands
