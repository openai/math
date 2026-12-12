module

public import OAI.AlgebraicGeometry.ZilberPink.HodgeMetric.Slice
public import OAI.AlgebraicGeometry.ZilberPink.HodgeMetric.Evaluation

/-!
# Small linear disks in a chart
-/

@[expose] public section

noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.HodgeMetric

open Transport OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems Matrix
open scoped Matrix.Norms.Elementwise

variable {E : IntermediateField ℚ ℂ} [FiniteDimensional ℚ E]
variable {ι : Type} [Fintype ι]
variable {B : BoundaryPair E ι}
variable {n : Type} [DecidableEq n] [Fintype n]

open Metric _root_.Topology Filter

def tab (B : BoundaryPair E ι) (x : B.U.Mark) := charge B (xy B.open x)

lemma tab_cont : Continuous (tab B) :=
  let c : Continuous (xy B.open) := B.open.continuous_coord.comp B.U.loc.continuous
  have g (x : B.U.Mark) := (B.good_open _).mp (B.open.good_coord (B.U.loc x))
  ((continuous_const.add c.norm).add ((B.continuous_eval.comp c).norm.inv₀
    fun x => norm_ne_zero_iff.mpr (g x).1)).add
      (((continuous_apply none).comp c).norm.inv₀ fun x => norm_ne_zero_iff.mpr (g x).2)

lemma xy_local (P : Plain E ι) : IsLocalHomeomorph (xy P) :=
  P.isOpenEmbedding_coord.isLocalHomeomorph.comp P.H.covering.isLocalHomeomorph

def Span (B : BoundaryPair E ι) (K : ℝ) (y z : B.U.Mark) :=
  ∃ (a : Option ι → ℂ) (f : ℂ → B.U.Mark), ‖a‖ ≤ 1 ∧ f 0 = y ∧ f 1 = z ∧
    ∀ w ∈ ball 0 3, Slice B.open f w ∧ tab B (f w) ≤ K ∧
      ∀ i, HasDerivAt (fun u => xy B.open (f u) i) (a i) w

lemma span_nhds (x : B.U.Mark) :
    ∃ K, ∃ S ∈ 𝓝 x, ∀ y ∈ S, ∀ z ∈ S, Span B K y z := by
  obtain ⟨e,h,E⟩ := xy_local B.open x
  have m := e.map_source h
  obtain ⟨K,k⟩ := exists_gt (tab B (e.symm (e x)))
  obtain ⟨r,rp,small⟩ := Metric.mem_nhds_iff.mp <| inter_mem (e.open_target.mem_nhds m)
    ((tab_cont.continuousAt.comp (e.symm.continuousAt m)).eventually (gt_mem_nhds k))
  let d := min r 1 / 8
  refine ⟨K, _, inter_mem (e.open_source.mem_nhds h)
    ((e.continuousAt h) (ball_mem_nhds (e x) (by unfold d; positivity : 0 < d))), ?_⟩
  rintro y ⟨Y,hy⟩ z ⟨Z,hz⟩
  change dist (e y) (e x) < d at hy
  change dist (e z) (e x) < d at hz
  let a := e z - e y
  let L (w : ℂ) := e y + w • a
  have A : ‖a‖ < d+d :=
    lt_of_le_of_lt (by rw [← dist_eq_norm]; exact dist_triangle_right ..)
      (add_lt_add hz hy)
  dsimp only [d] at hy A
  have ok (w) (hw : w ∈ ball (0:ℂ) 3) := small (show L w ∈ _ from mem_ball.mpr <| by
    apply lt_of_le_of_lt (dist_triangle _ (e y) _)
    rw [show dist (L w) (e y) = ‖w‖ * ‖a‖ by simp [L,norm_smul]]
    have b := mul_le_mul_of_nonneg_right (mem_ball_zero_iff.mp hw).le (norm_nonneg a)
    linarith [min_le_left r (1:ℝ)])
  refine ⟨a,e.symm ∘ L, by linarith [min_le_right r (1:ℝ)],
    by simp [L,e.left_inv Y], by simp [L,a,e.left_inv Z], ?_⟩
  intro w hw
  have eq (i) : (fun u => xy B.open ((e.symm ∘ L) u) i) =ᶠ[𝓝 w] (fun u => e y i + u * a i) :=
    (isOpen_ball.eventually_mem hw).mono fun _ b => by dsimp; rw [E,e.right_inv (ok _ b).1]; rfl
  refine ⟨⟨(e.symm.continuousAt (ok w hw).1).comp (by unfold L; fun_prop),
    fun i => AnalyticAt.congr (by fun_prop) (eq i).symm⟩,le_of_lt (ok w hw).2,?_⟩
  intro i
  exact (show HasDerivAt (fun u => e y i + u * a i) (a i) w from by
    simpa using ((hasDerivAt_id' w).mul_const (a i)).const_add (e y i)).congr_of_eventuallyEq (eq i)

end OAI.AlgebraicGeometry.ZilberPink.HodgeMetric
