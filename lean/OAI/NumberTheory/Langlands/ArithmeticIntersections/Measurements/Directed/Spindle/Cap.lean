module
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bridge.BridgeScore
public import OAI.Probability.Langlands.Aqua.Flood
import Mathlib.Topology.Algebra.Module.Cardinality
import OAI.NumberTheory.Langlands.ScoreTensorGrid


/-! Scores with bounded representatives; convergence of calls. -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.Spindle
open Arith Filter
open scoped Ac _root_.Topology

variable {I : Type} {U : UFrame I} {R : I → Arith} {S : Arith}
  [∀ i, Coherent (R i)] [Coherent S]
  {p : Passage U R S} {A : ∀ i, (R i).Bundle} {X : S.Bundle}
  {B : ∀ i, (R i).Bundle} {Y : S.Bundle}

structure Cap (b : Bridge p A X) (f : ∀ i, Score (A i).Cut)
    (F : Score X.Cut) : Prop where
  score : b.HasScore f F
  rim : ∃ a d, ∀ᶠ i in U.f, (f i).InRange a d

namespace Cap

open CategoryTheory.Langlands Probability.Langlands

variable {b : Bridge p A X} {f : ∀ i, Score (A i).Cut} {F : Score X.Cut}
variable {d : Bridge p B Y} {g : ∀ i, Score (B i).Cut} {G : Score Y.Cut}

private theorem fence (b : Bridge p A X) (t : ℝ) :
    b.HasScore (fun _ => .constant t) (.constant t) := by
  refine dense_iff_closure_eq.mpr ?_
  convert closure_univ (X := ℝ)
  ext s
  simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true, Score.ge_constant]
  by_cases h : s ≤ t
  · simp only [ite_eq_left h]; exact b.Cut_top
  · simp only [ite_eq_right h]; exact b.Cut_bot

theorem limit (hf : Cap b f F) {a c : ℝ} (h : ∀ᶠ i in U.f, (f i).InRange a c) :
    F.InRange a c :=
  ⟨(fence b a).le hf.score (h.mono fun _ e => e.1),
    hf.score.le (fence b c) (h.mono fun _ e => e.2)⟩

theorem bounded (hf : Cap b f F) : F.Bounded := by
  obtain ⟨a, c, h⟩ := hf.rim
  exact ⟨a, c, hf.limit h⟩

theorem zero (b : Bridge p A X) : Cap b (fun _ => 0) 0 :=
  ⟨b.hasScore_zero, 0, 0, .of_forall fun _ => ⟨le_rfl, le_rfl⟩⟩

theorem scale (hf : Cap b f F) (t : ℝ) :
    Cap b (fun i => (f i).scale t) (F.scale t) := by
  obtain ⟨a, c, h⟩ := hf.rim
  refine ⟨hf.score.scale tendsto_const_nhds, max t 0 * a, max t 0 * c,
    h.mono fun i e => ?_⟩
  rw [(Score.realizes (f i)).inRange_iff] at e
  rw [((Score.realizes (f i)).scale_max t).inRange_iff]
  exact e.mono fun x h => ⟨mul_le_mul_of_nonneg_left h.1 (le_max_right _ _),
    mul_le_mul_of_nonneg_left h.2 (le_max_right _ _)⟩

theorem tensor (hf : Cap b f F) (hg : Cap d g G) :
    Cap (b.tensor d) (fun i => (f i).tensor (g i)) (F.tensor G) := by
  obtain ⟨a, c, h⟩ := hf.rim
  obtain ⟨u, v, k⟩ := hg.rim
  exact ⟨hf.score.tensor hg.score, a+u, c+v, (h.and k).mono fun i e => e.1.tensor _ e.2⟩

theorem tendsto_call [SingAPI S.G] [∀ i, SingAPI (R i).G]
    {r : ∀ i, Mor (A i).gen (B i).gen} {s : Mor X.gen Y.gen}
    (hf : Cap b f F) (hg : Cap d g G) (h : b.GenMor d r s) (t : ℝ) :
    Tendsto (fun i => singCall (f i) (g i) (r i) t) U.f (𝓝 (singCall F G s t)) := by
  obtain ⟨a, c, k⟩ := hf.rim
  obtain ⟨u, v, l⟩ := hg.rim
  refine Aqua.flood_limit F G s t f g r (hf.limit k) (hg.limit l) k l ?_
  have ct : Set.Countable {x | G.gt (x - t) ≠ G.ge (x - t)} :=
    G.countable_gt_ne_ge.preimage (by intro x y e; exact sub_left_inj.mp e)
  refine ((F.countable_gt_ne_ge.union ct).dense_compl ℝ).mono ?_
  intro x hx
  simp only [Set.mem_compl_iff, Set.mem_union, Set.mem_ofPred_eq, not_or, not_not] at hx
  have cut := hg.score.at_level hx.2
  exact ⟨((h.push (hf.score.at_level hx.1)).sup cut).tendsto_rk, cut.tendsto_rk⟩

end Cap

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.Spindle
