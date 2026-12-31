module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.PlaceBridge.Local
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Full
import OAI.NumberTheory.Langlands.LMS.Sequence
import OAI.NumberTheory.Langlands.AggregatePolish
import OAI.NumberTheory.Langlands.LMS.Paste
import OAI.NumberTheory.Langlands.SquareChain
import OAI.NumberTheory.Langlands.BTGaussian
public import OAI.NumberTheory.Langlands.GaussianDefs

/-! # Local state transport by uniform clipping -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands

open Filter _root_.MeasureTheory ProbabilityTheory
open scoped _root_.Topology

namespace LMS.Sections

variable {C : Ac} [Tensor C] [Rows C] {Ω : Type*}
    [MeasurableSpace Ω] [TopologicalSpace Ω]
    {S : LMS C} {μ : Measure Ω} [IsProbabilityMeasure μ]
    {L : Ω → LMS C}
    (s : S.Sections μ L) {A : Row C}

lemma dist_bound {x y : S A} {r : ℝ} (hr : 0 ≤ r)
    (h : ∀ i, dist (s.rep x i) (s.rep y i) ≤ r) : dist x y ≤ r := by
  apply le_of_sq_le_sq _ hr
  rw [← s.integral_dist_sq]
  calc
    _ ≤ ∫ _, r ^ 2 ∂μ := integral_mono (s.integrable_dist_sq x y)
      (integrable_const _) fun i => pow_le_pow_left₀ dist_nonneg (h i) _
    _ = _ := by simp

lemma uniform_finish [μ.IsOpenPosMeasure] [CompleteSpace (S A)]
    (x : ℕ → S A) (hx : ∀ n, s.Good (x n)) (δ : ℕ → ℝ) (hδ : Tendsto δ atTop (𝓝 0))
    (hn : ∀ n, 0 ≤ δ n)
    (he : ∀ m n i, dist (s.rep (x m) i) (s.rep (x n) i) ≤ δ m + δ n) :
    ∃ y, s.Good y ∧ ∀ n i, dist (s.rep y i) (s.rep (x n) i) ≤ δ n := by
  have hc : CauchySeq x := by
    rw [Metric.cauchySeq_iff]
    intro ε hε
    obtain ⟨n,h⟩ := eventually_atTop.mp (hδ.eventually (gt_mem_nhds (half_pos hε)))
    refine ⟨n,fun a ha b hb => ?_⟩
    calc
      _ ≤ δ a + δ b := s.dist_bound (add_nonneg (hn a) (hn b)) (he a b)
      _ < ε := (add_lt_add (h a ha) (h b hb)).trans_eq (add_halves ε)
  obtain ⟨y,hy⟩ := cauchySeq_tendsto_of_complete hc
  obtain ⟨f,hf,h⟩ := s.subseq_tendsto hy
  have h' n : ∀ᵐ i ∂μ, dist (s.rep y i) (s.rep (x n) i) ≤ δ n := by
    filter_upwards [h] with i hi
    nth_rw 1 [← zero_add (δ n)]
    exact le_of_tendsto_of_tendsto' (hi.dist tendsto_const_nhds)
      ((hδ.comp hf.tendsto_atTop).add_const (δ n)) fun m => he _ n i
  have hg : s.Good y := by
    apply s.complete
    intro ε hε
    obtain ⟨n,hn⟩ := (hδ.eventually (ge_mem_nhds hε)).exists
    exact ⟨_,hx n,(h' n).mono fun _ hi => hi.trans hn⟩
  exact ⟨y,hg,fun n i => closure_minimal (fun _ a => a)
    (isClosed_le (s.continuous_dist hg (hx n)) continuous_const) (Measure.dense_of_ae (h' n) i)⟩

end LMS.Sections

namespace ArithmeticIntersections.Arith

open Geometry.Langlands

variable [HaveSys]

lemma Place.grow_chop {S : Arith} [Full S] {B : Row S.B}
    {w : S.Place} (y : w.system B) {t : ℝ} (ht : 0 ≤ t) :
    ∃ X, (w.grow (-t) t B.bdl X).pt = chop 0 y t := by
  have h : chop 0 y t ∈ Set.Icc (w.scalarLat B.bdl (-t)).pt (w.scalarLat B.bdl t).pt := by
    rw [Lat.pt_scalarLat, Lat.pt_scalarLat]
    exact ⟨le_sup_right, chop_le _ _ ht⟩
  rw [← image_pt_Icc] at h
  obtain ⟨x,hx,he⟩ := h
  refine ⟨(w.proj (-t) t B.bdl.obj).push (x.part t), ?_⟩
  rw [grow_push_part _ _ _ _ x hx.2, min_eq_left (by linarith), sup_eq_left.mpr hx.1]
  exact he

variable {I : Type} {U : UFrame I} {R : I → Arith} {S : Arith}
    {p : Passage U R S}
    {v : ∀ i, (R i).Place} {w : S.Place}
    {A : ∀ i, Row (R i).B} {B : Row S.B}

/-- Eventual uniform control of chop radii, across all evaluations. -/
def Frost (U : UFrame I) (x : ∀ i, (v i).system (A i)) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ t, 0 ≤ t ∧
    ∀ᶠ i in U.f, ∀ e, dist ((v i).sections.rep (x i) e)
      ((v i).sections.rep (chop 0 (x i) t) e) ≤ ε

lemma frost_of_fixedLaw {x : ∀ i, (v i).system (A i)}
    {μ : Measure ℝ} (hx : ∀ i, (v i).sections.Good (x i))
    (hl : ∀ i e, displacement 0 ((v i).sections.rep (x i) e) = μ) :
    Frost U x := by
  have hf : MemLp id 2 μ := by
    obtain ⟨i⟩ := NeBot.nonempty U.f
    obtain ⟨e⟩ : Nonempty (v i).Eval := inferInstance
    rw [← hl i e]
    exact memLp_displacement _ _
  intro ε hε
  obtain ⟨t,ht,he⟩ := ((eventually_ge_atTop 0).and
    ((tendsto_excTail hf).eventually (ge_mem_nhds hε))).exists
  refine ⟨t,ht,Eventually.of_forall fun i e => ?_⟩
  rw [((v i).sections.good_zero _).rep_chop (hx i), (v i).sections.rep_zero_exact,
    dist_chop_eq_excTail _ _ ht, hl i e]
  exact he

lemma frost_of_gaussian {x : ∀ i, (v i).system (A i)} {M : ℝ}
    (hx : ∀ᶠ i in U.f, (v i).sections.Good (x i) ∧
      ∀ e, let z := (v i).sections.rep (x i) e
           dist z 0 ≤ M ∧ displacement 0 z = gaussianReal 0 (dist z 0 ^ 2).toNNReal) :
    Frost U x := by
  intro ε hε
  obtain ⟨t,ht,he⟩ := exists_uniform_excTail M hε
  refine ⟨t,ht,?_⟩
  filter_upwards [hx] with i hi
  intro e
  rw [((v i).sections.good_zero _).rep_chop hi.1, (v i).sections.rep_zero_exact,
    dist_chop_eq_excTail _ _ ht, (hi.2 e).2]
  exact he _ dist_nonneg (hi.2 e).1

namespace PlaceBridge
open Place

variable [∀ i, Full (R i)] (br : PlaceBridge p v w) (q : RowBridge p A B)

/-- If sampled distances converge, uniformly clipped states admit limits. -/
theorem place_from_frost
    (samples : ∀ e, Nonempty (br.Sample e))
    (distances : ∀ {e} (s : br.Sample e) {x y z t},
      s.Reaches q x y → s.Reaches q z t →
      Tendsto (fun j => dist (x j) (z j)) s.V.f (𝓝 (dist y t)))
    {x : ∀ i, (v i).system (A i)} (hx : Frost U x) :
    ∃ y, w.sections.Good y ∧ br.Placed q x y := by
  obtain ⟨δ,_,hδ,hd⟩ := exists_seq_strictAnti_tendsto (0 : ℝ)
  choose t ht hx' using fun n => hx _ (hδ n)
  choose X hX using fun n i => grow_chop (x i) (ht n)
  let xx := fun n i => (v i).grow (-t n) (t n) (A i).bdl (X n i)
  let yy := fun n => w.grow (-t n) (t n) B.bdl (br.win q _ _ (X n))
  have ht' n : -t n ≤ t n := by linarith [ht n]
  have hx2 n : ∀ᶠ i in U.f, ∀ e, dist ((v i).sections.rep (x i) e)
      (e.pt (xx n i)) ≤ δ n := by
    filter_upwards [hx' n] with i hi
    simpa only [xx, ← Lat.rep_pt, hX] using hi
  have he m n e : dist (w.sections.rep (yy m).pt e) (w.sections.rep (yy n).pt e)
      ≤ δ m + δ n := by
    obtain ⟨s⟩ := samples e
    rw [Lat.rep_pt, Lat.rep_pt]
    refine le_of_tendsto (distances s (s.reaches_grow q (ht' m) (X m))
      (s.reaches_grow q (ht' n) (X n))) ?_
    filter_upwards [s.proj.eventually ((hx2 m).and (hx2 n))] with j hj
    exact (dist_triangle _ _ _).trans
      (add_le_add ((dist_comm _ _).trans_le (hj.1 j.2)) (hj.2 j.2))
  obtain ⟨y,hg,hy⟩ := w.sections.uniform_finish _ (fun n => (yy n).good_pt) _ hd
    (fun n => (hδ n).le) he
  refine ⟨y,hg,⟨?_,?_⟩⟩
  · intro ε hε
    obtain ⟨n,hn⟩ := (hd.eventually (gt_mem_nhds hε)).exists
    refine ⟨_,_,X n,ht' n,?_,(w.sections.dist_bound (hδ n).le (hy n)).trans_lt hn⟩
    filter_upwards [hx' n] with i hi
    rw [hX]
    exact ((v i).sections.dist_bound (hδ n).le hi).trans_lt hn
  · intro e s ε hε
    obtain ⟨n,hn⟩ := (hd.eventually (gt_mem_nhds hε)).exists
    refine ⟨_,_,X n,ht' n,?_,?_⟩
    · filter_upwards [s.proj.eventually (hx2 n)] with j hj
      exact (hj j.2).trans_lt hn
    · rw [← Lat.rep_pt]
      exact (hy n e).trans_lt hn

end PlaceBridge
end ArithmeticIntersections.Arith
end OAI.NumberTheory.Langlands
