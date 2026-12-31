module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Fragments
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Frame.FrameUnits
import OAI.NumberTheory.Langlands.Score2.CharContinuous
import OAI.NumberTheory.Langlands.ScoreComplete

/-!
# Extension by continuity
-/

public section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Pieces

open Filter ProbabilityTheory MeasureTheory
open scoped NNRat _root_.Topology

variable {I : Type} {c : Clock I} {K : Ac} [Tensor K] [Abel K] [Measured K]
  [LengthComplete K] [TensorMeasured K]
  {F : Frame c K}
  {X Y : PureWire c}
  (p : Pieces F) (h : F.Valid)

/-- Approached by fragments up to the whole duration. -/
@[expose] def Whole (x : F.Flag X) : Prop :=
  ∃ (s : ℕ → ℚ≥0) (f : ℕ → F.Flag X), (∀ n, p.Fragment (s n) (f n)) ∧
    Tendsto (fun n => (c.binary (s n)).duration) atTop (𝓝 X.duration) ∧
    Tendsto f atTop (𝓝 x)

include h

theorem exists_near (X : PureWire c) {r : ℝ} (hr : r < X.duration) :
    ∃ s, ∃ x : F.Flag X, p.Fragment s x ∧ r < (c.binary s).duration := by
  rcases lt_or_ge r 0 with hr|hr'
  · exact ⟨0, 0, p.fragment_zero h X, hr.trans_le (c.binary 0).duration_nonneg⟩
  obtain ⟨s, lo, hi⟩ := duration_dense c hr' hr
  obtain ⟨Y, e⟩ := PureWire.exists_complement hi (by simp)
  obtain ⟨i⟩ := h.exists_iso e
  exact ⟨s, _, ⟨_, i, rfl⟩, lo⟩

theorem exists_whole (X : PureWire c) : ∃ x : F.Flag X, p.Whole x := by
  obtain ⟨r, -, lo, hr⟩ := exists_seq_strictMono_tendsto X.duration
  choose s f hf hlow using fun n => p.exists_near h X (lo n)
  have ht := tendsto_of_tendsto_of_tendsto_of_le_of_le hr tendsto_const_nhds
    (fun n => (hlow n).le) (fun n => (hf n).duration_le h)
  have hc : CauchySeq f := by
    rw [Metric.cauchySeq_iff]
    intro ε he
    have lim := (ht.const_sub X.duration).const_mul (2 * X.mass)
    rw [sub_self, mul_zero] at lim
    obtain ⟨N, hn⟩ := eventually_atTop.mp
      (lim.eventually (gt_mem_nhds (half_pos (sq_pos_of_pos he))))
    refine ⟨N, fun i hi j hj => ?_⟩
    rw [← sq_lt_sq₀ dist_nonneg he.le]
    refine ((hf i).compare h (hf j)).trans_lt ?_
    rw [mul_add]
    exact (add_lt_add (hn i hi) (hn j hj)).trans_eq (add_halves _)
  obtain ⟨x, hx⟩ := cauchySeq_tendsto_of_complete hc
  exact ⟨x, s, f, hf, ht, hx⟩

variable {p} {x x' : F.Flag X} {y : F.Flag Y}

theorem Whole.unique (hx : p.Whole x) (hy : p.Whole x') : x = x' := by
  obtain ⟨s, f, hf, t, lt⟩ := hx
  obtain ⟨s', g, hg, t', lt'⟩ := hy
  have d := le_of_tendsto_of_tendsto' ((lt.dist lt').pow 2)
    (((t.const_sub _).add (t'.const_sub _)).const_mul _) (fun n => (hf n).compare h (hg n))
  rw [sub_self, add_zero, mul_zero] at d
  rw [← dist_eq_zero, ← sq_eq_zero_iff]
  exact le_antisymm d (sq_nonneg _)

theorem Whole.iso (hx : p.Whole x) (i : F.Iso X Y) :
    p.Whole (carry i.toIsoA x) := by
  obtain ⟨s, f, hf, t, lt⟩ := hx
  rw [(i.same h).duration] at t
  have iso : Isometry (carry i.toIsoA) := Isometry.of_dist_eq fun _ _ => dist_carry ..
  exact ⟨_, _, fun n => (hf n).carry_iso h i, t, (iso.continuous.tendsto _).comp lt⟩

theorem Whole.pack (hx : p.Whole x) (hy : p.Whole y) : p.Whole (F.pack _ _ x y) := by
  obtain ⟨s, f, hf, t, lt⟩ := hx
  obtain ⟨s', g, hg, t', lt'⟩ := hy
  refine ⟨fun n => s n + s' n, fun n => F.pack X Y (f n) (g n),
    fun n => (hf n).pack h (hg n), ?_, ?_⟩
  · simpa [add_mul] using t.add t'
  · simpa only [Function.comp_def] using
      ((F.continuous_pack X Y).tendsto (x,y)).comp (lt.prodMk_nhds lt')

theorem Whole.law (hx : p.Whole x) :
    x.law = ENNReal.ofReal X.mass • gaussianReal 0 X.duration.toNNReal := by
  obtain ⟨s, f, hf, t, lt⟩ := hx
  let r := ENNReal.ofReal X.mass
  have char (v z : ℝ) : charFun (r • gaussianReal 0 v.toNNReal) z =
      r.toReal • charFun (gaussianReal 0 v.toNNReal) z := by
    rw [charFun_apply_real, integral_smul_measure, charFun_apply_real]
  have : IsFiniteMeasure (r • gaussianReal 0 X.duration.toNNReal) :=
    ⟨by simp [r]⟩
  change x.law = r • _
  apply Measure.ext_of_charFun
  funext z
  have hc : Continuous (fun v : ℝ => charFun (r • gaussianReal 0 v.toNNReal) z) := by
    simp only [char, charFun_gaussianReal]
    fun_prop
  exact tendsto_nhds_unique (((Score2.continuous_charFun_law z).tendsto x).comp lt)
    (((hc.tendsto _).comp t).congr fun n => by simp only [Function.comp_apply, (hf n).law h]; rfl)

variable (p)

/-- Extend to all wires. The `Whole` property says by what limits,
to also verify clearness. -/
theorem extend : ∃ x : Assignment F, x.Gaussian 1 ∧ (∀ X, p.Whole (x.flag X)) ∧
    ∀ t, x.flag (c.binary t) = p.x t := by
  choose f hf using p.exists_whole h
  let x : Assignment F := ⟨f⟩
  have r : x.Regular := {
    tensor X Y := (hf _).unique h ((hf X).pack h (hf Y))
    iso i := ((hf _).iso h i).unique h (hf _)
    short X hd := (hf X).unique h
      ⟨_, _, fun _ => p.fragment_zero h X, by simp [hd], tendsto_const_nhds⟩
  }
  exact ⟨x, ⟨r.charge h, zero_le_one, fun X => by rw [mul_one]; exact (hf X).law h⟩,
    hf, fun t => (hf _).unique h ⟨_, _, fun _ => p.fragment h t,
      tendsto_const_nhds, tendsto_const_nhds⟩⟩

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Pieces
