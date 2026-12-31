module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Horizontal.HorizAPI
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Sample.KernelCore
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.GLift.Sound
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.GLift.Cue
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Sky.Grouped
public import OAI.NumberTheory.Langlands.Base.Regular
public import OAI.NumberTheory.Langlands.BaseArtin
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.EvalAPI
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Horizontal.Frugal
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Horizontal.Lag
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Horizontal.Threshold
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.Eval.EvalLoss
import OAI.NumberTheory.Langlands.ArithmeticIntersections.GLift.Flag
import OAI.NumberTheory.Langlands.Horizon

/-! Matching at cheap horizontal thresholds. -/

public section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Horizontal

open ArithmeticIntersections Arith EN TimeGroup Filter
variable {B : Base} {K : LabelKit} [HaveSys] [Coherent B.R] [EvalRank]
    [∀ p, (B.prime p).canSpec.Good]
    {N : Sky K B.R} {G : GLift N} [G.Sound]
    {A : Lab K} {s : ℝ}

private lemma low (h : G.Cues) (hs : s ≠ 0) (t : PosReal)
    {u ε b : ℝ} (hu : 0 < u) (hb : 0 < b) (hr : b / u ≤ ε / 16 * |s|)
    (p : Nat.Primes) (e : (B.prime p).Eval) (x y : State N.gen A)
    (hxy : delta (N.fiberSun e) (u * deltaPrime p) x y ≤ (ε / 4 * (b/u)) / √t.val) :
    e.gap (B.P.spDepth p b (G.row t A).bdl ((G.flag t x).ge s))
      (B.P.spDepth p b (G.row t A).bdl ((G.flag t y).ge s)) / deltaPrime p ≤ b * (ε / 2) := by
  have hb' := mul_pos hb (deltaPrime_pos p)
  have ht := mul_pos hu (deltaPrime_pos p)
  have st := Real.sqrt_pos.mpr t.prop
  apply (div_le_iff₀ (deltaPrime_pos p)).mpr
  let z := ((G.flag t x).ge (s + b/u))
  apply le_trans (e.gap_triangle ((B.prime p).isLocal_reduce ..) _
    (B.P.spDepth p b _ z) _)
  rw [mul_right_comm, show ε/2 = ε/4 + ε/4 by ring, mul_add]
  apply add_le_add
  · refine le_trans (e.sp_eval_gap_le (B.prime p).canSpec _ _ _ _ _) ?_
    rw [Arith.width, depthLo, zero_sub, neg_neg, max_eq_left hb'.le]

    apply mul_le_mul_of_nonneg_left _ hb'.le
    apply (width (G.law_flag t x) hs (div_pos hb hu).le).trans
    rw [div_le_iff₀ (abs_pos.mpr hs)]
    linarith only [hr]
  · refine le_trans (h _ e t x y s _ _ (depthLo p b) 0 (div_pos hb hu) ht
      (by rw [depthLo, zero_sub, neg_neg, ← mul_assoc, div_mul_cancel₀ _ hu.ne'])) ?_
    refine (mul_le_mul_of_nonneg_left ((div_le_iff₀ ht).mp hxy) st.le).trans ?_
    rw [← mul_assoc, mul_div_cancel₀ _ st.ne', mul_assoc, ← mul_assoc (b/u),
      div_mul_cancel₀ _ hu.ne', mul_comm]

private lemma directed (h : G.Cues) (hs : s ≠ 0) (t : PosReal)
    (γ : ReturnGerm B.P)
    {u ε b : ℝ} (hu : 0 < u) (hb : 0 < b) (hr : b / u ≤ ε / 16 * |s|)
    {x y : ℝ → State N.gen A}
    (hxy : ∀ᶠ i in γ.filter, delta (N.fiberSun i.2.2) (u * deltaPrime i.2.1)
      (x i.1) (y i.1) ≤ (ε / 4 * (b/u)) / √t.val) :
    γ.directed (G.row t A).bdl b (fun n => (G.flag t (x n)).ge s)
      (fun n => (G.flag t (y n)).ge s) ≤ b * (ε / 2) := by
  have aux (f : PIndex B.P → ℝ)
      (hf : ∀ᶠ i in γ.filter, f i ∈ Set.Icc 0 (b * (ε / 2))) :
      γ.lim f ≤ b * (ε / 2) := by
    obtain ⟨z,hz,h⟩ := isCompact_Icc.ultrafilter_le_nhds (γ.ultra.map f)
      (le_principal_iff.mpr hf)
    rw [ReturnGerm.lim, (show Tendsto f γ.filter (nhds z) from h).limUnder_eq]
    exact hz.2
  apply aux
  filter_upwards [hxy] with i hi
  exact ⟨div_nonneg (i.2.evaluation.gap_nonneg ((B.prime _).isLocal_reduce ..) ..)
    (deltaPrime_pos _).le, low h hs t hu hb hr _ _ _ _ hi⟩

theorem Wave.core [B.Regular] [B.R.Grouping] [B.R.GroupingEval] [N.Grouped]
    (hg : G.Cues) {E : GField} {x : TimeGroup Gal(E/ℚ) → State N.gen A}
    (h : Wave B N E x) (t : PosReal) (hs : s ≠ 0) :
    (B.artin E).sample.IsCoreFamily (G.row t A).bdl
      (fun z => (G.flag t (x z)).ge s) where
  neutral := G.neutral t A
  visible z := visible_ge G t hs (x z)
  continuous := (uniform_ge G t hs).continuous.comp h.continuous
  cheap z := cheap_ge G t hs (h.cheap z)
  matching := by
    have := G.blue
    obtain ⟨c, hc, lag⟩ := h.germ
    intro ε he
    refine ⟨ε / 16 * |s| * c, by positivity, ?_⟩
    intro z γ _ b hb hbc
    have hu := mul_pos hc (scale_pos z)
    have hr : b / (c * scale z) ≤ ε / 16 * |s| :=
      (div_le_iff₀ hu).mpr (by rwa [← mul_assoc])
    have ht := t.prop
    have l := lag z ((ε / 4 * (b/(c * scale z))) / √t.val) (by positivity) γ
    refine le_trans (add_le_add (directed hg hs t γ hu hb hr l)
      (directed hg hs t γ hu hb hr ?_)) ?_
    · filter_upwards [l] with i hi
      rw [delta, dist_comm]
      exact hi
    · rw [← mul_add, add_halves]

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Horizontal
