module

public import OAI.NumberTheory.BSD.RADCOM.C02.Market.Buckets.Slices

/-!
# Coarse binning of joint scores

A score (histogram invariant) decomposes as sum of local contributions.
Therefore a pair of scores of controlled oscillation admits a rectangle coloring
of bounded size with small oscillation on each color. Apply on powers
to average scores.
-/

noncomputable section
@[expose] public section
namespace OAI.NumberTheory.BSD.RADCOM.TPM.Bucketing

open OAI.NumberTheory.Transcendence.Tensor OAI.NumberTheory.RankCircuits ScoreSector Filter
open scoped Classical

variable {J X : Type} [Fintype J] {N : Layout J X} {w z : X → ℝ}

/-- Oscillation at most C. -/
def Range (C : ℝ) (w : X → ℝ) : Prop := ∀ x y, w x - w y ≤ C

lemma decompose (hw : N.IsScore w) {C : ℝ} (hb : Range C w) (a : X) :
    ∃ f : J → X → Set.Icc (-C) C, (∀ j, N.At j (f j)) ∧
      ∀ x, w x = w a + ∑ j, (f j x : ℝ) := by
  choose p hp using fun j x => N.glue a (fun k => if k = j then x else a)
  have localAt (j) : N.At j (p j) := fun x y h => by
    refine N.separate fun k => N.trans (hp _ _ _) (N.trans ?_ (N.symm (hp _ _ _)))
    by_cases e : k = j
    · subst k
      simpa
    · simp [e]
  refine ⟨fun j x => ⟨w (p j x) - w a,
      by linarith [hb a (p j x)], hb _ _⟩,
    fun j x y h => Subtype.ext (by dsimp; rw [localAt j x y h]), fun x => ?_⟩
  have e : N.SameHist
      (fun i : Option J => i.elim x fun _ => a) (fun i => i.elim a fun j => p j x) := by
    intro j
    refine ⟨Equiv.swap none (some j), ?_⟩
    rintro (_|k)
    · simpa using N.symm (hp j x j)
    · by_cases h : k = j
      · subst k
        simp
      rw [Equiv.swap_apply_of_ne_of_ne (by simp) (by simpa)]
      simpa [Ne.symm h] using N.symm (hp k x j)
  have h := hw e
  rw [Fintype.sum_option, Fintype.sum_option] at h
  dsimp at h ⊢
  rw [Finset.sum_sub_distrib, ← add_sub_assoc, ← h, add_sub_cancel_right]

/-- Bin-by-bin oscillation at most ε. -/
def Tight {N : Layout J X} {I : Type} (ε : ℝ) (c : Bin N I) (w : X → ℝ) : Prop :=
  ∀ x y, c.code x = c.code y → w x - w y ≤ ε

variable {C ε : ℝ}

/-- Palette chosen independently of alphabet, layout, absolute score. -/
def Uniform (J : Type) (C ε : ℝ) (I : Type) : Prop :=
  ∀ {X : Type} [Nonempty X] {N : Layout J X} {w : X → ℝ},
    N.IsScore w → Range C w → ∃ c : Bin N I, Tight ε c w

lemma uniform (J : Type) [Fintype J] (C : ℝ) (hε : 0 < ε) :
    ∃ I : Type, Finite I ∧ Uniform J C ε I := by
  let δ := ε / (2 * ((Fintype.card J : ℝ) + 1))
  have hd : 0 < δ := by unfold δ; positivity
  obtain ⟨t, -, hfin, ht⟩ := (isCompact_Icc (a := -C) (b := C)).finite_cover_balls hd
  have := hfin.fintype
  have h (x : Set.Icc (-C) C) : ∃ y : t, |x.val - y.val| < δ := by
    obtain ⟨y, hy, hdist⟩ := Set.mem_iUnion₂.mp (ht x.property)
    exact ⟨⟨y,hy⟩, by simpa [Metric.mem_ball, Real.dist_eq] using hdist⟩
  choose q hq using h
  refine ⟨J → t, inferInstance, ?_⟩
  intro X _ N w hw hr
  obtain ⟨f, hf, he⟩ := decompose hw hr (Classical.arbitrary X)
  let c : Bin N (J → t) := {
    code := fun x j => q (f j x)
    rect := by
      intro i _ x h
      apply funext
      intro j
      obtain ⟨y, hy, hy'⟩ := h j
      exact (congrArg q (hf j x y hy')).trans (congrFun hy j)
  }
  refine ⟨c, fun x y e => ?_⟩
  rw [he x, he y, add_sub_add_left_eq_sub, ← Finset.sum_sub_distrib]
  have b (j) : (f j x : ℝ) - f j y ≤ 2 * δ := by
    have e : q (f j x) = q (f j y) := congrFun e j
    have h := hq (f j x)
    rw [e] at h
    linarith only [(abs_lt.mp h).2, (abs_lt.mp (hq (f j y))).1]
  refine (Finset.sum_le_sum (fun j _ => b j)).trans ?_
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have h : δ * (2 * ((Fintype.card J : ℝ) + 1)) = ε :=
    div_mul_cancel₀ _ (by positivity)
  linarith only [hd, h]

def Bin.join {I : Type} (c c' : Bin N I) : Bin N (I × I) where
  code x := (c.code x, c'.code x)
  rect i := by
    rintro ⟨a,ha⟩ x h
    exact Prod.ext
      (c.rect i.1 ⟨a,congrArg Prod.fst ha⟩ x fun j => by
        obtain ⟨y,hy,r⟩ := h j; exact ⟨y,congrArg Prod.fst hy,r⟩)
      (c'.rect i.2 ⟨a,congrArg Prod.snd ha⟩ x fun j => by
        obtain ⟨y,hy,r⟩ := h j; exact ⟨y,congrArg Prod.snd hy,r⟩)

variable {I : Type} {n : ℕ} [Nonempty X]

omit [Fintype J] in
private lemma Uniform.power (u : Uniform J C ε I) (hn : 0 < n)
    (hw : N.IsScore w) (hb : Range C w) :
    ∃ c : Bin (N.pow n) I, Tight (n * ε) c (fun x => ∑ i, w (x i)) := by
  have hp : (0 : ℝ) < n := by positivity
  let W (x : Fin n → X) := (n : ℝ)⁻¹ * ∑ i, w (x i)
  have score : (N.pow n).IsScore W :=
    (Layout.IsScore.pi (fun _ => hw)).const_mul _
  have ran : Range C W := by
    intro x y
    unfold W
    rw [← mul_sub, ← Finset.sum_sub_distrib, inv_mul_le_iff₀ hp]
    exact (Finset.sum_le_sum (fun i _ => hb (x i) (y i))).trans (by simp)
  obtain ⟨c, hc⟩ := u score ran
  refine ⟨c, fun x y e => ?_⟩
  rw [← inv_mul_le_iff₀ hp, mul_sub]
  exact hc x y e

omit [Fintype J] in
/-- Canonical trials for a joint partition have small score oscillation. -/
lemma Uniform.pair [Finite X] (u : Uniform J C ε I) (n : ℕ) [NeZero n]
    (hw : N.IsScore w) (hz : N.IsScore z) (hb : Range C w) (hb' : Range C z) :
    ∃ c : Bin (N.pow n) (I × I), ∀ i,
      Range (n * ε) ((c.trial i).score w) ∧ Range (n * ε) ((c.trial i).score z) := by
  obtain ⟨c, hc⟩ := u.power (NeZero.pos n) hw hb
  obtain ⟨c', hc'⟩ := u.power (NeZero.pos n) hz hb'
  refine ⟨c.join c', fun i => ⟨fun x y => ?_, fun x y => ?_⟩⟩
  · exact hc x.val y.val (congrArg Prod.fst (Eq.trans x.property (Eq.symm y.property)))
  · exact hc' x.val y.val (congrArg Prod.snd (Eq.trans x.property (Eq.symm y.property)))

end OAI.NumberTheory.BSD.RADCOM.TPM.Bucketing
