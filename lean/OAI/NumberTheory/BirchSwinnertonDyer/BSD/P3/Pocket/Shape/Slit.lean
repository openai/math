module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Pocket.Clock

/-!
Binary subdivision induction on a rectangle's time support.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Pocket
open Stars Real Set Filter
open scoped Topology

variable {t t' u : ℝ → ℝ} {δ ε i : ℝ}
variable {T U S : Shape} {v : ℝ → Window}

namespace Shape

/-- Split one leaf's window into a common part plus two tails. -/
structure Slit (T : Shape) where
  i : ℝ
  hi : i ∈ T.leaves
  b : Window
  l : Window
  r : Window
  sum : b + l + r = T.w i
  sep : Disjoint (tsupport l) (tsupport r)

namespace Slit

variable (s : Slit T)

def L := Function.update T.w s.i (s.b + s.l)
def R := Function.update T.w s.i (s.b + s.r)
def M := Function.update T.w s.i s.b

lemma over_L : T.Over s.L := by
  intro j _
  obtain rfl | ne := eq_or_ne j s.i
  · simp [L, ← s.sum]
  · simp [L, ne]

lemma sum' : s.b + s.r + s.l = T.w s.i := (add_right_comm ..).trans s.sum

lemma over_R : T.Over s.R := by
  intro j _
  obtain rfl | ne := eq_or_ne j s.i
  · simp [R, ← s.sum']
  · simp [R, ne]

lemma over_LM : (T.atW s.L).Over s.M := by
  intro j _
  obtain rfl | ne := eq_or_ne j s.i
  · simp [L, M]
  · simp [L, M, ne]

lemma over_RM : (T.atW s.R).Over s.M := by
  intro j _
  obtain rfl | ne := eq_or_ne j s.i
  · simp [R, M]
  · simp [R, M, ne]

/-- At least one child agrees with the parent locally on the shape
(level of path payment). -/
lemma cover (r : T.root ∈ T.face) (t : ℝ → ℝ) :
    (∀ᶠ u in lagFilter T.face t, Route (T.atW s.L) T u) ∨
    (∀ᶠ u in lagFilter T.face t, Route (T.atW s.R) T u) := by
  have f := tendsto_lag (t := t) (Finset.mem_erase.mp s.hi).2 r
  by_cases h : t s.i - t T.root ∈ tsupport s.l
  · left
    filter_upwards [f.eventually <| notMem_tsupport_iff_eventuallyEq.mp
      (disjoint_left.mp s.sep h)] with u hu
    change s.r _ = 0 at hu
    refine route_of_same rfl fun j _ => ?_
    obtain rfl | ne := eq_or_ne j s.i
    · simp [L, ← s.sum, hu]
    · simp [L, ne]
  · right
    filter_upwards [f.eventually (notMem_tsupport_iff_eventuallyEq.mp h)] with u hu
    change s.l _ = 0 at hu
    refine route_of_same rfl fun j _ => ?_
    obtain rfl | ne := eq_or_ne j s.i
    · simp [R, ← s.sum', hu]
    · simp [R, ne]

end Slit

/-- Positive locus in an interval with span strictly smaller than the bound. -/
def Narrow (w : Window) (B : ℝ) : Prop :=
  ∃ a b, b - a < B ∧ ∀ x, 0 < w x → x ∈ Icc a b

variable {w : Window} {B : ℝ}

lemma narrow_exists (w : Window) (hε : 0 < ε) :
    ∃ n : ℕ, Narrow w (ε * (1 + n / 2)) := by
  obtain ⟨M, g⟩ := w.support_bound
  obtain ⟨n, hn⟩ := exists_nat_gt (4 * M / ε)
  exact ⟨n, -M, M, by linarith [(div_lt_iff₀ hε).mp hn], fun x hx => abs_le.mp (g x hx)⟩

open scoped ContDiff in
private def prod (w : Window) (f : ℝ → ℝ) (nn : ∀ x, 0 ≤ f x)
    (smooth : ContDiff ℝ ∞ f) : Window where
  toFun := fun x => w x * f x
  nonneg' x := mul_nonneg (w.nonneg x) (nn x)
  smooth' := w.smooth.mul smooth
  compact' := w.compact.mul_right

open scoped ContDiff in
/-- The two children have narrower support; the removed tails are separated. -/
lemma Narrow.split (hw : Narrow w (B + ε / 2)) (hε : 0 < ε) (le : ε ≤ B) :
    ∃ l r b : Window, b + l + r = w ∧ Disjoint (tsupport l) (tsupport r) ∧
      Narrow (b + l) B ∧ Narrow (b + r) B := by
  obtain ⟨a, z, wid, supp⟩ := hw
  let c := (a + z) / 2
  let d := ε / 10
  have hd : 0 < d := by unfold d; positivity
  let L (x : ℝ) := smoothTransition ((c - d - x) / d)
  let R (x : ℝ) := smoothTransition ((x - (c + d)) / d)
  have lc : ContDiff ℝ ∞ L :=
    smoothTransition.contDiff.comp ((contDiff_const.sub contDiff_id).div_const _)
  have rc : ContDiff ℝ ∞ R :=
    smoothTransition.contDiff.comp ((contDiff_id.sub contDiff_const).div_const _)
  let l := prod w L (fun _ => smoothTransition.nonneg _) lc
  let r := prod w R (fun _ => smoothTransition.nonneg _) rc
  have l0 x (h : c - d ≤ x) : L x = 0 :=
    smoothTransition.zero_iff_nonpos.mpr ((div_le_iff₀ hd).mpr (by linarith))
  have r0 x (h : x ≤ c + d) : R x = 0 :=
    smoothTransition.zero_iff_nonpos.mpr ((div_le_iff₀ hd).mpr (by linarith))
  have nn x : 0 ≤ 1 - L x - R x := by
    rcases le_total x c with h | h
    · rw [r0 x (by linarith), sub_zero]; exact sub_nonneg.mpr (smoothTransition.le_one _)
    · rw [l0 x (by linarith), sub_zero]; exact sub_nonneg.mpr (smoothTransition.le_one _)
  let b := prod w _ nn ((contDiff_const.sub lc).sub rc)
  have sum : b + l + r = w := by
    ext x
    change w x * (1 - L x - R x) + w x * L x + w x * R x = w x
    ring
  refine ⟨l, r, b, sum, ?_, ⟨a, c + 2 * d, by unfold c d; linarith, ?_⟩,
    ⟨c - 2 * d, z, by unfold c d; linarith, ?_⟩⟩
  · have sl : tsupport l ⊆ Iic (c - d) := by
      refine closure_minimal (fun x hx => ?_) isClosed_Iic
      by_contra gt
      exact hx (show w x * L x = 0 by rw [l0 x (le_of_not_ge gt), mul_zero])
    have sr : tsupport r ⊆ Ici (c + d) := by
      refine closure_minimal (fun x hx => ?_) isClosed_Ici
      by_contra gt
      exact hx (show w x * R x = 0 by rw [r0 x (le_of_not_ge gt), mul_zero])
    exact disjoint_left.mpr fun x xl xr =>
      (show c - d < c + d by linarith).not_ge (le_trans (sr xr) (sl xl))
  · intro x hx
    have e : (b + l) x + w x * R x = w x := congrArg (fun v : Window => v x) sum
    have hr : 0 ≤ w x * R x := r.nonneg x
    refine ⟨(supp x (by linarith)).1, ?_⟩
    by_contra! gt
    have : R x = 1 := smoothTransition.one_of_one_le ((le_div_iff₀ hd).mpr (by linarith))
    rw [this, mul_one] at e
    linarith
  · intro x hx
    have e : (b + r) x + w x * L x = w x :=
      congrArg (fun v : Window => v x) ((add_right_comm ..).trans sum)
    have hl : 0 ≤ w x * L x := l.nonneg x
    refine ⟨?_, (supp x (by linarith)).2⟩
    by_contra! gt
    have : L x = 1 := smoothTransition.one_of_one_le ((le_div_iff₀ hd).mpr (by linarith))
    rw [this, mul_one] at e
    linarith

/-- An induction on windows below a fixed tuple. For a predicate satisfying
binary gluing, if it holds in small neighborhoods at each point of the
footprint (and for empty rectangle), then it holds at the top. -/
lemma slit_induction (T : Shape) (P : (ℝ → Window) → Prop)
    (empty : ∀ v, T.Over v → (∀ t, ¬ (T.atW v).Pos t) → P v)
    (glue : ∀ v, T.Over v → ∀ s : Slit (T.atW v), P s.L → P s.R → P v)
    (local_case : ∀ t, T.Foot t → ∃ ε > 0,
      ∀ v, T.Over v → (T.atW v).Tight t ε → P v) :
    P T.w := by
  choose! e he ge using local_case
  obtain ⟨d, hd, g⟩ := uniform_foot e he
  let B (n : ℕ) := d / 2 * (1 + n / 2)
  have base (v) (over : T.Over v) (hn : ∀ i ∈ T.leaves, Narrow (v i) (d / 2)) : P v := by
    by_cases h : ∃ t, (T.atW v).Pos t
    · obtain ⟨t, ht⟩ := h
      obtain ⟨u, hu, gu⟩ := g t (over.pos ht).foot
      refine ge u hu v over fun z hz => gu z ?_
      refine near_of_leaves hd fun i hi => ?_
      obtain ⟨lo, hi', wid, w⟩ := hn i hi
      obtain ⟨l1, r1⟩ := w _ (ht i hi)
      obtain ⟨l2, r2⟩ := w _ (hz i hi)
      simp only [lag, atW_root] at l1 r1 l2 r2
      rw [abs_lt]
      constructor <;> linarith
    push Not at h
    exact empty _ over h
  suffices step : ∀ N : ℕ, ∀ (n : ℝ → ℕ), ∑ i ∈ T.leaves, n i = N →
      ∀ v, T.Over v → (∀ i ∈ T.leaves, Narrow (v i) (B (n i))) → P v by
    choose n hn using fun i => narrow_exists (T.w i) (half_pos hd)
    exact step _ n rfl T.w (fun _ _ => le_rfl) (fun i _ => hn i)
  intro N
  induction N using Nat.strong_induction_on with
  | h N ih =>
    intro n sum v over hn
    by_cases h : ∀ i ∈ T.leaves, n i = 0
    · exact base v over fun i hi => by simpa [h i hi, B] using hn i hi
    push Not at h
    obtain ⟨i, hi, nz⟩ := h
    obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero nz
    have wh := hn i hi
    rw [hk, show B k.succ = B k + (d / 2) / 2 by unfold B; push_cast; ring] at wh
    obtain ⟨l, r, b, eq, sep, nl, nr⟩ := wh.split (half_pos hd)
      (le_mul_of_one_le_right (by positivity) (le_add_of_nonneg_right (by positivity)))
    let m := Function.update n i k
    have lt : ∑ j ∈ T.leaves, m j < N := by
      rw [← sum]
      refine Finset.sum_lt_sum (fun j _ => ?_) ⟨i, hi, by simp [m, hk]⟩
      obtain rfl | ne := eq_or_ne j i
      · simp [m, hk]
      · simp [m, ne]
    have go (z) (le : (T.atW v).Over (Function.update v i z))
        (hz : Narrow z (B k)) : P (Function.update v i z) := by
      refine ih _ lt m rfl _ (fun j hj => (le j hj).trans (over j hj)) ?_
      intro j hj
      rcases eq_or_ne j i with rfl | ne
      · simpa [m] using hz
      · simpa [m, ne] using hn j hj
    let s : Slit (T.atW v) := ⟨i, hi, b, l, r, eq, sep⟩
    exact glue v over s (go _ s.over_L nl) (go _ s.over_R nr)

end Shape
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Pocket
