module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Toric.Deck.Spread
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.ScorePair.Dense

import OAI.NumberTheory.Langlands.ArithmeticIntersections.Toric.Deck.Face
import OAI.NumberTheory.Langlands.ArithmeticIntersections.FirstIndex
import OAI.NumberTheory.Langlands.RankedMoments
import OAI.NumberTheory.Langlands.ScoreAlgebra

/-!
# Vertical cone recovers the jet

Companion to P1 `pane_cone` for endpoint faces.

The vertical score on the *whole tape* for arbitrary jet site (including infinity)
is uniformly approximated from below by rescaled cones. Indeed every tile with
sufficiently short depth along this axis lands in the jet cut. And a slot
on just one band, with sufficiently large age, **fills** a wider source;
its row span dominates the jet cut. This single large slot is a variant on
SI (many disjoint all-color bands); we can subdivide cones.

Also record projection compatibility along width radices.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Torch

open ArithmeticIntersections Toric Axis Deck First Mixed
open scoped Ac

variable {g : ℕ} {τ : PlaceTower} {M : Press g τ} {F : GField}
  {W V : Width g} {a : Vec g}

/-- A score with jet levels: the Taylor rows on an axis, depth -t. -/
structure Leg (i : Fin g) (p : Apple) (x : Score (Cut M W a F)) : Prop where
  pos : Pos a
  over : p.Over F
  low {t} : t < -a i → x.gt t = ⊤
  high {t} : 0 ≤ t → x.gt t = ⊥
  rows {t} : -a i ≤ t → t < 0 → ∀ (Z : Width g),
    W.w + overhead (flag i p) a ≤ Z.w →
    x.gt t = (M.gen.map (row Z W (Rmat F (flag i p) a (notch a i (-t))))).push ⊤

namespace Leg

lemma tall {P : Mark g} (hp : Over F P)
    {y : Vec g} (hy : Deck.Depth a y) (h : W.w + overhead P a ≤ V.w) :
    Tall V W (Rmat F P a y) := by
  refine ⟨by linarith [overhead_nonneg P hy.pos_target.le],
    (bound_R hp hy).mono ((show _ ≤ overhead P a from ?_).trans (by linarith))⟩
  exact Finset.sum_le_sum fun j _ ↦ flux_le _ (hy.pos j).le (hy.pos_target j)

variable {i : Fin g} {p : Apple} {x : Score (Cut M W a F)}

private lemma depth (ha : Pos a) {t : ℝ} (l : -a i ≤ t) (h : t < 0) :
    Deck.Depth a (notch a i (-t)) :=
  ⟨notch_pos ha (neg_pos.mpr h), notch_le (by linarith)⟩

/-- Projection along radices. -/
lemma push {x' : Score (Cut M V a F)} (hx : Leg i p x)
    (hx' : Leg i p x') {j : Ix} (h : Hop V.w W.w j) (t : ℝ) :
    (M.gen.map (rad F (axes a) V W j)).push (x'.gt t) = x.gt t := by
  rcases lt_or_ge t (-a i) with l|l
  · rw [hx'.low l, hx.low l, Mor.push_top, (M.epic_rad h).range]
  rcases le_or_gt 0 t with u|u
  · rw [hx'.high u, hx.high u, Mor.push_bot]
  obtain ⟨Z, e⟩ := widen W (overhead_nonneg (flag i p) hx.pos.le)
  obtain ⟨Z', e'⟩ := widen Z (Ix.degree_nonneg h.nn)
  have hj : Hop Z'.w Z.w j := ⟨h.nn, Z.nonneg, by linarith⟩
  rw [hx.rows l u Z e.ge, hx'.rows l u Z' (by linarith [h.sub_degree]),
    ← send_seq, ← rad_row h (tall (flag_over hx.over) (depth hx.pos l u) e.ge),
    send_seq]
  congr 1
  rw [Mor.push_top, (M.epic_rad hj).range]

private lemma actual_one {P : Mark g} (hp : Over F P) : actual (1 : F.G) P = P := by
  funext j
  unfold actual Function.comp twist
  rw [(hp j).gal_eq (τ := 1) (by rw [map_one]; exact (F.surjective_proj 1).choose_spec),
    Apple.galois_one]

variable [Powered M]

private lemma upper_tile (hx : Leg i p x) (hw : 0 < W.w) (I : Band) (h : ℝ)
    {y : Vec g} (hy : Deck.Depth a y)
    {t : ℝ} (l : -a i ≤ t) (cy : y i ≤ -t) :
    tile M W a (1 : F.G) I (flag i p) h y ≤ x.gt t := by
  induction I using fit_induct hw (F := F) (h := h) with
  | step I J K s hJ hK => rw [tile_split s]; exact sup_le hJ hK
  | base I e =>
    have u : t < 0 := by linarith [hy.pos i]
    have d := depth hx.pos l u
    have le : y ≤ notch a i (-t) := by
      intro j
      by_cases he : j = i
      · subst j; simpa [notch] using cy
      · simpa [notch, he] using hy.le j
    obtain ⟨Z, r⟩ := widen W (overhead_nonneg (flag i p) hx.pos.le)
    refine (tile_mono (flag_over hx.over) e le d.le).trans ?_
    rw [tile_eq d.pos, actual_one (flag_over hx.over),
      span_eq e.loaded (tall (flag_over hx.over) d r.ge), hx.rows l u Z r.ge]
    exact Mor.push_mono _ le_top

private lemma lower_tile (hx : Leg i p x) {I : Band} {h : ℝ} (hp : 0 < h)
    (e : h * I.len = (W.w + overhead (flag i p) a) * F.d)
    {t : ℝ} (l : -a i ≤ t) (u : t < 0) :
    x.gt t ≤ tile M W a (1 : F.G) I (flag i p) h (notch a i (-t)) := by
  have d := depth hx.pos l u
  obtain ⟨Z, r⟩ := widen W (overhead_nonneg (flag i p) hx.pos.le)
  rw [← r] at e
  have full : slot M Z (notch a i (-t)) (profile (1 : F.G) I h) = ⊤ := by
    apply eq_of_le_of_rk_ge le_top
    apply ge_of_eq
    change rk (rect M Z _ _ _ _) = _
    rw [rect_rank e.le, max_eq_left hp.le, e, M.mass]
    change _ = area _ * (F.d : ℝ) * Z.w
    ring
  rw [tile_eq d.pos, actual_one (flag_over hx.over), hx.rows l u Z r.ge, ← full]
  exact send_span (tall (flag_over hx.over) d r.ge)

/-- A rescaled vertical cone approximates x uniformly from below. -/
lemma approximate (hx : Leg i p x) (hw : 0 < W.w) (I : Band)
    {ε : ℝ} (hε : 0 < ε) : ∃ q > (0 : ℝ),
    let y := ((cone M W a (1 : F.G) I (flag i p) (Pi.single i q) (q * a i)).scale (1 / q)).addConst (-a i)
    y ≤ x ∧ x ≤ y.addConst ε := by
  let h := (W.w + overhead (flag i p) a) * F.d / I.len
  have eh : h * I.len = _ := div_mul_cancel₀ _ I.len_pos.ne'
  have hp : 0 < h := div_pos (mul_pos
    (add_pos_of_pos_of_nonneg hw (overhead_nonneg _ hx.pos.le)) (d_pos F)) I.len_pos
  obtain ⟨q, hq⟩ := exists_gt (h / ε)
  have qp := (div_pos hp hε).trans hq
  have k : 0 ≤ (Pi.single i q : Vec g) := fun _ => by
    rw [Pi.single_apply]
    exact ite_nonneg qp.le le_rfl
  refine ⟨q, qp, Score.le_iff_gt.mpr ?_, Score.le_iff_gt.mpr ?_⟩
  · intro t
    rcases lt_or_ge t (-a i) with l|l
    · rw [hx.low l]; exact le_top
    rw [Score.gt_addConst, Score.gt_scale _ (one_div_pos.mpr qp),
      one_div, div_inv_eq_mul, cone_gt k (mul_nonneg (by linarith) qp.le)]
    apply pit_le.mpr
    rintro y d b hb e
    rw [single_dotProduct] at e
    apply hx.upper_tile hw I b d l
    apply le_of_mul_le_mul_left _ qp
    linarith
  · intro t
    rcases le_or_gt 0 t with u|u
    · rw [hx.high u]; exact bot_le
    rw [Score.gt_addConst, Score.gt_addConst, Score.gt_scale _ (one_div_pos.mpr qp), one_div, div_inv_eq_mul]
    rcases lt_or_ge (t - ε) (-a i) with l|l
    · rw [gt_full cone_nonneg (mul_neg_of_neg_of_pos (by linarith) qp)]
      exact le_top
    have l' : -a i ≤ t := by linarith
    rw [cone_gt k (mul_nonneg (by linarith) qp.le)]
    refine (hx.lower_tile hp eh l' u).trans (tile_le_pit (depth hx.pos l' u) hp ?_)
    rw [single_dotProduct, notch, Function.update_self]
    linarith [(div_lt_iff₀ hε).mp hq]

/-- If vertical cones have mates, so does x. -/
lemma mate (hx : Leg i p x) (hw : 0 < W.w)
    {L : Type} [CompleteLattice L] [Ranked L] [CutOK L]
    {pair : ScorePair (Cut M W a F) L} {D} (dense : pair.Dense D)
    (cost : ∀ t, D (x.gt t) ≠ ⊥)
    (I : Band)
    (mates : ∀ q : ℝ, 0 < q → ∃ y,
      pair.rel (cone M W a (1 : F.G) I (flag i p) (Pi.single i q) (q * a i)) y) :
    ∃ y, pair.rel x y := by
  have b : x.Bounded := by
    refine ⟨-a i, 0, Score.le_iff_gt.mpr ?_, Score.le_iff_gt.mpr ?_⟩
    · intro t; simp; split
      · exact (hx.low ‹_›).ge
      · exact bot_le
    · intro t; simp; split
      · exact le_top
      · exact (hx.high (by linarith)).le
  apply dense x b cost
  intro c hc
  let r := rk (⊤ : Cut M W a F)
  have hr : 0 ≤ r := rk_nonneg _
  let ε := (x.mean - c) / (r + 1)
  have ep : 0 < ε := div_pos (by linarith) (by linarith)
  have e : ε * (r + 1) = x.mean - c := div_mul_cancel₀ _ (by linarith)
  obtain ⟨q, hq, l, u⟩ := hx.approximate hw I ep
  obtain ⟨y, hy⟩ := mates q hq
  have rel := (hy.scale (1 / q)).shift (-a i)
  refine ⟨_, ⟨_, rel⟩, l, ?_⟩
  rw [Score.addConst_eq_add _ ε] at u
  have f := rel.bounded.1.l2.l1
  have g := (Score.bounded_constant (L := Cut M W a F) ε).l2.l1
  have t := Score.mean_monotone b.l2.l1 (f.add g) u
  rw [Score.mean_add f g, Score.mean_constant] at t
  unfold r at e
  linarith

end Leg
end OAI.NumberTheory.Langlands.BlochKato.TP.Torch
