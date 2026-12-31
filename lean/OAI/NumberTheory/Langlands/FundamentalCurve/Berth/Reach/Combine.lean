module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Berth.Reach
public import OAI.NumberTheory.Langlands.FundamentalCurve.Wires.WireLaws
import OAI.NumberTheory.Langlands.Fat
import OAI.NumberTheory.Langlands.FundamentalCurve.Scores.ScoresBasic
import Mathlib.Tactic.LinearCombination

/-! Elementary reachability steps. -/

public section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Berth

open Payload Filter
open scoped Ac

variable {G : Ground} [G.Places] {A : Arena G} {k : Type} [Field k]
  {W : Wires A k} {D : W.Denoms} {C : Ac.{0}} {j : W.C → C}
  {γ : Ultrafilter G.Far} {χ : G.Pt} {v : ℝ}
  {p : Payload W j γ} {P H : Pattern G.Z} {X Y : W.C}

variable {f : G.Z → G.Z → Mor X Y}

namespace Reach

private theorem hit_of_pose (hp : p.Valid D P χ v) (hfit : Fits H P)
    {R : p.S.pred (bip (j X) (j Y))}
    (hc : p.ch.rel R (p.pose f)) (hd : p.σ.deficit R = 0) {ε : ℝ} (he : 0 < ε) :
    ∃ R, p.Hit R H f ε :=
  ⟨_, (p.ch.approx (p.ch.fat hc (hp.tab_rel hfit Y))).mono he.le,
    (p.σ.deficit_fat ..).trans (hd.trans_le (mul_nonneg p.σ.nonneg he.le))⟩

theorem left {r : Mor X Y} (hr : W.Strict r) :
    Reach D j γ χ v (fun x _ => W.score.tr x r) := by
  intro H h ε he
  filter_upwards [bulk_fits h] with P hp p k
  obtain ⟨_, hc, hd⟩ := k.moving hr
  exact hit_of_pose k hp hc hd he

theorem right [W.Laws] {r : Mor X Y} (hr : W.Strict r) :
    Reach D j γ χ v (fun _ y => W.score.tr y r) := by
  intro H h ε he
  filter_upwards [bulk_fits h] with P hp p k
  refine hit_of_pose k hp ?_ (k.good hr).deficit_zero he
  unfold pose
  simp only [W.score.tr_one hr.rat]
  exact k.fix_rel hr

theorem add {g : G.Z → G.Z → Mor X Y}
    (hf : Reach D j γ χ v f) (hg : Reach D j γ χ v g)
    (sf : ∀ x y, W.Strict (f x y)) (sg : ∀ x y, W.Strict (g x y)) :
    Reach D j γ χ v (f + g) := by
  intro H h ε he
  rw [← add_halves ε]
  filter_upwards [hf h (half_pos he), hg h (half_pos he)] with P r s p hp
  obtain ⟨R, hR⟩ := r hp
  obtain ⟨T, hT⟩ := s hp
  refine ⟨_, (hR.near.plus hT.near).congr ?_,
    (p.σ.deficit_plus ..).trans ((add_le_add hR.low hT.low).trans_eq (mul_add ..).symm)⟩
  intro a
  filter_upwards with i
  have k := hp.reads a i
  simp only [target, pose, Pi.add_apply]
  rw [k.view_add (sf ..) (sg ..)]
  exact (k.fn (sf ..)).plus_fat (k.fn (sg ..)) _

theorem seq {Z : W.C} {g : G.Z → G.Z → Mor Y Z}
    (hf : Reach D j γ χ v f) (hg : Reach D j γ χ v g)
    (sf : ∀ x y, W.Strict (f x y)) (sg : ∀ x y, W.Strict (g x y)) :
    Reach D j γ χ v (fun x y => f x y ≫ₐ g x y) := by
  intro H h ε he
  rw [← add_halves ε]
  filter_upwards [hf h (half_pos he), hg h (half_pos he), bulk_fits h] with P r s hfit p hp
  obtain ⟨R, hR⟩ := r hp
  obtain ⟨T, hT⟩ := s hp
  refine ⟨_, (hR.near.seq hT.near).congr ?_,
    (p.σ.deficit_seq ..).trans ((add_le_add hR.low hT.low).trans_eq (mul_add ..).symm)⟩
  intro a
  filter_upwards with i
  have k := hp.reads a i
  simp only [target, pose]
  rw [k.view_seq (sf ..) (sg ..)]
  exact (k.fn (sf ..)).seq_fat (k.fn (sg ..))
    (k.carry (sg ..) (pulse_nonneg ..) (pulse_le hfit.le ..))

variable [W.Laws]

private theorem price {g : G.Z → G.Z → Mor X Y}
    (sf : ∀ x y, W.Strict (f x y)) (sg : ∀ x y, W.Strict (g x y))
    (hp : p.Valid D P χ v) (hh : H ≤ P)
    {δ : ℝ} (h : ∀ x y, W.rank (f x y - g x y) ≤ δ) :
    Paid γ (fun a i => dist (p.target H f a i) (p.target H g a i)) (H.mass * (2 * δ)) := by
  apply (Net.pattern ..).paid.of_le
  intro a
  filter_upwards with i
  let t := a / i.jump
  let b := f t 1 - g t 1
  have hb : W.score.Strict b := (sf ..).sub (sg ..)
  have k := hp.reads a i
  simp only [target, pose]
  rw [show f t 1 = b + g t 1 from (sub_add_cancel ..).symm,
      k.view_add hb (sg ..), (k.fn (sg ..)).dist_fat_plus (k.fn hb),
      hp.gap_ran hb hh, mul_left_comm]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    ((W.score.q_le _ (hb.strictAt _)).trans (h ..)) (by norm_num)) (pulse_nonneg ..)

omit [W.Laws] in
theorem small (c : ℝ) {ε : ℝ} (he : 0 < ε) : ∃ δ, 0 < δ ∧ c * δ ≤ ε := by
  rcases le_or_gt c 0 with hc|hc
  · exact ⟨1, one_pos, (mul_one _).trans_le (hc.trans he.le)⟩
  · exact ⟨ε / c, div_pos he hc, (mul_div_cancel₀ _ hc.ne').le⟩

theorem limit {g : G.Z → G.Z → Mor X Y} (f : ℕ → G.Z → G.Z → Mor X Y)
    (hf : ∀ n, Reach D j γ χ v (f n))
    (sf : ∀ n x y, W.Strict (f n x y)) (sg : ∀ x y, W.Strict (g x y))
    (u : W.score.UnifRank (fun n => Function.uncurry (f n)) (Function.uncurry g)) :
    Reach D j γ χ v g := by
  intro H h ε he
  obtain ⟨δ, hd, b⟩ := small (H.mass * 2) (half_pos he)
  obtain ⟨n, hn⟩ := (u _ hd).exists
  filter_upwards [hf n h (half_pos he), bulk_fits h] with P r hfit p hp
  obtain ⟨R, hR⟩ := r hp
  refine ⟨R, ?_, hR.low.trans (mul_le_mul_of_nonneg_left (half_le_self he.le) p.σ.nonneg)⟩
  rw [← add_halves ε]
  rw [mul_assoc] at b
  exact hR.near.near ((price (sf n) sg hp hfit.le (fun x y => (hn (x, y)).le)).mono b)

section Divide

variable {Z : W.C} {d : G.Z → G.Z → Mor Y Z} {F : Pattern G.Z}
    {g : G.Z → G.Z → Mor X Z}

omit [W.Laws] in
theorem divide [Pattern.CylRules G.K]
    (hg : Reach D j γ χ v g)
    (hd : D.Has F d) (hF : F.IsProfile)
    (q : Wires.Quotient F d g f)
    (sd : ∀ x y, W.Strict (d x y)) (sf : ∀ x y, W.Strict (f x y))
    (pole : ∀ a, ∀ᶠ i : G.Far in γ, ∃ e : IsoA Y Z,
      e.hom = d (a / i.jump) 1 ∧ W.score.rat e.inv ∧
        (↑(-pulse F a i) : EReal) ≤ W.score.depth (A.inc i.pt) e.inv) :
    Reach D j γ χ v f := by
  intro H h ε he
  have step := hg (h.add hF) (half_pos he)
  filter_upwards [step, bulk_fits (h.add hF)] with P r fit p hp
  have hH : Fits H P := ⟨h, (le_add_of_nonneg_right (Pattern.zero_le F)).trans fit.le⟩
  have hFP : Fits F P := ⟨hF, (le_add_of_nonneg_left (Pattern.zero_le H)).trans fit.le⟩
  obtain ⟨R, hR⟩ := r hp
  obtain ⟨T, hT, len⟩ := hp.stamp hd hFP
  have ideal (a i) :
      p.target (H + F) g a i =
        (p.T a i).fat ((p.T a i).seq (p.pose f a i) (p.pose d a i))
          (p.mark (H + F) Z a i) := by
    simp only [target, pose]
    rw [← q.seq, (hp.reads ..).view_seq (sf ..) (sd ..)]
  have localPole (a) : ∀ᶠ i in γ,
      p.mark (H + F) Z a i ≤ (p.T a i).ran (p.pose d a i) ∧
        (p.T a i).image ((p.T a i).rev (p.pose d a i)) (p.mark (H + F) Z a i) ≤
          p.mark H Y a i := by
    filter_upwards [pole a] with i hi
    obtain ⟨e, eq, rat, t⟩ := hi
    simp only [mark, pose, pulse_add, ← eq]
    obtain ⟨e₁, e₂⟩ := (hp.reads a i).pole e (by rw [eq]; exact sd ..) rat
      (pulse_nonneg H a i) (pulse_nonneg F a i)
      ((pulse_add ..).symm.trans_le (pulse_le fit.le ..)) t
    refine ⟨?_, e₂⟩
    rw [← pulse_add]
    exact (hp.mark_le (le_add_of_nonneg_left (Pattern.zero_le H)) fit.le ..).trans e₁
  refine ⟨p.S.fat (p.S.seq R (p.S.rev T)) (p.tab H Y), ?_, ?_⟩
  · have near := (hR.near.seq (p.ch.approx (p.ch.rev hT))).fat (p.ch.approx (hp.tab_rel hH Y))
    rw [add_zero, add_zero] at near
    apply (near.mono (half_le_self he.le)).congr
    intro a
    filter_upwards [localPole a] with i hi
    rw [ideal]
    exact ((hp.reads a i).fn (sf ..)).div_fat ((hp.reads a i).fn (sd ..)) hi.2
  · have gap' : gap (p.S.ran R) (p.S.ran T) ≤ ε / 2 := by
      apply hR.near.ran.gap_of_le (p.ch.ran hT)
      intro a
      filter_upwards [localPole a] with i hi
      rw [ideal]
      exact (p.T a i).ran_fat_seq_le _ _ hi.1
    apply (p.σ.deficit_fat ..).trans
    apply (p.σ.deficit_seq' ..).trans
    rw [p.S.dom_rev, p.σ.sp_rev, p.U.dom_rev, len, ← hp.scale, sub_self, add_zero]
    linear_combination hR.low + mul_le_mul_of_nonneg_left gap' p.σ.nonneg

end Divide

end Reach

end OAI.NumberTheory.Langlands.FundamentalCurve.Berth
