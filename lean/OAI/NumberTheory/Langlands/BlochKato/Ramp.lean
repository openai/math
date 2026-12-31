module
public import OAI.ArithmeticGeometry.Langlands.BareProduct
import OAI.NumberTheory.Langlands.RankMono.RankMonoScoreSpace
import OAI.NumberTheory.Langlands.Score.ScoreAffine

import OAI.NumberTheory.Langlands.ScoreTensorSpace
import OAI.NumberTheory.Langlands.Score2.ScoreGeneration
import OAI.NumberTheory.Langlands.CAT0Projection
import OAI.NumberTheory.Langlands.ScoreComplete
import OAI.NumberTheory.Langlands.BTMetric.Interval
import OAI.NumberTheory.Langlands.Score2.ScoreBT

/-!
# Trimmed gate erasure

Along a heated factor, a gate that fixes a score fixes (asymptotically)
its monotone recalibrations on an independent factor.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato

open _root_.Filter _root_.Topology MeasureTheory

namespace Ramp

open ArithmeticGeometry.Langlands Combinatorics.Langlands Langlands

variable {L : Type*} [CompleteLattice L] [Ranked L] [CutOK L]

open Langlands.Score2

/-- Localized version of the indicator generation argument. -/
private theorem mem {s : Set (Score2 L)} (hs : GeoConvex s) (x : Score2 L)
    (hc : ∀ r : ℝ, constant r ∈ closure s)
    (hi : ∀ t r : ℝ, 0 ≤ r → dilate r (ind (x.ge t)) ∈ closure s) :
    x ∈ closure s := by
  have hp := hs.closure.isGeoProj isClosed_closure.isComplete ⟨_, hc 0⟩ x
  let y := geoProj (closure s) x
  have hd (z) (hz : z ∈ closure s) : dist y z ≤ dist x z :=
    hp.dist_le (isGeoProj_self hz)
  have gap (z : Score2 L) (hz : ∀ r : ℝ, 0 ≤ r → dilate r z ∈ closure s) :
      pairing x z ≤ pairing y z := by
    by_contra! lt
    let r := (dist x 0 ^ 2 + 1) / (pairing x z - pairing y z)
    have p := sub_pos.mpr lt
    have hr : 0 ≤ r := by unfold r; positivity
    have e : r * (pairing x z - pairing y z) = dist x 0 ^ 2 + 1 := div_mul_cancel₀ _ p.ne'
    have k := pow_le_pow_left₀ dist_nonneg (hd _ (hz r hr)) 2
    rw [dist_sq_eq, dist_sq_eq x (dilate _ _), pairing_dilate_right _ _ hr,
      pairing_dilate_right _ _ hr] at k
    nlinarith
  have m (u) : x.mean * u ≤ y.mean * u := by
    have l := gap (constant u) (fun r hr => by
      rcases hr.eq_or_lt with rfl | hr
      · rw [zero_dilate]; exact hc 0
      have : dilate r (constant (L:=L) u) = constant (u*r) := by
        ext; simp [dilate_eq, Score.ge_scale _ hr, div_le_iff₀ hr]
      rw [this]
      exact hc _)
    simpa [pairing_eq] using l
  have hm : x.mean = y.mean := by linarith [m 1, m (-1)]

  have p : pairing x x ≤ pairing y x := by
    obtain ⟨hx, he⟩ := x.l2.pair_by_layer x.l2
    obtain ⟨hy, he'⟩ := y.l2.pair_by_layer x.l2
    rw [pairing_eq, pairing_eq, he, he']
    apply integral_mono hx hy
    intro t
    rw [Score.pairLayer, Score.pairLayer, hm]
    apply sub_le_sub_right
    simpa only [pairing_eq, toScore_ind] using gap (ind _) (hi t)
  have r : dist y 0 ^ 2 ≤ dist x 0 ^ 2 := pow_le_pow_left₀ dist_nonneg (hd _ (hc 0)) _
  rw [pairing_self, pairing] at p
  have e : y = x := dist_eq_zero.mp (by nlinarith)
  rw [← e]
  exact hp.mem

private def ramp (x : Score2 L) (a r n : ℝ) :=
  constant r ⊓ (constant 0 ⊔ (x.scale n).addConst (r - a*n))

private theorem between (x : Score2 L) (a) {r n : ℝ} (hr : 0 < r) (hn : 0 < n) :
    dilate r (ind (x.ge a)) ≤ ramp x a r n ∧
      ramp x a r n ≤ dilate r (ind (x.ge (a-r/n))) := by
  constructor <;> intro u <;>
    simp [dilate_eq, ramp, Score.ge_scale _ hr, Score.ge_scale _ hn, div_le_iff₀ hr, Score.ge_addConst]

  all_goals
    split_ifs <;> simp <;> first | linarith | apply x.ge_antitone
  · rw [div_le_iff₀ hn]; linarith
  · field_simp; linarith

private theorem limit (x : Score2 L) (a) {r : ℝ} (hr : 0 < r) :
    Tendsto (ramp x a r) atTop (𝓝 (dilate r (ind (x.ge a)))) := by
  let := Ranked.metricSpace L
  have lt : Tendsto (fun n => a - r/n) atTop (𝓝[<] a) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · simpa using tendsto_const_nhds (x:=a) |>.sub (tendsto_const_nhds (x:=r) |>.div_atTop tendsto_id)
    · filter_upwards [eventually_gt_atTop 0] with n hn
      exact sub_lt_self _ (div_pos hr hn)
  have lim := tendsto_iff_dist_tendsto_zero.mp
    (((continuous_dilate_ind hr.le).tendsto _).comp ((x.toScore.tendsto_ge_left _).comp lt))
  apply tendsto_iff_dist_tendsto_zero.mpr
  refine squeeze_zero' (.of_forall fun _ => dist_nonneg) ?_ lim
  filter_upwards [eventually_gt_atTop 0] with n hn
  obtain ⟨p, q⟩ := between x a hr hn
  have h := BTMetric.dist_sq_add_le_of_le p q
  refine le_of_sq_le_sq ?_ dist_nonneg
  simpa only [Function.comp_apply, dist_comm] using! (le_add_of_nonneg_right (sq_nonneg _)).trans h

variable {G : Type*} [Group G] [ActsOnScores G] [MulAction G L] [RankAction G L]
  (g : G)

lemma carry_scale (x : Score2 L) (r : ℝ) : g • x.scale r = (g • x).scale r :=
  (RankAction.map L g).mapScore2_scale x r

private theorem stays (mass : rk (⊤ : L) = 1) (p : IndepPair L L L)
    (h x : Score2 L)
    (zero : g • p.tensor2 h 0 = p.tensor2 h 0)
    (one : g • p.tensor2 h x = p.tensor2 h x)
    (y : Score2 L)
    (cuts : ∀ t, y.ge t = ⊤ ∨ y.ge t = ⊥ ∨ ∃ a, y.ge t = x.ge a) :
    Tendsto (fun t => dist (g • p.tensor2 (h.scale t) y) (p.tensor2 (h.scale t) y))
      atTop (𝓝 0) := by
  let S := {z | ∀ᶠ t : ℝ in atTop, g • p.tensor2 (h.scale t) z = p.tensor2 (h.scale t) z}
  have iso t : Isometry (p.tensor2 (h.scale t)) :=
    Isometry.of_dist_eq fun a b => by simp [p.dist_tensor2_right, mass]
  have cv : GeoConvex S := by
    intro u hu v hv r _ _
    filter_upwards [hu, hv] with t hu hv
    rw [(iso t).interp, (isometry_smul g).interp, hu, hv]
  have affine (n u) (hn : 0 ≤ n) : (x.scale n).addConst u ∈ S := by
    filter_upwards [eventually_ge_atTop n] with t ht
    have add : h.scale t = h.scale (t - n) + h.scale n := by

      apply toScore_injective
      simpa using! h.toScore.scale_add (sub_nonneg.mpr ht) hn
    have shift (z w : Score2 L) :
        p.tensor2 z (w.addConst u) = (p.tensor2 z w).addConst u :=
      toScore_injective (p.tensor_addConst_right z w u)
    have sh z : g • (z : Score2 L).addConst u = (g • z).addConst u :=
      (RankAction.map L g).mapScore2_addConst z u
    have ins : x.scale n = (0 : Score2 L).scale (t - n) + x.scale n := by
      simp
    rw [shift, sh, add, ins, p.tensor2_add, p.tensor2_scale, p.tensor2_scale,
        Score2.smul_add, carry_scale, carry_scale, zero, one]
  have hc (r : ℝ) : constant r ∈ S := by
    convert affine 0 r le_rfl
    rw [← dilate_eq, zero_dilate]
    ext; simp [Score.ge_addConst, show (0:Score L) = Score.constant 0 from rfl]
  have sup {z w} (hz : z ∈ S) (hw : w ∈ S) : z ⊔ w ∈ S := by
    filter_upwards [hz, hw] with t hz hw
    have a (u : Score2 L) : p.tensor2 u (z ⊔ w) = p.tensor2 u z ⊔ p.tensor2 u w :=
      toScore_injective (p.tensor_sup_right u z w)
    have b (z w : Score2 L) : g • (z ⊔ w) = g • z ⊔ g • w := by ext; simp [RankAction.sup]
    rw [a, b, hz, hw]
  have inf {z w} (hz : z ∈ S) (hw : w ∈ S) : z ⊓ w ∈ S := by
    filter_upwards [hz, hw] with t hz hw
    have a (u : Score2 L) : p.tensor2 u (z ⊓ w) = p.tensor2 u z ⊓ p.tensor2 u w :=
      toScore_injective (p.tensor_inf_right u z w)
    have b (z w : Score2 L) : g • (z ⊓ w) = g • z ⊓ g • w := by ext; simp [RankAction.inf]
    rw [a, b, hz, hw]
  have hy : y ∈ closure S := by
    apply mem cv _ fun r => subset_closure (hc _)
    intro t r hr
    rcases hr.eq_or_lt with rfl | pr
    · rw [zero_dilate]
      exact subset_closure (hc 0)
    rcases cuts t with e|e|⟨a, e⟩ <;> rw [e]
    · convert subset_closure (hc r)
      ext; simp [dilate_eq, Score.ge_scale _ pr, div_le_iff₀ pr]
      intros; exfalso; linarith
    · convert subset_closure (hc 0)
      ext; simp [dilate_eq, Score.ge_scale _ pr, div_le_iff₀ pr]
    · apply isClosed_closure.mem_of_tendsto (limit x a pr)
      filter_upwards [eventually_ge_atTop 0] with n hn
      exact subset_closure (inf (hc _) (sup (hc _) (affine _ _ hn)))
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  obtain ⟨z, hz, k⟩ := Metric.mem_closure_iff.mp hy _ (half_pos hε)
  filter_upwards [hz] with t fix
  rw [Real.dist_eq, sub_zero, abs_of_nonneg dist_nonneg]
  apply lt_of_le_of_lt (dist_triangle _ (g • p.tensor2 (h.scale t) z) _)
  rw [Score2.dist_smul, fix, (iso t).dist_eq, (iso t).dist_eq, dist_comm z]
  linarith

open Langlands.ArithmeticIntersections.Packet

def Reads (x y : Score2 L) : Prop := ∀ t, y.ge t = ⊤ ∨ y.ge t = ⊥ ∨ ∃ a, y.ge t = x.ge a

lemma Reads.fix {x y : Score2 L} (r : Reads x y) (e : g • x = x) : g • y = y := by
  ext t
  simp only [toScore_smul, Score.ge_smul]
  rcases r t with e|e|⟨a, eq⟩
  · rw [e, RankAction.top]
  · rw [e, RankAction.bot]
  · rw [eq]
    exact congrArg (fun z => z.ge a) e

lemma Reads.supp [MulAction Sym L] [RankAction Sym L] {x y : Score2 L} (r : Reads x y) {s} (p : Supports s x) : Supports s y :=
  fun g e => r.fix g (p g e)

lemma Reads.smul {x y : Score2 L} (r : Reads x y) : Reads (g • x) (g • y) := by
  intro t
  simp only [toScore_smul, Score.ge_smul]
  rcases r t with e|e|⟨a, e⟩
  · left; rw [e, RankAction.top]
  · right; left; rw [e, RankAction.bot]
  · exact Or.inr (.inr ⟨a, by rw [e]⟩)

lemma Reads.scale {x y : Score2 L} (r : Reads x y) (a) : Reads x (y.scale a) := by
  intro t
  simp only [toScore_scale]
  rcases le_or_gt a 0 with k|k
  · rw [Score.scale_neg_or_zero _ k,
        show (0:Score L) = Score.constant 0 from rfl, Score.ge_constant]
    split <;> simp
  · rw [Score.ge_scale _ k]
    exact r _

theorem wipe [MulAction Sym L] [RankAction Sym L] (bare : BareProduct L) {h x y : Score2 L}
    (ha : Apart h x) (zero : g • h = h) (one : g • (h + x) = h + x) (r : Reads x y) :
    Tendsto (fun t => dist (h.scale t + g • y) (h.scale t + y)) atTop (𝓝 0) := by
  obtain ⟨s, t, p, q, b, c, d⟩ := ha
  obtain ⟨P, j, k⟩ := bare.fork p q d
  have l : P.leftHom.mapScore2 h = h := by
    ext u
    exact j _ (b.map (fun x => x.ge u) (fun _ => rfl))
  have m (z : Score2 L) (hz : Supports t z) : P.rightHom.mapScore2 z = z := by
    ext u
    exact k _ (hz.map (fun x => x.ge u) (fun _ => rfl))
  have tt u z : P.tensor2 u z = P.leftHom.mapScore2 u + P.rightHom.mapScore2 z := rfl
  refine (stays g bare.one P h x ?_ ?_ y r).congr (fun n => ?_)
  · rw [P.tensor2_zero, l, zero]
  · rw [tt, l, m x c, one]
  · have sc : P.leftHom.mapScore2 (h.scale n) = (P.leftHom.mapScore2 h).scale n :=
      toScore_injective (P.leftHom.mapScore_scale h n)
    rw [tt, m y (r.supp c), sc, l, Score2.smul_add, carry_scale, zero]

end Ramp
end OAI.NumberTheory.Langlands.BlochKato
