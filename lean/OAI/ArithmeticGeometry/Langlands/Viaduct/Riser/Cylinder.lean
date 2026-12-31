module

public import OAI.ArithmeticGeometry.Langlands.Viaduct.TierAPI
public import OAI.ArithmeticGeometry.Langlands.Viaduct.Projection
import OAI.NumberTheory.Langlands.PP.CutsBasic
import OAI.NumberTheory.Langlands.WireSys.AttainedTest
import OAI.NumberTheory.Langlands.WireSys.Triple
import OAI.Probability.Langlands.Call

/-!
# Projection compatibility with amplification

Net bids on samples are replica-supermodular and continuous for attainment (the
continuity is uniform over positive spectator masses by normalization). Thus there is
a maximizer even against amplified competitors at an ordinary base cut; this implies any
maximizer works also after amplification, and hence HN compatibility.
-/

public section

noncomputable section

namespace OAI.ArithmeticGeometry.Langlands.Viaduct.Riser

open NumberTheory.Langlands

open _root_.Filter _root_.MeasureTheory _root_.Topology
open WireSys
open scoped Ac

variable {W : Ac.{0}} [Tensor W] {H B : WireSys W} [H.Complete]
  {X Y Z : W}

namespace Cylinder

open Probability.Langlands

variable (t : ℝ)

private def bid (F : Score (H.pred X)) (x : H.pred X) : ℝ :=
  F.pair (.ind x) - t * rk x

private theorem bid_map (F : Score (H.pred X)) (x : H.pred X)
    (k : RankHom (H.pred X) (H.pred Y)) :
    bid t (k.mapScore F) (k x) = k.scale * bid t F x := by
  rw [bid, ← k.mapScore_ind, k.pair_mapScore, k.rk_apply, bid]
  ring

private theorem bid_super {F : Score (H.pred X)} (h : F.L1) :
    Supermodular (bid t F) := by
  intro x y
  unfold bid
  linear_combination Score.supermodular_pair_ind h x y + t * (rk_sup_add_rk_inf x y)

private theorem bid_err {F : Score (H.pred X)} (h : F.L1)
    (x y : H.pred X) (u : ℝ) :
    bid t F x ≤ bid t F y + (u + |t|) * dist x y +
      (callPayoff F.law u + callPayoff (F.law.map Neg.neg) u) := by
  have hdist : -(t * (rk x - rk y)) ≤ |t| * rdist x y :=
    (neg_le_abs _).trans (by
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left (abs_rk_sub_le_rdist ..) (abs_nonneg _))
  unfold bid
  rw [dist_eq_rdist]
  linarith [le_of_abs_le (Score.abs_pair_ind_sub_le h x y u)]

variable (i : B.Emb H) (F : Score (H.pred X))

private def offer (a : B.Sample X) : ℝ :=
  bid t ((H.rankCyl a.Y).mapScore F) (i a.p) / B.mass a.Y

private theorem bid_cyl (x : B.pred X) :
    bid t ((H.rankCyl Y).mapScore F) (i (B.ten.cyl Y x)) = B.mass Y * bid t F (i x) := by
  rw [i.app_cyl, ← H.rankCyl_apply, bid_map, rankCyl_scale, i.mass_eq]

private theorem bare (x : B.pred X) :
    offer t i F (Sample.bare x) = bid t F (i x) := by
  dsimp only [offer, Sample.bare]
  rw [bid_cyl, mass_unit, one_mul, div_one]

private theorem append (a : B.Sample X) (h : 0 < B.mass Y) :
    offer t i F (a.append h) = offer t i F a := by
  let k := H.rankCyl12 Y (X := X) (Y := a.Y)
  have hf : (H.rankCyl (a.Y ⊗ₒ Y)).mapScore F =
      k.mapScore ((H.rankCyl a.Y).mapScore F) :=
    Score.ext (funext fun _ => (H.ten.cyl_assoc ..).symm)
  have ha : i (B.ten.cyl12 Y a.p) = k (i a.p) := by simp [k, TensorPP.cyl12]
  dsimp only [offer, Sample.append]
  rw [hf, ha, bid_map, rankCyl12_scale, mass_tensor, ← i.mass_eq,
      mul_comm (B.mass Y), mul_div_mul_right _ _ h.ne']

private theorem prepend (a : B.Sample X) (h : 0 < B.mass Y) :
    offer t i F (a.prepend h) = offer t i F a := by
  let k := H.rankCyl13 Y (X := X) (Z := a.Y)
  have hf : (H.rankCyl (Y ⊗ₒ a.Y)).mapScore F =
      k.mapScore ((H.rankCyl a.Y).mapScore F) :=
    Score.ext (funext fun _ => (H.ten.cyl_assoc ..).symm.trans (Sample.same_point ..))
  have ha : i (B.ten.cyl13 Y a.p) = k (i a.p) := by
    simp [k, TensorPP.cyl13, TensorPP.cyl12]
  dsimp only [offer, Sample.prepend]
  rw [hf, ha, bid_map, rankCyl13_scale, mass_tensor, ← i.mass_eq, mul_div_mul_left _ _ h.ne']

variable {F} (h : F.L1)
include h

private theorem super (a b : B.Sample X) :
    offer t i F a + offer t i F b ≤ offer t i F (a.join b) + offer t i F (a.meet b) := by
  rw [← append _ _ _ a b.pos, ← prepend _ _ _ b a.pos]
  dsimp only [offer, Sample.append, Sample.prepend, Sample.join, Sample.meet]
  rw [← add_div, ← add_div, i.app_sup, i.app_inf]
  exact div_le_div_of_nonneg_right (bid_super t (h.mapScore _) ..) (B.mass_nonneg _)

private theorem bdd : BddAbove (Set.range (offer t i F)) := by
  use callPayoff F.law t
  rintro _ ⟨a, rfl⟩
  rw [offer, bid, div_le_iff₀ a.pos]
  apply (Score.pair_ind_sub_le_call (h.mapScore _) _ _).trans
  rw [RankHom.law_mapScore, rankCyl_scale, ← i.mass_eq, callPayoff_smul_measure,
      ENNReal.toReal_ofReal a.pos.le, mul_comm]

private theorem err (a : B.Sample X) (x : B.pred X) (u : ℝ) :
    offer t i F a ≤ bid t F (i x) + (u + |t|) * a.err x +
      (callPayoff F.law u + callPayoff (F.law.map Neg.neg) u) := by
  rw [offer, div_le_iff₀ a.pos]
  apply (bid_err t (h.mapScore _) _ (i (B.ten.cyl a.Y x)) u).trans
  rw [bid_cyl, i.dist_app, dist_comm, RankHom.law_mapScore, rankCyl_scale, ← i.mass_eq,
      Measure.map_smul _ (by fun_prop), callPayoff_smul_measure, callPayoff_smul_measure,
      ENNReal.toReal_ofReal a.pos.le, Sample.err]
  exact le_of_eq (by field_simp [a.pos.ne'])

private theorem usc {a : ℕ → B.Sample X} {x r} (hc : Sample.Converges a x)
    (hr : Tendsto (fun n => offer t i F (a n)) atTop (𝓝 r)) :
    r ≤ offer t i F (Sample.bare x) := by
  rw [bare]
  have hl := (tendsto_callPayoff_atTop h).add
    (tendsto_callPayoff_atTop (integrable_id_map_neg h))
  rw [add_zero] at hl
  rw [← add_zero (bid ..)]
  refine ge_of_tendsto' (tendsto_const_nhds.add hl) fun u => ?_
  rw [← add_zero (bid ..), ← mul_zero (u + |t|)]
  exact le_of_tendsto_of_tendsto' hr
    ((tendsto_const_nhds.add (hc.tendsto.const_mul _)).add tendsto_const_nhds)
    fun n => err t i h (a n) x u

omit h in
private theorem best [B.Complete] (x : B.pred X) :
    Bearing.Best (i.rankHom X) F t x ↔ ∀ z : B.pred X, bid t F (i z) ≤ bid t F (i x) := by
  simp [Bearing.Best, bid]

theorem best_cyl [B.Attained] {x : B.pred X} (hx : Bearing.Best (i.rankHom X) F t x) :
    Bearing.Best (i.rankHom _) ((H.rankCyl Y).mapScore F) t (B.ten.cyl Y x) := by
  rcases (B.mass_nonneg Y).eq_or_lt with h0 | hpos
  · have he (z : B.pred (X ⊗ₒ Y)) : z = ⊤ := by
      refine eq_of_le_of_rk_ge le_top ?_
      rw [B.rk_top, mass_tensor, ← h0, mul_zero]
      exact B.rk_nonneg z
    intro z
    rw [he z, he (B.ten.cyl _ x)]
  obtain ⟨y, hy, -⟩ := Sample.exists_greatest_maximizer B.sequential (offer t i F)
    (bdd t i h) (super t i h) (fun _ _ _ => usc t i h)
  rw [best] at hx ⊢
  intro z
  rw [bid_cyl, ← div_le_iff₀' hpos]
  apply (hy ⟨_, hpos, z⟩).trans
  rw [bare]
  exact hx y

end Cylinder

variable {F : Score (H.pred X)}

theorem tryIso [B.Complete] (i : B.Emb H) (k r : B.Emb B)
    (e : k.comp r = .id _) (h : F.L1) :
    proj (i.comp k) F = (r.rankHom X).mapScore (proj i F) := by
  refine Bearing.eq_of_best _ h _ fun t x => ?_
  have ek (z : B.pred X) : k (r z) = z := by rw [← k.comp_app, e, Emb.id_app]
  simpa only [proj, RankHom.ge_mapScore, Emb.rankHom_apply, Emb.comp_app,
      ek, Emb.rk_app] using
    (Bearing.opt (i.rankHom X) h t (k x))

variable [B.Attained]

theorem cyl (i : B.Emb H) (Y : W) (h : F.L1) :
    proj i ((H.rankCyl Y).mapScore F) = (B.rankCyl Y).mapScore (proj i F) :=
  Bearing.eq_of_best _ (h.mapScore _) _ fun t =>
    Cylinder.best_cyl t i h (Bearing.opt _ h t)

theorem thin_cyl {i : B.Emb H} (Y : W) {t} (h : F.L1) (ht : Thin i F t) :
    Thin i ((H.rankCyl Y).mapScore F) t := by
  apply (Bearing.thin (i.rankHom _) (h.mapScore _) t).mpr
  rw [← proj, cyl i Y h, ← (B.rankCyl Y (X := X)).mapScore_constant]
  exact (B.rankCyl Y).mapScore_mono ((Bearing.thin _ h _).mp ht)

theorem thin_lcyl {i : B.Emb H} (Y : W) {t} (h : F.L1) (ht : Thin i F t) :
    Thin i ((H.rankLCyl Y).mapScore F) t := by
  let e := tBraid X Y
  intro x
  obtain ⟨z, hz⟩ := (B.iso e).surjective x
  change (B.rankIso e) z = x at hz
  change ((H.rankIso e).mapScore ((H.rankCyl Y).mapScore F)).pair _ ≤ _
  rw [← hz, RankHom.rk_apply, RankPP.rankIso_scale, RankPP.rankIso_apply, i.app_map,
      ← H.rankIso_apply, ← RankHom.mapScore_ind, RankHom.pair_mapScore,
      RankPP.rankIso_scale, one_mul, one_mul]
  exact thin_cyl Y h ht z

end OAI.ArithmeticGeometry.Langlands.Viaduct.Riser
