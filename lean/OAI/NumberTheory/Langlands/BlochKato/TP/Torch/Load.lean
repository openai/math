module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Torch.Bearing
public import OAI.NumberTheory.Langlands.BlochKato.TP.Torch.SceneAPI
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Toric.Deck.Bid
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed.Load
import OAI.NumberTheory.Langlands.BlochKato.TP.Torch.Marked.Flash
import OAI.NumberTheory.Langlands.BlochKato.TP.Torch.Stand
import OAI.NumberTheory.Langlands.Medium
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Reed.RealizationAPI
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.Degree
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.SatDegree

/-!
# Prepare ready pencils in root hubs

Bundle P1's hub loading with the priority argument. Projection code follows
`Hub.foundation_of_sync`.
-/

public noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Torch

open ArithmeticIntersections First Mixed Toric Toric.Axis Toric.Deck Arith RankProjection OrderDual

variable {μ : Type} [Finite μ] {g : ℕ} {T : PlaceTower} {M : Machine (frame g) T}
  {e : μ ≃ Fin g} {F : GField} {a : Vec g} {W V : (frame g).Width}

private lemma fuel {L : Type} [CompleteLattice L] [Ranked L] [CutOK L]
    {P : ScorePair (Cut M W a F) L} (D : Display M e F a W) (b : Bearing D)
    (adm : (M.reed F (axes a) W).Admits P) {r}
    (valid : (M.reed F (axes a) W).Valid r W.w)
    {i : Ix} (hi : 0 ≤ i) :
    Fuel P D.reel F ((M.reed F (axes a) W).index i) := by
  apply Ix.induction hi
  · rw [valid.index_zero]; exact Fuel.bot
  · intro p t ht
    obtain ⟨d, hd, eq⟩ := b p t
    obtain ⟨y, hy⟩ := adm.weight p t
    exact ⟨_, y, ⟨hy, _, hd, eq⟩, by simpa [ht] using valid.gt_weight p t le_rfl⟩
  · intro i j hi hj seed more
    rw [valid.index_sup hi hj]
    exact seed.sup more

private lemma soot (D : Display M e F a W) (d : Dial μ) (h : d.Over F) (t : ℝ) :
    M.d _ ((D.reel.emit d).gt t) = 0 := by
  rw [Cartridge.gt_emit, D.cleared h]

variable {B : Base} [Full B.R] [HaveCanSpec] {k : ℕ}

private lemma matchstick
    {D : Display M e (T.K k) a V} {x : Hub B.R} {r s : ℝ}
    {P : ScorePair (Cut M V a (T.K k)) x.X.Cut}
    (ratio : P.ratio = ((axes a).r (T.K k))⁻¹)
    (res : P.Resonant (M.ar k) (tape (T.K k) (axes a) V) (B.pal (T.K k)) x.X)
    (valid : (M.reed (T.K k) (axes a) V).Valid r V.w)
    (sync : (M.reed (T.K k) (axes a) V).Sync (x.reed (T.K k)) P)
    (good : (x.reed (T.K k)).Valid s V.w)
    (can : ∃ c, Sparks P (T.K k) D.reel c x.X.d) :
    ∃ c, Ember B k D x c := by
  obtain ⟨c, ok⟩ := can
  refine ⟨c, ok.clear, ?_, ?_, ?_⟩
  · intro d hd t
    rw [← ratio]
    exact (ok.marked hd t).rank_dual
  · intro d hd t f hf
    have mv := (Marked.strict (sync.slot valid good hf)).gap (ok.marked hd t)
    rw [← gap_toDual, ← gap_toDual (ofDual ((D.reel.eval d).ge t)), ratio] at mv
    exact mv
  · intro d hd t f hf v H h pos le inc
    have : ((B.pal (T.K k)).spec v).Good := HaveCanSpec.good _
    exact (ok.marked hd t).flash res v sync valid good hf inc pos le

variable [SceneAPI] [ResonanceTheory]

private lemma fire
    (full : M.Full) (ha : Pos a) (hw : 0 < W.w)
    (D : Display M e (T.K k) a W) (b : Bearing D)
    {x : Hub B.R} {P : ScorePair (Cut M W a (T.K k)) x.X.Cut}
    (hx : x.Rooted B.pal (Set.Iic (T.K k)) 1 W.w)
    (hr : M.Return B k (axes a) W ((axes a).r (T.K k))⁻¹ x.X P)
    (cones : HasCones P)
    (hf : (x.reed (T.K k)).Full 1 W.w)
    (hs : (M.reed (T.K k) (axes a) W).Sync (x.reed (T.K k)) P)
    (hv : 0 < V.w) (Dv : Display M e (T.K k) a V)
    {i} (hi : Hop W.w V.w i) :
    ∃ c, Ember B k Dv (x.child i) c := by
  -- Project paired kernels and bills to the child.
  have hw' : (M.reed (T.K k) (axes a) W).Valid _ _ := full.toSlots.valid (m := axes a) (area_pos ha) hw
  have hv' : (M.reed (T.K k) (axes a) V).Valid _ _ := full.toSlots.valid (m := axes a) (area_pos ha) hv
  have hp := M.epic_rad (F := T.K k) (m := axes a) hi
  have hq := x.projG_epic i
  have hk : P.cut (M.gen.map (rad (T.K k) (axes a) W V i)).ker (x.projG i).ker := by
    rw [M.rad_ker hi, Hub.ker_projG hx.works.toValid hi.nn]
    exact hs.index hw' hf.toValid hi.nn
  have hn := (hx.child hi).neutral
  have res := (hr.resonant k).project (M.flat k) (fun _ => HaveCanSpec.good _)
    hr.neutral hn hp hq ⟨_, rfl⟩ ⟨_, x.proj_epic i, rfl⟩ hk
  have pair := hs.project_full hw' hf hv' hi.nn (ofEpic hp) (ofEpic hq) (full.toSlots.steps hi)
    (hk.ofEpic hp hq)
  refine matchstick (P := P.project (ofEpic hp) (ofEpic hq) (hk.ofEpic hp hq))
    ((P.project_ratio _ _ _).trans hr.ratio) res hv' pair.2 pair.1.toValid ?_
  · have : Powered M := ⟨full⟩
    have cost d h t := Ne.symm <| ne_of_lt <| (show (⊥ : EReal) < 0 by simp).trans_eq (soot D d h t).symm
    refine sparks (C := D.reel) (D' := (x.child i).X.degree)
      Dv.reel (hk.ofEpic hp hq) ?_ (blazing (P := P) hr.blends ?_ cost) ?_ ?_
      res.costs hn.nonpos ((x.child i).X.d_top.trans (by rw [hn.deg, EReal.coe_zero])) (soot Dv)
    · change Fuel P D.reel _ ((M.gen.map (rad (T.K k) (axes a) W V i)).pull ⊥)
      rw [Mor.pull_bot, M.rad_ker hi]
      exact fuel D b hr.admits hw' hi.nn
    · intro d hd t
      obtain ⟨z, hz⟩ := D.split hd (-t)
      rw [Cartridge.gt_emit]
      exact ⟨_, hz.ofDual⟩
    · intro i x h
      refine Score.ext_gt fun t => ?_
      rw [RankProjection.score_gt]
      exact (Dv.leg ha h).push (D.leg ha h) hi t
    · intro i x h
      refine (D.leg ha h).mate hw (pair := P) hr.dense (cost _ h.over)
        ⟨0, 1/2, by norm_num, by norm_num⟩ ?_
      intro q hq
      refine cones _ _ _ (flag_over h.2) _ ?_ _
      intro j; rw [Pi.single_apply]; exact ite_nonneg hq.le le_rfl

theorem loadHearth [B.Regular] [GroupingSpec B.R] [ScreenAPI] [WidthTheory] [BidAPI]
    (offer : M.Offer B) (invoice : M.Invoiced)
    (ha : Pos a) (rat : ∀ i, ∃ q : ℚ, (q : ℝ) = a i)
    (b : ∀ (F : GField) W, 0 < W.w → ∀ D : Display M e F a W, Bearing D) :
    Hearth B M e a := by
  have full := offer_full offer
  have pos : 0 < (axes a).ρ := area_pos ha
  refine ⟨full, ?_⟩
  intro k W hw
  obtain ⟨X, P, ret, cones⟩ := BidAPI.bid offer full invoice k ha hw
    (inv_pos.mpr ((axes a).r_pos pos (T.K k)))
  obtain ⟨E, hf, hs, hx⟩ := Mixed.load offer pos hw ret
  obtain ⟨D⟩ := exists_display M full e (T.K k) ha rat W
  refine ⟨_, hx.toRooted, fun V hv Dv i hi => ?_⟩
  exact fire full ha hw D (b _ _ hw D) (x := Hub.ofReed X E) (P := P)
    hx.toRooted ret cones (by rwa [Hub.reed_ofReed]) (by rwa [Hub.reed_ofReed]) hv Dv hi

end OAI.NumberTheory.Langlands.BlochKato.TP.Torch
