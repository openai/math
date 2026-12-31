module

public import OAI.ArithmeticGeometry.Langlands.Viaduct.AddAPI
import OAI.ArithmeticGeometry.Langlands.Viaduct.Riser.Packing
import OAI.NumberTheory.Langlands.ScoreTensorGrid
import OAI.NumberTheory.Langlands.ScoreTensorSlice
import OAI.NumberTheory.Langlands.Degree.HNSlice

/-!
# Window version by padding

Both factors padded with large high weights and much more negative low weights
=> product visibly exhibits the cell between two thresholds as well.
At visible endpoints we can slice projection.
-/

noncomputable section

namespace OAI.ArithmeticGeometry.Langlands.Viaduct.Pad

open NumberTheory.Langlands

section

open scoped RankMetric

variable {L : Type} [CompleteLattice L] [Ranked L] [CutOK L] {a b : L} {h : a ≤ b}

structure Collar (r : ℝ) (a b : L) (F : Score L) : Prop where
  bounds : F.InRange (-100*r) (10*r)
  peak : F.ge (10*r) = a
  upper : F.ge (2*r) = a
  lower : F.ge (-r) = b
  pit : F.ge (-20*r) = b

theorem lift {r : ℝ} (hr : 0 < r) {F : Score (RankIcc h)} (hf : F.InRange (-r) r) :
    ∃ F', Collar r a b F' ∧ F'.slice h = F := by
  let := Ranked.metricSpace L
  let U : Score L := .constant (10*r)
  let D : Score L := .constant (-100*r)
  have cont := (RankIcc.isometry_val h).continuous
  let G := Score.ofLimits (fun t => (F.ge t).val ⊓ U.ge t ⊔ D.ge t)
    (fun _ _ ht => sup_le_sup (inf_le_inf ((RankIcc.le_def ..).mp (F.ge_antitone ht))
      (U.ge_antitone ht)) (D.ge_antitone ht))
    (fun t => (((cont.tendsto _).comp (F.tendsto_ge_left t)).inf_nhds
      (U.tendsto_ge_left t)).sup_nhds (D.tendsto_ge_left t))
    (by simpa using (((cont.tendsto _).comp F.tendsto_ge_atBot).inf_nhds
      U.tendsto_ge_atBot).sup_nhds D.tendsto_ge_atBot)
    (by simpa using (((cont.tendsto _).comp F.tendsto_ge_atTop).inf_nhds
      U.tendsto_ge_atTop).sup_nhds D.tendsto_ge_atTop)
  have bounds : G.InRange (-100*r) (10*r) :=
    ⟨fun _ => le_sup_right, fun t =>
      sup_le inf_le_right (Score.constant_mono (by linarith : -100*r ≤ 10*r) t)⟩
  have mid {t} (ht : -100*r < t) (ht' : t ≤ 10*r) : G.ge t = (F.ge t).val := by
    change _ ⊓ U.ge t ⊔ D.ge t = _
    simp [-neg_mul, U, D, ht.not_ge, ht']
  refine ⟨G, ⟨bounds, ?_, ?_, ?_, ?_⟩, ?_⟩
  · rw [mid (by linarith) le_rfl, hf.ge_eq_bot (by linarith), RankIcc.val_bot]
  · rw [mid (by linarith) (by linarith), hf.ge_eq_bot (by linarith), RankIcc.val_bot]
  · rw [mid (by linarith) (by linarith), hf.ge_eq_top le_rfl, RankIcc.val_top]
  · rw [mid (by linarith) (by linarith), hf.ge_eq_top (by linarith), RankIcc.val_top]
  · refine Score.ext (funext fun t => ?_)
    rw [Score.ge_slice]
    rcases le_or_gt t (-100*r) with ht | ht
    · rw [bounds.ge_eq_top ht, hf.ge_eq_top (by linarith)]
      exact RankIcc.ext (by simp [sup_eq_left.mpr h])
    rcases le_or_gt t (10*r) with ht' | ht'
    · rw [mid ht ht', RankIcc.cut_val]
    · rw [bounds.ge_eq_bot ht', hf.ge_eq_bot (by linarith)]
      exact RankIcc.ext (by simp)

variable {M N : Type}
  [CompleteLattice M] [Ranked M] [CutOK M]
  [CompleteLattice N] [Ranked N] [CutOK N]

theorem terraced (P : IndepPair L M N) {r : ℝ} (hr : 0 < r)
    {F : Score L} {G : Score M} {c d} (hf : Collar r a b F) (hg : Collar r c d G) :
    (P.tensor F G).ge (5*r) = P.rect a d ⊔ P.rect b c ∧
    (P.tensor F G).ge (-r + -r) = P.rect b d := by
  have up {t t' : ℝ} (ht : t' < t) (ht' : -5*r ≤ t') {k : N}
      (h : ∀ x y, t' < x+y → F.ge x ≤ b → G.ge y ≤ d → P.rect (F.ge x) (G.ge y) ≤ k) :
      (P.tensor F G).ge t ≤ k := by
    apply ((P.tensor F G).ge_le_gt ht).trans
    rw [P.gt_tensor]
    refine iSup₂_le fun x y => iSup_le fun hz => ?_
    rcases lt_or_ge (10*r) x with hx | hx
    · simp [hf.bounds.ge_eq_bot hx]
    rcases lt_or_ge (10*r) y with hy | hy
    · simp [hg.bounds.ge_eq_bot hy]
    exact h x y hz ((F.ge_antitone (by linarith)).trans hf.pit.le)
      ((G.ge_antitone (by linarith)).trans hg.pit.le)
  constructor
  · refine le_antisymm (up (t' := 4*r) (by linarith) (by linarith) ?_) ?_
    · intro x y hz hx hy
      rcases le_or_gt (2*r) x with he | he
      · exact (P.rect_mono ((F.ge_antitone he).trans hf.upper.le) hy).trans le_sup_left
      · exact (P.rect_mono hx ((G.ge_antitone (by linarith)).trans hg.upper.le)).trans
          le_sup_right
    · rw [← hf.peak, ← hg.lower, ← hf.lower, ← hg.peak]
      exact sup_le
        ((P.rect_le_ge_tensor ..).trans ((P.tensor F G).ge_antitone (by linarith)))
        ((P.rect_le_ge_tensor ..).trans ((P.tensor F G).ge_antitone (by linarith)))
  · refine le_antisymm (up (by linarith) le_rfl fun _ _ _ => P.rect_mono) ?_
    rw [← hf.lower, ← hg.lower]
    exact P.rect_le_ge_tensor ..

end

variable {W : Ac.{0}} [Tensor W] {B H : WireSys W} [B.Complete] [H.Complete]
  {X : W} {i : B.Emb H}

theorem tight {F : Score (H.pred X)} (hf : F.L1)
    {s a} (ha : F.ge s = i a) :
    (loadAlong (i.rankHom X) F.degree).Tight a := by
  apply Degree.IsOpt.tight (t := s)
  apply (Bearing.best_iff _ hf _ _).mp
  intro x
  rw [WireSys.Emb.rankHom_apply, WireSys.Emb.rankHom_apply, ← i.rk_app x, ← i.rk_app a, ← ha,
    Score.pair_ind_ge hf, mul_comm _ s, add_sub_cancel_right]
  exact Score.pair_ind_sub_le_call hf _ _

theorem window (p : Pane i X) {F : Score (H.pred X)} (hf : F.L1)
    {s t} (ha : F.ge s = p.lo) (hb : F.ge t = p.hi) :
    p.project (F.slice p.whole) = (proj i F).slice p.base := by
  rw [proj, Pane.project, bearing, bearing,
    ← Degree.hn_slice p.base (tight hf (ha.trans p.mapLo.symm)) (tight hf (hb.trans p.mapHi.symm))]
  apply congrArg Degree.hn
  ext x
  rw [Degree.slice_apply, Bearing.load_apply _ (hf.slice _),
    Riser.slice_pair hf, Bearing.load_apply _ hf, Bearing.load_apply _ hf,
    EReal.coe_sub, WireSys.Emb.rankHom_apply _ _ p.a, p.mapLo]
  rfl

public theorem close [B.Independent] [H.Independent] (h : Additive i) : Laminates i := by
  intro X Y p q F G hf hg
  obtain ⟨s, hs, hf⟩ := hf.exists_inRange
  obtain ⟨t, ht, hg⟩ := hg.exists_inRange
  have hr : 0 < s+t+1 := by linarith
  obtain ⟨F, hF, rfl⟩ := lift hr (hf.mono (by linarith) (by linarith))
  obtain ⟨G, hG, rfl⟩ := lift hr (hg.mono (by linarith) (by linarith))
  obtain ⟨ha, hb⟩ := terraced (H.pair X Y) hr hF hG
  rw [← IndepPair.slice_tensor_cell, window p hF.bounds.l2.l1 hF.upper hF.lower,
    window q hG.bounds.l2.l1 hG.upper hG.lower]
  refine (window (p.cell q) (hF.bounds.tensor _ hG.bounds).l2.l1 ha hb).trans ?_
  rw [h hF.bounds.bounded hG.bounds.bounded]
  exact IndepPair.slice_tensor_cell _ _ _ p.base q.base

end OAI.ArithmeticGeometry.Langlands.Viaduct.Pad
