module

public import OAI.ArithmeticGeometry.Langlands.Viaduct.TierAPI
import OAI.ArithmeticGeometry.Langlands.Viaduct.Riser.Rising
import OAI.NumberTheory.Langlands.ScoreClip

/-!
# From one-sided test to projection bounds

If a high bid earns more on a low cut than its projected bid, extract a profitable tier.
There it beats a flat bid at the tier price, but is thin at that price, contradicting
the test. Integrate layers to conclude.
-/

noncomputable section

namespace OAI.ArithmeticGeometry.Langlands.Viaduct.Riser

open NumberTheory.Langlands

open _root_.MeasureTheory WireSys

variable {W : Ac.{0}} [Tensor W] {H L B : WireSys W} [H.Complete] [L.Complete]
  {Ω : Type} [TopologicalSpace Ω] [MeasurableSpace Ω] [CompactSpace Ω]
  [OpensMeasurableSpace Ω]
  {J : Joint H L Ω} {m : Measure Ω} [IsProbabilityMeasure m]
  {X : W} {F : Score (H.pred X)} {G : Score (L.pred X)}

section

variable [B.Attained] [B.HasTransverse] {i : B.Emb H} {j : B.Emb L}

theorem single_cut (hm : J.Test i m) (ha : J.Agree i j)
    (hF : F.Bounded) (x : L.pred X) :
    pay J m F x ≤ ((j.rankHom X).mapScore (proj i F)).pair (.ind x) := by
  obtain ⟨_, _, hF⟩ := hF
  by_contra! h
  obtain ⟨t, -, Y, D, y, -, hd, -, ht, hy⟩ := extract (μ := m) (x := x)
    ha hF (le_refl 0) (by simpa using h)
  rw [add_zero] at hy
  exact hy.not_ge (hm hd ht y)

theorem single (hm : J.Test i m) (ha : J.Agree i j)
    (hF : F.Bounded) (hG : G.Bounded) :
    ∫ ω, J.pair ω F G ∂m ≤ ((j.rankHom X).mapScore (proj i F)).pair G := by
  have hb : (proj i F).L2 := Bearing.l2 _ rfl hF.l2
  obtain ⟨ig, hg⟩ := J.pair_by_layer m hF hG
  obtain ⟨iu, hu⟩ := (hb.mapScore (j.rankHom X)).pair_by_layer hG.l2
  rw [hg, hu]
  refine integral_mono ig iu fun t => ?_
  have e : ((j.rankHom X).mapScore (proj i F)).mean = F.mean := by
    simp [proj, Bearing.mean _ hF.l2.l1]
  rw [Score.pairLayer, e]
  exact sub_le_sub (single_cut hm ha hF _) le_rfl

private theorem pair_bound {A : Type} [CompleteLattice A] [Ranked A] [CutOK A]
    {F G : Score A} (hF : F.L2) (hG : G.L2) {t : ℝ}
    (hf : F ≤ .constant t) (hg : 0 ≤ G) :
    F.pair G ≤ t * G.mean := by
  have f := F.realizes_fst G
  have g := F.realizes_snd G
  rw [f.pair g, g.mean, ← integral_const_mul]
  apply integral_mono_ae (f.integrable_mul g hF hG) ((g.integrable hG.l1).const_mul _)
  filter_upwards [(f.le_iff ((F.pairGrid G).realizes_constant t)).mp hf,
    ((F.pairGrid G).realizes_zero.le_iff g).mp hg] with x h₁ h₂
  exact mul_le_mul_of_nonneg_right h₁ h₂

theorem test_iff_commute (ha : J.Agree i j) :
    J.Test i m ↔ J.Commutes i j m := by
  constructor
  · intro hm X F G hF hG
    refine (single hm ha hF hG).trans ?_
    rw [Score.pair_comm _ G, Score.pair_comm _ (proj j G)]
    exact Bearing.major _ rfl hG.l2 (Bearing.l2 _ rfl hF.l2)
  · intro hc X F t hF ht y
    refine (hc hF (Score.bounded_ind y)).trans ?_
    have ib := Score.inRange_ind y
    unfold proj
    refine (pair_bound (Bearing.l2 _ rfl hF.l2) (Bearing.l2 _ rfl ib.l2)
      ((Bearing.thin (i.rankHom X) hF.l2.l1 t).mp ht) (Bearing.inRange _ rfl ib).1).trans_eq ?_
    rw [Bearing.mean _ ib.l2.l1, Score.mean_ind]

theorem test_swap (hm : J.Test i m) (ha : J.Agree i j) :
    J.swap.Test j m := by
  rw [test_iff_commute ha] at hm
  rw [test_iff_commute ha.swap]
  intro X F G hF hG
  simp only [Joint.pair_swap]
  rw [Score.pair_comm]
  exact hm hG hF

theorem point_bounded {ω : Ω} (hm : J.Test i (Measure.dirac ω)) (ha : J.Agree i j)
    (hF : F.Bounded) :
    proj (J.right ω) (((J.left ω).rankHom X).mapScore F) =
    (j.rankHom X).mapScore (proj i F) := by
  let G := (j.rankHom X).mapScore (proj i F)
  have hG : G.L1 := (Bearing.l1 _ F).mapScore _
  refine Bearing.eq_of_best _ (hF.l2.l1.mapScore _) G fun t y => ?_
  have sharp : J.pair ω F (.ind (G.ge t)) = G.pair (.ind (G.ge t)) := by
    rw [show G.ge t = j ((proj i F).ge t) from rfl, ha.pair_ind_right]
    unfold G
    rw [← j.rankHom_apply, ← RankHom.mapScore_ind, RankHom.pair_mapScore,
        Emb.rankHom_scale, one_mul]
    exact Bearing.sharp_cut _ hF.l2.l1 (Bearing.opt (i.rankHom X) hF.l2.l1 t)
  have h := single_cut hm ha hF y
  rw [pay, integral_dirac' _ _
    (J.continuous_pair hF.l2 (Score.bounded_ind _).l2).stronglyMeasurable] at h
  simp only [Joint.pair, RankHom.mapScore_ind] at h sharp
  apply (sub_le_sub h le_rfl).trans
  rw [sharp, Score.pair_ind_ge hG, mul_comm _ t, add_sub_cancel_right]
  exact Score.pair_ind_sub_le_call hG y t

end

private def bproj (i : H.Emb L) (F : Score2 (L.pred X)) : Score2 (H.pred X) :=
  ⟨proj i F, Bearing.l2 _ rfl F.l2⟩

private theorem cont_bproj (i : H.Emb L) : Continuous (bproj (X := X) i) :=
  (LipschitzWith.of_dist_le_mul (K := 1) fun F G => by
    rw [NNReal.coe_one, one_mul]
    exact Bearing.d2 (i.rankHom X) rfl F.l2 G.l2).continuous

private theorem cont_map (i : H.Emb L) : Continuous (i.rankHom X).mapScore2 :=
  (isometry_iff_dist_eq.mpr fun F G => by simp [Score2.dist_eq]).continuous

theorem point [B.Attained] [B.HasTransverse] {i : B.Emb H} {j : B.Emb L}
    {ω : Ω} (hm : J.Test i (Measure.dirac ω)) (ha : J.Agree i j)
    (hF : F.L2) :
    proj (J.right ω) (((J.left ω).rankHom X).mapScore F) =
    (j.rankHom X).mapScore (proj i F) := by
  let x : Score2 (H.pred X) := ⟨F, hF⟩
  have cl := isClosed_eq ((cont_bproj (X := X) (J.right ω)).comp (cont_map (J.left ω)))
    ((cont_map j).comp (cont_bproj i))
  change Score2.toScore (bproj _ (((J.left ω).rankHom X).mapScore2 x)) =
    Score2.toScore ((j.rankHom X).mapScore2 (bproj i x))
  refine congrArg _ (cl.mem_of_tendsto x.tendsto_clip_symm (.of_forall fun t => ?_))
  exact Score2.ext (congrArg Score.ge (point_bounded hm ha (F.bounded_clip (-t) t)))

end OAI.ArithmeticGeometry.Langlands.Viaduct.Riser

namespace OAI.ArithmeticGeometry.Langlands.Viaduct

public theorem tierKit : TierKit where
  l1 := fun i F => Bearing.l1 (i.rankHom _) F
  mean := fun i => fun h => Bearing.mean (i.rankHom _) h
  opt := fun i => fun h t x => Bearing.opt (i.rankHom _) h t x
  threshold := fun i => fun h t => Bearing.sharp_cut _ h (Bearing.opt (i.rankHom _) h t)
  thin_iff := fun i => fun h => Bearing.thin (i.rankHom _) h _
  nonneg := fun i => fun h => Bearing.nonneg (i.rankHom _) rfl h
  inRange := fun i => fun h => Bearing.inRange (i.rankHom _) rfl h
  bounded := fun i => fun h => Bearing.bounded (i.rankHom _) rfl h
  l2 := fun i => fun h => Bearing.l2 (i.rankHom _) rfl h
  major := fun i => fun h hz => Bearing.major (i.rankHom _) rfl h hz
  pair_self := fun i => fun h => Bearing.square (i.rankHom _) rfl h
  obtuse := fun i => fun h hz => Bearing.obtuse (i.rankHom _) rfl h hz
  d2 := fun i => fun h h' => Bearing.d2 (i.rankHom _) rfl h h'
  tryIso := fun i => fun k r => Riser.tryIso i k r
  cyl := fun i => fun Y h => Riser.cyl i Y h.l1
  thin_cyl := fun Y => fun h => Riser.thin_cyl Y h.l2.l1
  thin_lcyl := fun Y => fun h => Riser.thin_lcyl Y h.l2.l1
  single := fun hm ha => fun hF hG => Riser.single hm ha hF hG
  test_iff_commute := fun _ => fun ha => Riser.test_iff_commute ha
  test_swap := fun hm ha => Riser.test_swap hm ha
  point := fun hm ha => fun hF => Riser.point hm ha hF
  flatten := fun hm ha => fun _ he => Riser.flatten hm ha he

end OAI.ArithmeticGeometry.Langlands.Viaduct

