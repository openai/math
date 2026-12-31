module

public import OAI.ArithmeticGeometry.Langlands.Viaduct.Gauge
import Mathlib.MeasureTheory.Integral.Bochner.Set
import OAI.NumberTheory.Langlands.AcBasic
import OAI.NumberTheory.Langlands.PP.CutsBasic
import OAI.NumberTheory.Langlands.RankPP.RankIso
import OAI.ArithmeticGeometry.Langlands.Viaduct.Joint.Pair
import OAI.NumberTheory.Langlands.RankedMoments
import OAI.NumberTheory.Langlands.PairInd
import OAI.NumberTheory.Langlands.Score.PairLayer
import OAI.NumberTheory.Langlands.Score.ScoreAffine
import OAI.NumberTheory.Langlands.Score.ScoreBounds
import OAI.NumberTheory.Langlands.ScoreTensorGrid
import OAI.NumberTheory.Langlands.TensorIsomorphisms
import OAI.NumberTheory.Langlands.TensorPP.PPBasic
import OAI.NumberTheory.Langlands.TensorPP.TripleLaws

/-!
# Localization using the regular label

Main result `Pose.local_tensor`: given a mean
high→low test relative to C and `Sums` there, deduce a mean test for tensor sums
even conditionally on motion (and relative to M).
-/

noncomputable section

open OAI.NumberTheory.Langlands

/-!
## Thin amplifiers

`Amp` certifies a *local* pairing bound on samples in s, via a *global* thin flag
on a larger wire. A tag cut y (high) is sure to be present on s upon pinning the
low cut z. Amplifiers for two flags imply one for the tensor sum (assuming `Sums`).
-/

namespace OAI.ArithmeticGeometry.Langlands.Viaduct

open _root_.MeasureTheory Set
open scoped Ac

variable {W : Ac.{0}} [Tensor W] {B H L : WireSys W}
variable {Ω : Type} [TopologicalSpace Ω] {X X' Y Y' : W}
variable [H.Complete]

def Joint.Amp (J : Joint H L Ω) (i : B.Emb H)
    (F : Score (H.pred X)) (u : ℝ) (s : Set Ω) : Prop :=
  ∃ (Y : W) (y : H.pred Y) (z : L.pred Y),
    0 < rk z ∧ (∀ ω ∈ s, J.right ω z ≤ J.left ω y) ∧
    ∃ G : Score (H.pred (X ⊗ₒ Y)),
      G.Bounded ∧ 0 ≤ G ∧ Thin i G u ∧
      ∀ t, H.ten.rect (F.ge t) y ≤ G.ge t

variable {i : B.Emb H} {F : Score (H.pred X)} {u : ℝ}

theorem iso_thin (h : Thin i F u) (e : IsoA X X') :
    Thin i ((H.rankIso e).mapScore F) u := by
  intro y
  obtain ⟨x, rfl⟩ := (B.iso e).surjective y
  rw [PP.iso_apply, RawPP.Hom.app_map]
  rw [← RankPP.rankIso_apply, ← RankPP.rankIso_apply, ← RankHom.mapScore_ind,
    RankHom.pair_mapScore, RankHom.rk_apply, RankPP.rankIso_scale,
    RankPP.rankIso_scale, one_mul, one_mul]
  exact h x

namespace Joint.Amp

open scoped IsoA

variable (X' Y Y') in
def turn : IsoA (Y ⊗ₒ X' ⊗ₒ Y') (X' ⊗ₒ Y ⊗ₒ Y') :=
  (tAssoc ..).symm ≫ᵢₐ (tBraid Y X' ⊗ᵢₐ .refl Y') ≫ᵢₐ tAssoc ..

variable (X X' Y Y') in
def shuffle :
    IsoA ((X ⊗ₒ Y) ⊗ₒ X' ⊗ₒ Y') ((X ⊗ₒ X') ⊗ₒ Y ⊗ₒ Y') :=
  tAssoc .. ≫ᵢₐ (.refl X ⊗ᵢₐ turn X' Y Y') ≫ᵢₐ (tAssoc ..).symm

omit [H.Complete] in
theorem unassoc (x : H.pred X) (y : H.pred Y) (z : H.pred Y') :
    H.map (tAssoc X Y Y').symm.hom (H.ten.rect x (H.ten.rect y z)) =
      H.ten.rect (H.ten.rect x y) z := by
  rw [IsoA.symm_hom, ← H.ten.assoc_rect, PP.map_inv_hom]

omit [H.Complete] in
theorem turn_rect (y : H.pred Y) (x : H.pred X') (z : H.pred Y') :
    H.map (turn X' Y Y').hom (H.ten.rect y (H.ten.rect x z)) =
      H.ten.rect x (H.ten.rect y z) := by
  rw [turn, IsoA.trans_hom, PP.map_seq, unassoc, IsoA.trans_hom, PP.map_seq,
    IsoA.tensor_hom, H.ten.iso_rect, H.ten.braid_rect, IsoA.refl_hom, PP.map_aid,
    H.ten.assoc_rect]

omit [H.Complete] in
theorem shuffle_rect (x : H.pred X) (y : H.pred Y) (x' : H.pred X') (y' : H.pred Y') :
    H.map (shuffle X X' Y Y').hom
      (H.ten.rect (H.ten.rect x y) (H.ten.rect x' y')) =
      H.ten.rect (H.ten.rect x x') (H.ten.rect y y') := by
  rw [shuffle, IsoA.trans_hom, PP.map_seq, H.ten.assoc_rect, IsoA.trans_hom, PP.map_seq,
    IsoA.tensor_hom, H.ten.iso_rect, turn_rect, IsoA.refl_hom, PP.map_aid, unassoc]

variable [H.Independent]

theorem dominate
    {F' : Score (H.pred X')} {G : Score (H.pred (X ⊗ₒ Y))}
    {G' : Score (H.pred (X' ⊗ₒ Y'))} {y : H.pred Y} {y' : H.pred Y'}
    (h : ∀ t, H.ten.rect (F.ge t) y ≤ G.ge t)
    (h' : ∀ t, H.ten.rect (F'.ge t) y' ≤ G'.ge t) (t : ℝ) :
    H.ten.rect (((H.pair X X').tensor F F').ge t) (H.ten.rect y y') ≤
      ((H.rankIso (shuffle X X' Y Y')).mapScore ((H.pair _ _).tensor G G')).ge t := by
  rw [Score.ge_eq_iInf_gt (RankHom.mapScore ..)]
  refine le_iInf₂ fun v hv =>
    (H.ten.rect_mono (Score.ge_le_gt _ hv) le_rfl).trans ?_
  rw [IndepPair.gt_tensor, ← WireSys.pair_rect]
  simp only [IndepPair.iSup_rect]
  refine iSup_le fun a => iSup_le fun b => iSup_le fun hab => ?_
  rw [WireSys.pair_rect, WireSys.pair_rect, ← shuffle_rect, RankHom.gt_mapScore,
    RankPP.rankIso_apply]
  refine H.map_mono _ ((H.ten.rect_mono (h a) (h' b)).trans ?_)
  rw [← WireSys.pair_rect]
  exact IndepPair.rect_le_gt_tensor _ _ _ hab

variable {J : Joint H L Ω} {s : Set Ω}

theorem tensor [L.Independent] {F' : Score (H.pred X')} {u' : ℝ}
    (hs : Sums i) (h : J.Amp i F u s) (h' : J.Amp i F' u' s) :
    J.Amp i ((H.pair X X').tensor F F') (u + u') s := by
  obtain ⟨Y, y, z, hz, hp, G, hb, hn, ht, hd⟩ := h
  obtain ⟨Y', y', z', hz', hp', G', hb', hn', ht', hd'⟩ := h'
  refine ⟨_, H.ten.rect y y', L.ten.rect z z', ?_, ?_, _,
    (hb.tensor _ hb').mapScore _, ?_, iso_thin (hs hb hb' ht ht') _, dominate hd hd'⟩
  · rw [WireSys.rk_rect]
    exact mul_pos hz hz'
  · intro ω hω
    rw [WireSys.Emb.app_rect, WireSys.Emb.app_rect]
    exact (J.world ω).ten.rect_mono (hp ω hω) (hp' ω hω)
  · simpa only [IndepPair.tensor_zero, RankHom.mapScore_zero] using
      (H.rankIso (shuffle X X' Y Y')).mapScore_mono ((H.pair _ _).tensor_mono hn hn')

end Joint.Amp

namespace Beacon

theorem layer_compare {A D : Type} [CompleteLattice A] [Ranked A] [CutOK A]
    [CompleteLattice D] [Ranked D] [CutOK D]
    {f : Score A} {g : Score D} {x : A} {y : D} {c : ℝ} (hc : 0 ≤ c)
    (hf : f.Bounded) (hg : g.Bounded) (ng : 0 ≤ g)
    (h : ∀ t : ℝ, 0 < t → c * rk (x ⊓ f.ge t) ≤ rk (y ⊓ g.ge t)) :
    c * f.pair (.ind x) ≤ g.pair (.ind y) := by
  obtain ⟨a, b⟩ := Score.pair_ind_by_layer hf.l2.l1 x
  obtain ⟨a', b'⟩ := Score.pair_ind_by_layer hg.l2.l1 y
  rw [b, b', ← integral_const_mul]
  refine integral_mono (a.const_mul c) a' fun t => ?_
  dsimp
  rcases le_or_gt t 0 with ht | ht
  · have e := Score.le_def.mp ng t
    rw [Score.zero_def, Score.ge_constant, ite_eq_left ht] at e
    simp only [ht, ↓reduceIte, top_unique e, inf_top_eq, sub_self]
    exact mul_nonpos_of_nonneg_of_nonpos hc (sub_nonpos.mpr (rk_mono inf_le_left))
  · simpa only [ite_eq_right ht.not_ge, sub_zero] using h t ht

end Beacon

variable [L.Complete]
variable [MeasurableSpace Ω] [OpensMeasurableSpace Ω] [CompactSpace Ω]
  {J : Joint H L Ω} {m : Measure Ω} [IsFiniteMeasure m] {s : Set Ω}

theorem Joint.Amp.bound [L.Independent] (ha : J.Amp i F u s) (hs : MeasurableSet s)
    (h : J.Test i m) (hF : F.Bounded) (x : L.pred X) :
    ∫ ω in s, J.pair ω F (.ind x) ∂m ≤ u * rk x := by
  classical
  obtain ⟨Y, y, z, hz, hp, G, hb, hn, ht, hd⟩ := ha
  apply le_of_mul_le_mul_left _ hz
  rw [mul_comm (rk z) (u * _), mul_assoc, ← L.rk_rect, ← integral_indicator hs,
    ← integral_const_mul]
  refine le_trans ?_ (h hb ht _)
  refine integral_mono
    (((J.integrable_pair hF.l2 (Score.bounded_ind _).l2).indicator hs).const_mul _)
    (J.integrable_pair hb.l2 (Score.bounded_ind _).l2) fun ω => ?_
  dsimp only
  rw [indicator_apply, mul_ite, mul_zero, ← ite_zero_mul]
  rw [Joint.pair, Joint.pair, RankHom.mapScore_ind, RankHom.mapScore_ind]
  apply Beacon.layer_compare (by split; exact hz.le; exact le_rfl)
    (hF.mapScore _) (hb.mapScore _)
  · simpa only [RankHom.mapScore_zero] using ((J.left ω).rankHom _).mapScore_mono hn
  intro t _
  rw [RankHom.ge_mapScore, RankHom.ge_mapScore]
  simp only [WireSys.Emb.rankHom_apply]
  split
  · rename_i hω
    rw [mul_comm, ← (J.right ω).rk_app z, ← WireSys.rk_rect]
    refine rk_mono (le_inf ?_ ?_)
    · rw [(J.right ω).app_rect]
      exact (J.world ω).ten.rect_mono inf_le_left le_rfl
    · refine le_trans ?_ ((J.left ω).app_le_app.mpr (hd t))
      rw [(J.left ω).app_rect]
      exact (J.world ω).ten.rect_mono inf_le_right (hp ω hω)
  · rw [zero_mul]
    exact rk_nonneg _

end OAI.ArithmeticGeometry.Langlands.Viaduct

/-!
## Localization

Masking by a gauge cell → amplifier. Normalize by Haar mass.
-/

@[expose] public section

namespace OAI.ArithmeticGeometry.Langlands.Viaduct

open MeasureTheory.Langlands

open _root_.MeasureTheory Set Filter
open scoped Ac _root_.Topology

variable {K : Type} [Group K] [TopologicalSpace K] [MeasurableSpace K]
  [IsTopologicalGroup K] [BorelSpace K] [SecondCountableTopology K] [CompactSpace K]

variable {W : Ac.{0}} [Tensor W] {C M H L : WireSys W} {X X' : W}
variable {Ω : Type} [TopologicalSpace Ω] {J : Joint H L Ω}
  {c : C.Emb M} {i : M.Emb H} {j : M.Emb L} {a : M.RightAct K} {g : Ω → K}
variable [H.Complete] {F : Score (H.pred X)} {F' : Score (H.pred X')} {t t' : ℝ}

/-- Thin under cylinders (will come from thin). -/
def Far (i : M.Emb H) (F : Score (H.pred X)) (t : ℝ) : Prop :=
  ∀ Y : W, Thin i ((H.rankCyl Y).mapScore F) t

-- Amplify on demand, focusing anywhere in motion space, at the price of Haar mass.
private def Lens (J : Joint H L Ω) (ic : C.Emb H) (g : Ω → K)
    (F : Score (H.pred X)) (t : ℝ) : Prop :=
  ∀ ⦃s v⦄, IsCompact s → IsOpen v → s ⊆ v →
    J.Amp ic F ((haarProb K).real v * t) (g ⁻¹' s)

private theorem mask {A : Type} [CompleteLattice A] [Ranked A] [CutOK A]
    {f : Score A} (hf : f.Bounded) (nf : 0 ≤ f) (x : A) :
    ∃ g : Score A, g.Bounded ∧ 0 ≤ g ∧
      ∀ t, 0 < t → g.ge t = f.ge t ⊓ x := by
  obtain ⟨b, hb, bd⟩ := hf.exists_inRange
  have pos : 0 < b + 1 := by positivity
  refine ⟨f ⊓ (Score.ind x).scale (b + 1), hf.inf ((Score.bounded_ind _).scale _), ?_, ?_⟩
  · refine le_inf nf (Score.le_def.mpr fun t => ?_)
    rw [Score.zero_def, Score.ge_constant, Score.ge_scale _ pos, Score.ge_ind]
    simp only [div_le_iff₀ pos, zero_mul]
    split <;> simp
  · intro t ht
    rw [Score.ge_inf, Score.ge_scale _ pos, Score.ge_ind, ite_eq_right (div_pos ht pos).not_ge]
    simp only [div_le_one pos]
    split
    · rfl
    · simp [bd.ge_eq_bot (show b < t by linarith)]

private theorem Far.lens (p : Pose J c i j a g)
    (h : Far i F t) (hf : F.Bounded) (nf : 0 ≤ F) (nt : 0 ≤ t) :
    Lens J (i.comp c) g F t := by
  intro s v hs hv sub
  obtain ⟨Y, q, hq⟩ := p.gauge
  obtain ⟨z, hz, hp⟩ := p.pin hq (fun _ : Unit => hs) (fun _ => hv) (fun _ => sub)
  have nc : 0 ≤ (H.rankCyl Y).mapScore F := by
    simpa only [RankHom.mapScore_zero] using (H.rankCyl Y).mapScore_mono nf
  obtain ⟨G, hb, hn, hge⟩ := mask (hf.mapScore _) nc (H.ten.lcyl X (i (q.cell v)))
  refine ⟨Y, i (q.cell v), z, hz, hp (), G, hb, hn, ?_, ?_⟩
  · intro x
    let b := M.ten.lcyl X (q.cell v) ⊓ c x
    calc
      _ ≤ ((H.rankCyl Y).mapScore F).pair (.ind (i b)) := by
        rw [← one_mul (G.pair _)]
        refine Beacon.layer_compare zero_le_one hb (hf.mapScore _) nc fun u hu => ?_
        dsimp only [b]
        rw [one_mul, hge u hu, RawPP.Hom.app_inf, i.app_lcyl, WireSys.Emb.comp_app]
        exact le_of_eq (congrArg rk (by ac_rfl))
      _ ≤ t * rk b := h Y b
      _ ≤ _ := by
        have bound := hq.lcyl_inf_le (fun k => p.fixed k x) hv.measurableSet
        rw [c.rk_app] at bound
        simpa only [← mul_assoc, mul_comm t ((haarProb K).real v)] using
          mul_le_mul_of_nonneg_left bound nt
  · intro u
    rcases le_or_gt u 0 with hu | hu
    · have e := Score.le_def.mp hn u
      rw [Score.zero_def, Score.ge_constant, ite_eq_left hu] at e
      exact le_top.trans e
    · rw [hge u hu]
      exact le_rfl

private theorem translate_pair {A : Type} [CompleteLattice A] [Ranked A] [CutOK A]
    {f : Score A} (hf : f.Bounded) (x : A) (d : ℝ) :
    (f.addConst d).pair (.ind x) = f.pair (.ind x) + d * rk x := by
  have l := f.realizes_fst (.ind x)
  have r := f.realizes_snd (.ind x)
  have hg := (Score.bounded_ind x).l2
  rw [(l.addConst d).pair r, l.pair r, ← Score.mean_ind x, r.mean]
  simp_rw [add_mul]
  rw [integral_add (l.integrable_mul r hf.l2 hg) ((r.integrable hg.l1).const_mul _),
    integral_const_mul]

private theorem Far.translate (h : Far i F t) (hf : F.Bounded) (d : ℝ) :
    Far i (F.addConst d) (t + d) := by
  intro Y y
  rw [RankHom.mapScore_addConst, translate_pair (hf.mapScore _), add_mul, i.rk_app]
  exact add_le_add_left (h Y y) _

private theorem Far.focus (p : Pose J c i j a g) (h : Far i F t) (hf : F.Bounded) :
    ∃ d, Lens J (i.comp c) g (F.addConst d) (t + d) := by
  obtain ⟨b, -, hb⟩ := hf.exists_inRange
  let d := max b (-t)
  refine ⟨d, (h.translate hf d).lens p (hf.addConst d) ?_ ?_⟩
  · exact (Score.constant_mono (by linarith [show b ≤ d from le_max_left ..])).trans (hb.addConst d).1
  · exact neg_le_iff_add_nonneg'.mp (le_max_right ..)

variable [T2Space K] [L.Complete] [L.Independent]
variable [CompactSpace Ω] [MeasurableSpace Ω] [OpensMeasurableSpace Ω]
  {m : Measure Ω} [IsProbabilityMeasure m]

/-- Test, locally in motion space. -/
def Joint.Local (J : Joint H L Ω) (g : Ω → K) (m : Measure Ω)
    (F : Score (H.pred X)) (t : ℝ) : Prop :=
  ∀ ⦃s : Set K⦄, IsCompact s → ∀ x : L.pred X,
    ∫ ω in g ⁻¹' s, J.pair ω F (.ind x) ∂m ≤ (haarProb K).real s * t * rk x

private theorem Lens.localize {ic : C.Emb H} (hg : Continuous g)
    (h : Lens J ic g F t) (hm : J.Test ic m) (hf : F.Bounded) :
    J.Local g m F t := by
  intro s hs x
  by_contra! bad
  have sm := hg.measurable hs.measurableSet
  have fin := measure_lt_top (haarProb K) s
  -- Still failing even if using Haar mass of an open superset.
  have ct := ((ENNReal.tendsto_toReal fin.ne).mul_const t).mul_const (rk x)
  obtain ⟨b, hb, sub⟩ := exists_Ico_subset_of_mem_nhds
    (ct (gt_mem_nhds bad)) ⟨_, fin⟩
  obtain ⟨v, hsv, hv, vb⟩ := s.exists_isOpen_lt_of_lt b hb
  exact not_lt.mpr ((h hs hv hsv).bound sm hm hf x)
    (sub ⟨measure_mono hsv, vb⟩)

/-- Any testing measure projects to Haar measure. -/
theorem Pose.haar (p : Pose J c i j a g) (hm : J.Test (i.comp c) m) :
    MeasurePreserving g m (haarProb K) := by
  have hf : Far i (X := tUnit W) (.constant 1) 1 := by
    intro Y y
    rw [RankHom.mapScore_constant, Score.constant_pair, Score.mean_ind, i.rk_app]
  have hl := (hf.lens p (Score.bounded_constant _) (Score.constant_mono zero_le_one)
    zero_le_one).localize p.continuous hm (Score.bounded_constant _)
  have hg := p.continuous.measurable
  have := (Measure.isProbabilityMeasure_map_iff (μ := m) hg.aemeasurable).mpr inferInstance
  refine ⟨hg, Measure.eq_of_le_of_isProbabilityMeasure (Measure.le_iff.mpr fun t ht => ?_)⟩
  rw [ht.measure_eq_iSup_isCompact]
  refine iSup_le fun s => iSup_le fun sub => iSup_le fun hs =>
    le_trans ?_ (measure_mono sub)
  rw [Measure.map_apply hg hs.measurableSet,
    ← ENNReal.toReal_le_toReal (measure_ne_top _ _) (measure_ne_top _ _)]
  simpa only [Joint.pair, RankHom.mapScore_constant, RankHom.mapScore_ind,
    Score.constant_pair, Score.mean_ind, WireSys.Emb.rankHom_apply, WireSys.Emb.rk_app,
    WireSys.rk_top, WireSys.mass_unit, mul_one, setIntegral_const, smul_eq_mul, Measure.real]
    using hl hs ⊤

private theorem untranslate (p : Pose J c i j a g) (hm : J.Test (i.comp c) m)
    (hf : F.Bounded) (d : ℝ) (h : J.Local g m (F.addConst d) (t + d)) :
    J.Local g m F t := by
  intro s hs x
  have step ω : J.pair ω (F.addConst d) (.ind x) = J.pair ω F (.ind x) + d * rk x := by
    rw [Joint.pair, Joint.pair, RankHom.mapScore_addConst, RankHom.mapScore_ind,
      translate_pair (hf.mapScore _), WireSys.Emb.rankHom_apply, WireSys.Emb.rk_app]
  specialize h hs x
  simp_rw [step] at h
  rw [integral_add (J.integrable_pair hf.l2 (Score.bounded_ind _).l2) (integrable_const _),
    setIntegral_const, (p.haar hm).measureReal_preimage hs.measurableSet.nullMeasurableSet,
    smul_eq_mul] at h
  linarith

theorem Pose.local_far (p : Pose J c i j a g)
    (hm : J.Test (i.comp c) m) (hf : F.Bounded) (h : Far i F t) :
    J.Local g m F t := by
  obtain ⟨d, h⟩ := h.focus p hf
  exact untranslate p hm hf d (h.localize p.continuous hm (hf.addConst _))

theorem Pose.local_tensor [H.Independent] (p : Pose J c i j a g)
    (hm : J.Test (i.comp c) m) (add : Sums (i.comp c))
    (hf : F.Bounded) (hf' : F'.Bounded) (h : Far i F t) (h' : Far i F' t') :
    J.Local g m ((H.pair X X').tensor F F') (t + t') := by
  obtain ⟨d, h⟩ := h.focus p hf
  obtain ⟨d', h'⟩ := h'.focus p hf'
  have b := hf.tensor (H.pair X X') hf'
  refine untranslate p hm b d (untranslate p hm (b.addConst d) d' ?_)
  refine Lens.localize p.continuous ?_ hm ((b.addConst d).addConst d')
  intro s v hs hv sub
  rw [← IndepPair.tensor_addConst_left, ← IndepPair.tensor_addConst_right,
    show t + t' + d + d' = (t + d) + (t' + d') by ring, mul_add]
  exact Joint.Amp.tensor add (h hs hv sub) (h' hs hv sub)

end OAI.ArithmeticGeometry.Langlands.Viaduct
