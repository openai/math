module

public import OAI.NumberTheory.Langlands.AF.SubVia
public import OAI.NumberTheory.Langlands.FundamentalCurve.AtlasMap
public import OAI.NumberTheory.Langlands.FundamentalCurve.SourceAPI
public import OAI.NumberTheory.Langlands.FundamentalCurve.PersistenceCuts
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Diagonal.Diagonal
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.KernelAPI
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.KernelPersistence
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bridge.CutOps
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.BundleMap

/-!
# Persistent assays by sections with clear cuts
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Tower

open scoped Ac

open ArithmeticIntersections


open Arith Filter Topology

theorem _root_.OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Diagonal.cutTensor {R S : Arith} {I : Type} {U : UFrame I}
    {m : Map R S} {p : Passage U (fun _ => R) S} (d : Diagonal p m)
    (X Y : R.Bundle) (q : (X.tensor Y).Cut) :
    ((d.bridge X).tensor (d.bridge Y)).Cut (fun _ => q)
      (m.g.subVia (m.tg.mul X.gen Y.gen).symm q) := by
  have h := d.cut (X.tensor Y) q
  rw [d.tensor, Bridge.via_Cut_iff, TMap.mul_hom] at h
  rwa [AF.subVia, IsoA.symm_hom, ← IsoA.pull_eq_push]

variable [LevelSourceAPI] [PersistenceAPI]
  {B B' : Base} [B.Valid] [B'.Valid] [B.R.Ambient] [B'.R.Ambient]
  {T : Tower B} [T.Valid] [SecondCountableTopology T.K]
  {m : Map B.R B'.R} {X : B.R.N} {q : (B.R.ofN X).Cut}

theorem map_core_act (hm : m.Strong) (hp : B.Preserves B' m)
    (hq : T.sample.Core (B.R.ofN X) q) :
    (T.map B' m).sample.Core (m.bundle (B.R.ofN X)) (m.g.sub q) ∧
      ∀ z, (T.map B' m).sample.act (m.bundle (B.R.ofN X)) z (m.g.sub q) =
        m.g.sub (T.sample.act (B.R.ofN X) z q) := by
  let := T.map_valid hm hp
  let L : T.Level := .full
  let L' : (T.map B' m).Level := .full
  have hc : hm.wireEmb.Carries L.D L'.D := PersistenceAPI.full T hm hp
  have hmem := (L.mem_iff_core (Y := X) q).mpr hq
  constructor
  · have h := hc.maps hmem
    rw [L'.mem_iff_core, hm.wireEmb_app] at h
    exact h
  · intro z
    have h := hc.eval z hmem
    rw [L.eval_eq_act, L'.eval_eq_act, hm.wireEmb_app, hm.wireEmb_app] at h
    exact h

variable [KernelAPI] [AtlasMapAPI]
    (A : T.Atlas) [A.Valid] {w : ℝ}

theorem Atlas.map_sections (hm : m.Strong) (hp : B.Preserves B' m)
    (hw : 0 ≤ w) (hq : T.sample.Core (B.R.ofN X) q) :
    m.g.subVia (m.tg.mul (B.R.ofN X).gen (A.tape.T w).gen).symm
      (A.label.source.sections T.sample w (B.R.ofN X) q) =
      (A.map B' m).label.source.sections (T.map B' m).sample w
        (m.bundle (B.R.ofN X)) (m.g.sub q) := by
  let := T.map_valid hm hp
  let := AtlasMapAPI.atlas_valid A hm hp
  have ha : A.label.source.Good T.sample 1 := A.isTape.source_good
  have hb : (A.map B' m).label.source.Good (T.map B' m).sample 1 :=
    (A.map B' m).isTape.source_good
  obtain ⟨hq',he⟩ := map_core_act hm hp hq
  refine ha.sectionLaws.map_sections hb.sectionLaws ha.source.mult_pos hb.source.mult_pos
    hw hw hq hq' _ (m.exactG.subVia_inf _) (m.g.subVia_top _) 1 zero_lt_one
    (fun x y => by rw [one_mul]; exact (m.gap_subVia _ x y).le) ?_
  refine .of_forall fun f z => ?_
  unfold KernelSource.test
  rw [Map.subVia_mul_boxPlus, he]
  exact congrArg _ (AtlasMapAPI.atlas_kernel A hm hp _ _).symm

omit [LevelSourceAPI] [PersistenceAPI] [KernelAPI] [AtlasMapAPI] in
private theorem capacity_error {R : Arith} [R.Coherent] {Z : R.Bundle} (hn : Z.Neutral)
    {a y : Z.Cut} (hy : Z.Clear y) {d ε : ℝ} (hd : ↑d ≤ Z.d a) (hw : 0 < w)
    (he : -d < ε * w) :
    |rk (a ⊓ y) - Z.degree.capacity (a ⊓ y) w / w| < ε := by
  have hlow : ↑d ≤ Z.degree (a ⊓ y) := by
    have h := Z.d_add_d_le a y
    rw [show Z.d y = 0 from hy, add_zero] at h
    exact hd.trans (h.trans (add_le_of_nonpos_left (hn.nonpos _)))
  have h1 := Z.degree.le_capacity w le_rfl hlow
  have h2 : Z.degree.capacity (a ⊓ y) w ≤ rk (a ⊓ y) * w := by
    refine Z.degree.capacity_le_of_forall fun x hx d hd => ?_
    rw [mul_comm _ w]
    exact (add_le_of_nonpos_left (EReal.coe_nonpos.mp (hd.trans (hn.nonpos x)))).trans
      (mul_le_mul_of_nonneg_left (rk_mono hx) hw.le)
  rw [abs_of_nonneg (sub_nonneg.mpr ((div_le_iff₀ hw).mpr h2)),
    sub_lt_comm, lt_div_iff₀ hw]
  linarith

/-- Uniform latest-axis estimate for a fixed rational latest cut and any
auxiliary cut which becomes clear in the limit. -/
theorem Atlas.assay_error {I : Type} {U : UFrame I}
    {p : Passage U (fun _ => B.R) B'.R} (D : Diagonal p m) (hp : B.Preserves B' m)
    (hq : T.sample.Core (B.R.ofN X) q)
    {r : I → (B.R.ofN X).Cut} {y : (m.bundle (B.R.ofN X)).Cut}
    (hr : (D.bridge (B.R.ofN X)).Cut r y)
    (hy : (m.bundle (B.R.ofN X)).Clear y)
    {d ε : ℝ} (hd : ↑d ≤ (B.R.ofN X).d q) (hw : 0 < w) (he : -d < ε * w) :
    ∀ᶠ i in U.f,
      |rk (q ⊓ r i) - rk (A.label.source.sections T.sample w (B.R.ofN X) q ⊓
        (r i).tensor ⊤) / (A.tape.mult * w)| < ε := by
  let := T.map_valid D.strong hp
  let := AtlasMapAPI.atlas_valid A D.strong hp
  let Z := m.bundle (B.R.ofN X)
  let k' := (A.map B' m).label.source
  let s' := (T.map B' m).sample
  have hb : k'.Good s' 1 := (A.map B' m).isTape.source_good
  have ha : s'.Core Z (m.g.sub q) := (map_core_act D.strong hp hq).1
  have hy' := hb.sample.action.core_clear ha.neutral hy
  have hc := D.cutTensor (B.R.ofN X) (A.tape.T w)
    (A.label.source.sections T.sample w (B.R.ofN X) q)
  rw [A.map_sections D.strong hp hw.le hq] at hc
  have hs : k'.sections s' w Z (m.g.sub q) ⊓ y.tensor ⊤ =
      k'.sections s' w Z (m.g.sub q ⊓ y) := by
    rw [hb.sectionLaws.sections_inf hw.le ha hy',
      hb.sectionLaws.sections_clear hw.le ha.neutral hy, Sb.tensor_top]
  have hsec := hc.inf (hr.tensor (D.bridge _).Cut_top)
  rw [hs] at hsec
  have hcap := hsec.tendsto_rk.div_const (k'.mult * w)
  rw [hb.sectionLaws.rk_sections hw.le (hb.sample.action.core_inf ha hy'),
    mul_div_mul_left _ _ hb.source.mult_pos.ne'] at hcap
  have hd' : ↑d ≤ Z.d (m.g.sub q) :=
    hd.trans (D.strong.d (B.R.ofN X) q).symm.le
  exact (((D.cut _ q).inf hr).tendsto_rk.sub hcap).abs.eventually
    (gt_mem_nhds (capacity_error ha.neutral hy hd' hw he))

end OAI.NumberTheory.Langlands.FundamentalCurve.Tower
