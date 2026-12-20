module
public import OAI.NumberTheory.HeckeWeil.AR.CutLaw
public import OAI.NumberTheory.BSD.RADCOM.C04.Jet.Rate
public import OAI.NumberTheory.BSD.RADCOM.C04.Jet.Packet
import OAI.NumberTheory.BSD.RADCOM.C04.First.Paint

/-!
# Aggregating events across colors
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Jet

open First Set Tape OAI.NumberTheory.HeckeWeil.AR MeasureTheory

variable {T : First} [T.Valid] {E : Curve} {ι : Type} [Fintype ι] [DecidableEq ι]

namespace Page

variable {w : ℝ} {B : Box}

lemma event_empty' (p : Page T E ι) (hw : B.mass ≤ w) (C P) : p.event w B C P ∅ = ⊥ := by
  simp [event, rows_empty, T.paint_bot _ hw]

lemma event_univ' (p : Page T E ι) (hw : B.mass ≤ w) (C P) :
    p.event w B C P univ = p.packet w B C := by
  simp [event, rows_univ, packet, T.paint_top _ hw]

omit [T.Valid] in
lemma event_paint_congr (p : Page T E ι) (w) (B : Box) (C P) {U V}
    (h : ∀ g ∈ C, ∀ u ∈ Ioc 0 B.h, p.rows (P g) U u = p.rows (P g) V u) :
    p.event w B C P U = p.event w B C P V :=
  iSup_congr fun g => iSup_congr fun hg =>
    T.paint_congr w g fun u hu => .of_forall fun k => congrFun (h g hg u hu) k

namespace Valid

variable [JetRowThm] {p : Page T E ι} (hp : p.Valid)
variable {P : Labels T E ι} {U V : Event ι}

include hp

omit [T.Valid] [JetRowThm] in
lemma event_eq (w) (B : Box) (C P) {U V}
    (h : ∀ u ∈ Ioc 0 B.h, ∀ y, indoor p.span y → ((u,y) ∈ U ↔ (u,y) ∈ V)) :
    p.event w B C P U = p.event w B C P V :=
  p.event_paint_congr _ _ _ _ fun _ _ u hu =>
    le_antisymm (hp.rows_le _ fun y hy => (h u hu y hy).mp)
      (hp.rows_le _ fun y hy => (h u hu y hy).mpr)

lemma event_le (hw : B.mass ≤ w) {A} (hA : A ≤ B) (C)
    (hP : Named T P) (hU : Desc U) (hV : Desc V)
    (h : ∀ u ∈ Ioc 0 A.h, ∀ y, indoor p.span y → (u,y) ∈ U → (u,y) ∈ V) :
    p.event w A C P U ≤ p.event w B C P V :=
  iSup_mono fun g => iSup_mono fun _ =>
    T.paint_mono hA hw g (hp.portrait (hP g) hU _) (hp.portrait (hP g) hV _)
      (fun u hu => .of_forall (hp.rows_le _ (h u hu)))

lemma rows_inside (hw : B.mass ≤ w) (hP : Named T P) (hU : Desc U) (g) :
    T.paint w B g (p.rows (P g) U) ≤ T.slot p.dim w B g :=
  T.paint_le hw g (hp.portrait (hP g) hU _)

lemma event_inside (hw : B.mass ≤ w) (C) (hP : Named T P) (hU : Desc U) :
    p.event w B C P U ≤ p.packet w B C :=
  iSup_mono fun g => iSup_mono fun _ => hp.rows_inside hw hP hU g

lemma len_paint (hw : B.mass ≤ w) (g) {P}
    (hP : ∀ i, P i ∈ E.rational T.K) (hU : IsLowerSet U) :
    len (T.paint w B g (p.rows P U)) =
      p.dim.ratio * B.ell * (fiber B.h p.span).real U := by
  rw [T.len_paint hw g (hp.portrait hP (desc hU) _)]
  simp_rw [hp.rows_ratio _ hU]
  rw [integral_const_mul, fiber_real_eq hU B.h_nonneg,
    intervalIntegral.integral_of_le B.h_nonneg]
  ring

lemma len_event (hw : B.mass ≤ w) (C) (hP : Named T P) (hU : IsLowerSet U) :
    len (p.event w B C P U) = p.scale C * B.ell * (fiber B.h p.span).real U := by
  rw [event, (p.slot_indep hw).len_biSup_const C
    (fun g _ => hp.rows_inside hw hP (desc hU) g)
    (fun g _ => hp.len_paint hw g (hP g) hU)]
  rw [scale]; ring

lemma complemented (hw : B.mass ≤ w) (C) (hP : Named T P) (hU : Desc U) :
    IsComplemented (p.event w B C P U) :=
  p.complemented_inside hw C (fun g _ => hp.rows_inside hw hP hU g)
    fun g _ => T.complemented_paint hw g (hp.portrait (hP g) hU _)

lemma event_union (hw : B.mass ≤ w) (C) (hP : Named T P) (hU : Desc U) (hV : Desc V) :
    p.event w B C P (U ∪ V) = p.event w B C P U ⊔ p.event w B C P V := by
  simp only [event, ← iSup_sup_eq, p.rows_union]
  exact iSup_congr fun g => iSup_congr fun _ =>
    (T.paint_sup hw g (hp.portrait (hP g) hU _) (hp.portrait (hP g) hV _)).symm

lemma event_inter (hw : B.mass ≤ w) (C) (hP : Named T P) (hU : Desc U) (hV : Desc V) :
    p.event w B C P (U ∩ V) = p.event w B C P U ⊓ p.event w B C P V := by
  rw [event, event, event, (p.slot_indep hw).biSup_inf_biSup C C
    (fun g _ => hp.rows_inside hw hP hU g) (fun g _ => hp.rows_inside hw hP hV g),
    inter_self]
  refine iSup_congr fun g => iSup_congr fun _ => ?_
  rw [p.rows_inter]
  refine (T.paint_inf hw g (hp.portrait (hP g) hU _) (hp.portrait (hP g) hV _) ?_).symm
  rw [← p.rows_inter]
  exact hp.portrait (U := U ∩ V) (hP g) (fun _ _ _ h hm => ⟨hU h hm.1, hV h hm.2⟩) _

lemma event_restrict (hw : B.mass ≤ w) {A} (hA : A ≤ B) {C D} (hD : D ⊆ C)
    (hP : Named T P) (hU : Desc U) :
    p.event w B C P U ⊓ p.packet w A D = p.event w A D P U := by
  rw [event, packet, (p.slot_indep hw).biSup_inf_biSup C D
    (fun g _ => hp.rows_inside hw hP hU g)
    (fun g _ => T.slot_mono p.dim (B.mass_nonneg.trans hw) hA g),
    inter_eq_self_of_subset_right hD]
  exact iSup_congr fun g => iSup_congr fun _ =>
    T.paint_restrict hA hw g (hp.portrait (hP g) hU _)

lemma event_subdivide (hw : B.mass ≤ w)
    {κ : Type} [Finite κ] {f : κ → Band} (hf : B.band.Subdivision f) (C)
    (hP : Named T P) (hU : Desc U) :
    (⨆ j, p.event w (B.withBand (f j)) C P U) = p.event w B C P U := by
  unfold event
  rw [iSup_comm]
  refine iSup_congr fun g => ?_
  rw [iSup_comm]
  exact iSup_congr fun _ => T.paint_subdivide hw g (hp.portrait (hP g) hU _) hf

variable {b : ι → ℝ}

lemma level_sweep (hw : B.mass ≤ w) (C) (hP : Named T P) (hb : 0 ≤ b) (t : ℝ) :
    p.level w B C P b t =
      ⨆ u ∈ Ioc 0 B.h, p.pureCut w (B.band.box u) C P b (t-u) := by
  apply le_antisymm
  · refine iSup₂_le fun g hg => iSup₂_le fun u hu => le_iSup₂_of_le u hu ?_
    have he : p.rows (P g) (levelTest b t) u = p.rows (P g) (pureTest b (t-u)) u :=
      le_antisymm (hp.rows_le _ fun _ _ h => mem_pureTest.mpr (lt_sub_iff_add_lt'.mpr (mem_levelTest.mp h)))
        (hp.rows_le _ fun _ _ h => mem_levelTest.mpr (lt_sub_iff_add_lt'.mp (mem_pureTest.mp h)))
    have hm : u ∈ Ioc 0 (B.band.box u).h := by
      rw [Band.h_box_of_nonneg _ hu.1.le]; exact ⟨hu.1,le_rfl⟩
    refine le_iSup₂_of_le g hg (le_iSup₂_of_le u hm ?_)
    rw [he]; exact le_rfl
  refine iSup₂_le fun u hu => ?_
  have ha : B.band.box u ≤ B :=
    ⟨le_rfl, (Band.h_box_of_nonneg _ hu.1.le).le.trans hu.2⟩
  refine hp.event_le hw ha C hP (desc (lower_pureTest hb _))
    (desc (lower_levelTest hb _)) ?_
  intro v hv y _ h
  exact (add_le_add_left (hv.2.trans (Band.h_box_of_nonneg _ hu.1.le).le) _).trans_lt
    (lt_sub_iff_add_lt'.mp h)

end Valid

open Filter Topology

private lemma score {X : Type*} [Flags X] [CutTheory X]
    (g : ℝ → Obj X) (hg : Antitone g)
    (hc : Continuous fun t => len (g t))
    (b : ℝ) (hb : 0 ≤ b) (h : ∀ t, b < t → g t = ⊥)
    {t} (ht : 0 < t) :
    cut (anchor 0 ⊔
      (assemble X (fun t => if t ≤ 0 then ⊤ else g t) ⊓ anchor b)) t = g t := by
  let f x := if x ≤ 0 then ⊤ else g x
  have hm : Antitone f := by
    intro x y hxy
    by_cases hx : x ≤ 0
    · simp [f, hx]
    have hy : ¬ y ≤ 0 := fun hy => hx (hxy.trans hy)
    simpa only [f, ite_eq_right hx, ite_eq_right hy] using hg hxy
  have hl (x : ℝ) : ContinuousWithinAt f (Iic x) x := by
    rw [ContinuousWithinAt, tendsto_iff_dist_tendsto_zero]
    by_cases hx : x ≤ 0
    · refine tendsto_const_nhds.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with y hy
      simp [f,hx,(mem_Iic.mp hy).trans hx]
    have hd := (hc.continuousWithinAt (s := Iic x) (x := x)).tendsto.sub_const (len (g x))
    rw [sub_self] at hd
    refine hd.congr' ?_
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
      (lt_mem_nhds (not_le.mp hx))] with y hy hy0
    rw [dist_comm]
    simp [f,hx, (not_le.mpr hy0), dist_rank_of_le (hg (mem_Iic.mp hy))]

  have hf := isFil_bounded f hm hl 0 b (fun _ h => ite_eq_left h)
    fun t ht => (ite_eq_right (not_le.mpr (hb.trans_lt ht))).trans (h t ht)
  rw [cut_sup, cut_inf, cut_assemble hf, cut_anchor, cut_anchor, ite_eq_right ht.not_ge,
    bot_sup_eq]
  change (if t ≤ 0 then ⊤ else g t) ⊓ _ = _
  rw [ite_eq_right ht.not_ge]
  split
  · simp
  · simp [h t (by exact not_le.mp (by assumption))]

theorem Valid.cut_simplex [CutAPI.{1}] [JetRowThm]
    {p : Page T E ι} (hp : p.Valid) (hw : B.mass ≤ w)
    (C) {P b} (hP : Named T P) (hb : 0 ≤ b) {t} (ht : 0 < t) :
    cut (p.simplex w B C P b) t = p.level w B C P b (B.h - t) := by
  have low := lower_levelTest hb
  refine score (X := p.X w) (fun t => p.level w B C P b (B.h - t))
    ?_ ?_ _ B.h_nonneg ?_ ht
  · intro x y h
    exact hp.event_le hw le_rfl _ hP (desc (low _)) (desc (low _))
      fun _ _ _ _ m => monotone_levelTest b (sub_le_sub_left h _) m
  · simp_rw [level, hp.len_event hw C hP (low _)]
    exact continuous_const.mul ((lipschitz_fiber_levelTest B.h hp.pos b).continuous.comp
      (continuous_const.sub continuous_id))
  · intro t ht
    rw [level, ← p.event_empty' hw C P]
    refine hp.event_eq _ _ _ _ fun u hu y hy => ?_
    simp only [mem_levelTest, notMem_empty, iff_false, not_lt]
    exact (sub_nonpos.mpr ht.le).trans
      (add_nonneg hu.1.le (bill_nonneg hb (fun i => (hy i).1.le)))

end Page

end OAI.NumberTheory.BSD.RADCOM.Jet
