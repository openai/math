import OAI.Geometry.Skein.DiskReading
import OAI.Geometry.Skein.FramedFamily.FramedPoints
import OAI.Geometry.Skein.TangleCategory

/-!
A conical extension identifies ball fillings with diagrams carrying the same surface and input
balls.
-/

namespace OAI.Geometry.Skein.BallEvaluation

noncomputable section

set_option backward.isDefEq.respectTransparency false

open Manifold.Gluing Skein Set Filter Function _root_.Topology _root_.Manifold TangleCategory
open scoped ContDiff
open DiskReading FramedFamily

variable {K : BallOperations} {L : FramedLink}

abbrev Ambient := TangleCategory.Euclidean 4

abbrev OpenBall := ball.toOpenManifold

abbrev inc : OpenBall.X → Ambient.X := Subtype.val

lemma inc_here (x : OpenBall.X) : LocalDiffeoAt OpenBall Ambient inc x :=
  localDiffeoAt_val (A := Ambient) ⟨disk 4, Metric.isOpen_ball⟩ x

lemma d_inc (x : OpenBall.X) :
    derivAt OpenBall Ambient inc x = ContinuousLinearMap.id ℝ AmbientSpace :=
  mfderiv_extChartAt_self (I := OpenBall.atlas.I) (x := x)

lemma back_inc (w : Frame Ambient) : pullFrame OpenBall inc w = fun x => w (inc x) := by
  funext x
  change (w (inc x)).comp (derivAt OpenBall Ambient inc x) = _
  rw [d_inc]
  rfl

lemma inc_pp {x : AmbientSpace} (hx : x ∈ disk 4) : inc (toOpenBall x) = x := by
  simp only [toOpenBall, hx, dite_eq_left]

lemma pp_inc (x : OpenBall.X) : toOpenBall (inc x) = x :=
  Subtype.ext (inc_pp x.prop)

lemma pp_here {x : AmbientSpace} (hx : x ∈ disk 4) :
    LocalDiffeoAt Ambient OpenBall toOpenBall x := by
  have h := inc_here ⟨x, hx⟩
  exact h.of_left (Eventually.of_forall pp_inc)

private lemma pos_det (f : AmbientSpace → OpenBall.X) (x : AmbientSpace)
    (h : LocalDiffeoAt Ambient OpenBall f x) :
    Manifold.TangentOrientation.map (Manifold.TangentOrientation.AtlasOrientation.derivativeEquiv h)
      4 (standardOrientation 4) = ball.dir (f x) ↔
      0 < ((derivAt Ambient Ambient (inc ∘ f) x : AmbientSpace →L[ℝ] AmbientSpace)).det := by
  rw [(inc_here _).smoothAt.d_comp h.smoothAt, d_inc]
  exact Orientation.map_eq_iff_det_pos (standardOrientation 4)
    (Manifold.TangentOrientation.AtlasOrientation.derivativeEquiv h).toLinearEquiv (by simp [Skein.Euclidean])

lemma chartHere (a : InputBall ball) {x : AmbientSpace} (hx : x ∈ a.c.source) :
    LocalDiffeoAt Ambient OpenBall a.c x :=
  localDiffeoAt_partialDiffeo _ hx

def asPort (a : InputBall ball) : EmbeddedBall ℬ where
  chart := openPartialDiffeo (A := Ambient) a.c.open_source
    (fun _ hx => (inc_here _).comp (chartHere a hx))
    (fun _ hx _ hy e => a.c.toPartialEquiv.injOn hx hy (Subtype.ext e))
  disk_subset_source := a.covers
  preserves_orientation := (Manifold.ChartOrientation.chart_preservesOrientation_iff ℬ _).mpr fun x hx => by
    obtain ⟨h, eh⟩ := a.pos x hx
    exact (pos_det _ _ h).mp eh

lemma portChart (p : EmbeddedBall ℬ) {x : AmbientSpace} (hx : x ∈ p.chart.source) :
    LocalDiffeoAt Ambient Ambient p.chart x := localDiffeoAt_partialDiffeo _ hx

def asHole (p : EmbeddedBall ℬ) (hp : p.body ⊆ disk 4) : InputBall ball where
  c := openPartialDiffeo (A := Ambient) (B := OpenBall) (s := p.chart.source ∩ p.chart ⁻¹' (disk 4))
    ((Manifold.PartialDiffeomorph.continuousOn p.chart).isOpen_inter_preimage p.chart.open_source Metric.isOpen_ball)
    (fun _ hx => (pp_here hx.2).comp (portChart p hx.1))
    (fun _ hx _ hy e => p.chart.injOn_source hx.1 hy.1
      ((inc_pp hx.2).symm.trans ((congrArg inc e).trans (inc_pp hy.2))))
  covers _ hx := ⟨p.disk_subset_source hx, hp ⟨_, hx, rfl⟩⟩
  pos x hx := by
    have h := (pp_here hx.2).comp (portChart p hx.1)
    refine ⟨h, ?_⟩
    change Manifold.TangentOrientation.map
      (Manifold.TangentOrientation.AtlasOrientation.derivativeEquiv h) 4 (standardOrientation 4) =
      ball.dir ((toOpenBall ∘ p.chart) x)
    rw [pos_det]
    change 0 < ((derivAt Ambient Ambient (inc ∘ toOpenBall ∘ p.chart) x :
          AmbientSpace →L[ℝ] AmbientSpace)).det
    have e : inc ∘ toOpenBall ∘ p.chart =ᶠ[𝓝 x] (p.chart : AmbientSpace → AmbientSpace) :=
      ((portChart p hx.1).continuous.eventually
        (show ∀ᶠ y in 𝓝 (p.chart x), y ∈ disk 4 from Metric.isOpen_ball.mem_nhds hx.2)).mono
        fun _ h => inc_pp h
    rw [d_congr e]
    exact (Manifold.ChartOrientation.chart_preservesOrientation_iff ℬ _).mp p.preserves_orientation
      x hx.1

lemma asPort_body (a : InputBall ball) : (asPort a).body = inc '' a.body :=
  (image_image inc a.c _).symm

lemma asPort_inside (a : InputBall ball) : (asPort a).inside = inc '' a.opening :=
  (image_image inc a.c _).symm

def toLabelledPort (a : LabelledBall K ball) : Slot K :=
  ⟨asPort a.toInputBall, a.lbl.boundaryLink, a.lbl.g, a.lbl.x⟩

def label (p : Slot K) : Label K :=
  ⟨p.link, p.deg, p.label⟩

def toLabelledBall (p : Slot K) (hp : p.port.body ⊆ disk 4) : LabelledBall K ball :=
  ⟨asHole p.port hp, label p⟩

lemma toLabelledPort_toLabelledBall (p : Slot K) (hp : p.port.body ⊆ disk 4) :
    p.Same (toLabelledPort (toLabelledBall p hp)) := by
  refine ⟨rfl, fun x hx => ?_⟩
  have e : ∀ᶠ y in 𝓝 (p.port.chart x), y ∈ disk 4 :=
    Metric.isOpen_ball.mem_nhds (hp ⟨_, hx, rfl⟩)
  exact ((portChart _ (p.port.disk_subset_source hx)).continuous.eventually e).mono fun _
    h => (inc_pp h).symm

lemma same_labelledPort {p q : Slot K} :
    p.Same q ↔ label q = label p ∧ p.port.SameGerm q.port := by
  have iff : q = p.rechart q.port ↔ label q = label p :=
    ⟨fun e => by rw [e]; rfl, fun e => congrArg (fun a : Label K => Slot.mk q.port a.boundaryLink a.g a.x) e⟩
  exact and_congr_left (fun _ => iff)

lemma reparam_toLabelledPort {a b : LabelledBall K ball} (h : a.Reparametrizes b) :
    (toLabelledPort a).Reparam (toLabelledPort b) := by
  obtain ⟨h₁, h₂, f, h₃, h₄⟩ := h
  refine ⟨⟨f, ⟨?_, ?_, fun x => congrArg inc (h₃ x)⟩, ?_⟩⟩
  · exact (asPort_body a.toInputBall).trans (h₁ ▸ (asPort_body b.toInputBall).symm)
  · exact (asPort_inside a.toInputBall).trans (h₂ ▸ (asPort_inside b.toInputBall).symm)
  · exact congrArg (fun a : Label K => Slot.mk (asPort b.toInputBall) a.boundaryLink a.g a.x) h₄

def AgreesNearBall (p : Slot K) (w : Frame Ambient) :=
  ∀ x ∈ closedDisk 4, pullFrame Ambient p.port.chart w =ᶠ[𝓝 x] p.link.cone.frame

lemma matches_iff (p : Slot K) (s : FramedSubmanifold AmbientSpace AmbientSpace 2) :
    p.Matches s ↔ AgreesNearBall p s.frame := by
  constructor
  · intro h x hx
    by_cases h0 : x = 0
    · subst x
      filter_upwards [Metric.isOpen_ball.mem_nhds
        (show (0 : AmbientSpace) ∈ disk 4 from Metric.mem_ball_self (by norm_num))] with y hy
      by_cases hy0 : y = 0
      · subst y
        change (s.frame (p.port.center ℬ)).comp (derivAt Ambient Ambient p.port.chart 0) = _
        rw [s.frame_zero_off_support _ h.omitted, p.link.cone.frame_zero_off_support _
            p.link.zero_not_mem_cone]
        rfl
      exact (h.collar y (Metric.ball_subset_closedBall hy) hy0).self_of_nhds
    exact h.collar x hx h0
  · intro h
    refine ⟨?_, fun x hx _ => h x hx⟩
    have hx : (0 : AmbientSpace) ∈ closedDisk 4 := Metric.mem_closedBall_self (by norm_num)
    have hz := (h 0 hx).self_of_nhds
    rw [p.link.cone.frame_zero_off_support _ p.link.zero_not_mem_cone] at hz
    exact fun he => s.frame_ne.mpr he <|
      (portChart p.port (p.port.disk_subset_source hx)).cancel (b' := 0) |>.mp hz

lemma AgreesNearBall.same {p q : Slot K} {w : Frame Ambient} (h : AgreesNearBall p w)
    (e : p.Same q) :
    AgreesNearBall q w := by
  intro x hx
  have i : q.link = p.link := congrArg Label.boundaryLink (same_labelledPort.mp e).1
  rw [i]
  exact (pullFrame_congr (A := Ambient) w (e.2.symm x hx)).trans (h x hx)

lemma agreesNearBall_toLabelledPort (a : LabelledBall K ball) (w : Frame Ambient)
    (v : Frame OpenBall) (e : v = pullFrame OpenBall inc w) :
    AgreesNearBall (toLabelledPort a) w ↔
    ∀ x ∈ closedDisk 4, pullFrame Ambient a.c v =ᶠ[𝓝 x] a.lbl.boundaryLink.cone.frame := by
  subst v
  refine forall_congr' (fun x => forall_congr' (fun hx => ?_))
  have e := (chartHere _ (a.covers hx)).smoothAt.pullFrame_near (inc_here _).smoothAt w
  exact ⟨fun h => e.trans h, fun h => e.symm.trans h⟩

lemma openings_labelledPorts (b : TangleCategory.Filling K ball) (x : OpenBall.X) :
    inc x ∈ (slotInteriors (b.list.map toLabelledPort))ᶜ ↔ x ∈ b.exterior := by
  simp only [Filling.exterior, mem_compl_iff, mem_iUnion, slotInteriors_mem, List.mem_map,
    exists_exists_and_eq_and]
  simp only [toLabelledPort, asPort_inside, Subtype.val_injective.mem_set_image, exists_prop]

lemma apart_toLabelledPort {a b : LabelledBall K ball} :
    (toLabelledPort a).Apart (toLabelledPort b) ↔ a.Disjoint b := by
  unfold Slot.Apart toLabelledPort
  rw [asPort_body, asPort_body]
  exact disjoint_image_iff Subtype.val_injective

structure Represents (s : DiskReading.Filling K L) (b : TangleCategory.Filling K ball) : Prop where
  eqn : b.w = pullFrame OpenBall (B := Ambient) inc s.sheet.frame
  holes : List.Forall₂ Slot.Same s.holes (b.list.map toLabelledPort)

def toOperation (D : BallOperation K L) : IndexedFilling K L := ⟨D.n, D.l, D.g, D.d, D.input⟩

def fromOperation (u : IndexedFilling K L) : BallOperation K L :=
  ⟨u.n, u.link, u.deg, u.labels, u.ball⟩

lemma chart_pp_iff (p : EmbeddedBall ℬ) (hp : p.body ⊆ disk 4) (a : InputBall ball) :
    p.SameGerm (asPort a) ↔
      ∀ x ∈ closedDisk 4, toOpenBall ∘ p.chart =ᶠ[𝓝 x] a.c := by
  constructor
  · intro h x hx
    filter_upwards [h x hx] with y hy
    simpa only [comp_apply] using (congrArg toOpenBall hy).trans (pp_inc (a.c y))
  · intro h x hx
    have e : ∀ᶠ y in 𝓝 (p.chart x), y ∈ disk 4 :=
      Metric.isOpen_ball.mem_nhds (hp ⟨_, hx, rfl⟩)
    filter_upwards [h x hx, (portChart _ (p.disk_subset_source hx)).continuous.eventually e] with y
      hy hi
    exact (inc_pp hi).symm.trans (congrArg inc hy)

lemma represents_list (u : IndexedFilling K L) (b : TangleCategory.Filling K ball) :
    BallEvaluation.Represents u.list b ↔ TangleCategory.Represents (fromOperation u) b := by
  constructor
  · rintro ⟨h, e⟩
    change List.Forall₂ _ (List.ofFn u.slot) _ at e
    rw [List.ofFn_eq_map, List.forall₂_map_left_iff, List.forall₂_map_right_iff] at e
    exact ⟨h, e.imp fun i a he => ⟨(same_labelledPort.mp he).1,
      (chart_pp_iff _ (u.ball.interior i) _).mp he.2⟩⟩
  · rintro ⟨h, e⟩
    refine ⟨h, ?_⟩
    change List.Forall₂ _ (List.ofFn u.slot) _
    rw [List.ofFn_eq_map, List.forall₂_map_left_iff, List.forall₂_map_right_iff]
    exact e.imp fun i a he => same_labelledPort.mpr ⟨he.1,
      (chart_pp_iff _ (u.ball.interior i) _).mpr he.2⟩

lemma represents_toOperation (D : BallOperation K L) (b : TangleCategory.Filling K ball) :
    BallEvaluation.Represents (toOperation D).list b ↔ TangleCategory.Represents D b :=
  represents_list (toOperation D) b

lemma ballFillings_iff (b : TangleCategory.Filling K ball) :
    b ∈ ballFillings K L ↔ ∃ s : DiskReading.Filling K L, BallEvaluation.Represents s b := by
  constructor
  · rintro ⟨D, h⟩
    exact ⟨_, (represents_toOperation _ _).mpr h⟩
  · rintro ⟨s, h⟩
    exact ⟨_, (represents_list s.toIndexed b).mp (by rwa [s.toIndexed_list])⟩

abbrev Surface := FramedSubmanifold AmbientSpace AmbientSpace 2

lemma neat4 (s : Surface) : Neat (n := 2) Ambient s.frame :=
  neat_sheet (by simp [AmbientSpace, Skein.Euclidean]) s

lemma restrict_list (u : IndexedFilling K L) :
    ∃ b : TangleCategory.Filling K ball, BallEvaluation.Represents u.list b := by
  let i (n : Fin u.n) := toLabelledBall (u.slot n) (u.ball.interior n)
  have same (n) : (u.slot n).Same (toLabelledPort (i n)) :=
    toLabelledPort_toLabelledBall _ _
  refine ⟨{ w := pullFrame OpenBall (B := Ambient) inc u.list.sheet.frame
            neat := neat_iff.mpr fun x hx =>
              (inc_here x).pull (regularFrameAt_of_neat (neat4 _) _ ((inc_here x).supp_iff.mp hx))
            list := List.ofFn i
            pair := ?_
            collar := ?_ }, rfl, ?_⟩
  · rw [List.pairwise_ofFn]
    intro n m h
    rw [← apart_toLabelledPort, Slot.Apart, ← (same n).2.body, ← (same m).2.body]
    exact u.ball.disjoint_balls h.ne
  · intro a ha
    obtain ⟨n, rfl⟩ := List.mem_ofFn.mp ha
    exact (agreesNearBall_toLabelledPort _ _ _ rfl).mp
      (((matches_iff _ _).mp (u.list.valid.matching _ (List.mem_ofFn.mpr ⟨n, rfl⟩))).same (same n))
  · change List.Forall₂ _ (List.ofFn u.slot) ((List.ofFn i).map toLabelledPort)
    rw [List.map_ofFn, List.forall₂_iff_get]
    refine ⟨by simp, ?_⟩
    simp only [List.get_eq_getElem, List.getElem_ofFn, comp_apply]
    exact fun _ _ _ => same _

lemma restrict (s : DiskReading.Filling K L) :
    ∃ b : TangleCategory.Filling K ball, BallEvaluation.Represents s b := by
  simpa using restrict_list s.toIndexed

end

end OAI.Geometry.Skein.BallEvaluation

/-! Outer cone continuation and admissibility. -/

namespace OAI.Geometry.Skein.BallEvaluation

noncomputable section

set_option backward.isDefEq.respectTransparency false

open Manifold.Gluing Skein Set Filter Function _root_.Topology _root_.Manifold TangleCategory
open scoped ContDiff
open DiskReading FramedFamily

variable {K : BallOperations} {L : FramedLink}

private lemma hollow_same {l r : List (Slot K)} (e : List.Forall₂ Slot.Same l r) :
    slotInteriors l = slotInteriors r := by
  induction e with
  | nil => rfl
  | @cons p q _ _ h _ ih =>
    rw [← List.singleton_append, ← List.singleton_append (x := q),
      slotInteriors_append, slotInteriors_append, slotInteriors_one, slotInteriors_one,
      h.2.inside, ih]

open scoped Classical in
def extendByCone (L : FramedLink) (w : Frame OpenBall) : Frame Ambient :=
  fun x => if h : x ∈ disk 4 then w ⟨x, h⟩ else L.cone.frame x

lemma tail_inc (L : FramedLink) (w : Frame OpenBall) (x : OpenBall.X) :
    extendByCone L w (inc x) = w x := dite_eq_left x.prop

lemma back_tail (L : FramedLink) (w : Frame OpenBall) :
    pullFrame OpenBall inc (extendByCone L w) = w := by
  rw [back_inc]
  exact funext (tail_inc _ _)

def ConicalNearBoundary (L : FramedLink) (w : Frame OpenBall) :=
  ∀ z ∉ disk 4, extendByCone L w =ᶠ[𝓝 z] L.cone.frame

lemma tail_ext (w : Frame Ambient) (h : ∀ z ∉ disk 4, w z = L.cone.frame z) :
    extendByCone L (pullFrame OpenBall inc w) = w := by
  funext x
  by_cases hx : x ∈ disk 4
  · rw [extendByCone, dite_eq_left hx, back_inc]
  · rw [extendByCone, dite_eq_right hx, h x hx]

variable {b : TangleCategory.Filling K ball} {s : DiskReading.Filling K L}

lemma Represents.tail (h : BallEvaluation.Represents s b) : extendByCone L b.w = s.sheet.frame := by
  rw [h.eqn]; exact tail_ext _ fun z hz => (s.valid.outerCollar z hz).self_of_nhds

lemma Represents.conicalNearBoundary (h : BallEvaluation.Represents s b) :
    ConicalNearBoundary L b.w := by
  unfold ConicalNearBoundary; rw [h.tail]; exact s.valid.outerCollar

lemma conicalNearBoundary_of_ballFillings (h : b ∈ ballFillings K L) : ConicalNearBoundary L b.w :=
  let ⟨_, ht⟩ := (ballFillings_iff _).mp h; ht.conicalNearBoundary

lemma interiorFrame (x : OpenBall.X) :
    inc x ∈ (TangleCategory.support (extendByCone L b.w) ∩ (slotInteriors (b.list.map toLabelledPort))ᶜ) ∩
      closedDisk 4 ↔
      x ∈ b.exteriorSurface := by
  rw [mem_inter_iff, mem_inter_iff, openings_labelledPorts,
    and_iff_left (Metric.ball_subset_closedBall x.prop)]
  change (_ ≠ 0 ∧ _) ↔ (_ ∧ _)
  rw [tail_inc]
  exact and_comm

lemma Represents.closed (h : BallEvaluation.Represents s b) : IsClosed b.exteriorSurface := by
  have e := s.valid.compact
  have eq : s.sheet.support = TangleCategory.support (extendByCone L b.w) := by
    rw [h.tail]; ext; exact s.sheet.frame_ne.symm
  rw [eq, hollow_same h.holes] at e
  exact (show inc ⁻¹' _ = b.exteriorSurface from Set.ext interiorFrame) ▸ e.isClosed.preimage
    continuous_subtype_val

lemma closed_of_ballFillings (h : b ∈ ballFillings K L) : IsClosed b.exteriorSurface :=
  let ⟨_, ht⟩ := (ballFillings_iff _).mp h; ht.closed

lemma cone_nice (L : FramedLink) {x : AmbientSpace} (h : x ≠ 0) :
    RegularFrameAt Ambient L.cone.frame x := by
  by_cases hx : x ∈ closure L.cone.support
  · exact regularFrameAt_of_neat (neat4 _) x (L.cone.frame_ne.mpr
        (L.cone_closed_away_from_zero h hx))
  · apply regularFrameAt_blank
    filter_upwards [isClosed_closure.isOpen_compl.mem_nhds hx] with y hy he
    exact hy (subset_closure (L.cone.frame_ne.mp he))

lemma ConicalNearBoundary.regular_outside {w : Frame OpenBall} (h : ConicalNearBoundary L w) {x}
    (hx : x ∉ disk 4) :
    RegularFrameAt Ambient (extendByCone L w) x :=
  (cone_nice L (x := x) (fun e => hx (e ▸ Metric.mem_ball_self (by norm_num)))).congr (h x hx).symm

private def extendedSurface (hf : ConicalNearBoundary L b.w) : Surface :=
  toSheet (h := show Module.finrank ℝ AmbientSpace =
      2+2 from by simp [AmbientSpace, Skein.Euclidean])
    (w := extendByCone L b.w) <| show Neat (n := 2) Ambient _ from neat_iff.mpr (by
      intro x hx
      by_cases hx' : x ∈ disk 4
      · apply (inc_here ⟨x, hx'⟩).regular_of_pullback
        rw [back_tail]
        apply regularFrameAt_of_neat b.neat
        exact ((inc_here ⟨x, hx'⟩).same (congrFun (back_tail L b.w) _)).mpr hx
      · exact hf.regular_outside hx')

private lemma compact_tail (hf : ConicalNearBoundary L b.w) (hc : IsClosed b.exteriorSurface) :
    IsCompact ((TangleCategory.support (extendByCone L b.w) ∩ (slotInteriors (b.list.map toLabelledPort))ᶜ) ∩
        closedDisk 4) := by
  refine (isCompact_closedBall _ _).of_isClosed_subset
    (isOpen_compl_iff.mp (isOpen_iff_mem_nhds.mpr ?_)) inter_subset_right
  intro x hx
  by_cases hx' : x ∈ disk 4
  · apply (inc_here ⟨x, hx'⟩).lift
    have h : (⟨x, hx'⟩ : OpenBall.X) ∉ b.exteriorSurface :=
      fun he => hx ((interiorFrame (L := L) ⟨x, hx'⟩).mpr he)
    exact mem_of_superset (hc.isOpen_compl.mem_nhds h) (fun _ hy he => hy ((interiorFrame _).mp he))
  · by_cases hd : x ∉ closedDisk 4
    · exact mem_of_superset (Metric.isClosed_closedBall.isOpen_compl.mem_nhds hd)
        (fun _ hy he => hy he.2)
    by_cases hh : x ∈ slotInteriors (b.list.map toLabelledPort)
    · exact mem_of_superset ((slotInteriors_open _).mem_nhds hh) (fun _ hy he => he.1.2 hy)
    have hn : x ∉ TangleCategory.support (extendByCone L b.w) := fun he => hx ⟨⟨he, hh⟩, not_not.mp hd⟩
    exact mem_of_superset ((hf.regular_outside hx').off hn) (fun _ hy he => hy he.1.1)

def mkPresentation (b : TangleCategory.Filling K ball) (hf : ConicalNearBoundary L b.w)
    (hc : IsClosed b.exteriorSurface) :
    DiskReading.Filling K L where
  holes := b.list.map toLabelledPort
  sheet := extendedSurface hf
  valid := {
    apart := List.pairwise_map.mpr (b.pair.imp (fun h => apart_toLabelledPort.mpr h))
    fits := by
      simp only [List.mem_map, forall_exists_index, and_imp]
      rintro _ i _ rfl
      simp only [toLabelledPort, asPort_body]
      exact image_subset_iff.mpr (fun x _ => x.prop)
    matching := by
      simp only [List.mem_map, forall_exists_index, and_imp]
      rintro _ i hi rfl
      exact (matches_iff _ _).mpr
        ((agreesNearBall_toLabelledPort _ _ _ (back_tail _ _).symm).mpr (b.collar _ hi))
    outerCollar := hf
    compact := compact_tail hf hc }

lemma represents_mkPresentation (hf : ConicalNearBoundary L b.w) (hc : IsClosed b.exteriorSurface) :
    BallEvaluation.Represents (mkPresentation b hf hc) b :=
  ⟨(back_tail L b.w).symm,
    List.forall₂_iff_get.mpr ⟨rfl, fun _ _ _ => Slot.Same.refl _⟩⟩

lemma ballFillings_geo :
    b ∈ ballFillings K L ↔ ConicalNearBoundary L b.w ∧ IsClosed b.exteriorSurface :=
  ⟨fun h => ⟨conicalNearBoundary_of_ballFillings h, closed_of_ballFillings h⟩,
    fun ⟨hf, hc⟩ => (ballFillings_iff _).mpr ⟨_, represents_mkPresentation hf hc⟩⟩

def presentation (b : ballFillings K L) : DiskReading.Filling K L :=
  mkPresentation b.val (conicalNearBoundary_of_ballFillings b.prop) (closed_of_ballFillings b.prop)

lemma presentation_frame (b : ballFillings K L) :
    (presentation b).sheet.frame = extendByCone L b.val.w := rfl

lemma presentation_holes (b : ballFillings K L) :
    (presentation b).holes = b.val.list.map toLabelledPort := rfl

end

end OAI.Geometry.Skein.BallEvaluation
