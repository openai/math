import OAI.Geometry.Skein.CouponArray.RegularHeights

/-!
Uniform displacement bounds control height deformations and transport slab partitions.
-/

namespace OAI.Geometry.Skein.CouponArray.FreeCoupon.GridResolution

noncomputable section

set_option backward.isDefEq.respectTransparency false

open LittleDisks FramedFamily Manifold.Gluing Set Function Filter _root_.Topology
  _root_.CategoryTheory
open scoped Classical
open TangleCategory SpatialAlgebra PhasedTangle Skein
open OAI.Geometry.Skein.Cylinder (TestPlot plotFilter plotFilter_iff)

open Diagram

structure HeightMap where
  mapPoint : BoxCoordinates → BoxCoordinates
  smoothAt (x) : SmoothAt smoothBox smoothBox mapPoint x
  base (x) : (mapPoint x).1 = x.1

namespace HeightMap

variable (f : HeightMap)

def pullFrame (t : WireFrame) : WireFrame :=
  TangleCategory.pullFrame smoothBox (B := smoothBox) f.mapPoint t

def FixesCollars (s : DiagramData) (x : BoxCoordinates) :=
  ∀ g ∈ s.slots, f.pullFrame g.collarWires x = g.collarWires x

def update (s : DiagramData) : DiagramData :=
  { s with wire := fun x => if f.FixesCollars s x then f.pullFrame s.wire x else s.wire x }

lemma reads {s : DiagramData} {x} (h : f.FixesCollars s x) :
    (f.update s).wire x = f.pullFrame s.wire x :=
  ite_eq_left h

lemma same {s : DiagramData} {x} (h : f.FixesCollars s x → f.pullFrame s.wire x = s.wire x) :
    (f.update s).wire x = s.wire x := by
  by_cases k : f.FixesCollars s x
  · exact (f.reads k).trans (h k)
  · exact ite_eq_right k

lemma update_wire_of_collarWires {s : DiagramData} {g : Slot} (m : g ∈ s.slots)
    {x} (a : s.wire x = g.collarWires x) (b : s.wire (f.mapPoint x) = g.collarWires
        (f.mapPoint x)) :
    (f.update s).wire x = s.wire x :=
  f.same fun h => (pullFrame_mono b).trans ((h g m).trans a.symm)

lemma wire {s : DiagramData} {x} (w : (f.update s).wire x ≠ 0) :
    s.wire x ≠ 0 ∨ s.wire (f.mapPoint x) ≠ 0 := by
  by_contra! k
  exact w ((f.same (fun _ => (pullFrame_mono (b' := 0) k.2).trans k.1.symm)).trans k.1)

lemma update_eq_self (h : f.mapPoint = id) (s : DiagramData) : f.update s = s :=
  DiagramData.ext rfl rfl (funext fun _ => f.same
      fun _ => by rw [HeightMap.pullFrame, h, pullFrame_id]) rfl

end HeightMap

def Unchanged (s : DiagramData) (x y : BoxCoordinates) :=
  ∀ f : HeightMap, f.mapPoint x = y → (f.update s).wire x = s.wire x

def PreservesCollars (s : DiagramData) (x y : BoxCoordinates) :=
  OutsideSlots s x ∧ OutsideSlots s y ∧ ∀ f : HeightMap, f.mapPoint x = y → f.FixesCollars s x

/-- Both values of the field agree with a straight field. -/
def CommonVerticalFrame (t : WireFrame) (x y : BoxCoordinates) :=
  ∃ m : DiskFrame, t x = straight m x ∧ t y = straight m y

lemma CommonVerticalFrame.read {f : HeightMap} {t : WireFrame} {x}
    (d : CommonVerticalFrame t x (f.mapPoint x)) :
    f.pullFrame t x = t x :=
  let ⟨m, a, b⟩ := d
  (pullFrame_mono b).trans ((TransverseSlice.productFrame_back (f.smoothAt x)
        (.of_forall f.base) m).trans a.symm)

lemma CommonVerticalFrame.unchanged {s : DiagramData} {x y} (d : CommonVerticalFrame s.wire x y) :
    Unchanged s x y := by
  rintro f rfl
  exact f.same fun _ => d.read

variable {P : Topology.Prism} {v : P → DiagramData} {p : P} {x y : BoxCoordinates}

def LocallyUnchanged (v : P → DiagramData) (p : P) (x y : BoxCoordinates) :=
  ∀ᶠ r in 𝓝 (p, x, y), Unchanged (v r.1) r.2.1 r.2.2

def LocallyPreservesCollars (v : P → DiagramData) (p : P) (x y : BoxCoordinates) :=
  ∀ᶠ r in 𝓝 (p, x, y), PreservesCollars (v r.1) r.2.1 r.2.2

def AdmissiblePair (v : P → DiagramData) (p : P) (x y : BoxCoordinates) :=
  (LocallyUnchanged v p x y ∧ TransverseAt (v p).wire x) ∨ LocallyPreservesCollars v p x y

lemma commonVerticalFrame_germ {m : P → DiskFrame}
    (k : ∀ᶠ r in 𝓝 (p, x), (v r.1).wire r.2 = straight (m r.1) r.2)
    (l : ∀ᶠ r in 𝓝 (p, y), (v r.1).wire r.2 = straight (m r.1) r.2) :
    LocallyUnchanged v p x y := by
  filter_upwards [((continuous_fst.prodMk continuous_snd.fst).tendsto (p, x, y)).eventually k,
    ((continuous_fst.prodMk continuous_snd.snd).tendsto (p, x, y)).eventually l]
  exact fun _ a b => CommonVerticalFrame.unchanged ⟨m _, a, b⟩

lemma LocallyVertical.locallyUnchanged (e : LocallyVertical (DiagramData.wire ∘ v) p x) :
    LocallyUnchanged v p x x := by
  obtain ⟨m, k⟩ := e
  exact commonVerticalFrame_germ k k

lemma collarWires_core (g : Slot) (m : g.collarWires x ≠ 0) :
    x.1 ∈ g.box.disk.openBall := by
  rcases le_or_gt x.2 g.box.strip.lo with l|l
  · rw [g.collarWires_low l, Ne, straight_eq_zero_iff] at m
    exact DiskConfig.place_core _ _ m
  rcases le_or_gt g.box.strip.hi x.2 with h|h
  · rw [g.collarWires_high h, Ne, straight_eq_zero_iff] at m
    exact DiskConfig.place_core _ _ m
  exact (m (g.collarWires_gap l h)).elim

lemma locallyVertical_collarWires {f : P → Slot} (ct : ContinuousAt (Slot.box ∘ f) p)
    (e : x ∉ (f p).block) :
    LocallyVertical (Slot.collarWires ∘ f) p x := by
  have t : Tendsto (fun r => ((f r.1).box, r.2)) (𝓝 (p, x)) (𝓝 ((f p).box, x)) :=
    (ct.tendsto.comp (continuous_fst.tendsto _)).prodMk_nhds (continuous_snd.tendsto _)
  by_cases h : x.1 ∈ (f p).box.disk.closedBall
  · have k : x.2 ∉ (f p).box.strip.closedBall := fun a => e ⟨h, a⟩
    rw [Homothety.closedBall_real] at k
    have c := Continuity.asScale.comp (Continuity.strip.comp (continuous_fst (Y := BoxCoordinates)))
    by_cases l : x.2 < (f p).box.strip.lo
    · refine ⟨fun q => (DiskConfig.place (f q).box.disk (f q).boundaryPair.1).frame, ?_⟩
      filter_upwards [t ((isOpen_lt continuous_snd.snd (Continuity.lo.comp c)).mem_nhds l)] with r
        lt
      exact (f _).collarWires_low (le_of_lt lt)

    · have u : (f p).box.strip.hi < x.2 := lt_of_not_ge fun lt => k ⟨le_of_not_gt l, lt⟩
      refine ⟨fun q => (DiskConfig.place (f q).box.disk (f q).boundaryPair.2).frame, ?_⟩
      filter_upwards [t ((isOpen_lt (Continuity.hi.comp c) continuous_snd.snd).mem_nhds u)] with r
        lt
      exact (f _).collarWires_high (le_of_lt lt)
  · apply LocallyVertical.zero
    filter_upwards [t ((Continuity.body (Continuity.asScale.comp
            (Continuity.disk.comp continuous_fst))
      continuous_snd.fst).isOpen_compl.mem_nhds h)] with r k
    exact by_contra fun n => k (openBall_subset_closedBall (collarWires_core _ n))

lemma DiagramFamily.locallyPreservesCollars (h : DiagramFamily v) (c : OutsideSlots (v p) x) :
    LocallyPreservesCollars v p x x := by
  have e :
      ∀ᶠ r in 𝓝 (p, x, x), ∀ g ∈ (v r.1).slots, CommonVerticalFrame g.collarWires r.2.1 r.2.2 := by
    apply h.slotMembership.eventually_forall_slots (s := fun r g => CommonVerticalFrame g.collarWires r.2.1 r.2.2)
      (continuous_fst.tendsto (p, x, x))
    intro f a
    obtain ⟨m, k⟩ := locallyVertical_collarWires a.continuous (c _ a.mem)
    filter_upwards [((continuous_fst.prodMk continuous_snd.fst).tendsto (p, x, x)).eventually k,
      ((continuous_fst.prodMk continuous_snd.snd).tendsto (p, x, x)).eventually k]
    exact fun _ i j => ⟨m _, i, j⟩

  have k := h.slotMembership.off c
  filter_upwards [e, ((continuous_fst.prodMk continuous_snd.fst).tendsto (p, x, x)).eventually k,
    ((continuous_fst.prodMk continuous_snd.snd).tendsto (p, x, x)).eventually k]
  exact fun _ e i j => ⟨i, j, fun _ eq g hg => CommonVerticalFrame.read (by rw [eq]; exact e g hg)⟩

lemma DiagramFamily.admissiblePair (h : DiagramFamily v) : AdmissiblePair v p x x := by
  by_cases c : OutsideSlots (v p) x
  · exact Or.inr (h.locallyPreservesCollars c)
  · unfold OutsideSlots SlotFamily.Clear at c
    push Not at c
    obtain ⟨g, hg, k⟩ := c
    obtain ⟨f, a, rfl⟩ := h.slotMembership.localSlot hg
    have e := h.collarWires a k
    left
    refine ⟨?_, (collarWires_transverseAt _).congr e.self_of_nhds.symm⟩
    filter_upwards [(continuous_fst.tendsto (p, x, x)).eventually a.member,
      ((continuous_fst.prodMk continuous_snd.fst).tendsto (p, x, x)).eventually e,
      ((continuous_fst.prodMk continuous_snd.snd).tendsto (p, x, x)).eventually e]
    exact fun _ m i j r e' => r.update_wire_of_collarWires m i (by rw [e']; exact j)

lemma DiagramFamily.near_admissiblePair (h : DiagramFamily v) :
    ∀ᶠ r in 𝓝 (p, x, x), AdmissiblePair v r.1 r.2.1 r.2.2 := by
  rcases h.admissiblePair (p := p) (x := x) with ⟨s,b⟩|l
  · filter_upwards [Eventually.eventually_nhds s,
      ((continuous_fst.prodMk continuous_snd.fst).tendsto (p, x, x)).eventually (h.near_balance b)]
    exact fun _ a k => Or.inl ⟨a, k⟩
  · filter_upwards [Eventually.eventually_nhds l]
    exact fun _ k => Or.inr k

lemma DiagramFamily.unchanged_transverse (h : DiagramFamily v) {b : Diagram.Plane} {z t u : ℝ}
    (far : (b, z) ∉ GridResolution.closedDisk ×ˢ Icc (-2 : ℝ) 2)
    (ht : |t - z| < 1) (hu : |u - z| < 1) :
    LocallyUnchanged v p (b, t) (b, u) ∧ TransverseAt (v p).wire (b, t) := by
  rcases le_or_gt 1 ‖b‖ with l|l
  · have k (a : ℝ) : ∀ᶠ r in 𝓝 (p, b, a), (v r.1).wire r.2 = straight 0 r.2 := by
      rw [map_zero]; exact h.side l
    exact ⟨commonVerticalFrame_germ (m := fun _ => 0) (k t) (k u), TransverseSlice.Regular.off
        (fun n => n ((h.diagram p).side l))⟩
  rcases le_or_gt z (-2) with lo|lo
  · have k (x : BoxCoordinates) (g : |x.2 - z| < 1) := h.low (p := p)
      (show x.2 ≤ -1 by linarith [(abs_lt.mp g).2])
    exact ⟨commonVerticalFrame_germ (m := fun q => (v q).bot.frame) (k (b, t) ht) (k (b, u) hu),
      (straight_transverseAt _).congr
      (k (b, t) ht).self_of_nhds.symm⟩
  · have hi : 2 < z := lt_of_not_ge fun e => far ⟨l.le, lo.le, e⟩
    have k (x : BoxCoordinates) (g : |x.2 - z| < 1) := h.high (p := p)
      (show 1 ≤ x.2 by linarith [(abs_lt.mp g).1])
    exact ⟨commonVerticalFrame_germ (m := fun q => (v q).top.frame) (k (b, t) ht) (k (b, u) hu),
      (straight_transverseAt _).congr
      (k (b, t) ht).self_of_nhds.symm⟩

/-- Uniformly for all pairs of heights near an anchor. -/
def UniformBound (pair : P → BoxCoordinates → BoxCoordinates → Prop) (anchors : Set (P × ℝ))
    (δ : ℝ) :=
  ∀ ⦃p z⦄, (p,z) ∈ anchors → ∀ b t u, |t - z| < δ → |u - z| < δ → pair p (b,t) (b,u)

abbrev nhdsPosZero : Filter ℝ := 𝓝[>] 0

lemma small_pos : ∀ᶠ δ in nhdsPosZero, 0 < δ := self_mem_nhdsWithin

lemma small_lt {ε : ℝ} (h : 0 < ε) : ∀ᶠ δ in nhdsPosZero, δ < ε :=
  nhdsWithin_le_nhds (gt_mem_nhds h)

lemma compact_prism (P : Topology.Prism) : IsCompact (univ : Set P) :=
  letI : CompactSpace P := isCompact_iff_compactSpace.mp P.cell.compact
  isCompact_univ

lemma DiagramFamily.uniformBound (h : DiagramFamily v) {d : P → BoxCoordinates → BoxCoordinates →
      Prop} {A : Set (P × ℝ)} (ca : IsClosed A)
    (near : ∀ p x, (p, x.2) ∈ A → ∀ᶠ r in 𝓝 (p, x, x), d r.1 r.2.1 r.2.2)
    (sub : ∀ p x y, LocallyUnchanged v p x y ∧ TransverseAt (v p).wire x → d p x y) :
    ∀ᶠ δ in nhdsPosZero, UniformBound d A δ := by
  let K : Set (P × BoxCoordinates) := univ ×ˢ (GridResolution.closedDisk ×ˢ Icc (-2 : ℝ) 2) ∩
    {r | (r.1,r.2.2) ∈ A}
  have ck : IsCompact K :=
    ((compact_prism P).prod (compact_court.prod isCompact_Icc)).inter_right
      (ca.preimage (continuous_fst.prodMk continuous_snd.snd))

  let c (s : ℝ × ℝ) (r : P × BoxCoordinates) := d r.1 (r.2.1, s.1+r.2.2) (r.2.1, s.2+r.2.2)
  have e : ∀ᶠ s in 𝓝 ((0 : ℝ), (0 : ℝ)), ∀ r ∈ K, c s r := by
    apply confine ck
    rintro ⟨p, b, z⟩ ⟨_, a⟩
    rw [← nhds_prod_eq]
    refine Filter.Tendsto.eventually ?_ (near p (b, z) a)
      (f := fun r : (ℝ × ℝ) × P × BoxCoordinates =>
        (r.2.1, (r.2.2.1, r.1.1+r.2.2.2), (r.2.2.1, r.1.2+r.2.2.2)))
    simpa only [Pi.add_apply, zero_add] using
      ((continuous_snd.fst.prodMk
        ((continuous_snd.snd.fst.prodMk (continuous_fst.fst.add continuous_snd.snd.snd)).prodMk
          (continuous_snd.snd.fst.prodMk (continuous_fst.snd.add continuous_snd.snd.snd)))).tendsto
            (((0 : ℝ), (0 : ℝ)), p, b, z))

  obtain ⟨ε, pos, r⟩ := Metric.eventually_nhds_iff.mp e
  filter_upwards [small_lt pos, small_lt zero_lt_one]
    with δ small₁ small₂ p z m b t u ht hu
  by_cases k : (b, z) ∈ GridResolution.closedDisk ×ˢ Icc (-2 : ℝ) 2
  · have dist : dist (t-z, u-z) ((0 : ℝ), (0 : ℝ)) < ε := by
      rw [Prod.dist_eq]
      exact max_lt (by simpa using ht.trans small₁) (by simpa using hu.trans small₁)
    simpa [c] using r dist (p, b, z) ⟨⟨trivial, k⟩, m⟩
  · exact sub _ _ _ (h.unchanged_transverse k (ht.trans small₂) (hu.trans small₂))

lemma DiagramFamily.eventually_uniformBound (h : DiagramFamily v) {A : Set (P × ℝ)}
    (ca : IsClosed A)
    (k : ∀ p z, (p, z) ∈ A → VerticalSlice v p z) :
    ∀ᶠ δ in nhdsPosZero, UniformBound (LocallyUnchanged v) A δ :=
  h.uniformBound ca (fun p x m => Eventually.eventually_nhds ((k p x.2 m x.1).locallyUnchanged))
    (fun _ _ _ => And.left)

structure DeformationBound (v : P → DiagramData) (δ : ℝ) : Prop where
  admissiblePair : UniformBound (AdmissiblePair v) univ δ
  ends : UniformBound (LocallyUnchanged v) (univ ×ˢ (Ioo (-1 : ℝ) 1)ᶜ) δ

lemma DiagramFamily.deformationBound (h : DiagramFamily v) :
    ∀ᶠ δ in nhdsPosZero, DeformationBound v δ := by
  filter_upwards [h.uniformBound (d := AdmissiblePair v) isClosed_univ
      (fun _ _ _ => h.near_admissiblePair)
      (fun _ _ _ => Or.inl),
    h.eventually_uniformBound (isClosed_univ.prod isOpen_Ioo.isClosed_compl)
      (fun _ _ m => h.verticalSlice_end _ m.2)]
  exact fun _ a b => ⟨a, b⟩

def HeightMap.DisplacementBound (f : HeightMap) (δ : ℝ) :=
  ∀ x, |(f.mapPoint x).2 - x.2| < δ

lemma UniformBound.use {A : Set (P × ℝ)} {d : P → BoxCoordinates → BoxCoordinates → Prop} {δ : ℝ}
    (h : UniformBound d A δ)
    {f : HeightMap} (c : f.DisplacementBound δ) (m : (p, x.2) ∈ A) :
    d p x (f.mapPoint x) := by
  rw [show f.mapPoint x = (x.1, (f.mapPoint x).2) from Prod.ext (f.base _) rfl]
  exact h m x.1 x.2 _ (by rw [sub_self, abs_zero]; exact (abs_nonneg _).trans_lt (c x)) (c x)

end

end OAI.Geometry.Skein.CouponArray.FreeCoupon.GridResolution

namespace OAI.Geometry.Skein.CouponArray.FreeCoupon.GridResolution

noncomputable section

set_option backward.isDefEq.respectTransparency false

open LittleDisks FramedFamily Manifold.Gluing Set Function Filter _root_.Topology
  _root_.CategoryTheory
open scoped Classical
open TangleCategory SpatialAlgebra PhasedTangle Skein
open OAI.Geometry.Skein.Cylinder (TestPlot plotFilter plotFilter_iff)

open Diagram

open OAI.Topology.Prism

structure HeightHomotopy where
  mapAt : ℝ → HeightMap
  start : (mapAt 0).mapPoint = id
  smoothAt (z : ℝ × BoxCoordinates) : SmoothAt (R.prod smoothBox) smoothBox (fun r => (mapAt r.1).mapPoint r.2) z

abbrev cyl (P : Topology.Prism) := P.prod Topology.Prism.interval

variable {P : Topology.Prism}

abbrev base : cyl P ⟶ P := fst _ _

abbrev time : cyl P ⟶ interval := snd _ _

abbrev last : P ⟶ cyl P := onLeft _ 1

variable {v : P → DiagramData} {x : BoxCoordinates} {q : cyl P}

namespace HeightHomotopy
variable (f : HeightHomotopy)

def atTime (t : Topology.Prism.interval) := f.mapAt t.val

def now (q : cyl P) := f.atTime (time q)

def sweep (v : P → DiagramData) (q : cyl P) :=
  (f.now q).update (v (base q))

lemma sweep_zero (p : P) :
    f.sweep v (pair p 0) = v p :=
  (f.mapAt 0).update_eq_self f.start _

lemma continuous : Continuous (fun r : cyl P × BoxCoordinates => (f.now r.1).mapPoint r.2) :=
  (continuous_iff_continuousAt.mpr (fun s => (f.smoothAt s).continuous)).comp
    ((continuous_subtype_val.comp ((Continuity.prism time).comp continuous_fst)).prodMk
        continuous_snd)

lemma germ_orig (s : LocallyUnchanged v (base q) x ((f.now q).mapPoint x)) :
    ∀ᶠ r in 𝓝 (q, x), (f.sweep v r.1).wire r.2 = (v (base r.1)).wire r.2 :=
  ((((Continuity.prism base).comp continuous_fst).prodMk
    (continuous_snd.prodMk f.continuous)).tendsto (q, x)).eventually s |>.mono fun _ k => k _ rfl

lemma germ_read (l : LocallyPreservesCollars v (base q) x ((f.now q).mapPoint x)) :
    ∀ᶠ r in 𝓝 (q, x), (f.sweep v r.1).wire r.2 = (f.now r.1).pullFrame (v (base r.1)).wire r.2 :=
  ((((Continuity.prism base).comp continuous_fst).prodMk
    (continuous_snd.prodMk f.continuous)).tendsto (q, x)).eventually l |>.mono
      fun _ k => HeightMap.reads _ (k.2.2 _ rfl)

def DisplacementBound (δ : ℝ) := ∀ t, (f.atTime t).DisplacementBound δ

lemma cover_smoothAt :
    ∀ᶠ r in Cylinder.plotFilter (cyl P).s, ∀ z : r.P.X × BoxCoordinates, z.1 ∈ r.s →
      SmoothGermWithin (r.P.prod smoothBox) smoothBox (fun y : r.P.X ×
          BoxCoordinates => (f.now (r.r y.1)).mapPoint y.2)
        (Prod.fst ⁻¹' r.s) z := by
  have hour_silk : ∀ᶠ r in Cylinder.plotFilter Topology.Prism.interval.s, ∀ y ∈ r.s,
      SmoothGermWithin r.P (vec ℝ) (fun s => (r.r s).val) r.s y :=
    plotFilter_iff.mpr (.of_forall fun _ _ r => r.smooth)

  filter_upwards [(Cylinder.plotFilter_reindex (piecewiseLinear (time (P := P)))).eventually hour_silk]
    with r h z hz
  have ht : SmoothGermWithin r.P R (fun y => (time (r.r y)).val) r.s z.1 := h _ hz
  have hg : SmoothGermWithin (r.P.prod smoothBox) R (fun y => (time (r.r y.1)).val)
      (Prod.fst ⁻¹' r.s) z :=
    ht.comp (A := r.P.prod smoothBox) (x := z) (s := Prod.fst ⁻¹' r.s)
      smoothAt_fst.smoothGermWithin hz self_mem_nhdsWithin
  exact (f.smoothAt _).compOn (hg.pair smoothAt_snd.smoothGermWithin) hz

structure AdmissibleDeformation (v : P → DiagramData) (δ : ℝ) : Prop where
  diagramFamily : DiagramFamily v
  displacementBound : f.DisplacementBound δ
  deformationBound : DeformationBound v δ
  transverse (q : cyl P) (x : BoxCoordinates) :
    OutsideSlots (v (base q)) ((f.now q).mapPoint x) →
    (v (base q)).wire ((f.now q).mapPoint x) ≠ 0 →
    Surjective ((f.now q).pullFrame (v (base q)).wire x)

namespace AdmissibleDeformation
variable {f} {δ : ℝ} (g : f.AdmissibleDeformation v δ)
include g

lemma lift : DiagramFamily (v ∘ (base (P := P))) := g.diagramFamily.pull _

lemma admissiblePair : AdmissiblePair v (base q) x ((f.now q).mapPoint x) :=
  g.deformationBound.admissiblePair.use (g.displacementBound _) trivial

lemma regular : DiagramFamily.Regular (f.sweep v) := by
  filter_upwards [DiskDensity.plotFilter_control, f.cover_smoothAt, g.lift.regular] with r ct h k y
    hy x c
  rcases g.admissiblePair (q := r.r y) (x := x) with ⟨s,-⟩|l
  · exact (k y hy x c).congr
      (((tendsto_prod_restriction ct hy).eventually (f.germ_orig s)).mono (fun _ e => e.symm))
  · have b : OutsideSlots (v (base (r.r y))) ((f.now (r.r y)).mapPoint x) :=
      (Eventually.self_of_nhds l).2.1
    let w : r.P.X → WireFrame := fun a => (v (base (r.r a))).wire
    have ns := RegularFamilyAt.pull (P := r.P) (B := smoothBox) (w := w)
      (k y hy _ b) hy (h (y, x) hy) (g.transverse _ _ b)
    exact ns.congr
      (((tendsto_prod_restriction ct hy).eventually (f.germ_read l)).mono (fun _ e => e.symm))

lemma collar : DiagramFamily.SlotCollars (f.sweep v) := by
  intro q x
  by_cases c : OutsideSlots (v (base q)) x
  · filter_upwards [((continuous_fst.prodMk continuous_snd.fst).tendsto (q, x, x)).eventually
      (g.lift.slotMembership.off c)]
    exact fun _ k a m b => (k a m b).elim
  rcases g.admissiblePair (q := q) (x := x) with ⟨s,-⟩|l
  · filter_upwards [((continuous_fst.prodMk continuous_snd.snd).tendsto (q, x, x)).eventually
      (f.germ_orig s), g.lift.collar q x]
    exact fun _ e k a m b => e.trans (k a m b)
  · exact (c (Eventually.self_of_nhds l).1).elim

lemma end_germ (e : x.2 ∉ Ioo (-1 : ℝ) 1) :
    ∀ᶠ r in 𝓝 (q, x), (f.sweep v r.1).wire r.2 = (v (base r.1)).wire r.2 :=
  f.germ_orig (g.deformationBound.ends.use (g.displacementBound _) ⟨trivial, e⟩)

lemma swept : DiagramFamily (f.sweep v) := by
  refine DiagramFamily.mk ⟨g.lift.bot, g.lift.top, ?_, ?_, ?_⟩ g.lift.slotMembership g.regular g.collar
  · intro q x h
    by_contra w
    rcases (f.now q).wire w with w|w
    · exact w (g.diagramFamily.edge.side _ _ h)
    · exact w (g.diagramFamily.edge.side _ _ (by rw [HeightMap.base]; exact h))
  · intro q x l
    filter_upwards [g.end_germ (x := x) (fun m => m.1.not_ge l), g.lift.low (x := x) l]
    exact fun _ e k => e.trans k
  · intro q x u
    filter_upwards [g.end_germ (x := x) (fun m => m.2.not_ge u), g.lift.high (x := x) u]
    exact fun _ e k => e.trans k

lemma finiteSlices (k : ∀ x, OutsideSlots (v (base q)) ((f.now q).mapPoint x) →
    FiniteSlicesAt ((f.now q).pullFrame (v (base q)).wire) x ∨
    TransverseAt ((f.now q).pullFrame (v (base q)).wire) x) :
    FiniteSlices (f.sweep v q) := by
  intro x
  by_cases c : OutsideSlots (f.sweep v q) x
  · have n := (g.swept.diagram q).regular c
    rcases g.admissiblePair (q := q) (x := x) with ⟨s,b⟩|l
    · exact (b.congr (f.germ_orig s).self_of_nhds.symm).finite n
    rcases k x (Eventually.self_of_nhds l).2.1 with w|b
    · exact w.congr (((tendsto_const_nhds.prodMk_nhds tendsto_id).eventually
        (f.germ_read l)).mono fun _ e => e.symm)
    · exact (b.congr (f.germ_read l).self_of_nhds.symm).finite n
  · exact g.swept.finiteSlices_of_occupied c

end AdmissibleDeformation

variable {K : Type} {ν : K → BoundaryPair} {m n : ℕ} {a : GridCriterion.TestFamily ν m n}

def homotopy (a : GridCriterion.TestFamily ν m n)
    (h : DiagramFamily (f.sweep (diagramData a.diagrams))) :
    GridCriterion.Homotopy a where
  diagrams z :=
    { a.diagrams (base z) with toWiredDiagram := h.diagram z }
  isPlot := tile_iff.mpr ⟨h, fun k => ((tile_iff.mp a.isPlot).2 k).pull base⟩
  start q := LabeledDiagram.ext (WiredDiagram.ext (f.sweep_zero q)) rfl
  bot _ := rfl
  top _ := rfl

lemma homotopy_eq {b : GridCriterion.TestFamily ν m n} {g : HeightHomotopy}
    (ha : DiagramFamily (f.sweep (diagramData a.diagrams))) (hb : DiagramFamily
        (g.sweep (diagramData b.diagrams)))
    {p : a.parameters} {r : b.parameters} (t : Topology.Prism.interval)
    (e : f = g) (k : a.diagrams p = b.diagrams r) :
    (f.homotopy a ha).diagrams (pair p t) = (g.homotopy b hb).diagrams (pair r t) := by
  subst g
  have e' := congrArg LabeledDiagram.slotsOfLabel k
  refine LabeledDiagram.ext (WiredDiagram.ext ?_) e'
  exact congrArg (fun x : LabeledDiagram ν => (f.atTime t).update x.toDiagramData) k

end HeightHomotopy

end

end OAI.Geometry.Skein.CouponArray.FreeCoupon.GridResolution

/-! Grid transfer under vertical motion. -/

namespace OAI.Geometry.Skein.CouponArray.FreeCoupon.GridResolution

noncomputable section

set_option backward.isDefEq.respectTransparency false

open LittleDisks FramedFamily Manifold.Gluing Set Function Filter _root_.Topology
  _root_.CategoryTheory
open scoped Classical
open TangleCategory SpatialAlgebra PhasedTangle Skein
open OAI.Geometry.Skein.Cylinder (TestPlot plotFilter plotFilter_iff)

open Diagram

def HeightMap.Respects (f : HeightMap) (z : ℝ) :=
  ∀ x, (x.2 ≤ z → (f.mapPoint x).2 ≤ z) ∧ (z ≤ x.2 → z ≤ (f.mapPoint x).2)

def UnchangedOnExit (f : HeightMap) (s : DiagramData) (V : Set ℝ) :=
  ∀ x, x.2 ∈ V → (f.mapPoint x).2 ∉ V → (f.update s).wire x = s.wire x

variable {atomic : Prop}

lemma SlabCover.update {s : DiagramData} {V D} (h : SlabCover atomic s V D)
    {f : HeightMap} (r : UnchangedOnExit f s V)
    (a : atomic → ∀ d ∈ D, HasInjectiveProjection (f.update s).wire d.closedBall V) :
    SlabCover atomic (f.update s) V D where
  cover := by
    intro z hz y w
    by_cases m : (f.mapPoint (y, z)).2 ∈ V
    · rcases f.wire w with w|w
      · exact h.cover _ hz y w
      · have k := h.cover _ m (f.mapPoint (y, z)).1 w
        rwa [f.base] at k
    · exact h.cover _ hz y (by rw [← r _ hz m]; exact w)
  owns := h.owns
  inj := h.inj

  collarWires := by
    intro g hg x hx
    have a := h.collarWires g hg hx
    by_cases m : (f.mapPoint x).2 ∈ V
    · exact (f.update_wire_of_collarWires (s := s) hg.1 a (h.collarWires g hg ⟨by rw [f.base]; exact hx.1, m⟩)).trans a
    · exact (r x hx.2 m).trans a
  hasInjectiveProjection := a

variable {P : Topology.Prism} {m : ℕ} {v : P → DiagramData} {s : MarkedSubdivision P m} {i : Fin m}

def GapBound (v : P → DiagramData) (s : MarkedSubdivision P m) :=
  UniformBound (LocallyUnchanged v) {r | Gap s.slabPartition r.1 r.2 ∧ r.2 ∉ s.cuts}

def UniformGapBound (v : P → DiagramData) (c : SlabPartition P m) :=
  GapBound v ⟨c,∅⟩

lemma AdmissibleOffCuts.gapBound (h : AdmissibleOffCuts atomic i v s) (hv : DiagramFamily v) :
    ∀ᶠ δ in nhdsPosZero, GapBound v s δ :=
  hv.eventually_uniformBound h.cutsAreEndpoints.closed (fun _ _ a => h.verticalSlice _ _ a.1 a.2)

lemma Admissible.uniformGapBound {c : SlabPartition P m} (h : Admissible atomic v c i)
    (hv : DiagramFamily v) :
    ∀ᶠ δ in nhdsPosZero, UniformGapBound v c δ :=
  (admissibleOffCuts hv (cutsAreEndpoints_empty c) h).gapBound hv

variable {f : HeightHomotopy} {δ : ℝ}

namespace GapBound

lemma returns (k : GapBound v s δ) {g : HeightMap}
    (cost : g.DisplacementBound δ) (fence : ∀ z ∈ s.cuts, g.Respects z)
    (p : P) {r} (hr : r ∈ s.slabPartition.labels) :
    UnchangedOnExit g (v p) (r.base.get p).closedBall := by
  intro x h n
  rw [Homothety.closedBall_real] at h n
  have quiet {z} (a : Gap s.slabPartition p z) (b : z ∉ s.cuts)
      (l : |x.2 - z| < δ) (u : |(g.mapPoint x).2 - z| < δ) :
      (g.update (v p)).wire x = (v p).wire x := by
    have m := k (p := p) ⟨a, b⟩ x.1 _ _ l u
    exact Eventually.self_of_nhds m g (Prod.ext (g.base _) rfl)
  have e := abs_lt.mp (cost x)
  by_cases l : (g.mapPoint x).2 < (r.base.get p).lo
  · refine quiet (gap_lo hr p) (fun m => l.not_ge ((fence _ m x).2 h.1)) ?_ ?_ <;>
      rw [abs_lt] <;> constructor <;> linarith [h.1]
  · have u : (r.base.get p).hi < (g.mapPoint x).2 :=
      lt_of_not_ge fun e => n ⟨le_of_not_gt l, e⟩
    refine quiet (gap_hi hr p) (fun m => u.not_ge ((fence _ m x).1 h.2)) ?_ ?_ <;>
      rw [abs_lt] <;> constructor <;> linarith [h.2]

lemma verticalSlice (k : GapBound v s δ) (cost : f.DisplacementBound δ)
    {q : cyl P} {z} (a : Gap s.slabPartition (base q) z) (b : z ∉ s.cuts)
    (e : VerticalSlice v (base q) z) :
    VerticalSlice (f.sweep v) q z :=
  fun y => (LocallyVertical.pull (t := DiagramData.wire ∘ v) (Continuity.prism base) (e y)).copy
    (f.germ_orig (UniformBound.use k (cost (time q)) ⟨a, b⟩))

end GapBound

def HeightHomotopy.preservesProjection (f : HeightHomotopy) (v : P → DiagramData) (i : Fin m)
    (c : SlabPartition P m) :=
  ∀ q : cyl P, ∀ r ∈ c.labels,
    UnchangedOnExit (f.now q) (v (base q)) (r.base.get (base q)).closedBall →
    ∀ d ∈ (r.payload i).disksAt (base q),
      HasInjectiveProjection (v (base q)).wire d.closedBall (r.base.get (base q)).closedBall →
      HasInjectiveProjection (f.sweep v q).wire d.closedBall (r.base.get (base q)).closedBall

lemma AdmissibleOffCuts.transport (h : AdmissibleOffCuts atomic i v s)
    (k : GapBound v s δ) (g : f.AdmissibleDeformation v δ)
    (fence : ∀ q : cyl P, ∀ z ∈ s.cuts, (f.now q).Respects z)
    (l : ∀ q, ∀ z ∈ s.cuts, RegularHeight (f.sweep v q) z)
    (a : atomic → f.preservesProjection v i s.slabPartition) :
    AdmissibleOffCuts atomic i (f.sweep v) (s.pull base) where
  cutsAreEndpoints := h.cutsAreEndpoints.pull _
  avoidsSlots _ _ gap := h.avoidsSlots _ _ ((gap_pull ..).mp gap)

  verticalSlice _ _ gap n :=
    let b := (gap_pull ..).mp gap
    k.verticalSlice g.displacementBound b n (h.verticalSlice _ _ b n)
  regularHeight q z gap := by
    by_cases u : z ∈ s.cuts
    · exact l q z u
    · have b := (gap_pull ..).mp gap
      exact VerticalSlice.regularHeight g.swept (k.verticalSlice g.displacementBound b u
          (h.verticalSlice _ _ b u)) (h.avoidsSlots _ _ b)
  coversSlabs := by
    rintro q _ ⟨r, hr, rfl⟩
    change SlabCover atomic _ (r.base.get (base q)).closedBall
      ((ColumnPackings.pull base r.payload i).disksAt q)
    rw [ColumnPackings.pull_disksAt]
    have t := k.returns (g.displacementBound (time q)) (fence q) (base q) hr
    have w := h.coversSlabs (base q) r hr
    exact w.update t (fun m d hd => a m q r hr t d hd (w.hasInjectiveProjection m d hd))

lemma Admissible.transport {c : SlabPartition P m} (h : Admissible atomic v c i)
    (k : UniformGapBound v c δ) (g : f.AdmissibleDeformation v δ)
    (a : atomic → f.preservesProjection v i c) :
    Admissible atomic (f.sweep v) (SlabPartition.pull base c) i :=
  ((admissibleOffCuts g.diagramFamily (cutsAreEndpoints_empty c) h).transport k g
    (fun _ _ n => n.elim) (fun _ _ n => n.elim) a).admissible (fun _ _ n => n.elim)

lemma slabPartition_pull_twice {Q S : Topology.Prism} (r : Q ⟶ P) (u : S ⟶ Q)
    (c : SlabPartition P m) :
    SlabPartition.pull u (SlabPartition.pull r c) = SlabPartition.pull (u ≫ r) c :=
  DisjointPlacements.map_comp _ _ _ _ rfl (ColumnPackings.pull_pull ..) c

lemma slabPartition_pull_last (c : SlabPartition P m) :
    SlabPartition.pull last (SlabPartition.pull base c) = c := by
  rw [slabPartition_pull_twice, show (last ≫ (base (P := P))) = 𝟙 _ from rfl]
  exact DisjointPlacements.map_id rfl ColumnPackings.pull_id _

lemma MarkedSubdivision.pull_last (s : MarkedSubdivision P m) : (s.pull base).pull last = s :=
  congrArg (MarkedSubdivision.mk · _) (slabPartition_pull_last _)

lemma GridCriterion.Homotopy.holdsOn_stop {K : Type} {ν : K → BoundaryPair} {n : ℕ}
    {p : GridCriterion.TestFamily ν m n}
    {r : GridCriterion.Homotopy p} {b : GridCriterion} (h : b.HoldsOn r.path) :
      b.HoldsOn r.endpoint :=
  ⟨fun q => h.1 (last q), fun k => by
    change b.test _ _ (p.subdivisions k)
    rw [← MarkedSubdivision.pull_last (p.subdivisions k)]
    exact b.pull last (h.2 k)⟩

end

end OAI.Geometry.Skein.CouponArray.FreeCoupon.GridResolution
