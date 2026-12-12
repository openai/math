import OAI.Geometry.Skein.DiskDensity.Contraction
import OAI.Geometry.Skein.TransverseSlice.Perturbation

/-!
Small isotopies supported in the interior transport slots and frames while fixing the ends.
-/

namespace OAI.Geometry.Skein.DiskDensity

noncomputable section

set_option backward.isDefEq.respectTransparency false

open Manifold.Gluing Manifold.Cutting Set Function Filter _root_.Topology
open Skein TangleCategory EnhancedSewing FramedFamily PhasedTangle Cylinder

open _root_.CategoryTheory TransverseSlice

variable {ι : Type} {hue : PhaseMode} {Y : Manifold.Collars.OrientedManifold 2}
  {P Q : Topology.Prism}
  {D : Type} {X : D → Manifold.Collars.OrientedManifold 2}
  {e : P → Cylinder.Boundary hue Y} {p : P} {t : ℝ} {K U : Set ℝ}
  {s : Slots hue ι} {a : Layout P X Y}

abbrev VerticalMap (P : Topology.Prism) (Y : Manifold.Collars.OrientedManifold 2) :=
  P → Y.X × ℝ → Y.X × ℝ

structure TransportsSlots (f g : DiskDensity.PlacementFamily s P e) (r : VerticalMap P Y) :
    Prop where
  smoothAt (p : P) (x) : SmoothAt (infiniteCylinder Y) (infiniteCylinder Y) (r p) x
  base (p : P) (x) : (r p x).1 = x.1
  spot (p : P) (z i x) : z = g.placement p i x ↔ r p z = f.placement p i x
  frame (p : P) : g.frame p = pullFrame (infiniteCylinder Y) (B := infiniteCylinder Y) (r p) (f.frame p)

variable {r : VerticalMap P Y} {f g : DiskDensity.PlacementFamily s P e} {ε : ℝ}

namespace TransportsSlots

lemma field (h : TransportsSlots f g r) (p z) : z ∈ g.slotRegion p ↔ r p z ∈ f.slotRegion p :=
  exists_congr fun i => exists_congr fun x => eq_comm.trans ((h.spot p z i x).trans eq_comm)

lemma contents (h : TransportsSlots f g r) {z} (hz : z ∈ g.contents p) :
    r p z ∈ f.contents p := by
  rcases hz with hw|hf
  · rw [h.frame] at hw
    exact .inl (fun e => hw (pullFrame_mono (b' := 0) e))
  · exact .inr ((h.field ..).mp hf)

lemma rewire (h : TransportsSlots f g r) (p) (c : s.Labels) :
    g.rewire p c = pullFrame (infiniteCylinder Y) (B := infiniteCylinder Y) (r p)
      (f.rewire p c) := by
  apply g.frame_eq (p := p)
  · intro i
    rw [g.read_rewire]
    funext x
    rw [(g.placement_here p i x).smoothAt.pullFrame_comp (h.smoothAt ..),
      show r p ∘ g.placement p i = f.placement p i from
        funext fun x => (h.spot ..).mp rfl, f.read_rewire]
  · intro z off
    refine (g.off_rewire off _ s.label).trans ?_
    rw [g.rewire_label, h.frame]
    exact pullFrame_mono (f.off_rewire (mt (h.field ..).mpr off) s.label _)

lemma roll [Finite ι] (h : TransportsSlots f g r) (C : SlotContractions s)
    (t : P ⟶ Topology.Prism.interval) :
    TransportsSlots (f.rescale C t) (g.rescale C t) r where
  smoothAt := h.smoothAt
  base := h.base
  spot p z i x := by rw [PlacementFamily.rescale_placement,PlacementFamily.rescale_placement]; exact h.spot ..
  frame p := h.rewire p (C.mapLabels (t p) s.label)

lemma iterate [Finite ι] (h : TransportsSlots f g r) (C : SlotContractions s) (n : ℕ) :
    TransportsSlots (f.iterate C n) (g.iterate C n) r := by
  induction n with
  | zero => exact h
  | succ _ hi =>
    rw [PlacementFamily.iterate_succ, PlacementFamily.iterate_succ]
    exact hi.roll ..

end TransportsSlots

def DisplacementBound (r : VerticalMap P Y) (ε : ℝ) :=
  ∀ p z, (r p z).2 ∈ strip z.2 ε

/-- Not crossing a given level. -/
def Respects (r : VerticalMap P Y) (t : ℝ) :=
  ∀ p z, (t ≤ z.2 → t ≤ (r p z).2) ∧ (z.2 ≤ t → (r p z).2 ≤ t)

lemma UniformSeparation.verticalMap (s : UniformSeparation a f) :
    ∀ᶠ ε in widths, ∀ (Q : Topology.Prism) (u : Q ⟶ P) (r : VerticalMap Q Y),
      DisplacementBound r ε →
      ∀ g, TransportsSlots (f.pull u) g r → UniformSeparation (a.pull u) g := by
  obtain ⟨δ, hδ, k⟩ := widths_exists s
  filter_upwards [widths_small (half_pos hδ)] with ε hε Q u r small g h

  filter_upwards [widths_small (half_pos hδ)] with d hd p t gap z hz ht
  exact k _ _ ((a.gap_pull ..).mp gap) _ ((h.field ..).mp hz)
    (strip_add (by linarith) ht (small p z))

lemma width_double {G : ℝ → Prop} (h : ∀ᶠ ε in widths, G ε) :
    ∀ᶠ ε in widths, G (ε + ε) :=
  (((show Continuous (fun x : ℝ => x+x) from continuous_id.add continuous_id).continuousAt
    (x := 0)).continuousWithinAt.tendsto_nhdsWithin (s := Ioi 0) (t := Ioi (0+(0 : ℝ)))
      (fun _ hx => add_lt_add hx hx) |> fun a => by simpa only [add_zero] using a :
       Tendsto (fun x : ℝ => x+x) widths widths).eventually h

lemma TransportsSlots.same (h : TransportsSlots f g r) (hr : DisplacementBound r ε)
    (st : DiskDensity.Straight (f.frame p) (strip t (ε + ε))) (hε : 0 < ε) :
    SameOn (f.frame p) (g.frame p) (strip t ε) := by
  rw [h.frame]
  exact fun _ ht _ => st.fixed (h.smoothAt ..) (h.base p)
    (strip_mono (by linarith) ht)
    (strip_add le_rfl ht (hr ..))

variable {J : Set ℝ}

lemma TransportsSlots.packs (h : TransportsSlots f g r) (hr : DisplacementBound r ε) (hε : 0 < ε)
    (res : ∀ t ∈ J, Respects r t)
    (st : ∀ p t, a.Gap p t → t ∉ J → DiskDensity.Straight (f.frame p) (strip t (ε+ε)))
    (cl : ∀ p t, a.Gap p t → AvoidsSlots f p (strip t (ε+ε)))
    (pack : Packs a f) :
    Packs a g := by
  intro q hq p z ht hz
  by_cases hx : (r p z).2 ∈ q.body p
  · rw [← h.base p z]
    exact pack _ hq p _ hx (h.contents hz)
  have near : |(r p z).2 - z.2| ≤ ε := (Metric.mem_ball.mp (hr p z)).le
  obtain ⟨t, ht₁, ht₂, zt⟩ : ∃ t, a.Gap p t ∧ t ∉ J ∧ z.2 ∈ strip t ε := by
    by_cases hl : q.lo p ≤ (r p z).2
    · have zlt : q.hi p < (r p z).2 := lt_of_not_ge (fun k => hx ⟨hl, k⟩)
      refine ⟨_, a.gap_hi hq p,
        fun j => zlt.not_ge ((res _ j p z).2 ht.2), ?_⟩
      rw [strip, Metric.mem_ball, Real.dist_eq, abs_lt]
      constructor <;> linarith [ht.2, (abs_le.mp near).2]

    · refine ⟨_, a.gap_lo hq p, fun j => hl ((res _ j p z).1 ht.1), ?_⟩
      rw [strip, Metric.mem_ball, Real.dist_eq, abs_lt]
      constructor <;> linarith [ht.1, (abs_le.mp near).1]
  rcases hz with hw|hf
  · apply pack _ hq p z ht
    exact .inl (fun e => hw ((h.same hr (st _ _ ht₁ ht₂) hε z.2 zt z.1).symm.trans e))
  · exact (cl _ _ ht₁ _ ((h.field ..).mp hf) (strip_add le_rfl zt (hr p z))).elim

lemma CompatibleExcept.verticalMap (k : CompatibleExcept a f J) (s : UniformSeparation a f) :
    ∀ᶠ ε in widths, ∀ (Q : Topology.Prism) (u : Q ⟶ P) (r : VerticalMap Q Y),
      DisplacementBound r ε →
      (∀ t ∈ J, Respects r t) →
      ∀ g, TransportsSlots (f.pull u) g r → (∀ t ∈ J, ∀ p, Transverse (g.frame p) t) →
        CompatibleExcept (a.pull u) g J ∧ UniformSeparation (a.pull u) g := by
  filter_upwards [s.verticalMap, widths_pos, width_double k.straight, width_double s]
    with ε ks hε st cl Q u r hr res g h tr
  have sg := ks Q u r hr g h
  have st' : ∀ p t, (a.pull u).Gap p t → t ∉ J →
      DiskDensity.Straight (g.frame p) (strip t ε) := by
    intro p t gap nt
    have sf := st _ _ ((a.gap_pull ..).mp gap) nt
    exact (sf.mono (strip_mono (by linarith))).congr (h.same hr sf hε)
  exact ⟨⟨h.packs hr hε res
            (fun _ _ gap => st _ _ ((a.gap_pull ..).mp gap))
            (fun _ _ gap => cl _ _ ((a.gap_pull ..).mp gap)) (k.pull u).packs,
    sg.avoids, fun p t gap => or_iff_not_imp_left.mpr
      (fun nt : t ∉ J => (st' _ _ gap nt).transverse (strip_self hε) (fun _ => g.regularAt ..))
      |>.elim (fun ht => tr t ht p) id,
    (widths_small hε).mono fun _ h _ _ gap nt =>
      (st' _ _ gap nt).mono (strip_mono h.le)⟩, sg⟩

lemma place_ext {n : ℕ} {A B : Manifold.Collars.OrientedManifold n}
    {a b : Manifold.Collars.OrientedEmbedding A B} (e : a.f = b.f) :
    a = b := by
  cases a; cases b; congr

structure TransportsFrame (f g : DiskDensity.PlacementFamily s P e) (r : VerticalMap P Y) :
    Prop extends TransportsSlots f g r where
  pen (p : P) : (g.flat p).field = gaugePull (B := infiniteCylinder Y) (infiniteCylinder Y) (r p) 1 (f.flat p).field

namespace TransportsFrame

lemma id (f : DiskDensity.PlacementFamily s P e) : TransportsFrame f f (fun _ x => x) where
  smoothAt _ _ := smoothAt_id
  base _ _ := rfl
  spot _ _ _ _ := .rfl
  frame p := (pullFrame_id (f.frame p)).symm
  pen _ := (gaugePull_id _).symm

lemma unique {g' : DiskDensity.PlacementFamily s P e} (h : TransportsFrame f g r)
    (h' : TransportsFrame f g' r) :
    g = g' := by
  refine PlacementFamily.ext (fun p => Insertion.insertionSample_ext ?_ s.label ?_)
  · funext i
    refine place_ext ?_
    funext x
    have e : g.placement p i x = g'.placement p i x :=
      (h'.spot ..).mpr ((h.spot ..).mp rfl)
    exact Prod.ext (congrArg (fun z : Y.X × ℝ => z.1) e) (Subtype.ext (congrArg Prod.snd e))
  · rw [← PlacementFamily.realize, ← PlacementFamily.realize,
      ExtendedDecoration.ext ((h.pen p).trans (h'.pen p).symm)]

lemma pull (h : TransportsFrame f g r) (u : Q ⟶ P) :
    TransportsFrame (f.pull u) (g.pull u) (fun p => r (u p)) where
  smoothAt p := h.smoothAt (u p)
  base p := h.base (u p)
  spot p := h.spot (u p)
  frame p := h.frame (u p)
  pen p := h.pen (u p)

end TransportsFrame

abbrev Slots.Places (s : Slots hue ι) (Y : Manifold.Collars.OrientedManifold 2) :=
  ∀ i : ι, Manifold.Collars.OrientedEmbedding (s.chamber i).inside Y.cylinder.inside

lemma placementFamily_seed [Finite ι] (w : ∀ p, ExtendedDecoration (e p))
    (hw : ExtendedDecorationPiecewiseSmooth w)
    (m : P → s.Places Y)
    (apart : ∀ p, Pairwise fun i j => Disjoint (range (m p i).f) (range (m p j).f))
    (pp : ∀ i, PlacementPiecewiseSmooth (fun p => m p i))
    (read : ∀ p i, pullFrame (Inner (s.chamber i)) (B := infiniteCylinder Y)
      (bandIncl ∘ (m p i).f) (w p).field.frame = (s.label i).tangle.w) :
    ∃ f : DiskDensity.PlacementFamily s P e, (∀ p, (f.op p).placements = m p) ∧ f.flat = w := by
  have hg : ∀ p, ∃ g : Insertion s.sig (e p).signature,
      g.placements = m p ∧ g.insert s.label = (w p).act := by
    intro p
    refine (insertionSample_insertion (c := (e p).signature) (m p) (apart p) s.label _ ?_).exists
    intro i
    funext x
    exact ((place_here (m p i) x).smoothAt.pullFrame_comp (bandIncl_here _).smoothAt
      (w p).field.frame).trans (congrFun (read p i) x)

  choose g ge ga using hg
  have gpp : InsertionPlot g := by
    have gp (i) : PlacementPiecewiseSmooth (fun p => (g p).placements i) := by simp_rw [ge]; exact pp i
    refine op_plotFilter.mpr ?_
    filter_upwards [eventually_all.mpr gp, act_plotFilter.mp hw.act] with q gq wq
    apply InsertionSmooth.familyOn gq (fun _ => s.label) (fun _ => .const _)
    simp_rw [ga]; exact wq
  exact ⟨⟨g, gpp⟩, ge, funext fun p =>
    (congrArg DecoratedTangle.flat (ga p)).trans (ExtendedDecoration.act_extendedDecoration _)⟩

structure Pushes (f : DiskDensity.PlacementFamily s P e) (r : VerticalMap P Y) : Prop where
  base (p : P) (x) : (r p x).1 = x.1
  smoothAt (p : P) (x) : SmoothAt (infiniteCylinder Y) (infiniteCylinder Y) (r p) x
  nearEnds : ∃ d : ℝ, d < 1 ∧ ∀ p x, d < |x.2| → r p x = x
  pp : ∀ᶠ q in plotFilter P.s, ∀ z : q.P.X × (infiniteCylinder Y).X, z.1 ∈ q.s →
    SmoothGermWithin (q.P.prod (infiniteCylinder Y)) (infiniteCylinder Y) (fun v : q.P.X × (infiniteCylinder Y).X => r (q.r v.1) v.2)
      (Prod.fst ⁻¹' q.s) z
  transverse (p : P) (x) : r p x ∈ TangleCategory.support (f.frame p) →
    Surjective (pullFrame (infiniteCylinder Y) (B := infiniteCylinder Y) (r p) (f.frame p) x)

lemma Pushes.make [Finite ι] (h : Pushes f r) :
    ∃ w : ∀ p, ExtendedDecoration (e p), ExtendedDecorationPiecewiseSmooth w ∧ ∀ p,
      (w p).field = gaugePull (B := infiniteCylinder Y) (infiniteCylinder Y) (r p) 1
        (f.flat p).field := by
  let a (p : P) := gaugePull (B := infiniteCylinder Y) (infiniteCylinder Y) (r p) 1 (f.flat p).field
  obtain ⟨d, hd, near⟩ := h.nearEnds
  obtain ⟨δ, dδ, hδ, tδ⟩ := flat_stops f.flatPlotwiseRegular
  obtain ⟨v, hv, v₁⟩ := exists_between (max_lt hd hδ)
  obtain ⟨dv, δv⟩ := max_lt_iff.mp hv
  have vp := dδ.trans δv
  have stops (p) : ConstantEnds (e p) (a p) v := by
    have atEnds (x : Y.X × ℝ) (hx : v ≤ |x.2|) : a p x = (f.flat p).field x :=
      (gaugePull_germ (B := infiniteCylinder Y) (g := 1) (A := infiniteCylinder Y) (f := r p) (f.flat p).field (f' := id)
        (((continuous_snd.abs.tendsto x).eventually (lt_mem_nhds (dv.trans_le hx))).mono
          (fun x hx => near p x hx)) rfl).trans (congrFun (gaugePull_id _) _)

    exact ⟨fun _ hx =>
      (atEnds _ ((le_neg.mpr hx).trans (neg_le_abs _))).trans (((tδ p).mono δv.le).west _ hx),
      fun _ hx => (atEnds _ (hx.trans (le_abs_self _))).trans (((tδ p).mono δv.le).east _ hx)⟩
  have small : ∀ᶠ y in cocompact Y.X, ∀ p t, a p (y, t) = 0 := by
    filter_upwards [flat_small f.flatPlotwiseRegular] with y hy p t
    refine pullField_blank ?_
    have hb := h.base p (y, t)
    change (f.flat p).field ((r p (y, t)).1, (r p (y, t)).2) = 0
    rw [hb]
    exact hy ..
  have glow (p) : CompatibleField hue (infiniteCylinder Y) ((e p).src.phases ∘ Prod.fst) (a p) := by
    intro x
    refine ((f.flat p).phaseCondition (r p x)).pull (h.smoothAt p x) (.of_forall fun _ => trivial)
      ?_ (h.transverse p x)
    rw [Function.comp_assoc, show Prod.fst ∘ r p = Prod.fst from funext (h.base p)]
    exact .refl

  refine ⟨fun p => ⟨_, glow p, small.mono (fun _ k => k p), v, vp, v₁, stops p⟩,
    extendedDecoration_plotFilter.mpr ?_, fun _ => rfl⟩
  filter_upwards [h.pp, extendedDecoration_plotFilter.mp f.flatPlotwiseRegular] with q rpp fpp
  refine ⟨fpp.boundary, ?_, small.mono (fun _ k p _ => k (q.r p)), v, vp, v₁, fun _ _ => stops _⟩
  let R : q.P.X × (infiniteCylinder Y).X → (infiniteCylinder Y).X := fun z => r (q.r z.1) z.2
  let M (p) := (e (q.r p)).src.phases ∘ (Prod.fst : (infiniteCylinder Y).X → _)
  intro z hz
  refine (fpp.phaseCondition («over» R z) hz).pull (G := 1)
    (area hz) (rpp z hz) self_mem_nhdsWithin ?_ (h.transverse (q.r z.1) z.2)
  change GaugeAt _ _ (uncurry M ∘ «over» R) _ _ _
  rw [show uncurry M ∘ «over» R = uncurry M from
    funext fun _ => congrArg ((e _).src.phases) (h.base ..)]
  exact .refl

lemma Pushes.transportsFrame [Finite ι] (h : Pushes f r) (m : P → s.Places Y)
    (pp : ∀ i, PlacementPiecewiseSmooth (fun p => m p i))
    (spots : ∀ p z i x, z = bandIncl ((m p i).f x) ↔ r p z = f.placement p i x) :
    ∃ g, TransportsFrame f g r := by
  have rib_inj : Injective (bandIncl (Y := Y)) := by
    rintro ⟨_, ⟨_, _⟩⟩ ⟨_, ⟨_, _⟩⟩ e; cases e; rfl
  have apart (p) : Pairwise fun i j => Disjoint (range (m p i).f) (range (m p j).f) := by
    intro i j ne
    rw [disjoint_left]
    rintro z ⟨x, hx⟩ ⟨y, hy⟩
    exact disjoint_left.mp ((f.op p).disjoint_ranges ne) ⟨x, rfl⟩
      ⟨y, rib_inj (((spots p (bandIncl z) j y).mp (congrArg bandIncl hy.symm)).symm.trans
        ((spots p (bandIncl z) i x).mp (congrArg bandIncl hx.symm)))⟩
  obtain ⟨w, wpp, we⟩ := h.make
  have read (p i) :
      pullFrame (Inner (s.chamber i)) (B := infiniteCylinder Y)
        (bandIncl ∘ (m p i).f) (w p).field.frame = (s.label i).tangle.w := by

    rw [we]
    funext x
    refine (((bandIncl_here _).comp (place_here (m p i) x)).smoothAt.pullFrame_comp
      (h.smoothAt ..) (f.frame p)).trans ?_
    erw [show r p ∘ (bandIncl ∘ (m p i).f) = f.placement p i from
      funext fun _ => (spots ..).mp rfl, PlacementFamily.read_frame]
  obtain ⟨g, ge, gf⟩ := placementFamily_seed w wpp m apart pp read
  have pen (p) :
      (g.flat p).field = gaugePull (B := infiniteCylinder Y) (infiniteCylinder Y) (r p) 1
        (f.flat p).field := by
    rw [gf, we]
  refine ⟨g, ⟨h.smoothAt, h.base, ?_, fun p => congrArg Field.frame (pen p)⟩, pen⟩
  intro p z i x
  rw [← spots]
  rw [PlacementFamily.placement, ge]
  rfl

end

end OAI.Geometry.Skein.DiskDensity

/-! Perturb into finite-slicing by small time-dependent shears. -/

namespace OAI.Geometry.Skein.DiskDensity

noncomputable section

set_option backward.isDefEq.respectTransparency false

open Manifold.Gluing Manifold.Cutting Set Function Filter _root_.Topology
open Skein TangleCategory EnhancedSewing FramedFamily PhasedTangle Cylinder

open _root_.CategoryTheory TransverseSlice

variable {ι : Type} {hue : PhaseMode} {Y : Manifold.Collars.OrientedManifold 2}
  {P Q : Topology.Prism}
  {D : Type} {X : D → Manifold.Collars.OrientedManifold 2}
  {e : P → Cylinder.Boundary hue Y} {p : P} {t : ℝ} {K U : Set ℝ}
  {s : Slots hue ι} {a : Layout P X Y}

abbrev cyl (P : Topology.Prism) := P.prod Topology.Prism.interval

def fst (P : Topology.Prism) : cyl P ⟶ P := Topology.Prism.fst ..

def time (P : Topology.Prism) : cyl P ⟶ Topology.Prism.interval := Topology.Prism.snd ..

def atTime (P : Topology.Prism) (t : Topology.Prism.interval) : P ⟶ cyl P :=
  Topology.Prism.onLeft P t

def cylMap (u : Q ⟶ P) : cyl Q ⟶ cyl P := Topology.Prism.prodMap u (𝟙 _)

abbrev Homotopy (s : Slots hue ι) (P : Topology.Prism) (e : P → Cylinder.Boundary hue Y) :=
  DiskDensity.PlacementFamily s (cyl P) (fun p => e (fst P p))

abbrev VerticalHomotopy (Y : Manifold.Collars.OrientedManifold 2) :=
  VerticalMap Topology.Prism.interval Y

abbrev Slides (r : VerticalHomotopy Y) (f : DiskDensity.PlacementFamily s P e)
    (g : Homotopy s P e) :=
  TransportsFrame (f.pull (fst P)) g (fun p => r (time P p))

lemma Slides.zero {r : VerticalHomotopy Y} {f : DiskDensity.PlacementFamily s P e}
    {g : Homotopy s P e}
    (h : Slides r f g) (hr : r 0 = id) :
    g.pull (atTime P 0) = f := by
  have k : TransportsFrame f (g.pull (atTime P 0)) (fun _ => r 0) := h.pull (atTime P 0)
  rw [hr] at k
  exact k.unique (.id f)

lemma Slides.pull_cyl {r : VerticalHomotopy Y} {f : DiskDensity.PlacementFamily s P e}
    {g : Homotopy s P e}
    (h : Slides r f g) (u : Q ⟶ P) :
    Slides r (f.pull u) (g.pull (cylMap u)) :=
  h.pull (cylMap u)

lemma motion_pp {m n : ℕ} {A : OpenManifold m} {B : OpenManifold n} {F : ℝ → A.X → B.X}
    (h : ∀ z, SmoothAt (straightR.prod A) B (uncurry F) z) (t : P ⟶ Topology.Prism.interval) :
    ∀ᶠ q in plotFilter P.s, ∀ z : q.P.X × A.X, z.1 ∈ q.s →
      SmoothGermWithin (q.P.prod A) B (fun v : q.P.X × A.X => F (t (q.r v.1)).val v.2)
        (Prod.fst ⁻¹' q.s) z := by
  have time : ∀ᶠ q in plotFilter P.s, ∀ p ∈ q.s,
      SmoothGermWithin q.P straightR (fun x => (t (q.r x)).val) q.s p := by
    have base : ∀ᶠ q in plotFilter Topology.Prism.interval.s, ∀ p ∈ q.s,
        SmoothGermWithin q.P straightR (fun x => (q.r x).val) q.s p :=
      plotFilter_iff.mpr (.of_forall fun _ _ test => test.smooth)
    exact (plotFilter_reindex (Topology.Prism.piecewiseLinear t)).eventually base

  filter_upwards [time] with q k z hz
  have v : SmoothGermWithin (q.P.prod A) (straightR.prod A)
      (fun x : q.P.X × A.X => ((t (q.r x.1)).val, x.2)) (Prod.fst ⁻¹' q.s) z :=
    ((k z.1 hz).comp smoothAt_fst.smoothGermWithin hz self_mem_nhdsWithin).pair smoothAt_snd.smoothGermWithin
  exact (h _).smoothGermWithin.comp (t := univ) v hz (.of_forall fun _ => trivial)

/-! Shearing the open band. -/

private def openCylinder (z : Y.X × ℝ) : (cylinder Y).X :=
  (z.1, if hz : -1 < z.2 ∧ z.2 < 1 then ⟨z.2, hz⟩ else 0)

private lemma openCylinder_rib (x : (cylinder Y).X) : openCylinder (bandIncl x) = x := by
  unfold openCylinder; rw [dite_eq_left (show -1 < (bandIncl x).2 ∧ (bandIncl x).2 < 1 from x.2.prop)]; rfl

private lemma rib_openCylinder {z : Y.X × ℝ} (hz : z.2 ∈ Band) : bandIncl (openCylinder z) = z := by
  change -1 < z.2 ∧ z.2 < 1 at hz
  unfold openCylinder; rw [dite_eq_left hz]; rfl

private lemma openCylinder_here {z : Y.X × ℝ} (hz : z.2 ∈ Band) :
    LocalDiffeoAt (infiniteCylinder Y) (cylinder Y) openCylinder z :=
  (bandIncl_here (z.1, ⟨z.2, hz⟩)).of_left (.of_forall openCylinder_rib)

structure InteriorIsotopy (Y : Manifold.Collars.OrientedManifold 2) where
  F : ℝ → Shear Y.toOpenManifold
  start : F 0 = Shear.identity _
  smoothAt : ∀ z, SmoothAt (straightR.prod (infiniteCylinder Y)) (infiniteCylinder Y) (fun v : ℝ × (Y.X × ℝ) =>
    (F v.1).run v.2) z
  smoothAtRev : ∀ z, SmoothAt (straightR.prod (infiniteCylinder Y)) (infiniteCylinder Y) (fun v : ℝ × (Y.X × ℝ) =>
    (F v.1).rev v.2) z
  near : ∃ d : ℝ, d < 1 ∧ ∀ t z, d < |z.2| → (F t).run z = z

namespace InteriorIsotopy

variable (w : InteriorIsotopy Y)

lemma inside (t : ℝ) {z : Y.X × ℝ} (hz : z.2 ∈ Band) :
    ((w.F t).run z).2 ∈ Band := by
  by_contra ho
  have hn : 1 ≤ |((w.F t).run z).2| :=
    not_lt.mp (mt abs_lt.mp ho)
  obtain ⟨_, hd, k⟩ := w.near
  exact ho (((w.F t).bij.1 (k t _ (hd.trans_le hn))).symm ▸ hz)

def band (t : ℝ) : (cylinder Y).X → (cylinder Y).X :=
  openCylinder ∘ (w.F t).run ∘ bandIncl

lemma rib_band (t : ℝ) (x : (cylinder Y).X) :
    bandIncl (w.band t x) = (w.F t).run (bandIncl x) :=
  rib_openCylinder (w.inside t x.2.prop)

lemma smoothAt_band (t : ℝ) (x : (cylinder Y).X) :
    LocalDiffeoAt (cylinder Y) (cylinder Y) (w.band t) x :=
  (openCylinder_here (w.inside t x.2.prop)).comp (((w.F t).smoothAt _).comp (bandIncl_here x))

lemma motion (z : ℝ × (cylinder Y).X) :
    SmoothAt (straightR.prod (cylinder Y)) (cylinder Y) (uncurry w.band) z :=
  (openCylinder_here (w.inside z.1 z.2.2.prop)).smoothAt.comp
    ((w.smoothAt _).comp (smoothAt_fst.pair ((bandIncl_here _).smoothAt.comp smoothAt_snd)))

def place (t : ℝ) : Manifold.Collars.OrientedEmbedding Y.cylinder.inside Y.cylinder.inside where
  f := w.band t
  preservesOrientation := by
    refine Manifold.Orientation.PreservesOrientation.along (P := straightR) w.band
      isPreconnected_univ
      (fun p _ x => (w.motion (p, x)).atPoint) (fun p _ x => w.smoothAt_band p x)
      (mem_univ (0 : ℝ)) (mem_univ t) ?_
    rw [show w.band 0 = id from by unfold band; rw [w.start]; exact funext openCylinder_rib]
    exact .identity _
  inj := by
    intro x y e
    have eq := congrArg bandIncl e
    rw [rib_band, rib_band] at eq
    exact (openCylinder_rib x).symm.trans ((congrArg openCylinder ((w.F t).bij.1 eq)).trans
        (openCylinder_rib y))

def verticalHomotopy : VerticalHomotopy Y := fun p => (w.F p.val).rev

lemma verticalHomotopy_zero : w.verticalHomotopy 0 = id := by
  change (w.F 0).rev = _
  rw [w.start, Shear.rev_identity]

lemma shifts [Finite ι] (f : DiskDensity.PlacementFamily s P e) (t : P ⟶ Topology.Prism.interval) :
    ∃ g, TransportsFrame f g (fun p => w.verticalHomotopy (t p)) := by
  have push : Pushes f (fun p => w.verticalHomotopy (t p)) := by
    refine ⟨fun _ _ => Shear.base_rev .., fun p x => ((w.F (t p).val).smoothAt_rev x).smoothAt,
      ?_, motion_pp (A := infiniteCylinder Y) (B := infiniteCylinder Y)
        (F := fun t => (w.F t).rev) w.smoothAtRev t, fun p x hx =>
        ((f.regularAt p _).surjective hx).comp ((w.F (t p).val).smoothAt_rev x).bij.2⟩
    obtain ⟨_, hd, k⟩ := w.near
    exact ⟨_, hd, fun p x hx => ((w.F (t p).val).bij.1
      (((w.F (t p).val).right x).trans (k _ _ hx).symm))⟩
  have bw : PlacementPiecewiseSmooth (fun p => w.place (t p).val) := motion_pp w.motion t
  refine push.transportsFrame (fun p i => ((f.op p).placements i).comp (w.place (t p).val))
    (fun i => (f.op_placePlotwiseRegular i).thenP bw) ?_
  intro p z i x
  change z = bandIncl (w.band (t p).val _) ↔ (w.F (t p).val).rev z = _
  rw [rib_band, ← (w.F (t p).val).bij.1.eq_iff (a := (w.F (t p).val).rev z),
    Shear.right]
  rfl

end InteriorIsotopy

variable [Finite ι]

lemma PlacementFamily.reports (f : DiskDensity.PlacementFamily s P e) :
    ∃ R : Set (FrameFamily Y.toOpenManifold), R.Finite ∧
      (∀ r ∈ R, r.k = Module.finrank ℝ P.E) ∧
      ∀ (V : Set (Y.X × ℝ)) F, (∀ r ∈ R, r.LocallyFiniteAfterShear V F) →
        (∀ p x, x ∉ V → TransverseSlice.Regular Y.toOpenManifold (f.frame p) x) →
        ∀ p t, t ≠ 0 → SliceFinite ((F t).push (f.frame p)) := by
  obtain ⟨a, ha, k, c⟩ := plotFilter_cover (extendedDecoration_plotFilter.mp f.flatPlotwiseRegular)
  let r (q : Topology.AffinePlot.Piece P.s) : FrameFamily Y.toOpenManifold := {
    k := Module.finrank ℝ P.E
    P := (tileCoords q).P
    ct := inferInstanceAs (SecondCountableTopology P.E)
    s := q.v
    v := fun p => f.frame ((tileCoords q).r p)
  }
  refine ⟨r '' a, ha.image _, ?_, fun V F fresh off p t ht x => ?_⟩
  · rintro _ ⟨_, _, rfl⟩
    rfl
  obtain ⟨q, hq, hp⟩ := c p
  obtain ⟨x, rfl⟩ := (F t).bij.2 x
  rw [← tileCoords_eq hp]
  exact fresh _ ⟨q, hq, rfl⟩ hp ht ((k q hq).phaseCondition (p.val, x) hp).regularFrame (off _ x)

lemma compact_band {K : Set (Y.X × ℝ)} (hK : IsCompact K)
    (sub : K ⊆ Prod.snd ⁻¹' Band) :
    ∃ d : ℝ, d < 1 ∧ ∀ z ∈ K, |z.2| ≤ d := by
  rcases K.eq_empty_or_nonempty with rfl|ne
  · exact ⟨0, zero_lt_one, fun _ h => h.elim⟩
  obtain ⟨z, hz, d⟩ := hK.exists_isMaxOn ne continuous_snd.abs.continuousOn
  exact ⟨_, abs_lt.mpr (sub hz), fun _ h => d h⟩

lemma exists_transverse_perturbation {K : Set (Y.X × ℝ)} (hK : IsCompact K)
    (sub : K ⊆ Prod.snd ⁻¹' Band) {ε : ℝ} (hε : 0 < ε)
    (T : Set (FrameFamily Y.toOpenManifold)) (count : T.Countable)
    {N : ℕ} (dim : ∀ r ∈ T, r.k ≤ N) :
    ∃ (w : InteriorIsotopy Y) (V : Set (Y.X × ℝ)), K ⊆ V ∧
      DisplacementBound w.verticalHomotopy ε ∧ ∀ r ∈ T, r.LocallyFiniteAfterShear V w.F := by
  have := locallyCompact Y.toOpenManifold
  obtain ⟨A, hA, hKA, hB⟩ := exists_compact_between hK
    (isOpen_Ioo.preimage continuous_snd) sub
  obtain ⟨d, hd, ds⟩ := compact_band hA hB

  let := count.to_subtype
  have cl : IsCompact (closure (interior A)) :=
    hA.of_isClosed_subset isClosed_closure (closure_minimal interior_subset hA.isClosed)
  obtain ⟨F, w, fresh⟩ := ambient Y.toOpenManifold isOpen_interior cl hε
    (fun r : T => r.val) N (fun r => dim r.val r.prop)
  have v (z) : SmoothAt (straightR.prod (infiniteCylinder Y))
      (((TangleCategory.Euclidean 0).prod straightR).prod (infiniteCylinder Y)) (fun z => ((0, z.1), z.2)) z :=
    ((smoothAt_const _).pair smoothAt_fst).pair smoothAt_snd
  refine ⟨⟨F, w.start 0,
      fun z => (v z).comp_smoothMap (w.smooth _),
      fun z => (v z).comp_smoothMap (w.smooth_rev _), d, hd, ?_⟩, _, hKA, ?_,
    fun r hr => fresh ⟨r, hr⟩⟩
  · intro t z hz
    exact w.fix (p := 0) (fun m => hz.not_ge (ds _ (interior_subset m)))
  · intro p z
    change ((F p.val).rev z).2 ∈ strip z.2 ε
    rw [strip, Metric.mem_ball, dist_comm, Real.dist_eq]
    have h := w.displacementBound (0, p.val) ((F p.val).rev z)
    simpa only [Function.comp_apply, Shear.right] using h

variable (C : SlotContractions s)

structure MovesSliceFiniteIterates (f : DiskDensity.PlacementFamily s P e) (g : Homotopy s P e) :
    Prop where
  keep : SliceFiniteIterates C f → SliceFiniteIterates C g
  finish : SliceFiniteIterates C (g.pull (atTime P 1))

lemma MovesSliceFiniteIterates.of_cells {w : InteriorIsotopy Y}
    {f : DiskDensity.PlacementFamily s P e} {g : Homotopy s P e}
    (h : Slides w.verticalHomotopy f g)
    (fresh : ∀ n p t, t ≠ 0 → SliceFinite ((w.F t).push ((f.iterate C n).frame p))) :
    MovesSliceFiniteIterates C f g := by
  have eq (n : ℕ) (p : cyl P) :
      (g.iterate C n).frame p =
        (w.F (time P p).val).push ((f.iterate C n).frame (fst P p)) := by
    rw [(h.toTransportsSlots.iterate C n).frame p, ← PlacementFamily.pull_iterate]
    rfl
  constructor
  · intro hf n p
    rw [eq]
    by_cases hp : (time P p).val = (0 : ℝ)
    · rw [hp, w.start, Shear.push_identity]
      exact hf _ _
    exact fresh _ _ _ hp
  · intro n p
    rw [← PlacementFamily.pull_iterate]
    change SliceFinite ((g.iterate C n).frame (atTime P 1 p))
    rw [eq]
    exact fresh _ _ _ (one_ne_zero (α := ℝ))

abbrev UniformlyCompatible (a : Layout P X Y) (f : DiskDensity.PlacementFamily s P e) :=
  StrictlyCompatible a f ∧ UniformSeparation a f

omit [Finite ι] in
lemma uniformlyCompatible_verticalMap {f : DiskDensity.PlacementFamily s P e}
    (h : UniformlyCompatible a f) :
    ∀ᶠ ε in widths, ∀ r : VerticalHomotopy Y, DisplacementBound r ε →
      ∀ g, Slides r f g → UniformlyCompatible (a.pull (fst P)) g := by
  filter_upwards [h.1.verticalMap h.2] with ε k r cost g hg
  exact k _ (fst P) _ (fun p => cost (time P p))
    (fun _ m => m.elim) g hg.toTransportsSlots (fun _ m => m.elim)

variable {α β : Type} [Finite α]
  {P : α → Topology.Prism} {e : ∀ i, P i → Cylinder.Boundary hue Y}
  (f : ∀ i, DiskDensity.PlacementFamily s (P i) (e i))

lemma sliceFiniteIterates_verticalHomotopy {ε : ℝ} (hε : 0 < ε) :
    ∃ r : VerticalHomotopy Y, r 0 = id ∧ DisplacementBound r ε ∧
      ∀ i, ∃ g, Slides r (f i) g ∧ MovesSliceFiniteIterates C (f i) g := by
  choose R fin dim reports using fun i n => ((f i).iterate C n).reports
  let T := ⋃ i, ⋃ n, R i n
  have count : T.Countable :=
    countable_iUnion fun i => countable_iUnion fun n => (fin i n).countable
  obtain ⟨N, b⟩ := (finite_range (fun i => Module.finrank ℝ (P i).E)).bddAbove
  have small : ∀ r ∈ T, r.k ≤ N := by
    intro r hr
    obtain ⟨i, n, h⟩ := mem_iUnion₂.mp hr
    rw [dim i n r h]
    exact b ⟨_, rfl⟩

  choose K hK sub off using fun i => (f i).bound_critical C
  obtain ⟨w, V, hV, cost, F⟩ :=
    exists_transverse_perturbation (isCompact_iUnion hK) (iUnion_subset sub)
    hε T count small
  refine ⟨_, w.verticalHomotopy_zero, cost, fun i => ?_⟩
  obtain ⟨g, hg⟩ := w.shifts ((f i).pull (fst _)) (time _)
  exact ⟨g, hg, MovesSliceFiniteIterates.of_cells C hg (fun n =>
    reports i n V w.F (fun r hr => F _ (mem_iUnion₂.mpr ⟨i, n, hr⟩))
      (fun p x hx => off i n p x (fun m => hx (hV (mem_iUnion.mpr ⟨i, m⟩)))))⟩

theorem shake [Finite β] (a : ∀ i, β → Layout (P i) X Y)
    (hf : ∀ i j, UniformlyCompatible (a i j) (f i)) :
    ∃ r : VerticalHomotopy Y, r 0 = id ∧ ∀ i, ∃ g,
      Slides r (f i) g ∧ MovesSliceFiniteIterates C (f i) g ∧
      ∀ j, UniformlyCompatible ((a i j).pull (fst (P i))) g := by
  obtain ⟨_, hε, h⟩ := widths_exists (eventually_all.mpr fun i =>
    eventually_all.mpr fun j => uniformlyCompatible_verticalMap (hf i j))
  obtain ⟨_, r, c, fine⟩ := sliceFiniteIterates_verticalHomotopy C f hε
  exact ⟨_, r, fun i =>
    let ⟨_, m, k⟩ := fine i
    ⟨_, m, k, fun j => h i j _ c _ m⟩⟩

end

end OAI.Geometry.Skein.DiskDensity
