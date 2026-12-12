import OAI.Geometry.Skein.BoundaryAction
import OAI.Geometry.Skein.CylinderMovie.Families

/-!
Smooth families of boundary insertions admit compatible choices of positive collar depth.
-/

namespace OAI.Geometry.Skein.BoundaryAction

noncomputable section

set_option backward.isDefEq.respectTransparency false

open Manifold.Gluing Manifold.Cutting
open Function Set Filter _root_.Topology

open EnhancedSewing hiding chargeDifference
open FramedFamily hiding derivAt
open BallGerm CylinderMovie PhasedTangle Skein TangleCategory
open OAI.Algebra.BigradedComplex OAI.CategoryTheory.BigradedDG

variable {W : Manifold.Collars.CompactPiece 3} {h : PhaseMode} {K : BallOperations}
variable {k l : ℕ} {P : OpenManifold k} {Q : OpenManifold l}
variable {I : Set P.X} {J : Set Q.X}
variable {x : EnhancedSewing.PhasedTangle (boundarySite h W)}

lemma SheetFamily.const (w : Sheet K x) : SheetFamily P I (fun _ => w) :=
  ⟨DecoratedTangleFamilyOn.const (decoratedTangle x), w.thick.const, w.ends.mono fun _ h _ _ => h⟩

lemma SheetFamily.reparam {b : Q.X → EnhancedSewing.PhasedTangle (boundarySite h W)}
    {w : ∀ q, Sheet K (b q)}
    (hw : SheetFamily Q J w) {f : P.X → Q.X} (hf : SmoothChangeOn P Q I J f) :
    SheetFamily P I (fun p => w (f p)) :=
  ⟨hw.boundary.reparam hf, hw.spread.reparam hf,
    hw.ends.mono fun _ h _ hp => h _ (hf.maps hp)⟩

lemma motion_sheetFamily {u v : Sheet K x} (h : Motion h 1 u.val v.val) :
    ∃ w : ℝ → Sheet K x, SheetFamily R univ w ∧ w 0 = u ∧ w 1 = v := by
  obtain ⟨w, h₀, h₁, hs, ht⟩ := h.all
  let g (t) : Sheet K x :=
    ⟨w t, hs.admissible t trivial, (scope x).change u.ends (ht.mono fun _ h => (h t).symm)⟩
  refine ⟨g, ⟨DecoratedTangleFamilyOn.const _, hs, ?_⟩, Subtype.ext h₀, Subtype.ext h₁⟩
  filter_upwards [u.ends, (eventually_cocompact_iff_collar W).mp ht] with d hu ht t ht' x
  exact (gaugePull_mono (ht x t)).trans (hu x)

end

end OAI.Geometry.Skein.BoundaryAction

namespace OAI.Geometry.Skein.BoundaryAction

noncomputable section

set_option backward.isDefEq.respectTransparency false

open Manifold.Gluing Manifold.Cutting
open Function Set Filter _root_.Topology

open EnhancedSewing hiding chargeDifference
open FramedFamily hiding derivAt
open BallGerm CylinderMovie PhasedTangle Skein TangleCategory
open OAI.Algebra.BigradedComplex OAI.CategoryTheory.BigradedDG

variable {W : Manifold.Collars.CompactPiece 3} {h : PhaseMode} {K : BallOperations}
variable {x y z : EnhancedSewing.PhasedTangle (boundarySite h W)}

variable {k : ℕ} {P : OpenManifold k} {s : Set P.X}

structure PositiveDepth (P : OpenManifold k) (d : P.X → OpenUnit) : Prop where
  smoothAt (p) : SmoothAt P R (Subtype.val ∘ d) p
  bound : ∃ e, ∀ p, e ≤ d p

lemma PositiveDepth.const (d : OpenUnit) : PositiveDepth P (fun _ => d) :=
  ⟨fun _ => smoothAt_const _, d, fun _ => le_rfl⟩

open CollarContraction

lemma PositiveDepth.smoothAt_collar {d} (hd : PositiveDepth P d) (p : P.X)
    (z : (CollarDomain W.toCollaredPiece).X) :
    SmoothAt (P.prod (CollarDomain W.toCollaredPiece)) (Inner W.toCollaredPiece)
      (fun r => reversedCollar W (d r.1) r.2) (p, z) := by
  let f := fun r : (P.prod (CollarDomain W.toCollaredPiece)).X => pull (d r.1) r.2.2
  have sf : SmoothAt (P.prod (CollarDomain W.toCollaredPiece)) openUnitInterval f (p, z) := by
    have c :
        SmoothAt (P.prod (CollarDomain W.toCollaredPiece)) R ((Subtype.val ∘ d) ∘ Prod.fst)
          (p, z) :=
      SmoothAt.comp (hd.smoothAt p) smoothAt_fst
    have v : SmoothAt (P.prod (CollarDomain W.toCollaredPiece)) R (Subtype.val ∘ f) (p, z) :=
      c.mul ((smoothAt_const (B := R) (1 : ℝ)).sub
        ((LocalDiffeoAt.smoothAt (Manifold.Orientation.positive_pos_val.regular _)).comp smoothAt_snd.snd))
    let e : LocalDiffeoAt openUnitInterval R Subtype.val (f (p, z)) :=
      Manifold.Orientation.positive_pos_val.regular _
    exact (e.localDiffeoAt_inv.smoothAt.comp v).congr
      ((v.continuous.eventually e.right).mono fun _ r => Subtype.ext r)
  exact (strip_here W.toCollaredPiece _).smoothAt.comp (smoothAt_snd.fst.pair sf)

lemma PositiveDepth.factor {d} (hd : PositiveDepth P d) (b : OpenUnit) :
    ∀ᶠ t in startFilter, ∀ p, ∃ u, b < u ∧ t = pull (d p) u := by
  obtain ⟨e, he⟩ := hd.bound
  refine eventually_startFilter.mpr ⟨pull e b, fun t ht p => ?_⟩
  have lt : t < pull (d p) b :=
    ht.trans_le <| mul_le_mul_of_nonneg_right (show e.val ≤ (d p).val from he p) (sub_pos.mpr b.2.2).le
  obtain ⟨u, rfl⟩ := (range_pull (d p)).ge (lt.trans (pull_lt ..))
  exact ⟨u, (anti _).lt_iff_gt.mp lt, rfl⟩

lemma PositiveDepth.high {d} (hd : PositiveDepth P d) {p u}
    (hu : u ∉ range (reversedCollar W (d p))) (b : OpenUnit) :
    ∀ᶠ z : P.X × (Inner W.toCollaredPiece).X in 𝓝 (p, u), ∀ r, reversedCollar W (d z.1) r = z.2 →
      r.2 < b := by
  have lt : (pull (d p) b).val < W.toCollaredPiece.interiorDepth u :=
    lt_of_lt_of_le (show (pull (d p) b).val < (d p).val from pull_lt ..)
      (not_lt.mp ((not_congr mem_wall_iff).mp hu))
  have ct : ContinuousAt
      (fun z : P.X × (Inner W.toCollaredPiece).X => (pull (d z.1) b).val) (p, u) :=
    ((show ContinuousAt (Subtype.val ∘ d) p from (hd.smoothAt p).continuous).comp (x := (p, u)) continuousAt_fst).mul (continuousAt_const (y := 1 - b.val))
  filter_upwards [ct.eventually_lt
    (W.toCollaredPiece.interiorDepth_continuous.comp continuous_snd).continuousAt lt] with z hz r hr
  apply (anti (d z.1)).lt_iff_gt.mp
  rw [comp_apply, ← hr, high_wall] at hz
  exact hz

lemma CollaredThrough.place {d} {w : Sheet K x} (h : CollaredThrough w d) :
    Placed (reversedCollar W d) 1 [] w.val.labeledGerms (constantPicture K (decoratedTangle x))
      w.val :=
  ⟨h.frameData, rfl⟩

structure Restriction (d : OpenUnit) (a : WireMovie K x y)
    (w : Sheet K x) (b : UnrestrictedSheet K W) : Prop where
  collaredThrough : CollaredThrough w d
  place : Placed (reversedCollar W d) 1 [] w.val.labeledGerms a.val b
  out : EqOn b.field w.val.field (range (reversedCollar W d))ᶜ

section

variable {x y : P.X → EnhancedSewing.PhasedTangle (boundarySite h W)}
variable {w : ∀ p, Sheet K (x p)} {a : ∀ p, WireMovie K (x p) (y p)}
variable {d : P.X → OpenUnit} {b : P.X → UnrestrictedSheet K W}

lemma SheetFamily.held (hw : SheetFamily P s w) (r : ∀ p ∈ s, CollaredThrough (w p) (d p)) :
    PlacedFamily s (fun p => collarEmbedding W (d p)) (fun _ => 1)
      (fun _ => []) (fun p => (w p).val.labeledGerms)
      (fun p => constantPicture K (decoratedTangle (x p))) (fun p => (w p).val) where
  placed p hp := (r p hp).place
  outside p hp := (r p hp).disj
  llen := ⟨0, fun _ _ => rfl⟩
  rlen := hw.spread.compatibleGerms.length

lemma SheetFamily.restriction (hw : SheetFamily P s w) (hd : PositiveDepth P d)
    (ha : PictureFamily P s a)
    (m : ∀ p ∈ s, Restriction (d p) (a p) (w p) (b p)) :
    DiagramFamily h P s (fun _ => 1) b := by
  refine hw.spread.graft (e := fun p => collarEmbedding W (d p)) (g := fun _ => 1) ha.regularFamily
    ⟨fun p _ z => (hd.smoothAt_collar p z).smoothGermWithin, GaugeOn.refl⟩
    (hw.held fun p hp => (m p hp).collaredThrough) (fun p hp => (m p hp).place) ?_
  obtain ⟨t, ht⟩ := eventually_startFilter.mp ha.initialSlice
  intro p _ u hu
  filter_upwards [(hd.high hu t).filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin]
    with ⟨q, v⟩ hg hq
  by_cases hmem : v ∈ range (reversedCollar W (d q))
  · obtain ⟨r, rfl⟩ := hmem
    exact (Placed.eq_at (e₀ := collarEmbedding W (d q)) (m q hq).place
      (m q hq).collaredThrough.place r).mpr (ht _ (hg r rfl) q hq r.1)
  exact (m q hq).out hmem

lemma restriction_ends (hd : PositiveDepth P d) (ha : PictureFamily P s a)
    (h : ∀ p ∈ s, Restriction (d p) (a p) (w p) (b p)) :
    ∀ᶠ t in startFilter, ∀ p ∈ s, ∀ u, stripLook (b p).field (u, t) = productBoundary (y p)
      (u, t) := by
  obtain ⟨r, hr⟩ := eventually_endFilter.mp ha.finalSlice
  filter_upwards [hd.factor r] with t ht p hp u
  obtain ⟨t, lt, rfl⟩ := ht p
  exact wallLook_wire_iff.mp ((congrFun (h p hp).place.field _).trans (hr _ lt p hp u))

variable {v : ∀ p, Sheet K (y p)}

lemma SheetFamily.inserted (hw : SheetFamily P s w) (hd : PositiveDepth P d)
    (ha : PictureFamily P s a)
    (h : ∀ p ∈ s, Inserted (d p) (a p) (w p) (v p)) :
    SheetFamily P s v := by
  have m : ∀ p ∈ s, Restriction (d p) (a p) (w p) (v p).val :=
    fun p hp => ⟨(h p hp).collaredThrough, ⟨(h p hp).frameData, (h p hp).pins⟩, (h p hp).out⟩
  exact ⟨ha.finish, hw.restriction hd ha m, restriction_ends hd ha m⟩

lemma SheetFamily.collaredThrough (hw : SheetFamily P s w) (hc : IsCompact s) :
    ∀ᶠ d in startFilter, ∀ p ∈ s, CollaredThrough (w p) d := by
  obtain ⟨e, he⟩ := eventually_startFilter.mp
    (hw.ends.and ((eventually_cocompact_iff_collar W).mp (hw.spread.small hc)))
  exact eventually_startFilter.mpr ⟨e, fun _ hd p hp =>
    ⟨e, hd, fun _ ht => ⟨(he _ ht).1 p hp, fun u => (he _ ht).2 u p hp⟩⟩⟩

end

lemma CollaredThrough.exists_inserted {d} {w : Sheet K x} (hd : CollaredThrough w d)
    (a : WireMovie K x y) : ∃ v, Inserted d a w v := by
  obtain ⟨b, hb, o⟩ := exists_placed (collarEmbedding W d) 1 [] w.val.labeledGerms a.val w.val.field
  have m : Restriction d a w b := ⟨hd, hb, o⟩
  have sp := (SheetFamily.const (P := R) (I := univ) w).restriction
    (.const d) (.const a) (b := fun _ => b) (fun _ _ => m)
  have e := restriction_ends (P := R) (s := univ)
    (w := fun _ => w) (b := fun _ => b)
    (.const d) (.const a) (fun _ _ => m)
  exact ⟨⟨b, sp.admissible (0 : ℝ) trivial, e.mono fun _ h => h (0 : ℝ) trivial⟩,
    hd, hb.field, hb.labeledGerms, o⟩

/-- When sheets and movies vary over a compact parameter, there is uniform depth. -/
lemma SheetFamily.exists_inserted_family {x : P.X → EnhancedSewing.PhasedTangle (boundarySite h W)}
    {w : ∀ p, Sheet K (x p)} {a : ∀ p, WireMovie K (x p) y}
    (hw : SheetFamily P s w) (ha : PictureFamily P s a)
    {d} (hd : PositiveDepth P d) (hr : ∀ p ∈ s, CollaredThrough (w p) (d p)) (hne : s.Nonempty) :
    ∃ v : P.X → Sheet K y, SheetFamily P s v ∧
      ∀ p ∈ s, Inserted (d p) (a p) (w p) (v p) := by
  obtain ⟨p, hp⟩ := hne
  obtain ⟨v, _⟩ := (hr p hp).exists_inserted (a p)
  have : Nonempty (Sheet K y) := ⟨v⟩
  choose! f hf using fun p hp => (hr p hp).exists_inserted (a p)
  exact ⟨f, hw.inserted hd ha hf, hf⟩

lemma SheetFamily.insertions_at_endpoints {x : ℝ → EnhancedSewing.PhasedTangle (boundarySite h W)}
    {w : ∀ p, Sheet K (x p)} {a : ∀ p, WireMovie K (x p) y}
    (hw : SheetFamily R unitIntervalSet w) (ha : PictureFamily R unitIntervalSet a) :
    ∃ d v v', Inserted d (a 0) (w 0) v ∧ Inserted d (a 1) (w 1) v' ∧
      Motion h 1 v.val v'.val := by
  obtain ⟨d, hd⟩ := (hw.collaredThrough (show IsCompact unitIntervalSet from isCompact_Icc)).exists
  obtain ⟨_, hv, m⟩ :=
    hw.exists_inserted_family ha (.const d) hd (show unitIntervalSet.Nonempty from nonempty_Icc.mpr
        zero_le_one)
  exact ⟨d, _, _, m _ ⟨le_rfl, zero_le_one⟩, m _ ⟨zero_le_one, le_rfl⟩, hv.motion⟩

private lemma deeper {d e : OpenUnit} (h : d ≤ e) :
    ∃ f : ℝ → OpenUnit, PositiveDepth R f ∧ (∀ t, f t ≤ e) ∧ f 0 = d ∧ f 1 = e := by
  let g : ℝ → ℝ := fun t => d.val + Real.smoothTransition t * (e.val - d.val)
  have bound (t) : d.val ≤ g t ∧ g t ≤ e.val := by
    have de : d.val ≤ e.val := h
    unfold g
    constructor <;> nlinarith [Real.smoothTransition.nonneg t, Real.smoothTransition.le_one t]
  have s : ContDiff ℝ (WithTop.some ⊤) g :=
    contDiff_const.add (Real.smoothTransition.contDiff.mul contDiff_const)
  refine ⟨fun t => ⟨g t, d.2.1.trans_le (bound t).1, (bound t).2.trans_lt e.2.2⟩,
    ⟨smoothAt_of_global s.contMDiff, d, fun t => (bound t).1⟩, fun t => (bound t).2,
    Subtype.ext ?_, Subtype.ext ?_⟩ <;> simp [g]

lemma Inserted.motion_of_le {d e} {a : WireMovie K x y} {w v v'}
    (i : Inserted d a w v) (j : Inserted e a w v') (le : d ≤ e) :
    Motion h 1 v.val v'.val := by
  obtain ⟨f, hf, he, h₀, h₁⟩ := deeper le
  obtain ⟨b, hb, m⟩ := (SheetFamily.const (P := R) (I := unitIntervalSet) w).exists_inserted_family
    (.const a) hf (fun t _ => j.collaredThrough.mono (he t)) (show unitIntervalSet.Nonempty from nonempty_Icc.mpr zero_le_one)
  rw [← h₀] at i
  rw [← h₁] at j
  rw [i.unique (m _ ⟨le_rfl, zero_le_one⟩), j.unique (m _ ⟨zero_le_one, le_rfl⟩)]
  exact hb.motion

lemma Inserted.motion {d e} {a : WireMovie K x y} {w v v'}
    (i : Inserted d a w v) (j : Inserted e a w v') :
    Motion h 1 v.val v'.val :=
  (le_total d e).elim (i.motion_of_le j) (fun h => (j.motion_of_le i h).symm)

end

end OAI.Geometry.Skein.BoundaryAction
