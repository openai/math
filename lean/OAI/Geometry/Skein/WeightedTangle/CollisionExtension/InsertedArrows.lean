import OAI.Geometry.Skein.WeightedTangle.CollisionExtension.CuttingContexts
import OAI.Geometry.Skein.WeightedTangle.CollisionExtension.LocalInsertion

/-!
The standard crossing arrow acts inside a cut context. The resulting arrow is compatible with
reweighting.
-/

namespace OAI.Geometry.Skein.WeightedTangle

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option genInjectivity false

open Manifold.Gluing Set Function Filter _root_.Topology PhasedTangle FramedFamily
open TangleCategory (Frame support pullFrame Euclidean)
open _root_.CategoryTheory
variable {M N : Manifold.Collars.CollaredPiece 2} {P Q : Topology.Prism} {I : Type}
  {L : I → Manifold.Collars.CollaredPiece 2}

open Manifold.TangentOrientation Manifold.Cutting Crossing

namespace CollisionExtension
variable {X Y : Labels} {g : Prop}

section
variable {s : WeightedTangle.Site M} {x : ClosedTerm X g s} {d : CrossingChart M}

abbrev noMore (X : Labels) (g : Prop) (i : Empty) :
    ClosedTerm X g (noSites i) := i.elim

abbrev originalTerm (h : Fits x d) := localTerm X h.original

abbrev positiveTerm (X : Labels) (g : Prop) (d : CrossingChart M) :=
  localTerm X (positiveInsertion d g)

def cutContext (h : Fits x d) : Context X g (CollisionExtension.crossingSite d) s :=
  (cutTerm h).partialSubstitution (adjoinFilling (noMore _ _) (originalTerm h)) (.inl ())

lemma cutContext_slot (h : Fits x d) : ((cutContext h).placements ()).f = insertionMap d :=
  (congrArg Manifold.Collars.OrientedEmbedding.f (Term.partialSubstitution_placements ..)).trans
    h.cut.slot

lemma cutContext_fill (h : Fits x d) (b : CollisionExtension.Insertion d g) :
    (cutContext h).fill (localTerm X b) = insertLocal h b := by
  rw [← Term.plug_empty (insertLocal h b) (noMore _ _), InsertLocal.plug]
  refine Term.fill_partialSubstitution_at (cutTerm h) (adjoinFilling (noMore _ _) (originalTerm h))
    (.inl ()) (adjoinFilling (noMore _ _) (localTerm X b)) ?_
  rintro (_ | i) k
  · exact (k rfl).elim
  · exact i.elim

lemma cutContext_unplug (h : Fits x d) :
    (cutContext h).fill (originalTerm h) = x :=
  (cutContext_fill ..).trans (InsertLocal.restore h)

lemma cutContext_on (h : Fits x d) : (cutContext h).fill (positiveTerm X g d) = makePositive h :=
  cutContext_fill ..

lemma exposed (h : Fits x d) (A : Context X g (CollisionExtension.crossingSite d) s)
    (slot : (A.placements ()).f = insertionMap d)
    (fill : A.fill (originalTerm h) = x) :
    cutContext h = A :=
  Context.test _ _ (Manifold.Collars.OrientedEmbedding.ext_fun
      ((cutContext_slot _).trans slot.symm))
    ((cutContext_unplug _).trans fill.symm)

lemma Fits.on_cutContext (h : Fits x d) {d'} (k : Fits x d')
    (j : Disjoint (chartImage d) (chartImage d')) :
    Fits (cutContext h) d' := by
  have o {z} (m : z ∈ chartImage d') : outside (cutContext h) z := by
    refine ⟨?_, fun n t => (k.free m).2 n ?_⟩
    · intro r
      obtain ⟨_, r⟩ := mem_iUnion.mp r
      rw [cutContext_slot] at r
      exact disjoint_left.mp j (insertionRange_chartImage _ r) m
    exact (cutContext_unplug h) ▸
      (show n ∈ ((cutContext h).fill (originalTerm h)).marks from Or.inl t)
  have sky {z} (m : z ∈ chartImage d') c : x.profile c z = (cutContext h).profile c z :=
    Eq.trans (congrArg (fun u => u.profile c z) (cutContext_unplug h).symm)
      ((cutContext h).pasted_out _ c (o m).1)
  refine ⟨k.sort, k.inj, k.pos, o, ?_, ?_⟩
  · intro _ m c
    rw [← sky ⟨_, m, rfl⟩]
    exact k.support m c
  · intro _ m i e
    rw [← k.jet m i e]
    exact pullFrame_mono (sky ⟨_, m, rfl⟩ _).symm

end

lemma cutContext_plot {s : P → WeightedTangle.Site M} {d : P → CrossingChart M}
    {x : ∀ p, ClosedTerm X g (s p)} (a : TermPlot x) (b : CrossingChartPlot d)
    (h : ∀ p, Fits (x p) (d p)) :
    TermPlot (fun p => cutContext (h p)) := by
  refine (cutTerm_plot a b h).partialSubstitution
    (y := fun p => adjoinFilling _ (originalTerm (h p))) ?_ _
  rintro (_ | i)
  · exact TermPlot.ofColoredTangle _ b.crossingSite (b.installed (fun p => (h p).sort)) _
  · exact i.elim

section
variable {s : WeightedTangle.Site M} {t : WeightedTangle.Site N} {A : Context X g t s}
  {d : CrossingChart M}

lemma Fits.outer (h : Fits A d) (x : ClosedTerm X g t) :
    Fits (A.fill x) d :=
  (Context_outer A x).fits h

abbrev twice (x : ClosedTerm X g t) (v : ClosedTerm X g (CollisionExtension.crossingSite d)) :=
  adjoinFilling (I := Unit) (L := fun _ => N) (t := fun _ => t) (fun _ => x) v

lemma outer_plug (h : Fits A d) (x : ClosedTerm X g t) :
    (cutTerm h).plug (twice x (localTerm X h.original)) = A.fill x :=
  (InsertLocal.plug _ _ _).symm.trans (congrArg (fun k => k.plug (fun _ => x))
      (InsertLocal.restore h))

lemma outer_on (h : Fits A d) (x : ClosedTerm X g t) :
    (cutTerm h).plug (twice x (positiveTerm X g d)) = Context.fill (makePositive h) x :=
  (InsertLocal.plug ..).symm

lemma partialSubstitution_crossingChart (h : Fits A d) (x : ClosedTerm X g t)
    (v : ClosedTerm X g (CollisionExtension.crossingSite d)) :
    (cutTerm h).partialSubstitution (twice x v) (.inl ()) = cutContext (h.outer x) := by
  refine Eq.symm (exposed (h.outer x) _ ((congrArg Manifold.Collars.OrientedEmbedding.f
          (Term.partialSubstitution_placements ..)).trans h.cut.slot)
    (Eq.trans (Term.fill_partialSubstitution_at (cutTerm h) _ (.inl ()) (twice x (localTerm X h.original)) ?_)
      (outer_plug ..)))
  rintro (_|_) n
  · exact (n rfl).elim
  · rfl

lemma makePositive_outer (h : Fits A d) (x : ClosedTerm X g t) :
    makePositive (h.outer x) = Context.fill (makePositive h) x := by
  rw [← cutContext_on, ← partialSubstitution_crossingChart h x (positiveTerm X g d)]
  exact (Term.fill_partialSubstitution ..).trans (outer_on ..)

lemma partialSubstitution_var (h : Fits A d) (x : ClosedTerm X g t) :
    (cutTerm h).partialSubstitution (twice x (localTerm X h.original)) (.inr ()) = A :=
  (Term.test_partialSubstitution (cutTerm h) _ (.inr ()) _ (h.cut.rest ()).symm
      (outer_plug h x).symm).symm

lemma partialSubstitution_on (h : Fits A d) (x : ClosedTerm X g t) :
    (cutTerm h).partialSubstitution (twice x (positiveTerm X g d)) (.inr ()) = makePositive h :=
  (Term.test_partialSubstitution (cutTerm h) _ (.inr ()) _
    ((congrFun (makePositive_slots h) ()).trans (h.cut.rest ()).symm)
    (outer_on h x).symm).symm

end

variable {s : WeightedTangle.Site M} {t : WeightedTangle.Site N} {x : ClosedTerm X g t}
  {d : CrossingChart N}

lemma Fits.inner (h : Fits x d) (A : Context X g t s) :
    Fits (A.fill x) (nonzeroOffsetCrossingChart plain (A.placements ()) d) :=
  (Context_inner A x).fits h

lemma cutContext_inner (h : Fits x d) (A : Context X g t s) :
    cutContext (h.inner A) = A.pre (cutContext h) := by
  refine exposed _ _ ?_ ((A.fill_pre (cutContext h) (originalTerm h)).trans
    (congrArg A.fill (cutContext_unplug h)))
  rw [Context.pre_e]
  change (A.placements ()).f ∘ ((cutContext h).placements ()).f = _
  rw [cutContext_slot]
  rfl

lemma makePositive_inner (h : Fits x d) (A : Context X g t s) :
    makePositive (h.inner A) = A.fill (makePositive h) := by
  rw [← cutContext_on, cutContext_inner, ← cutContext_on h]
  exact A.fill_pre _ _

lemma makePositive_congr {y : ClosedTerm X g t} {e : CrossingChart N} (h : Fits x d) (k : Fits y e)
    (r : x = y) (p : d = e) : makePositive h = makePositive k := by subst y; subst e; rfl

lemma cutContext_cross {d' : CrossingChart N} (h : Fits x d) (k : Fits x d')
    (j : Disjoint (chartImage d) (chartImage d')) :
    cutContext (h.persist k j.symm) = makePositive (h.on_cutContext k j) :=
  exposed _ _ ((congrArg Manifold.Collars.OrientedEmbedding.f (congrFun (makePositive_slots _)
          ())).trans (cutContext_slot h))
    ((makePositive_outer _ (originalTerm h)).symm.trans (makePositive_congr _ _
          (cutContext_unplug h) rfl))

end CollisionExtension

end

end OAI.Geometry.Skein.WeightedTangle

namespace OAI.Geometry.Skein.WeightedTangle

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option genInjectivity false

open Manifold.Gluing Set Function Filter _root_.Topology PhasedTangle FramedFamily
open TangleCategory (Frame support pullFrame Euclidean)
open _root_.CategoryTheory
variable {M N : Manifold.Collars.CollaredPiece 2} {P Q : Topology.Prism} {I : Type}
  {L : I → Manifold.Collars.CollaredPiece 2}

open Manifold.TangentOrientation Manifold.Cutting Crossing

namespace CollisionExtension
variable {X Y : Labels} {g : Prop}

open OAI.Algebra.BigradedComplex OAI.CategoryTheory.BigradedDG
variable {C : Interpretation X} {W : FunctorialAction C} {D : Transport W True}
  {E : Interpretation Y} {V : FunctorialAction E} {D' : Transport V True}

abbrev NonzeroOffset := {e : Offset // e.val ≠ 0}

def positiveEndpoint : NonzeroOffset := ⟨plus, plus_pos.ne'⟩

def negativeEndpoint : NonzeroOffset := ⟨minus, minus_neg.ne⟩

def referenceOffset (e : NonzeroOffset) : NonzeroOffset :=
  if e.val.val < 0 then negativeEndpoint else positiveEndpoint

def offsetPath (e : NonzeroOffset) (t : Time) : NonzeroOffset :=
  ⟨⟨(1-t.val) * (referenceOffset e).val.val + t.val * e.val.val,
    abs_le.mpr ((convex_Icc _ _) (abs_le.mp (referenceOffset e).val.prop)
      (abs_le.mp e.val.prop) (sub_nonneg.mpr t.prop.2) t.prop.1 (sub_add_cancel _ _))⟩, by
    change (1-t.val) * (referenceOffset e).val.val + t.val * e.val.val ≠ 0
    rw [referenceOffset]; split
    · rename_i h
      exact ne_of_lt (convex_Iio (0 : ℝ) minus_neg h
        (sub_nonneg.mpr t.prop.2) t.prop.1 (sub_add_cancel _ _))
    · rename_i h
      exact ne_of_gt (convex_Ioi (0 : ℝ) plus_pos (lt_of_le_of_ne (not_lt.mp h) e.prop.symm)
        (sub_nonneg.mpr t.prop.2) t.prop.1 (sub_add_cancel _ _))⟩

lemma offsetPath_zero (e : NonzeroOffset) : offsetPath e 0 = referenceOffset e := by
  apply Subtype.ext; apply Subtype.ext; simp [offsetPath]

lemma offsetPath_one (e : NonzeroOffset) : offsetPath e 1 = e := by
  apply Subtype.ext; apply Subtype.ext; simp [offsetPath]

abbrev OffsetPlot (e : P → NonzeroOffset) := Crossing.OffsetPlot (fun p => (e p).val)

lemma offset_neg_of_neg {e : P → NonzeroOffset} (a : CollisionExtension.OffsetPlot e) (p q) :
    (e p).val.val < 0 → (e q).val.val < 0 := by
  intro i
  by_contra n
  have : PreconnectedSpace P := isPreconnected_iff_preconnectedSpace.mp P.cell.convex.isPreconnected
  obtain ⟨r, u⟩ := intermediate_value_univ p q (f := fun t => (e t).val.val) (PlotVal.continuous a)
    ⟨i.le, not_lt.mp n⟩
  exact (e r).prop u

lemma offsetPlot_offsetPath {e : P → NonzeroOffset} (a : CollisionExtension.OffsetPlot e)
    {t : P → Time} (b : PlotScalar (fun p => (t p).val)) :
    CollisionExtension.OffsetPlot (fun p => offsetPath (e p) (t p)) := by
  have c : PlotScalar (fun p => (referenceOffset (e p)).val.val) := by
    have m p : referenceOffset (e p) = referenceOffset (e P.point) := by
      rw [referenceOffset, referenceOffset]
      exact if_congr ⟨offset_neg_of_neg a _ _, offset_neg_of_neg a _ _⟩ rfl rfl
    rw [show (fun p => (referenceOffset (e p)).val.val) = _ from funext fun p =>
      congrArg (fun z : NonzeroOffset => z.val.val) (m p)]
    exact PlotVal.const _
  exact fun p => PlotAt.add (PlotAt.mul (PlotAt.sub (PlotVal.const (A := R) (1 : ℝ) p) (b p)) (c p))
    (PlotAt.mul (b p) (a p))

section
variable (f : CrossingTransport D) (k : Bool → ℝ) (h : Sorted k) (m : Framing) (e : NonzeroOffset)

abbrev regularTerm (X : Labels) (k : Bool → ℝ) (m : Framing) (e : NonzeroOffset) :=
  crossingTerm X k m _ e.prop

def referenceArrow : Arrow C (Crossing.crossingSite k m) :=
  if e.val.val < 0 then f.line k h m else C.idArrow (positive X k m)

lemma referenceArrow_isoBetween :
    IsoBetween (regularTerm X k m (offsetPath e 0)) (positive X k m)
      (referenceArrow f k h m e) := by
  rw [offsetPath_zero, referenceOffset, referenceArrow]
  split
  · exact IsoBetween.iso _
  exact IsoBetween.point _ _

def TransportedCrossing (s : Arrow C (Crossing.crossingSite k m)) :=
  Parallel D (fun t => regularTerm X k m (offsetPath e t)) (fun _ => positive X k m)
    0 1 (referenceArrow f k h m e) s

lemma exists_crossingArrow : ∃ s, TransportedCrossing f k h m e s :=
  Parallel.some D
    (crossingTerm_plot _ k (.const m) (offsetPlot_offsetPath (e := fun _ => e) (PlotVal.const _) time_plot)
        _)
    (.const _) (referenceArrow_isoBetween f k h m e).toEnds 1

def crossingArrow := (exists_crossingArrow f k h m e).choose

lemma transportedCrossing : TransportedCrossing f k h m e (crossingArrow f k h m e) :=
  (exists_crossingArrow f k h m e).choose_spec

lemma crossingArrow_isoBetween :
    IsoBetween (regularTerm X k m e) (positive X k m) (crossingArrow f k h m e) := by
  simpa only [offsetPath_one] using Parallel.isoBetween (transportedCrossing f k h m e)
    (referenceArrow_isoBetween ..)

end

section
variable (f : CrossingTransport D) (k : Bool → ℝ) (h : Sorted k)
    {m : P → Framing} (a : FramingPlot m) {e : P → NonzeroOffset}
      (b : CollisionExtension.OffsetPlot e)

include a b in
lemma referenceArrow_para (p q : P) :
    Parallel D (fun p => regularTerm X k (m p) (offsetPath (e p) 0))
      (fun p => positive X k (m p))
      p q (referenceArrow f k h (m p) (e p)) (referenceArrow f k h (m q) (e q)) := by
  simp only [offsetPath_zero, referenceOffset, referenceArrow]
  by_cases l : (e p).val.val < 0
  · simp_rw [ite_eq_left (offset_neg_of_neg b p _ l)]
    exact ⟨negative_plot _ k a, positive_plot _ k a, _, rfl,
      congrArg (C.arrow _ _) (f.moves k h a p q)⟩
  · simp_rw [ite_eq_right (mt (offset_neg_of_neg b _ p) l)]
    exact Parallel.point (positive_plot _ k a)

def rising (p : P) : Time ⟶ CollisionExtension.cylinder P :=
  Topology.Prism.liftProd (Topology.Prism.const _ p) (𝟙 _)

include a b in
lemma crossingArrow_para (p q : P) :
    Parallel D (fun p => regularTerm X k (m p) (e p))
      (fun p => positive X k (m p))
      p q (crossingArrow f k h (m p) (e p)) (crossingArrow f k h (m q) (e q)) := by
  let x :=
    fun y : CollisionExtension.cylinder P => regularTerm X k (m (baseProjection y))
      (offsetPath (e (baseProjection y)) (timeProjection y))
  let z := fun y : CollisionExtension.cylinder P => positive X k (m (baseProjection y))
  have u : TermPlot x := crossingTerm_plot _ _ (a.reindex baseProjection)
    (offsetPlot_offsetPath (e := fun y => e (baseProjection y)) (PlotVal.reindex _ b) axialProjection_plot) _
  have v : TermPlot z := positive_plot _ _ (a.reindex baseProjection)
  have v0 := Parallel.reflect (j := timeSlice P 0) (x := x) (y := z) (l := p) (r := q)
    (referenceArrow_para f k h a b p q) u v
  have w p := Parallel.reflect (j := rising p) (x := x) (y := z) (l := 0) (r := 1)
    (transportedCrossing f k h (m p) (e p)) u v
  have v1 := ((w p).symm.trans v0).trans (w q)
  suffices Parallel D (fun p => regularTerm X k (m p) (offsetPath (e p) 1))
      (fun p => positive X k (m p))
      p q (crossingArrow f k h (m p) (e p)) (crossingArrow f k h (m q) (e q)) by
    simpa only [offsetPath_one]
  exact v1.pull (j := timeSlice P 1) (l := p) (r := q)

end

abbrev chartArrow (f : CrossingTransport D) (d : CrossingChart M) (h : Sorted d.weights)
    (e : d.offset.val ≠ 0) :=
  crossingArrow f d.weights h d.framing ⟨d.offset, e⟩

abbrev Fits.chartArrow {s : WeightedTangle.Site M} {t : ∀ i, WeightedTangle.Site (L i)}
    {x : Term X True t s} {d} (h : Fits x d) (f : CrossingTransport D) :=
  CollisionExtension.chartArrow f d h.sort (h.offset x.disjointWeights)

lemma chartArrow_isoBetween {s : WeightedTangle.Site M} {t : ∀ i, WeightedTangle.Site (L i)}
    {x : Term X True t s} {d} (f : CrossingTransport D) (h : Fits x d) :
    IsoBetween (localTerm X h.original) (positiveTerm X True d) (h.chartArrow f) :=
  crossingArrow_isoBetween f d.weights h.sort d.framing ⟨d.offset, h.offset x.disjointWeights⟩

section
variable {s : WeightedTangle.Site M} {x : ClosedTerm X True s} {d : CrossingChart M}

def insertedArrow (f : CrossingTransport D) (h : Fits x d) : Arrow C s :=
  W.applyContext (cutContext h) (h.chartArrow f)

lemma insertedArrow_isoBetween (f : CrossingTransport D) (h : Fits x d) :
    IsoBetween x (makePositive h) (insertedArrow f h) := by
  have n : IsoBetween (originalTerm h) (positiveTerm X True d) (h.chartArrow f) :=
    chartArrow_isoBetween ..
  have a := n.applyContext W (cutContext h)
  rw [cutContext_unplug, cutContext_on] at a
  exact a

lemma insertedArrow_congr (f : CrossingTransport D) {y : ClosedTerm X True s} (h : Fits x d)
    (k : Fits y d) (e : x = y) :
    insertedArrow f h = insertedArrow f k := by cases e; rfl

lemma insertedArrow_inner {t : WeightedTangle.Site N} (f : CrossingTransport D) (h : Fits x d)
    (A : Context X True s t) :
    insertedArrow f (h.inner A) = W.applyContext A (insertedArrow f h) := by
  erw [insertedArrow, cutContext_inner]
  exact W.applyContext_pre A (cutContext h) (h.chartArrow f)

end

lemma chartArrow_para {k : P → Bool → ℝ} (f : CrossingTransport D)
    (key : ∀ p q, k p = k q) (h : ∀ p, Sorted (k p))
    {m : P → Framing} (a : FramingPlot m) {e : P → NonzeroOffset}
      (b : CollisionExtension.OffsetPlot e) (p q : P) :
    Parallel D (fun p => regularTerm X (k p) (m p) (e p))
      (fun p => positive X (k p) (m p)) p q
      (crossingArrow f (k p) (h p) (m p) (e p)) (crossingArrow f (k q) (h q) (m q) (e q)) := by
  obtain ⟨_, rfl⟩ : ∃ k', k = fun _ => k' := ⟨_, funext fun t => key t p⟩
  exact crossingArrow_para f _ _ a b p q

lemma insertedArrow_para {s : P → WeightedTangle.Site M} (f : CrossingTransport D)
    {x : ∀ p, ClosedTerm X True (s p)}
    {d : P → CrossingChart M} (a : TermPlot x) (b : CrossingChartPlot d) (h : ∀ p, Fits (x p) (d p))
      (p q) :
    Parallel D x (fun p => makePositive (h p)) p q (insertedArrow f (h p))
      (insertedArrow f (h q)) := by
  have t : Parallel D (fun p => originalTerm (h p)) (fun p => positiveTerm X True (d p)) p q
      ((h p).chartArrow f) ((h q).chartArrow f) :=
    chartArrow_para f b.key (fun _ => (h _).sort) b.transverseFrame
      (e := fun p => ⟨_, (h p).offset (x p).disjointWeights⟩) b.offset p q
  have u := t.applyContext (cutContext_plot a b h)
  simp only [cutContext_on, cutContext_unplug] at u
  exact u

lemma insertedArrow_swap {s : WeightedTangle.Site M} {t : WeightedTangle.Site N}
    {A : Context X True t s}
    (f : CrossingTransport D) {d} (h : Fits A d)
    {x y : ClosedTerm X True t} {v : Arrow C t} (e : Ends x y v)
    {r} (g : v.grade r) :
    insertedArrow f (h.outer y) * W.applyContext A v =
      W.applyContext (makePositive h) v * insertedArrow f (h.outer x) := by
  have n : IsoBetween (localTerm X h.original) (positiveTerm X True d) (h.chartArrow f) :=
    chartArrow_isoBetween f h
  have a := W.swap (cutTerm h)
    (twice x (localTerm X h.original)) (twice y (positiveTerm X True d))
    (nofun : Sum.inl () ≠ Sum.inr ())
    (by rintro (_|_) c b; exact (c rfl).elim; exact (b rfl).elim)
    (h.chartArrow f) v n.src n.tgt e.src e.tgt n.grade g
  erw [partialSubstitution_crossingChart, partialSubstitution_crossingChart,
      partialSubstitution_var, partialSubstitution_on, zero_koszulSign] at a
  have one (u : Arrow C s) : (1 : ℂ) • u = u :=
    congrArg (C.arrow _ _) (one_smul ℂ u.val)
  rw [one] at a
  exact a

lemma insertedArrow_swap_adj {s : WeightedTangle.Site M} {x : ClosedTerm X True s}
    (f : CrossingTransport D)
    {d d'} (h : Fits x d) (k : Fits x d')
    (j : Disjoint (chartImage d) (chartImage d')) :
    insertedArrow f (k.persist h j) * insertedArrow f h =
      insertedArrow f (h.persist k j.symm) * insertedArrow f k := by
  have n : IsoBetween (originalTerm h) (positiveTerm X True d) (h.chartArrow f) :=
    chartArrow_isoBetween f h
  have a := insertedArrow_swap f (h.on_cutContext k j) n.toEnds n.grade
  rw [insertedArrow_congr _ _ (k.persist h j) (cutContext_on h),
    insertedArrow_congr _ _ k (cutContext_unplug h), ← cutContext_cross h k j] at a
  exact a

end CollisionExtension

end

end OAI.Geometry.Skein.WeightedTangle

namespace OAI.Geometry.Skein.WeightedTangle

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option genInjectivity false

open Manifold.Gluing Set Function Filter _root_.Topology PhasedTangle FramedFamily
open TangleCategory (Frame support pullFrame Euclidean)
open _root_.CategoryTheory
variable {M N : Manifold.Collars.CollaredPiece 2} {P Q : Topology.Prism} {I : Type}
  {L : I → Manifold.Collars.CollaredPiece 2}

open Manifold.TangentOrientation Manifold.Cutting Crossing

namespace CollisionExtension
variable {X Y : Labels} {g : Prop}

open OAI.Algebra.BigradedComplex OAI.CategoryTheory.BigradedDG
variable {C : Interpretation X} {W : FunctorialAction C} {D : Transport W True}
  {E : Interpretation Y} {V : FunctorialAction E} {D' : Transport V True}

structure CompatibleReweighting (f : CrossingTransport D) (f' : CrossingTransport D') where
  profileMap : ProfileMap False
  action : profileMap.LabelLift X Y
  map : TransportMap D D' action.termMap.regular
  weightChange : ℝ ≃ ℝ
  preservesOrder : PreservesOrder profileMap weightChange
  crossingTransport : PreservesCrossingTransport f f' map preservesOrder

variable {f : CrossingTransport D} {f' : CrossingTransport D'}

namespace CompatibleReweighting
variable (J : CompatibleReweighting f f')

abbrev spot (d : CrossingChart M) :=
  nonzeroOffsetCrossingChart J.weightChange (identityPlacement M) d

variable {s : WeightedTangle.Site M} {d : CrossingChart M}

abbrev mark (x : ClosedTerm X False s) : ClosedTerm Y False (J.profileMap.site s) :=
  J.action.closedTerm x

abbrev mapRegularTerm (x : ClosedTerm X True s) : ClosedTerm Y True (J.profileMap.site s) :=
  J.action.termMap.regular.mapRegular x

abbrev «over» (u : Arrow C s) : Arrow E (J.profileMap.site s) :=
  J.map.mapArrow u

lemma mark_profile (x : ClosedTerm X False s) (c) :
    (J.mark x).profile (J.weightChange c) = x.profile c :=
  J.preservesOrder.profile _ _

lemma project (x : ClosedTerm X False s) :
    Project J.weightChange (identityPlacement M) x (J.mark x) :=
  project_relabel J.action J.preservesOrder x _ _

lemma markFits {x : ClosedTerm X False s} (h : Fits x d) : Fits (J.mark x) (J.spot d) :=
  (J.project x).fits h

lemma fits_mapRegularTerm {x : ClosedTerm X True s} (h : Fits x d) : Fits (J.mapRegularTerm x) (J.spot d) :=
  (J.markFits h.allowCollisions).wrap (fun _ => (J.mapRegularTerm x).disjointWeights)

omit J in
lemma braid {r : ℝ ≃ ℝ} (k : Bool → ℝ) (m : Framing) (e : NonzeroOffset) (c) :
    (regularTerm Y (r ∘ k) m e).profile (r c) = (regularTerm X k m e).profile c := by
  funext z
  change (coloredCrossing (r ∘ k) m e.val (.inr e.prop)).profile (r c) z =
    (coloredCrossing k m e.val (.inr e.prop)).profile c z
  by_cases v : ∃ i, k i = c ∧ Crossing.pos e.val.val i z.2.val = z.1.val
  · obtain ⟨i, rfl, j⟩ := v
    exact (coloredCrossing_eval _ i z j).trans (coloredCrossing_eval _ i z j).symm
  refine Eq.trans (by_contra fun n => ?_) (Eq.symm (by_contra fun n => ?_)) (b := 0)
  · obtain ⟨i, a, b⟩ := (coloredCrossing_support _ _ z).mp n
    exact v ⟨i, r.injective a, b⟩
  exact v ((coloredCrossing_support _ _ z).mp n)

lemma mark_makePositive {x : ClosedTerm X False s} (h : Fits x d) :
    J.mark (makePositive h) = makePositive (J.markFits h) := by
  refine ClosedTerm.ext ?_ ?_
  · funext c z
    obtain ⟨c, rfl⟩ := J.weightChange.surjective c
    rw [mark_profile]
    by_cases i : z ∈ insertionRange d
    · obtain ⟨v, rfl⟩ := i
      apply (place_here h.slot v).cancel.mp
      change TangleCategory.pullFrame (Inner Manifold.Collars.planeCylinder) (insertionMap d) _ v =
        TangleCategory.pullFrame (Inner Manifold.Collars.planeCylinder) (insertionMap (J.spot d)) _ v
      erw [InsertLocal.read, InsertLocal.read]
      exact congrFun (braid (X := X) (Y := Y) (r := J.weightChange) d.weights d.framing
          positiveEndpoint c).symm v
    rw [makePositive_shade h i, makePositive_shade (J.markFits h) i, J.mark_profile]
  · rw [makePositive_marks]
    change J.action.mark '' (makePositive h).marks = _
    rw [makePositive_marks]
    rfl

omit J in
lemma site_closedTerm {s t : WeightedTangle.Site M} (p : s = t)
    {x : ClosedTerm X g s} {y : ClosedTerm X g t} (w : x.profile = y.profile) (m : x.marks =
        y.marks) :
    HEq x y := by subst t; exact heq_of_eq (ClosedTerm.ext w m)

lemma mapRegularTerm_regularTerm (k : Bool → ℝ) (m : Framing) (e : NonzeroOffset) :
    HEq (J.mapRegularTerm (regularTerm X k m e)) (regularTerm Y (J.weightChange ∘ k) m e) := by
  apply site_closedTerm (J.preservesOrder.crossingSite k m)
  · funext c
    obtain ⟨c, rfl⟩ := J.weightChange.surjective c
    exact (J.preservesOrder.profile _ _).trans (braid (X := X) (Y := Y) ..).symm
  · exact image_empty J.action.mark

omit J in
lemma site_point {s t : WeightedTangle.Site M} (p : s = t)
    {x : ClosedTerm X True s} {y : ClosedTerm X True t} (h : HEq x y) :
    HEq (C.idArrow x) (C.idArrow y) := by subst t; cases h; rfl

omit J in
lemma site_parallel {s t : WeightedTangle.Site M} (p : s = t)
    {x y : P → ClosedTerm X True s} {x' y' : P → ClosedTerm X True t}
    {u v u' v'} {l r : P}
    (a : Parallel D x y l r u v) (b : Parallel D x' y' l r u' v')
    (hx : ∀ k, HEq (x k) (x' k)) (hy : ∀ k, HEq (y k) (y' k))
    (h : HEq u u') : HEq v v' := by
  subst t; cases h
  rw [show x' = x from funext fun _ => eq_of_heq (hx _).symm,
      show y' = y from funext fun _ => eq_of_heq (hy _).symm] at b
  exact heq_of_eq (a.unique b)

lemma over_referenceArrow (k : Bool → ℝ) (h : Sorted k) (m : Framing) (e : NonzeroOffset) :
    HEq (J.over (referenceArrow f k h m e))
      (referenceArrow f' (J.weightChange ∘ k) (J.preservesOrder.sort h) m e) := by
  unfold referenceArrow
  split
  · exact J.crossingTransport k h m
  rw [CompatibleReweighting.over, over_point]
  exact site_point (J.preservesOrder.crossingSite ..) (J.mapRegularTerm_regularTerm k m positiveEndpoint)

lemma over_crossingArrow (k : Bool → ℝ) (h : Sorted k) (m : Framing) (e : NonzeroOffset) :
    HEq (J.over (crossingArrow f k h m e))
      (crossingArrow f' (J.weightChange ∘ k) (J.preservesOrder.sort h) m e) :=
  site_parallel (J.preservesOrder.crossingSite k m)
    (Parallel.map J.map (transportedCrossing f k h m e))
    (transportedCrossing f' (J.weightChange ∘ k) (J.preservesOrder.sort h) m e)
    (fun t => J.mapRegularTerm_regularTerm k m (offsetPath e t))
    (fun _ => J.mapRegularTerm_regularTerm k m positiveEndpoint)
    (J.over_referenceArrow ..)

omit J in
lemma site_insertedArrow {x : ClosedTerm X True s} (h : Fits x d)
    {t : WeightedTangle.Site Manifold.Collars.planeCylinder} (p : t =
        CollisionExtension.crossingSite d) (A : Context X True t s)
    (z : ClosedTerm X True t) (u : Arrow C t)
    (e : HEq u (h.chartArrow f)) (slot : (A.placements ()).f = insertionMap d)
    (fill : A.fill z = x) :
    W.applyContext A u = insertedArrow f h := by
  subst t
  rw [eq_of_heq e,
    (Context.test z (originalTerm h)
      (Manifold.Collars.OrientedEmbedding.ext_fun (slot.trans (cutContext_slot h).symm))
      (fill.trans (cutContext_unplug h).symm))]
  rfl

lemma over_insertedArrow {x : ClosedTerm X True s} (h : Fits x d) :
    J.over (insertedArrow f h) = insertedArrow f' (J.fits_mapRegularTerm h) := by
  rw [CompatibleReweighting.over, insertedArrow, J.map.action]
  exact site_insertedArrow (J.fits_mapRegularTerm h) (J.preservesOrder.crossingSite d.weights d.framing) _
    (J.mapRegularTerm (originalTerm h)) _
    (J.over_crossingArrow d.weights h.sort d.framing ⟨d.offset, h.offset x.disjointWeights⟩)
    (cutContext_slot h)
    ((J.map.mapRegular_fill (cutContext h) (originalTerm h)).symm.trans
      (congrArg J.mapRegularTerm (cutContext_unplug h)))

lemma mapRegularTerm_makePositive {x : ClosedTerm X True s} (h : Fits x d) :
    J.mapRegularTerm (makePositive h) = makePositive (J.fits_mapRegularTerm h) := by
  have t := congrArg Arrow.tgt (J.over_insertedArrow h)
  exact Eq.trans (congrArg J.mapRegularTerm (insertedArrow_isoBetween f h).tgt.symm)
    (t.trans (insertedArrow_isoBetween f' (J.fits_mapRegularTerm h)).tgt)

end CompatibleReweighting
end CollisionExtension

end

end OAI.Geometry.Skein.WeightedTangle
