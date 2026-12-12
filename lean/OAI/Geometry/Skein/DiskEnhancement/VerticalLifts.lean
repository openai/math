import OAI.Geometry.Skein.DiskEnhancement.ElementaryOperations

/-!
Composition histories specify lifts of the vertical operations compatible with restriction to
subintervals.
-/

namespace OAI.Geometry.Skein.DiskEnhancement

noncomputable section

set_option backward.isDefEq.respectTransparency false

open OAI.CategoryTheory.DG
open _root_.CategoryTheory Category MonoidalCategory

open OAI.Algebra.BigradedComplex OAI.CategoryTheory.BigradedDG
open EnhancedSewing FramedFamily PhasedTangle Cylinder CylinderReparam CylinderMovie
open CouponArray SpatialAlgebra

variable [IntervalOperations]
variable {C : CylinderAlgebra .bare} {o : PrismExtension C} {X : VerticalEvaluation o}
variable {A : (point C).Lift}
variable {m n k : ℕ} {T : LabelFamily}

structure CompositionHistory (A : (point C).Lift) (T : LabelFamily) (x : Vertex n → FrameRow) where
  rep {i j} (h : i ≤ j) : GradedLabel A T (x i) (x j)
  pause (i) : (rep (le_refl i)).Along (GradedLabel.identity A T _)
  compatible_comp {i j k} (h : i ≤ j) (l : j ≤ k) :
    (rep (h.trans l)).Along ((rep h).seq (rep l))

section
variable {x : Vertex n → FrameRow}

def CompositionHistory.reindex (d : CompositionHistory A T x) {f : Vertex m → Vertex n}
    (p : Monotone f) : CompositionHistory A T (fun i => x (f i)) where
  rep h := d.rep (p h)
  pause _ := d.pause _
  compatible_comp h l := d.compatible_comp (p h) (p l)

omit [IntervalOperations] in
lemma equivalentObject (i : Fin n) : i.castSucc ≤ i.succ := Fin.castSucc_lt_succ.le

variable (w : ∀ i : Fin n, GradedLabel A T (x i.castSucc) (x i.succ))

private def joinLast (j : Vertex n) : ∀ (i : Vertex n),
    i ≤ j → GradedLabel A T (x i) (x j) :=
  Fin.induction
    (fun i h => (by obtain rfl : i = 0 := le_antisymm h (Fin.zero_le _); exact GradedLabel.identity A T _))
    (fun b ind i h => if l : i ≤ b.castSucc then (ind i l).seq (w b)
      else (by obtain rfl : i = b.succ := le_antisymm h (not_le.mp l); exact GradedLabel.identity A T _))
    j

private lemma join_refl (j : Vertex n) :
    joinLast w j j le_rfl = GradedLabel.identity A T _ := by
  induction j using Fin.induction with
  | zero => rfl
  | succ b _ =>
    rw [joinLast, Fin.induction_succ, dite_eq_right Fin.castSucc_lt_succ.not_ge]

private lemma join_succ {i : Vertex n} {b : Fin n} (l : i ≤ b.castSucc) :
    joinLast w b.succ i (l.trans (equivalentObject b)) =
      (joinLast w b.castSucc i l).seq (w b) := by
  rw [joinLast, Fin.induction_succ, dite_eq_left l]
  rfl

private lemma join_chunk (s : A.Coherent (pointUnits C))
    {i j k : Vertex n} (h : i ≤ j) (l : j ≤ k) :
    (joinLast w k i (h.trans l)).Along
      ((joinLast w j i h).seq (joinLast w k j l)) := by
  induction k using Fin.induction with
  | zero =>
    obtain rfl : j = 0 := le_antisymm l (Fin.zero_le _)
    rw [join_refl]
    exact (GradedLabel.seq_right s.unital _).symm

  | succ b ih =>
    rcases lt_or_eq_of_le l with t|rfl
    · have u : j ≤ b.castSucc := Nat.le_of_lt_succ t
      rw [join_succ w (h.trans u), join_succ w u]
      exact ((ih u).seq (.refl _)).trans (GradedLabel.seq_assoc s.associative ..)
    rw [join_refl]
    exact (GradedLabel.seq_right s.unital _).symm

lemma compositionHistory_exists (s : A.Coherent (pointUnits C)) :
    ∃ d : CompositionHistory A T x, ∀ i,
      (d.rep (equivalentObject i)).Along (w i) := by
  refine ⟨⟨fun {_ _} => joinLast w _ _, ?_, join_chunk w s⟩, ?_⟩
  · intro i
    rw [join_refl]
    exact .refl _
  intro i
  change (joinLast w _ _ (equivalentObject i)).Along _
  rw [join_succ w le_rfl, join_refl]
  exact GradedLabel.seq_left s.unital _

end

omit [IntervalOperations] in
lemma intervals_thin {a b : Intervals} (sa : a.Spaced) (sb : b.Spaced)
    (e : ∀ g, g ∈ a ↔ g ∈ b) : a = b := by
  let r (g h : Interval) := g.hi ≤ h.lo
  let : Std.Irrefl r := ⟨fun g => g.lo_lt_hi.not_ge⟩
  let : Std.Antisymm r := ⟨fun g h u v =>
    (g.lo_lt_hi.not_ge (le_trans u (le_trans h.lo_lt_hi.le v))).elim⟩
  exact List.Pairwise.eq_of_mem_iff (r := r) sa sb e

namespace GradedLabel

variable {x y z : FrameRow}

def RealizesSpacedLabels (a : GradedLabel A T x y) (s : Set Interval) (p : LabelledTangle A T x y) :
    Prop :=
  ∃ b, a.Along b ∧ b.intervals.Spaced ∧
    (∀ g, g ∈ b.intervals ↔ g ∈ s) ∧ b.a = p

lemma RealizesSpacedLabels.unique {a : GradedLabel A T x y} {s p q}
    (h : a.RealizesSpacedLabels s p) (l : a.RealizesSpacedLabels s q) : p = q := by
  obtain ⟨_, d, u, f, rfl⟩ := h
  obtain ⟨_, e, v, k, rfl⟩ := l
  exact (d.symm.trans e).eq (intervals_thin u v fun g => (f g).trans (k g).symm)

lemma RealizesSpacedLabels.via {a b : GradedLabel A T x y} {s p} (h : a.RealizesSpacedLabels s p)
    (d : b.Along a) : b.RealizesSpacedLabels s p :=
  h.imp fun _ w => ⟨d.trans w.1, w.2⟩

lemma elementary_realizesSpacedLabels (p : LabelledTangle A T x y) :
    (elementary p).RealizesSpacedLabels {1} p :=
  ⟨_, .refl _, Intervals.spaced_one 1, by simp [elementary], rfl⟩

lemma identity_realizesSpacedLabels (A : (point C).Lift) (T : LabelFamily) (x : FrameRow) :
    (identity A T x).RealizesSpacedLabels ∅ (A.modelObject T.toLaxLabels
        (DiskEnhancement.idle x)) :=
  ⟨_, .refl _, Intervals.spaced_nil, by simp [identity], rfl⟩

lemma RealizesSpacedLabels.transport {a : GradedLabel A T x y} {s p}
    (h : a.RealizesSpacedLabels s p) (g : Interval) :
    a.RealizesSpacedLabels ((g * ·) '' s) (T.map (pointReparam A x y g).hom p) := by
  obtain ⟨b, d, u, f, rfl⟩ := h
  refine ⟨b.transport g, d.trans (b.transport_along g), (Intervals.scale_spaced ..).mpr u, ?_, rfl⟩
  simp [GradedLabel.transport, Intervals.scale, f]

lemma RealizesSpacedLabels.stack {a : GradedLabel A T x y} {b : GradedLabel A T y z}
    {s p t q} (h : a.RealizesSpacedLabels s p) (k : b.RealizesSpacedLabels t q) (g : OrderedPair) :
    (a.seq b).RealizesSpacedLabels ((g.l * ·) '' s ∪ (g.r * ·) '' t)
      (T.map (pointStack A x y z g).hom (T.pair p q)) := by
  obtain ⟨c, d, u, f, rfl⟩ := h
  obtain ⟨a', e, v, f', rfl⟩ := k
  refine ⟨c.stack a' g, (d.seq e).trans (c.stack_along a' g), Intervals.orderedPair_spaced u v g,
      ?_, rfl⟩
  simp [GradedLabel.stack, Intervals.orderedPair, Intervals.scale, f, f']

end GradedLabel

variable {P Q : Topology.Prism}

omit [IntervalOperations] in section

def insertions (u : VerticalMap P m n) (t : P) (a : Fin m → Set Interval)
    (j : Fin n) : Set Interval :=
  {g | ∃ i, ∃ h : u.hit i j, g ∈ (((u.put h).get t * ·) '' (a i))}

lemma insertions_seq (u : VerticalMap P m n) (v : VerticalMap P n k) (t : P)
    (a : Fin m → Set Interval) (j : Fin k) :
    insertions (u.seq v) t a j = insertions v t (insertions u t a) j := by
  have fee {i l} (h : u.hit i l) (p : v.hit l j) (g : Interval) :
      (v.put p).get t * ((u.put h).get t * g) =
        ((u.seq v).put (i := i) (j := j) ⟨l, h, p⟩).get t * g := by
    rw [← mul_assoc]
    exact congrArg (fun z => z.get t * g) (Incidence.put_comp h p).symm
  ext g
  constructor
  · rintro ⟨i, ⟨l, h, p⟩, x, b, rfl⟩
    exact ⟨l, p, _, ⟨i, h, x, b, rfl⟩, fee h p x⟩
  · rintro ⟨l, p, _, ⟨i, h, x, b, rfl⟩, rfl⟩
    exact ⟨i, ⟨l, h, p⟩, x, b, (fee h p x).symm⟩

lemma insertions_slice (d : Offset m n) (t : P) (a : Fin m → Set Interval) (j : Fin n) :
    insertions (.slice _ d) t a j = a (d.index j) := by
  ext g
  constructor
  · rintro ⟨i, h, x, b, rfl⟩
    obtain rfl : i = d.index j := h
    exact show 1 * x ∈ _ by rwa [one_mul]
  · exact fun h => ⟨_, rfl, g, h, one_mul _⟩

lemma insertions_nil (u : VerticalMap P 0 n) (t : P) (a : Fin 0 → Set Interval) (j : Fin n) :
    insertions u t a j = ∅ := by simp [insertions]

lemma insertions_one (z : HeightTuple P 1) (t : P) (a : Fin 1 → Set Interval) :
    insertions z.verticalBar t a 0 = ((z.get 0).get t * ·) '' a 0 := by
  ext g
  exact Fin.exists_fin_one.trans ⟨fun ⟨_, h⟩ => h, fun h => ⟨trivial, h⟩⟩

lemma insertions_two (z : HeightTuple P 2) (t : P) (a : Fin 2 → Set Interval) :
    insertions z.verticalBar t a 0 =
      ((z.get 0).get t * ·) '' a 0 ∪ ((z.get 1).get t * ·) '' a 1 := by
  ext g
  constructor
  · rintro ⟨i, p, h⟩
    fin_cases i
    exact .inl h
    exact .inr h
  · exact fun h => Or.elim h (fun m => ⟨0, trivial, m⟩) (fun m => ⟨1, trivial, m⟩)

end

variable {E : FamilyEnhancement o A}

abbrev VerticalColumn.framing (s : VerticalColumn P m) (t : P) (i : Vertex m) := (s.pt i).conf t

namespace VerticalIdentification

variable (b : VerticalIdentification E X)

/-- Exact over-concatenation test. -/
def Recorded (s : VerticalColumn P m) (u : VerticalMap P m n) (j : Fin n)
    (q : VerticalArrow X s u j) : Prop :=
  ∀ (T : LabelFamily) (t : P) (d : CompositionHistory A T (s.framing t))
    (a : Fin m → Set Interval) (x : ∀ i, T.obj (X.cat (s.face i))),
  (∀ i, (d.rep (equivalentObject i)).RealizesSpacedLabels (a i)
      (T.map (b.evaluateOperand (s.feasible i) t) (x i))) →
    (d.rep (u.mono (equivalentObject j))).RealizesSpacedLabels (insertions u t a j)
      (T.map (b.evaluateOperand ((s.cut u).feasible j) t) (q.evalLabels T.toLaxLabels x))

lemma Recorded.seq {b : VerticalIdentification E X}
    {s : VerticalColumn P m} {u : VerticalMap P m n} {v : VerticalMap P n k} {j : Fin k}
    {q : VerticalArrow X (s.cut u) v j} (e : b.Recorded (s.cut u) v j q)
    {f : ∀ i, VerticalArrow X s u i} (h : ∀ i, b.Recorded s u i (f i))
    (w : SupportedMap.DisjointSupports f) :
    b.Recorded s (u.seq v) j ((X.tensorFamily (s.cut u).face).substitute f w q) := by
  intro T t d a x hx
  erw [insertions_seq, SupportedMap.sub_evalLabels f w q]
  exact e T t (d.reindex u.mono) _ _ (fun i => h i T t d a x hx)

lemma Recorded.post {b : VerticalIdentification E X}
    {s : VerticalColumn P m} {u : VerticalMap P m n} {j : Fin n} {q : VerticalArrow X s u j}
    (h : b.Recorded s (u.seq (.one _ j)) 0 q) :
    b.Recorded s u j q := by
  intro T t d a x hx
  have w := h T t d a x hx
  erw [insertions_seq, insertions_slice (.step j)] at w
  exact w

lemma recorded_slice (s : VerticalColumn P m) (d : Offset m n) (j : Fin n) :
    b.Recorded s (.slice _ d) j ((X.tensorFamily s.face).var (d.index j)) := by
  intro T t l a x hx
  erw [insertions_slice, SupportedMap.var_evalLabels]
  exact hx (d.index j)

variable {v : ArrayAction} {S : HorizontalSystem v}

lemma recorded_nullary (bs : VerticalGeneratorLaws S) (s : VerticalColumn P 0)
    (z : HeightTuple P 0) :
    b.Recorded s z.verticalBar 0 (nullaryArrow X (S.verticalTerm s z.verticalBar 0)) := by
  intro T t d a x hx
  erw [insertions_nil, nullaryArrow, SupportedMap.constObj_evalLabels, MarkedDG.map_labelOfObj,
      b.evaluateOperand_obj,
    emptyLabel, bs.pureGenerators]
  exact (GradedLabel.identity_realizesSpacedLabels ..).via (d.pause 0)

lemma recorded_unaryMap (s : VerticalColumn P 1) (z : HeightTuple P 1) :
    b.Recorded s z.verticalBar 0 (b.unaryTerm s z) := by
  intro T t d a x hx
  erw [insertions_one, unaryTerm, unaryArrow_evalLabels, ← T.map_comp, b.unaryMap_t, T.map_comp]
  exact (hx 0).transport _

lemma recorded_binaryMap (s : VerticalColumn P 2) (z : HeightTuple P 2) :
    b.Recorded s z.verticalBar 0 (b.binaryTerm s z) := by
  intro T t d a x hx
  erw [insertions_two, binaryTerm, binaryArrow_evalLabels, ← T.map_comp,
    b.binaryMap_t (s.feasible 0) (s.feasible 1), T.map_comp, T.map_tensor]
  exact ((hx 0).stack (hx 1) ((standardSplit z).get t)).via
    (d.compatible_comp (equivalentObject 0) (equivalentObject (1 : Fin 2)))

lemma reflect {x y : VertexLabel P} (p : Feasible x y)
    {a c : T.obj (X.cat (familyColor p))}
    (e : ∀ t, T.map (b.evaluateOperand p t) a = T.map (b.evaluateOperand p t) c) : a = c := by
  refine T.reflect (b.dk p P.point).qff (fun i => ObjectFamily.ext fun t => ?_) (e _)
  rw [← b.evaluateOperand_obj p t, ← b.evaluateOperand_obj p t, ← T.valueAt_map, ← T.valueAt_map, e]

lemma pull_evaluateOperand {x y : VertexLabel P} (p : Feasible x y) (r : Q ⟶ P) (t : Q) :
    X.pull (familyColor p) r ≫ b.evaluateOperand (feasible_pull p r) t = b.evaluateOperand p
      (r t) := by
  erw [evaluateOperand, ← assoc, b.pull, assoc]
  exact congrArg (b.compareCell p ≫ ·) (E.pull_evaluate r t x y)

lemma compositionHistory (s : VerticalColumn P m) (t : P) (x : ∀ i, T.obj (X.cat (s.face i))) :
    ∃ d : CompositionHistory A T (s.framing t),
      ∀ i, (d.rep (equivalentObject i)).RealizesSpacedLabels {1}
        (T.map (b.evaluateOperand (s.feasible i) t) (x i)) := by
  obtain ⟨d, e⟩ := compositionHistory_exists (x := s.framing t)
    (fun i => GradedLabel.elementary (T.map (b.evaluateOperand (s.feasible i) t) (x i))) E.point_coherent
  exact ⟨d, fun i => (GradedLabel.elementary_realizesSpacedLabels _).via (e i)⟩

namespace Recorded
variable {b}
variable {s : VerticalColumn P m} {u : VerticalMap P m n} {j : Fin n}

variable (v)
include v

lemma unique {q l} (h : b.Recorded s u j q) (k : b.Recorded s u j l)
    (e : q.support = l.support) : q = l := by
  apply LabelFamily.evalLabels_ext (fun _ => v.available _) e
  intro T x
  refine b.reflect ((s.cut u).feasible j) (fun t => ?_)
  obtain ⟨d, m⟩ := b.compositionHistory s t x
  exact (h T t d _ x m).unique (k T t d _ x m)

lemma pull (r : Q ⟶ P) {q l} (h : b.Recorded s u j q)
    (k : b.Recorded (s.pull r) (u.pull r) j l)
    (e : q.support = l.support) :
    q.post (X.pull _ r) = l.precompFamily (fun i => X.pull (s.face i) r) := by
  apply LabelFamily.evalLabels_ext (fun _ => v.available _) (show q.support = l.support from e)
  intro T x
  refine b.reflect (feasible_pull ((s.cut u).feasible j) r) (fun t => ?_)
  obtain ⟨d, m⟩ := b.compositionHistory s (r t) x
  erw [SupportedMap.post_evalLabels, SupportedMap.precompFamily_evalLabels, ← T.map_comp,
      b.pull_evaluateOperand]
  refine (h T _ d _ x m).unique (k T t d (fun _ => {1}) _ (fun i => ?_))
  erw [← T.map_comp, b.pull_evaluateOperand (s.feasible i)]
  exact m i

end Recorded

end VerticalIdentification

end

end OAI.Geometry.Skein.DiskEnhancement

/-! The vertical solution. -/

namespace OAI.Geometry.Skein.DiskEnhancement

noncomputable section

set_option backward.isDefEq.respectTransparency false

open OAI.CategoryTheory.DG
open _root_.CategoryTheory Category MonoidalCategory

open OAI.Algebra.BigradedComplex OAI.CategoryTheory.BigradedDG
open EnhancedSewing FramedFamily PhasedTangle Cylinder CylinderReparam CylinderMovie
open CouponArray SpatialAlgebra

variable [IntervalOperations]
variable {C : CylinderAlgebra .bare} {o : PrismExtension C} {X : VerticalEvaluation o}
variable {A : (point C).Lift} {E : FamilyEnhancement o A}
variable {v : ArrayAction}
variable {P Q : Topology.Prism} {m n k : ℕ}

namespace HorizontalSystem
variable (S : HorizontalSystem v)

lemma verticalTerm_slice (s : VerticalColumn P m) (d : Offset m n) (j : Fin n) :
    S.verticalTerm s (.slice _ d) j = Operation.var s.face (d.index j) :=
  ((rectangularOperations v P).verticalOps S).inert s (.slice _ d) ⟨_, rfl⟩
    (i := d.index j) (j := j) rfl rfl

lemma verticalTerm_one (s : VerticalColumn P m) (i : Fin m) :
    S.verticalTerm s (.one _ i) 0 = Operation.var s.face i :=
  S.verticalTerm_slice s (.step i) 0

lemma verticalTerm_disjointInputs (s : VerticalColumn P m) (u : VerticalMap P m n) :
    DisjointUses (S.verticalTerm s u) :=
  ((rectangularOperations v P).verticalOps S).disjointInputs s u

lemma verticalTerm_seq (s : VerticalColumn P m) (u : VerticalMap P m n) (w : VerticalMap P n k)
    (j : Fin k) :
    S.verticalTerm s (u.seq w) j =
      (S.verticalTerm (s.cut u) w j).sub (S.verticalTerm s u) (S.verticalTerm_disjointInputs _ _) :=
  ((rectangularOperations v P).verticalOps S).seq s u w j (S.verticalTerm_disjointInputs _ _)

lemma verticalTerm_post (s : VerticalColumn P m) (u : VerticalMap P m n) (j : Fin n) :
    S.verticalTerm s (u.seq (.one _ j)) 0 = S.verticalTerm s u j := by
  erw [S.verticalTerm_seq, S.verticalTerm_one, Operation.var_sub]

end HorizontalSystem

namespace VerticalIdentification
variable (b : VerticalIdentification E X) (S : HorizontalSystem v)

structure SupportedLift (s : VerticalColumn P m) (u : VerticalMap P m n) (j : Fin n)
    (q : VerticalArrow X s u j) : Prop where
  realizes : DiskEnhancement.Realizes X (S.verticalTerm s u j) q
  recorded : b.Recorded s u j q

lemma chosenLift_slice (s : VerticalColumn P m) (d : Offset m n) (j : Fin n) :
    b.SupportedLift S s (.slice _ d) j ((X.tensorFamily s.face).var (d.index j)) where
  realizes := by rw [S.verticalTerm_slice]; exact Realizes.var X _ _
  recorded := b.recorded_slice s d j

variable {S} (bs : VerticalGeneratorLaws S) (st : GeneratedByBinary)

include bs

lemma chosenLift_zero (s : VerticalColumn P 0) (z : HeightTuple P 0) :
    b.SupportedLift S s z.verticalBar 0 (nullaryArrow X (S.verticalTerm s z.verticalBar 0)) :=
  ⟨realizes_nullaryArrow .., b.recorded_nullary bs s z⟩

lemma chosenLift_one (s : VerticalColumn P 1) (z : HeightTuple P 1) :
    b.SupportedLift S s z.verticalBar 0 (b.unaryTerm s z) :=
  ⟨b.unaryMap_realizes bs s z, b.recorded_unaryMap s z⟩

lemma chosenLift_two (s : VerticalColumn P 2) (z : HeightTuple P 2) :
    b.SupportedLift S s z.verticalBar 0 (b.binaryTerm s z) :=
  ⟨b.binaryMap_realizes bs s z, b.recorded_binaryMap s z⟩

omit bs

namespace SupportedLift
variable {b} {s : VerticalColumn P m} {u : VerticalMap P m n} {j : Fin n}

lemma inputSupport {q} (h : b.SupportedLift S s u j q) :
    q.support = {i | u.hit i j} :=
  h.realizes.inputSupport.trans (bass_used S s u j)

lemma unique {q r} (h : b.SupportedLift S s u j q) (k : b.SupportedLift S s u j r) : q = r :=
  h.recorded.unique v k.recorded (h.inputSupport.trans k.inputSupport.symm)

lemma post {q : VerticalArrow X s u j} (h : b.SupportedLift S s (u.seq (.one _ j)) 0 q) :
    b.SupportedLift S s u j q where
  realizes := (S.verticalTerm_post s u j) ▸ h.realizes
  recorded := h.recorded.post

lemma seq {w : VerticalMap P n k} {i : Fin k} {f : ∀ j, VerticalArrow X s u j} {q}
    (g : b.SupportedLift S (s.cut u) w i q) (h : ∀ j, b.SupportedLift S s u j (f j))
    (a : SupportedMap.DisjointSupports f) :
    b.SupportedLift S s (u.seq w) i ((X.tensorFamily (s.cut u).face).substitute f a q) where
  realizes := by
    rw [S.verticalTerm_seq]
    exact g.realizes.sub (fun j => (h j).realizes)
  recorded := g.recorded.seq (fun j => (h j).recorded) a

end SupportedLift

include bs st

lemma supportedLift (s : VerticalColumn P m) (u : VerticalMap P m n) (j : Fin n) :
    ∃ q, b.SupportedLift S s u j q := by
  refine st P (fun m n u => ∀ s j, ∃ q, b.SupportedLift S s u j q)
    ?_ ?_ ?_ ?_ m n u s j
  · rintro m' n' _ ⟨d, rfl⟩ s' i
    exact ⟨_, b.chosenLift_slice S s' d i⟩
  · intro k z le t i
    obtain rfl : i = 0 := Subsingleton.elim ..
    interval_cases k
    · exact ⟨_, b.chosenLift_zero bs t z⟩
    · exact ⟨_, b.chosenLift_one bs t z⟩
    · exact ⟨_, b.chosenLift_two bs t z⟩
  · intro m' n' k w p h g t i
    choose f hf using h t
    obtain ⟨q, r⟩ := g (t.cut w) i
    exact ⟨_, r.seq hf (Realizes.disjointInputs (fun i => (hf i).realizes)
          (S.verticalTerm_disjointInputs t w))⟩
  · intro m' n' w h t i
    obtain ⟨q, r⟩ := h i t 0
    exact ⟨q, r.post⟩

def verticalOps (P : Topology.Prism) : VerticalOperations (enhancedSyntax X P) where
  col s u j := (b.supportedLift bs st s u j).choose
  atSet s u j := (b.supportedLift bs st s u j).choose_spec.inputSupport
  inert := by
    rintro m n s _ ⟨d, rfl⟩ i j h _
    obtain rfl : i = d.index j := h
    exact (b.supportedLift bs st s _ j).choose_spec.unique (b.chosenLift_slice S s d j)
  seq s u w i d :=
    (b.supportedLift bs st s (u.seq w) i).choose_spec.unique
      ((b.supportedLift bs st (s.cut u) w i).choose_spec.seq
        (fun j => (b.supportedLift bs st s u j).choose_spec) (eapart d))

lemma verticalOps_supportedLift (s : VerticalColumn P m) (u : VerticalMap P m n) (j : Fin n) :
    b.SupportedLift S s u j ((b.verticalOps bs st P).col s u j) :=
  (b.supportedLift bs st s u j).choose_spec

def verticalAction : VerticalAction S X where
  ops := b.verticalOps bs st
  realizes s u j := (b.verticalOps_supportedLift bs st s u j).realizes
  pull r := by
    intro m n s u j
    have a := b.verticalOps_supportedLift bs st s u j
    have c := b.verticalOps_supportedLift bs st (s.pull r) (u.pull r) j
    exact a.recorded.pull v r c.recorded (a.inputSupport.trans c.inputSupport.symm)
  binaryAgreement := by
    intro P s F x
    let z := (binarySubdivision .half).stationary P
    erw [(b.verticalOps_supportedLift bs st s (binaryContraction P) 0).unique
        (b.chosenLift_two bs s z)]
    change (b.binaryTerm s z).evalLabels F x = _
    erw [binaryTerm, binaryArrow_evalLabels, b.binaryMap_half]

end VerticalIdentification

end

end OAI.Geometry.Skein.DiskEnhancement
