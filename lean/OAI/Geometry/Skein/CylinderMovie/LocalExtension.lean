import OAI.Geometry.Skein.CylinderMovie.LocalWindows
import OAI.Geometry.Skein.CylinderMovie.TotalArrows

/-!
Subdivision at regular times extends an evaluation by composing local values. The extension respects
splicing.
-/

namespace OAI.Geometry.Skein.CylinderMovie

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option genInjectivity false

open Manifold.Gluing Manifold.Cutting Set Filter Function _root_.Topology _root_.Manifold
open Skein TangleCategory EnhancedSewing FramedFamily PhasedTangle Manifold.TransverseHeight
  BallGerm CylinderAlgebra CylinderAlgebra.TotalArrow

variable {h : PhaseMode} {K : BallOperations}
variable {M N T : Manifold.Collars.CollaredPiece 2} {b : Background h M} {c : Background h N}
  {d : Background h T}
variable {x y z : DecoratedTangle b} {p q : DecoratedTangle c} {l m u : OpenUnit}
variable {A : CylinderAlgebra h} {S : Domain h}

variable [HasMovieOperations]

/-- Evaluation of movies, not required a priori to respect edits or grading. -/
structure FiberEvaluation (K : BallOperations) (A : CylinderAlgebra h) (b : Background h M) where
  toArrow {x y : DecoratedTangle b} : Movie K x y → A.TotalArrow b
  hasEnds {x y : DecoratedTangle b} (a : Movie K x y) : (toArrow a).HasEnds x y
  eval_traceMovie {x y : DecoratedTangle b} (j : ObjectPath x y) (hj : ConstantNearEnds j.curve) :
    toArrow (j.traceMovie K hj) = A.pathArrow j.curve
  join {x y z : DecoratedTangle b} (a : Movie K y z) (g : Movie K x y) :
    toArrow (splice a g) = toArrow a * toArrow g
  motion {x y : DecoratedTangle b} {a v : Movie K x y} (m : Motion h (ambientWeight b) a.val v.val) :
    toArrow a = toArrow v
  reorderPins {x y : DecoratedTangle b} {a v : Movie K x y} {c : ℂ} (e : SignedPermutation a.val c v.val) :
    toArrow a = c • toArrow v

structure CompatibleEvaluations (K : BallOperations) (S : Domain h) (A : CylinderAlgebra h) where
  fiber {M : Manifold.Collars.CollaredPiece 2} {b : Background h M} : S b → FiberEvaluation K A b
  carry {M N : Manifold.Collars.CollaredPiece 2} {b : Background h M} {c : Background h N} {x y : DecoratedTangle b}
    (hb : S b) (hc : S c) (F : Unary b c) (a : Movie K x y) :
    (fiber hc).toArrow (placeUnary F a) = A.carry F ((fiber hb).toArrow a)

structure LocalExtension (K : BallOperations) (S : Domain h)
    (A : CylinderAlgebra h) extends CompatibleEvaluations K S A where
  shelter : LocallyCovered S
  transport {M N : Manifold.Collars.CollaredPiece 2} {b : Background h M} {c : Background h N} {x y : DecoratedTangle b}
    (hb : S b) (hc : S c) {F G : Unary b c} (r : OperationPath F G)
    (hr : ConstantNearEnds r.curve) (a : Movie K x y) :
    (fiber hc).toArrow (placeAlong r hr a) = A.transportedArrow r.curve ((fiber hb).toArrow a)
  transport_in_family {M : Manifold.Collars.CollaredPiece 2} {b : Background h M} (hb : S b)
    {x y : ℝ → DecoratedTangle b} {a : ∀ t, Movie K (x t) (y t)} (ha : PictureFamily R unitIntervalSet a) :
    A.pathArrow y * (fiber hb).toArrow (a 0) = (fiber hb).toArrow (a 1) * A.pathArrow x

lemma FiberEvaluation.toArrow_eq (C : FiberEvaluation K A b)
    {x' y' : DecoratedTangle b} {a : Movie K x y} {g : Movie K x' y'} (e : a.val = g.val) :
    C.toArrow a = C.toArrow g := by
  obtain ⟨rfl, rfl⟩ := a.endCondition.unique g.endCondition (congrArg GermDiagram.field e)
  exact congrArg C.toArrow (Subtype.ext e)

local instance : Inhabited OpenUnit := ⟨midTime⟩

section
omit [HasMovieOperations]

abbrev RegularTime (a : Picture K M) := {t // CylinderMovie.Regular a t}

lemma dense_regularTime (a : Movie K x y) :
    DenseRange (Subtype.val : RegularTime a.val → OpenUnit) :=
  (dense_regular a).mono (fun t ht => ⟨⟨t, ht⟩, rfl⟩)

@[elab_as_elim]
lemma cut_chain {a : Movie K x y}
    (P : ∀ l u, CylinderMovie.Regular a.val l → CylinderMovie.Regular a.val u → l < u → Prop)
    (hl : CylinderMovie.Regular a.val l) (hu : CylinderMovie.Regular a.val u) (lt : l < u)
    (join : ∀ r s t hr hs ht rs st, P r s hr hs rs → P s t hs ht st →
      P r t hr ht (lt_trans rs st))
    (small : ∀ t ∈ Icc l u, ∃ U ∈ 𝓝 t, ∀ r s hr hs rs, l ≤ r → s ≤ u →
      Icc r s ⊆ U → P r s hr hs rs) :
    P l u hl hu lt :=
  Topology.IntervalSubdivision.of_local (dense_regularTime a) (fun r s => P r.1 s.1 r.2 s.2)
    (a := ⟨l, hl⟩) (b := ⟨u, hu⟩) lt
    (fun _ _ _ rs st _ _ i j => join _ _ _ _ _ _ rs st i j)
    (fun t ht => by
      obtain ⟨U, h, i⟩ := small t ht
      exact ⟨U, h, fun r s rs => i _ _ r.2 s.2 rs⟩)

@[elab_as_elim]
lemma via_window {a : Movie K x y} (h : LocallyCovered S) (ta : AtMostTwoSingular a.val)
    (P : ∀ l u, CylinderMovie.Regular a.val l → CylinderMovie.Regular a.val u → l < u → Prop)
    (hl : CylinderMovie.Regular a.val l) (hu : CylinderMovie.Regular a.val u) (lt : l < u)
    (join : ∀ r s t hr hs ht rs st, P r s hr hs rs → P s t hs ht st →
      P r t hr ht (lt_trans rs st))
    (small : ∀ r s hr hs rs, l ≤ r → s ≤ u →
      ∀ N (c : Background _ N), S c → ∀ f : OpenUnit → Unary c b,
        View a.val (Icc r s) f → P r s hr hs rs) :
    P l u hl hu lt := by
  refine cut_chain P hl hu lt join fun t _ => ?_
  obtain ⟨U, m, N, c, hc, f, v⟩ := view_near h (ta t)
  exact ⟨U, m, fun r s hr hs rs le ge j => small r s hr hs rs le ge N c hc f (v.mono j)⟩

end

namespace LocalExtension
variable (C : LocalExtension K S A)
variable {a : Movie K p q} {f : OpenUnit → Unary b c}

private lemma windowValue_exists (hb : S b) (h : View a.val (Icc l u) f)
    (hl : CylinderMovie.Regular a.val l) (hu : CylinderMovie.Regular a.val u) (le : l ≤ u) :
    ∃ s, ∀ x y : DecoratedTangle b, ∀ v : Movie K x y, CarriesOn a f l u v →
      s = intervalSign a.val l u • A.transportedArrow (f ∘ clipTime l u)
        ((C.fiber hb).toArrow v) := by
  obtain ⟨x, y, v, hv⟩ := h.has_clip hl hu le
  refine ⟨intervalSign a.val l u • A.transportedArrow (f ∘ clipTime l u) ((C.fiber hb).toArrow v),
    fun x' y' w hw => ?_⟩
  rw [(C.fiber hb).toArrow_eq (a := v) (g := w)
    (hv.shows.inject hw.shows (operationFamily_clipReparam le h.wide))]

private def windowValue (hb : S b) (h : View a.val (Icc l u) f)
    (hl : CylinderMovie.Regular a.val l) (hu : CylinderMovie.Regular a.val u) (le : l ≤ u) :=
  (C.windowValue_exists hb h hl hu le).choose

private lemma windowValue_eq (hb : S b) (h : View a.val (Icc l u) f)
    {v : Movie K x y} (hv : CarriesOn a f l u v) :
    C.windowValue hb h hv.low hv.high hv.le =
      intervalSign a.val l u • A.transportedArrow (f ∘ clipTime l u) ((C.fiber hb).toArrow v) :=
  (C.windowValue_exists hb h hv.low hv.high hv.le).choose_spec x y v hv

omit [HasMovieOperations] in
lemma clipTime_le (le : l ≤ u) {I} (i : Icc l u ⊆ I) :
    SmoothChangeOn R openUnitInterval unitIntervalSet I (clipTime l u) :=
  ⟨fun _ h => i ((clipTime_change le).maps h), (clipTime_change le).smooth⟩

private lemma windowValue_split (hb : S b) (h : View a.val (Icc l u) f)
    (hl : CylinderMovie.Regular a.val l) (hm : CylinderMovie.Regular a.val m)
      (hu : CylinderMovie.Regular a.val u)
    (le : l ≤ m) (ge : m ≤ u) :
    C.windowValue hb h hl hu (le.trans ge) =
      C.windowValue hb (h.mono (Icc_subset_Icc le le_rfl)) hm hu ge *
      C.windowValue hb (h.mono (Icc_subset_Icc le_rfl ge)) hl hm le := by
  have i := Icc_subset_Icc le_rfl ge (a₁ := l)
  have j := Icc_subset_Icc le le_rfl (b₂ := u)
  obtain ⟨x, z, v, hv⟩ := h.has_clip hl hu (le.trans ge)
  obtain ⟨y, e⟩ := h.has_regularSlice ⟨le, ge⟩ hm
  obtain ⟨v₁, h₁⟩ := (h.interval i).carriesOn hl hm le hv.start e
  obtain ⟨v₂, h₂⟩ := (h.interval j).carriesOn hm hu ge e hv.finish
  obtain ⟨w, m, r⟩ := h.cleave hv h₁ h₂
  rw [C.windowValue_eq hb h hv, C.windowValue_eq hb _ h₁, C.windowValue_eq hb _ h₂,
    (C.fiber hb).motion m, (C.fiber hb).reorderPins r, (C.fiber hb).join, A.transportedArrow_smul,
    smul_smul, ← mul_assoc, intervalSign_sq, one_mul, TotalArrow.smul_mul, TotalArrow.mul_smul', smul_smul]

  rw [A.transportedArrow_paths_mul h.wide (clipTime_le le i) (clipTime_le ge j)
      (clipTime_change (le.trans ge))
    (by rw [clipTime_zero, clipTime_zero]) (by rw [clipTime_one, clipTime_zero]) (by rw [clipTime_one, clipTime_one])
    (((C.fiber hb).hasEnds v₁).dst.trans ((C.fiber hb).hasEnds v₂).src.symm)]

private lemma windowValue_nest (hb : S b) (hd : S d) {g : OpenUnit → Unary d c}
    (h : View a.val (Icc l u) f) (h' : View a.val (Icc l u) g)
    (hl : CylinderMovie.Regular a.val l) (hu : CylinderMovie.Regular a.val u) (le : l ≤ u)
    (i : ∀ t ∈ Icc l u, frameRange (f t) ⊆ frameRange (g t)) :
    C.windowValue hb h hl hu le = C.windowValue hd h' hl hu le := by
  obtain ⟨k, w, e⟩ := h.factor h' i isCompact_Icc (nonempty_Icc.mpr le)
  obtain ⟨x, y, v, hv⟩ := h.has_clip hl hu le
  rw [C.windowValue_eq hb h hv, C.windowValue_eq hd h' (hv.widen w h'.wide e), restrictMovingSlot,
      C.transport hb hd]
  congr 1
  have j := clipTime_change le
  exact (A.transportedArrow_congr (g := fun t => nest (g (clipTime l u t)) (k (clipTime l u t)))
    (fun _ h => (e _ (j.maps h)).symm) _).trans
      (A.transportedArrow_nest (w.reparam j) (h'.wide.reparam j) _)

private structure WindowCover (S : Domain h) (a : Movie K p q) where
  I : Set OpenUnit
  chamber : Manifold.Collars.CollaredPiece 2
  background : Background h chamber
  small : S background
  op : OpenUnit → Unary background c
  covered : View a.val I op

private def patches (ta : AtMostTwoSingular a.val) :
    Topology.IntervalSubdivision.Transport (Subtype.val : RegularTime a.val → OpenUnit)
      (fun _ _ => A.TotalArrow c) (· * ·)
      (WindowCover.I (a := a) (S := S)) where
  injective := Subtype.val_injective
  dense := dense_regularTime a
  assoc := mul_assoc
  cover t := by
    obtain ⟨I, i, N, b, h, f, v⟩ := view_near C.shelter (ta t)
    exact ⟨⟨I, N, b, h, f, v⟩, i⟩
  piece w {x y} lt i := C.windowValue w.small (w.covered.mono i) x.2 y.2 lt.le
  split w {x y z} lt gt i := C.windowValue_split w.small (w.covered.mono i) x.2 y.2 z.2 lt.le gt.le
  match_near w w' t i j := by
    obtain ⟨I, m, N, b, h, k, v, r, s⟩ := view_refine C.shelter (ta t) w.covered w'.covered i j
    refine ⟨I, m, fun x y lt a u u' => ?_⟩
    exact (C.windowValue_nest h w.small (v.mono a) (w.covered.mono u) x.2 y.2 lt.le
      (fun z t => r z (a t) (u t))).symm.trans
        (C.windowValue_nest h w'.small (v.mono a) (w'.covered.mono u') x.2 y.2 lt.le
          (fun z t => s z (a t) (u' t)))

open Classical in

def localValue (a : Movie K p q) (l u : OpenUnit) : A.TotalArrow c :=
  if h : AtMostTwoSingular a.val ∧ CylinderMovie.Regular a.val l ∧ CylinderMovie.Regular a.val u ∧
    l < u then
    (C.patches h.1).transport (x := ⟨l, h.2.1⟩) (y := ⟨u, h.2.2.1⟩) h.2.2.2
  else A.identityArrow p

private lemma localValue_def (ta : AtMostTwoSingular a.val)
    (hl : CylinderMovie.Regular a.val l) (hu : CylinderMovie.Regular a.val u) (lt : l < u) :
    C.localValue a l u = (C.patches ta).transport (x := ⟨l, hl⟩) (y := ⟨u, hu⟩) lt := by
  rw [localValue, dite_eq_left ⟨ta, hl, hu, lt⟩]

lemma split (ta : AtMostTwoSingular a.val)
    (hl : CylinderMovie.Regular a.val l) (hm : CylinderMovie.Regular a.val m)
      (hu : CylinderMovie.Regular a.val u)
    (lt : l < m) (gt : m < u) :
    C.localValue a l u = C.localValue a m u * C.localValue a l m := by
  rw [C.localValue_def ta hl hu (lt.trans gt), C.localValue_def ta hm hu gt,
      C.localValue_def ta hl hm lt]
  exact (C.patches ta).transport_split lt gt

theorem in_view (ta : AtMostTwoSingular a.val)
    (hb : S b) (h : View a.val (Icc l u) f)
    {v : Movie K x y} (hv : CarriesOn a f l u v) (lt : l < u) :
    C.localValue a l u =
      intervalSign a.val l u • A.transportedArrow (f ∘ clipTime l u) ((C.fiber hb).toArrow v) := by
  rw [C.localValue_def ta hv.low hv.high lt,
    (C.patches ta).transport_piece ⟨_,M,b,hb,f,h⟩ _ (by exact Subset.rfl)]
  exact C.windowValue_eq hb h hv

lemma hasEnds (ta : AtMostTwoSingular a.val)
    (hl : CylinderMovie.Regular a.val l) (hu : CylinderMovie.Regular a.val u) (lt : l < u) :
    (C.localValue a l u).HasEnds (regularSlice a hl) (regularSlice a hu) := by
  refine via_window C.shelter ta _ hl hu lt ?_ ?_
  · intro l m u hl hm hu lt gt i j
    rw [C.split ta hl hm hu lt gt]
    exact j.mul i
  · intro l u hl hu lt _ _ M b hb f h
    obtain ⟨x, y, v, hv⟩ := h.has_clip hl hu lt.le
    rw [C.in_view ta hb h hv lt]
    have i := ((C.fiber hb).hasEnds v).transportedArrow (f ∘ clipTime l u)
    rw [comp_apply, comp_apply, clipTime_zero, clipTime_one, hv.start, hv.finish] at i
    exact i.smul _

lemma localValue_of_regular (ta : AtMostTwoSingular a.val) (lt : l < u)
    (good : ∀ t ∈ Icc l u, CylinderMovie.Regular a.val t)
    (g : OpenUnit → DecoratedTangle c) (e : ∀ t h, regularSlice a (good t h) = g t) :
    C.localValue a l u = A.pathArrow (g ∘ clipTime l u) := by
  have hl := good l ⟨le_rfl, lt.le⟩
  have hu := good u ⟨lt.le, le_rfl⟩
  revert good
  refine via_window C.shelter ta _ hl hu lt ?_ ?_
  · intro l m u hl hm hu lt gt j k good e
    have w : DecoratedTangleFamilyOn openUnitInterval (Icc l u) g :=
      (PictureFamily.const a).regularSlice_wide (fun _ _ => smoothAt_id.smoothGermWithin)
        good e
    have r := Icc_subset_Icc lt.le le_rfl (b₂ := u)
    have s := Icc_subset_Icc le_rfl gt.le (a₁ := l)
    rw [C.split ta hl hm hu lt gt,
      j (fun t h => good t (s h)) (fun t h => e t (s h)),
      k (fun t h => good t (r h)) (fun t h => e t (r h))]
    exact A.pathArrow_paths w (clipTime_le lt.le s) (clipTime_le gt.le r)
      (clipTime_change (lt.trans gt).le)
      (by rw [clipTime_zero, clipTime_zero]) (by rw [clipTime_one, clipTime_zero]) (by rw [clipTime_one, clipTime_one])
  · intro l u hl hu lt _ _ M b hb f h good e
    obtain ⟨x, y, v, hv⟩ := h.has_clip hl hu lt.le
    obtain ⟨j, s, t, r⟩ := h.carriesOn_smooth hv good
    rw [C.in_view ta hb h hv lt, intervalSign_none (misses_slab good), one_smul,
      eq_run j s v t, (C.fiber hb).eval_traceMovie]
    exact A.transportedArrow_pulses j.smoothFamily (h.wide.reparam (clipTime_change lt.le))
      (fun t m => (r t).trans (e _ ((clipTime_change lt.le).maps m)))

lemma localValue_of_rest (ta : AtMostTwoSingular a.val) (lt : l < u) {x : DecoratedTangle c}
    (h : ∀ t ∈ Icc l u, Rest a.val t x) :
    C.localValue a l u = A.identityArrow x :=
  (C.localValue_of_regular ta lt (fun t m => (h t m).regular) (fun _ => x)
    (fun t m => (h t m).regularSlice_eq)).trans (A.pathArrow_const x)

end LocalExtension

attribute [local instance] startFilter_neBot endFilter_neBot

section
omit [HasMovieOperations]

structure EndTimes (a : Movie K x y) (l u : OpenUnit) : Prop where
  initialSlice : InitialSlice a l
  finalSlice : FinalSlice a u
  lt : l < u

abbrev endsPair := startFilter ×ˢ endFilter

lemma ends_far (l u : OpenUnit) :
    ∀ᶠ r in endsPair, r.1 < l ∧ u < r.2 :=
  (eventually_startFilter.mpr ⟨l, fun _ j => j⟩).prod_mk
    (eventually_endFilter.mpr ⟨u, fun _ j => j⟩)

lemma endTimes_often (a : Movie K x y) :
    ∀ᶠ r in endsPair, EndTimes a r.1 r.2 := by
  filter_upwards [ends_far midTime midTime, (initialSlice_often a).prod_mk (finalSlice_often a)]
    with r h e
  exact ⟨e.1, e.2, h.1.trans h.2⟩

lemma endTimes (a : Movie K x y) :
    ∃ l u, EndTimes a l u :=
  let ⟨_, h⟩ := (endTimes_often a).exists
  ⟨_, _, h⟩

lemma EndTimes.left {a : Movie K x y} (e : EndTimes a l u) : CylinderMovie.Regular a.val l :=
  e.initialSlice.regular _ le_rfl

lemma EndTimes.right {a : Movie K x y} (e : EndTimes a l u) : CylinderMovie.Regular a.val u :=
  e.finalSlice.regular _ le_rfl

end

namespace LocalExtension
variable (C : LocalExtension K S A)
variable {a : Movie K p q}

/-- Value on a thin movie. -/
def extendedValue (a : Movie K p q) :=
  C.localValue a (endTimes a).choose (endTimes a).choose_spec.choose

lemma extendedValue_eq (ta : AtMostTwoSingular a.val) (e : EndTimes a l u) :
    C.extendedValue a = C.localValue a l u := by
  have w {l u} (e : EndTimes a l u) :
      ∀ᶠ r in endsPair, C.localValue a r.1 r.2 = C.localValue a l u := by
    filter_upwards [ends_far l u, endTimes_often a] with r h w
    have j := C.hasEnds ta e.left e.right e.lt
    rw [C.split ta w.left e.right w.right (h.1.trans e.lt) h.2,
      C.split ta w.left e.left e.right h.1 e.lt,
      C.localValue_of_rest ta h.1 (fun t m => e.initialSlice.rest m.2),
      C.localValue_of_rest ta h.2 (fun t m => e.finalSlice.rest m.1),
      A.mul_identityArrow (j.src.trans e.initialSlice.start),
      A.identityArrow_mul (j.dst.trans e.finalSlice.finish)]
  obtain ⟨_, i, j⟩ := ((w (endTimes a).choose_spec.choose_spec).and (w e)).exists
  exact i.symm.trans j

lemma extendedValue_hasEnds (ta : AtMostTwoSingular a.val) : (C.extendedValue a).HasEnds p q := by
  obtain ⟨_, _, e⟩ := endTimes a
  rw [C.extendedValue_eq ta e]
  simpa only [e.initialSlice.start, e.finalSlice.finish] using C.hasEnds ta e.left e.right e.lt

theorem extendedValue_localDiffeo (ta : AtMostTwoSingular a.val) (hc : S c) :
    C.extendedValue a = (C.fiber hc).toArrow a := by
  obtain ⟨l, u, e⟩ := endTimes a
  rw [C.extendedValue_eq ta e, C.in_view ta hc (view_self ..)
    (carriesOn_self a e.left e.right e.lt.le) e.lt,
    e.initialSlice.intervalSign, one_smul]
  let v := clip a e.left e.right e.lt.le
  change A.transportedArrow (fun _ => selfOp c) ((C.fiber hc).toArrow v) = _
  rw [transportedArrow_const, carry_self, (C.fiber hc).motion
    (v := Movie.cast v e.initialSlice.start e.finalSlice.finish)
    (motion_clip e.initialSlice e.finalSlice e.lt.le)]
  exact (C.fiber hc).toArrow_eq rfl

theorem localValue_placedAlong {x y : DecoratedTangle d} {v : Movie K x y} {F : Unary c d}
    (ta : AtMostTwoSingular a.val) (h : PlacedAlong (fun _ => F) a.val v.val)
    (hl : CylinderMovie.Regular a.val l) (hu : CylinderMovie.Regular a.val u) (lt : l < u) :
    C.localValue v l u = A.carry F (C.localValue a l u) := by
  have ride : OperationFamily (fun _ => F) := InsertionFamilyOn.const F
  have tv := (h.atMostTwoSingular_iff ride)
  refine via_window C.shelter ta _ hl hu lt ?_ ?_
  · intro l m u hl hm hu lt gt i j
    rw [C.split ta hl hm hu lt gt,
      C.split (tv.mpr ta) (h.regular ride hl) (h.regular ride hm) (h.regular ride hu) lt gt,
      i, j, carry_mul]
  · intro l u hl hu lt _ _ M b hb f w
    obtain ⟨x, y, g, hg⟩ := w.has_clip hl hu lt.le
    rw [C.in_view ta hb w hg lt,
      C.in_view (tv.mpr ta) hb (w.extend ride h) (hg.extend w.wide ride h) lt,
      h.intervalSign_eq, carry_smul, ← transportedArrow_const]
    congr 1
    exact A.transportedArrow_nest (w.wide.reparam (clipTime_change lt.le))
      (InsertionFamilyOn.const F) _

theorem extendedValue_placeUnary (ta : AtMostTwoSingular a.val) (F : Unary c d) :
    AtMostTwoSingular (placeUnary F a).val ∧ C.extendedValue (placeUnary F a) =
      A.carry F (C.extendedValue a) := by
  have h := (placeUnary_spec F a).placedAlong
  have tv := (h.atMostTwoSingular_iff (InsertionFamilyOn.const F)).mpr ta
  obtain ⟨_, i, j⟩ := ((endTimes_often a).and (endTimes_often (placeUnary F a))).exists
  refine ⟨tv, ?_⟩
  rw [C.extendedValue_eq ta i, C.extendedValue_eq tv j, C.localValue_placedAlong ta h i.left i.right i.lt]

omit [HasMovieOperations] in
private lemma clipTime_affine {r : OpenUnit → OpenUnit} {g v : Picture K N}
    (h : TimePullback r g v) (le : l ≤ u) :
    EqOn (r ∘ clipTime l u) (clipTime (r l) (r u)) unitIntervalSet := by
  intro t ht
  rw [comp_apply]
  rcases ht.1.eq_or_lt with e|e
  · rw [← e, clipTime_zero, clipTime_zero]
  rcases ht.2.eq_or_lt with i|i
  · rw [i, clipTime_one, clipTime_one]
  exact h.aff le ⟨t, e, i⟩

theorem localValue_timePullback {x y : DecoratedTangle c} {v : Movie K x y} {r : OpenUnit → OpenUnit}
    (ta : AtMostTwoSingular a.val) (tv : AtMostTwoSingular v.val) (h : TimePullback r a.val v.val)
    (hl : CylinderMovie.Regular a.val l) (hu : CylinderMovie.Regular a.val u) (lt : l < u) :
    C.localValue v (r l) (r u) = C.localValue a l u := by
  refine cut_chain _ hl hu lt ?_ ?_
  · intro l m u hl hm hu lt gt i j
    rw [C.split ta hl hm hu lt gt,
      C.split tv (h.regular hl) (h.regular hm) (h.regular hu) (h.mono lt) (h.mono gt), i, j]
  · intro t _
    obtain ⟨I, m, M, b, hb, f, w⟩ := view_near C.shelter (tv (r t))
    refine ⟨r ⁻¹' I.ordConnectedComponent (r t),
      (h.admissibleReparametrization.smooth t).self_of_nhds.continuousAt (ordConnectedComponent_mem_nhds.mpr m), ?_⟩
    intro l u hl hu lt _ _ i
    have o : (I.ordConnectedComponent (r t)).OrdConnected := by infer_instance
    have w' := w.interval (show Icc (r l) (r u) ⊆ I from
      (o.out (i ⟨le_rfl, lt.le⟩) (i ⟨lt.le, le_rfl⟩)).trans ordConnectedComponent_subset)
    have w'' := h.view (show MapsTo r (Icc l u) I from
      fun t m => ordConnectedComponent_subset (i m)) w
    obtain ⟨x, y, g, hg⟩ := w''.has_clip hl hu lt.le
    rw [C.in_view tv hb w' (hg.timePullback h) (h.mono lt),
      C.in_view ta hb w'' hg lt, h.intervalSign_eq]
    congr 1
    exact A.transportedArrow_congr (fun t m => congrArg f (clipTime_affine h lt.le m).symm) _

theorem extendedValue_splice {g : Movie K x y} {a : Movie K y z}
    (ta : AtMostTwoSingular a.val) (tg : AtMostTwoSingular g.val) :
    AtMostTwoSingular (splice a g).val ∧ C.extendedValue (splice a g) = C.extendedValue a *
      C.extendedValue g := by
  have h := splice_spec a g
  have tv := h.atMostTwoSingular ta tg
  obtain ⟨l, m, i⟩ := endTimes g
  obtain ⟨n, u, j⟩ := endTimes a
  have lt := (half_before m).trans (half_after n)
  have left := lower_mono i.lt
  have right := upper_mono j.lt
  have k : EndTimes (splice a g) (lower l) (upper u) :=
    ⟨h.initialSlice i.initialSlice, h.finalSlice j.finalSlice, left.trans (lt.trans right)⟩
  have gm := h.timePullbackL.regular i.right
  have gn := h.timePullbackU.regular j.left
  refine ⟨tv, ?_⟩
  rw [C.extendedValue_eq tv k,
    C.split tv k.left gn k.right (left.trans lt) right,
    C.split tv k.left gm gn left lt,
    C.localValue_timePullback tg tv h.timePullbackL i.left i.right i.lt,
    C.localValue_timePullback ta tv h.timePullbackU j.left j.right j.lt,
    C.localValue_of_rest tv lt (h.middle i.finalSlice j.initialSlice),
    ← C.extendedValue_eq tg i, ← C.extendedValue_eq ta j, A.identityArrow_mul (C.extendedValue_hasEnds tg).dst]

lemma localValue_reorderPins {v : Movie K p q} {r}
    (ta : AtMostTwoSingular a.val) (h : SignedPermutation a.val r v.val)
    (hl : CylinderMovie.Regular a.val l) (hu : CylinderMovie.Regular a.val u) (lt : l < u) (s t : ℂ)
    (hs : ViaZ (lowPins a.val l) (lowPins v.val l) s)
    (ht : ViaZ (lowPins a.val u) (lowPins v.val u) t) :
    s • C.localValue a l u = t • C.localValue v l u := by
  have tv := ta.reorderPins h
  revert s t
  refine via_window C.shelter ta _ hl hu lt ?_ ?_
  · intro l m u hl hm hu lt gt i j s t hs ht
    obtain ⟨z, hz⟩ := h.exists_via (below N m)
    rw [C.split ta hl hm hu lt gt, C.split tv (h.good hl) (h.good hm) (h.good hu) lt gt,
      ← TotalArrow.mul_smul', i _ _ hs hz, TotalArrow.mul_smul',
      ← TotalArrow.smul_mul, j _ _ hz ht, TotalArrow.smul_mul]
  · intro l u hl hu lt _ _ M b hb f w s t hs ht
    obtain ⟨x, y, g, hg⟩ := w.has_clip hl hu lt.le
    obtain ⟨g', hg', z, e, r⟩ := w.carriesOn_reorderPins h hg hs ht
    rw [C.in_view ta hb w hg lt, C.in_view tv hb (w.reorderPins h) hg' lt,
      (C.fiber hb).reorderPins e, transportedArrow_smul, smul_smul, smul_smul, smul_smul, ← r]
    congr 1
    ring

theorem extendedValue_evaluate {v : Movie K p q} {r}
    (ta : AtMostTwoSingular a.val) (h : SignedPermutation a.val r v.val) :
    C.extendedValue a = r • C.extendedValue v := by
  obtain ⟨_, i, j⟩ := ((endTimes_often a).and (endTimes_often v)).exists
  rw [C.extendedValue_eq ta i, C.extendedValue_eq (ta.reorderPins h) j,
    ← C.localValue_reorderPins ta h i.left i.right i.lt 1 r, one_smul]
  · rw [i.initialSlice.lowPins, j.initialSlice.lowPins]
    exact SeparatingCut.SignedPerm.refl _
  · rw [i.finalSlice.lowPins, j.finalSlice.lowPins]
    exact h.2

theorem extendedValue_traceMovie (j : ObjectPath p q) (hj : ConstantNearEnds j.curve) :
    AtMostTwoSingular (j.traceMovie K hj).val ∧ C.extendedValue (j.traceMovie K hj) =
      A.pathArrow j.curve := by
  have h := j.run_spec K hj
  have ta := atMostTwoSingular_regular h.regular
  refine ⟨ta, ?_⟩
  obtain ⟨l, u, e⟩ := endTimes (j.traceMovie K hj)
  rw [C.extendedValue_eq ta e, C.localValue_of_regular ta e.lt (fun t _ => h.regular t) _
    (fun t _ => h.regularSlice_eq t)]
  let f := Subtype.val ∘ clipTime l u
  have hf : Tweens R unitIntervalSet f :=
    SmoothChangeOn.comp (Q := openUnitInterval) (A := R) (f := Subtype.val) (v := unitIntervalSet)
      ⟨fun t _ => ⟨t.property.1.le, t.property.2.le⟩, fun t _ => (pos_localDiffeo t).smoothAt.smoothGermWithin⟩
      (clipTime_change e.lt.le)
  have low (r : ℝ) (i : 0 ≤ r) (k : r ≤ l.val) : j.curve r = p := by
    rcases i.eq_or_lt with rfl|i
    · exact j.start
    let t : OpenUnit := ⟨r, i, k.trans_lt l.property.2⟩
    exact (h.regularSlice_eq t).symm.trans (e.initialSlice.mono k).start
  have high (r : ℝ) (i : r ≤ 1) (k : u.val ≤ r) : j.curve r = q := by
    rcases i.eq_or_lt with rfl|i
    · exact j.finish
    let t : OpenUnit := ⟨r, u.property.1.trans_le k, i⟩
    exact (h.regularSlice_eq t).symm.trans (e.finalSlice.mono k).finish
  have s : f 0 = l.val := congrArg Subtype.val (clipTime_zero ..)
  have t : f 1 = u.val := congrArg Subtype.val (clipTime_one ..)
  let g : ObjectPath p q :=
    ⟨j.curve ∘ f, low _ (hf.maps zero01).1 s.le,
      high _ (hf.maps one01).2 t.symm.le, j.smoothFamily.reparam hf⟩
  change A.pathArrow g.curve = _
  rw [A.pathArrow_eq, A.pathArrow_eq]
  apply congrArg A.pack
  have w := lerp_mem_unitInterval second (hf.comp first) first
  refine A.homotopy ⟨_, j.smoothFamily.reparam w, ?_, ?_, ?_, ?_⟩
  · intro r _; simp [g, lerp]
  · intro r hr
    apply high _ (w.maps ⟨one01, hr⟩).2
    change _ ≤ lerp r (f 1) 1
    rw [t, lerp]
    nlinarith [mul_nonneg hr.1 (sub_nonneg.mpr u.property.2.le)]
  · intro r hr
    apply low _ (w.maps ⟨zero01, hr⟩).1
    change lerp r (f 0) 0 ≤ _
    rw [s, lerp]
    nlinarith [mul_nonneg hr.1 l.property.1.le]
  · intro r _; simp [lerp]

/-! ## Motion -/
open Classical in
private def sliceAt (a : Movie K p q) (l : OpenUnit) : DecoratedTangle c :=
  if h : CylinderMovie.Regular a.val l then regularSlice a h else p

omit [HasMovieOperations] in
private lemma sliceAt_eq (hl : CylinderMovie.Regular a.val l) :
    sliceAt a l = regularSlice a hl :=
  dite_eq_left hl

section
variable {a : ℝ → Movie K p q}

private lemma through
    (ha : PictureFamily R unitIntervalSet a) (ta : ∀ t ∈ unitIntervalSet,
        AtMostTwoSingular (a t).val)
    (hb : S b) {f : ℝ → OpenUnit → Unary b c}
    (h : WindowFamilyOn R (unitIntervalSet ×ˢ Icc l u) (fun t => (a t).val) f)
    (hl : ∀ t ∈ unitIntervalSet, CylinderMovie.Regular (a t).val l)
    (hu : ∀ t ∈ unitIntervalSet, CylinderMovie.Regular (a t).val u) (lt : l < u) :
    A.pathArrow (fun t => sliceAt (a t) u) * C.localValue (a 0) l u =
      C.localValue (a 1) l u * A.pathArrow (fun t => sliceAt (a t) l) := by
  have w (t) (ht : t ∈ unitIntervalSet) : View (a t).val (Icc l u) (f t) :=
    h.view (fun _ i => ⟨ht, i⟩)
  have v (t) :
      ∃ x y : DecoratedTangle b, ∃ g : Movie K x y, t ∈ unitIntervalSet →
        CarriesOn (a t) (f t) l u g := by
    by_cases ht : t ∈ unitIntervalSet
    · obtain ⟨x, y, g, i⟩ := (w t ht).has_clip (hl _ ht) (hu _ ht) lt.le
      exact ⟨_, _, g, fun _ => i⟩
    · obtain ⟨x⟩ := h.nonempty_source
      exact ⟨_, _, idle K x, fun i => (ht i).elim⟩
  choose x y g i using v
  have hg := ha.down_clip (show IsPreconnected unitIntervalSet from isPreconnected_Icc)
    (timed_const l) (timed_const u) h (fun _ ht _ hr => ⟨ht, hr⟩)
    hl hu (fun _ _ => lt.le) (fun t ht => (i t ht).start)
    (fun t ht => (i t ht).finish) (v := g) (fun t ht => (i t ht).shows)
  have hf : InsertionFamilyOn (R.prod R) unitSquareSet (fun z => f z.2 (clipTime l u z.1)) :=
    h.wide.reparam (Q := R.prod openUnitInterval) (P := R.prod R) (r := fun z => (z.2, clipTime l u z.1))
      ⟨fun _ hz => ⟨hz.2, (clipTime_change lt.le).maps hz.1⟩,
        fun z hz => smoothAt_snd.smoothGermWithin.pair (((clipTime_change lt.le).comp first).smooth z hz)⟩
  have sq := A.transportedArrow_square hf ((C.fiber hb).hasEnds (g 0)).dst
    ((C.fiber hb).hasEnds (g 1)).src.symm (C.transport_in_family hb hg)
  simp only [clipTime_zero, clipTime_one] at sq
  have along {r} (hr : r ∈ Icc l u) : InsertionFamilyOn R unitIntervalSet (fun t => f t r) :=
    (h.along (timed_const r) (fun _ ht => ⟨ht, hr⟩)).wide
  erw [A.transportedArrow_pulses hg.start (along ⟨le_rfl, lt.le⟩)
        (k := fun t => sliceAt (a t) l)
        (fun t ht => (i t ht).start.trans (sliceAt_eq (hl t ht)).symm),
      A.transportedArrow_pulses hg.finish (along ⟨lt.le, le_rfl⟩)
        (k := fun t => sliceAt (a t) u)
        (fun t ht => (i t ht).finish.trans (sliceAt_eq (hu t ht)).symm)] at sq
  rw [C.in_view (ta _ zero01) hb (w _ zero01) (i _ zero01) lt,
    C.in_view (ta _ one01) hb (w _ one01) (i _ one01) lt,
    TotalArrow.mul_smul', TotalArrow.smul_mul,
    ha.intervalSign_eq (show IsPreconnected unitIntervalSet from isPreconnected_Icc)
      continuousOn_const continuousOn_const hl hu zero01 one01]
  exact congrArg (_ • ·) sq

private lemma covariance
    (ha : PictureFamily R unitIntervalSet a) (ta : ∀ t ∈ unitIntervalSet,
        AtMostTwoSingular (a t).val)
    {s} (hs : s ∈ unitIntervalSet) (hl : CylinderMovie.Regular (a s).val l)
    (hu : CylinderMovie.Regular (a s).val u) (lt : l < u) :
    ∃ V ∈ 𝓝[unitIntervalSet] s, ∀ r : ℝ → ℝ, Tweens R unitIntervalSet r →
      MapsTo r unitIntervalSet V →
      (∀ t ∈ unitIntervalSet, CylinderMovie.Regular (a (r t)).val l) →
      (∀ t ∈ unitIntervalSet, CylinderMovie.Regular (a (r t)).val u) →
      A.pathArrow (fun t => sliceAt (a (r t)) u) * C.localValue (a (r 0)) l u =
        C.localValue (a (r 1)) l u * A.pathArrow (fun t => sliceAt (a (r t)) l) := by
  have cs : IsCompact unitIntervalSet := isCompact_Icc
  refine cut_chain _ hl hu lt ?_ ?_
  · rintro l m u hl hm hu lt gt ⟨V, v, i⟩ ⟨W, w, j⟩
    have g : {t | Regular (a t).val m} ∈ 𝓝[unitIntervalSet] s :=
      eventually_nhdsWithin_iff.mpr
        ((tendsto_id.prodMk_nhds tendsto_const_nhds).eventually
          (ha.regular_near cs hm))
    refine ⟨_, inter_mem (inter_mem v w) g, fun r h maps gl gu => ?_⟩
    have gm : ∀ t ∈ unitIntervalSet, CylinderMovie.Regular (a (r t)).val m :=
      fun _ ht => (maps ht).2
    have k t (ht : t ∈ unitIntervalSet) :=
      C.split (ta _ (h.maps ht)) (gl t ht) (gm t ht) (gu t ht) lt gt
    rw [k _ zero01, k _ one01, ← mul_assoc,
      j r h (fun _ ht => (maps ht).1.2) gm gu, mul_assoc,
      i r h (fun _ ht => (maps ht).1.1) gl gm, ← mul_assoc]
  · intro t _
    let : SecondCountableTopology R.X := inferInstanceAs (SecondCountableTopology ℝ)
    obtain ⟨V, v, I, i, M, b, hb, f, w⟩ := ha.windowFamilyOn_near C.shelter cs hs (ta _ hs t)
    refine ⟨I, i, fun l u _ _ lt _ _ e => ⟨V, v, fun r h maps gl gu => ?_⟩⟩
    have d : SmoothChangeOn (R.prod openUnitInterval) (R.prod openUnitInterval)
        (unitIntervalSet ×ˢ Icc l u) (V ×ˢ I) (fun z => (r z.1, z.2)) :=
      ⟨fun z hz => ⟨maps hz.1, e hz.2⟩, fun z hz =>
        ((h.smooth _ hz.1).comp smoothAt_fst.smoothGermWithin hz
          (by filter_upwards [self_mem_nhdsWithin] with _ h; exact h.1)).pair smoothAt_snd.smoothGermWithin⟩
    exact C.through (ha.reparam h) (fun t ht => ta _ (h.maps ht)) hb
      (f := fun t => f (r t)) (w.reparam d) gl gu lt

private lemma extendedValue_toPictureFamily
    (ha : PictureFamily R unitIntervalSet a) (ta : ∀ t ∈ unitIntervalSet,
        AtMostTwoSingular (a t).val) :
    C.extendedValue (a 0) = C.extendedValue (a 1) := by
  have cs : IsCompact unitIntervalSet := isCompact_Icc
  obtain ⟨⟨l, u⟩, lt, i, j⟩ := ((ends_far midTime midTime).and
    ((ha.first cs).prod_mk (ha.last cs))).exists
  have e t (h : t ∈ unitIntervalSet) : EndTimes (a t) l u :=
    ⟨i t h, j t h, lt.1.trans lt.2⟩
  refine Topology.IntervalSubdivision.of_local denseRange_id (fun x y _ => C.extendedValue (a x) =
      C.extendedValue (a y))
    (a := 0) (b := 1) zero_lt_one (fun _ _ _ _ _ _ _ => Eq.trans) fun s hs => ?_
  obtain ⟨V, v, c⟩ := C.covariance ha ta hs (e s hs).left (e s hs).right (e s hs).lt
  obtain ⟨U, m, k⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.mp v
  refine ⟨U, m, fun x y xy hx hy inc => ?_⟩
  let r (t) := lerp t x y
  have h : Tweens R unitIntervalSet r :=
    lerp_mem_unitInterval (P := R) (s := unitIntervalSet) .refl (.const (Q := R) (t := unitIntervalSet) x ⟨hx, xy.le.trans hy⟩)
      (.const (Q := R) (t := unitIntervalSet) y ⟨hx.trans xy.le, hy⟩)
  have maps : MapsTo r unitIntervalSet V :=
    fun t ht => k ⟨inc (convex_Icc x y ⟨le_rfl, xy.le⟩ ⟨xy.le, le_rfl⟩
      (sub_nonneg.mpr ht.2) ht.1 (sub_add_cancel _ _)), h.maps ht⟩
  have f t (ht : t ∈ unitIntervalSet) := e _ (h.maps ht)

  have g t (ht : t ∈ unitIntervalSet) := ta _ (h.maps ht)
  have w := c r h maps (fun t ht => (f t ht).left) (fun t ht => (f t ht).right)
  rw [A.pathArrow_congr (g := fun _ => q)
        (fun t ht => (sliceAt_eq (f t ht).right).trans (f t ht).finalSlice.finish),
      A.pathArrow_congr (g := fun _ => p)
        (fun t ht => (sliceAt_eq (f t ht).left).trans (f t ht).initialSlice.start),
      ← C.extendedValue_eq (g _ zero01) (f _ zero01), ← C.extendedValue_eq (g _ one01) (f _ one01),
      pathArrow_const, pathArrow_const,
      A.identityArrow_mul (C.extendedValue_hasEnds (g _ zero01)).dst,
      A.mul_identityArrow (C.extendedValue_hasEnds (g _ one01)).src] at w
  simpa only [r, lerp, sub_zero, sub_self, zero_mul, one_mul, add_zero, zero_add] using w

end

theorem extendedValue_motion {v : Movie K p q} (ta : AtMostTwoSingular a.val)
    (tv : AtMostTwoSingular v.val)
    (m : Motion h (ambientWeight c) a.val v.val) :
    C.extendedValue a = C.extendedValue v := by
  obtain ⟨g, rfl, rfl, hg, tg⟩ := pictureFamily_atMostTwoSingular ta tv m
  exact C.extendedValue_toPictureFamily hg tg

end LocalExtension

end

end OAI.Geometry.Skein.CylinderMovie
