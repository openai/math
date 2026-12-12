import OAI.CategoryTheory.DG.SeamRigidity
import OAI.Geometry.Skein.Collar.GuidedPaths
import OAI.Geometry.Skein.CylinderMovie.EndRestrictions
import OAI.Geometry.Skein.CylinderMovie.SkeinPresentation

/-!
Marked movie evaluation respects motion and splicing. Small collar compressions adjust endpoints
along guided paths.
-/

namespace OAI.Geometry.Skein.Collar

noncomputable section

set_option genInjectivity false
set_option backward.isDefEq.respectTransparency false

open _root_.CategoryTheory OAI.Algebra.BigradedComplex OAI.CategoryTheory.BigradedDG
  OAI.CategoryTheory.DG
open Skein EnhancedSewing PhasedTangle BallGerm CylinderMovie

variable {h : PhaseMode} {a b : BoundaryColor h}
variable {K : BallOperations} {E : SplitDiagram (TermContext (BoundaryColor h)) DGCat}

namespace MovieEvaluation
open OAI.CategoryTheory.DG.BarGluing

variable [HasMovieOperations] (T : MovieEvaluation K E)

def evaluatedArrow (x y : MarkedObject E a) (F : WireMovie K x.wire y.wire) :
    BundledDGHom (E.obj ctx⟦a⟧) :=
  .put (T.evaluate x y F)

theorem baton_idle (x : MarkedObject E a) :
    T.evaluatedArrow x x (CylinderMovie.idle K (decoratedTangle x.wire)) = .one _ x.label :=
  congrArg BundledDGHom.put (T.idle x)

theorem baton_splice (x y z : MarkedObject E a)
    (G : WireMovie K y.wire z.wire) (F : WireMovie K x.wire y.wire) :
    T.evaluatedArrow x z (CylinderMovie.splice G F) =
      (T.evaluatedArrow x y F).compTotal (T.evaluatedArrow y z G) :=
  (congrArg BundledDGHom.put (T.splice ..)).trans (BundledDGHom.put_compTotal ..).symm

theorem baton_plant (t : UnaryExpression a b) (x y : MarkedObject E a)
    (F : WireMovie K x.wire y.wire) :
    T.evaluatedArrow (x.one t) (y.one t) (mapWire t.uno F) =
      (T.evaluatedArrow x y F).map (E.map t.erased) :=
  congrArg BundledDGHom.put (T.evaluate_placeUnary ..)

theorem baton_motion (x y : MarkedObject E a) (j : ObjectPath (decoratedTangle x.wire)
      (decoratedTangle y.wire))
    (hj : IsRealizedPath x.closedExpression y.closedExpression j.curve) :
    T.evaluatedArrow x y (j.trace K) = .one _ x.label :=
  BundledDGHom.ext rfl (MarkedObject.label_congr hj.erase).symm (T.motion x y j hj)

def EvaluatesTo (x y : MarkedObject E a) (P : Picture K a.site.piece)
    (u : BundledDGHom (E.obj ctx⟦a⟧)) : Prop :=
  ∃ F, F.val = P ∧ T.evaluatedArrow x y F = u

theorem evaluatesTo (x y : MarkedObject E a) (F : WireMovie K x.wire y.wire) :
    T.EvaluatesTo x y F.val (T.evaluatedArrow x y F) :=
  ⟨F, rfl, rfl⟩

variable {T}
variable {x y z : MarkedObject E a}
variable {P : Picture K a.site.piece}
variable {u v : BundledDGHom (E.obj ctx⟦a⟧)}

theorem EvaluatesTo.eq {F : WireMovie K x.wire y.wire}
    (h : T.EvaluatesTo x y F.val u) :
    T.evaluatedArrow x y F = u := by
  obtain ⟨G, e, rfl⟩ := h
  rw [show G = F from Subtype.ext e]

theorem EvaluatesTo.unique (h : T.EvaluatesTo x y P u) (k : T.EvaluatesTo x y P v) :
    u = v := by
  obtain ⟨_, rfl, rfl⟩ := h
  exact k.eq

theorem EvaluatesTo.src (h : T.EvaluatesTo x y P u) :
    u.src = x.label := by
  obtain ⟨_, _, rfl⟩ := h
  rfl

theorem EvaluatesTo.dst (h : T.EvaluatesTo x y P u) :
    u.dst = y.label := by
  obtain ⟨_, _, rfl⟩ := h
  rfl

theorem EvaluatesTo.degree (h : T.EvaluatesTo x y P u) :
    u.Homogeneous (P.degree + boundaryShift (site a.site)) := by
  obtain ⟨_, rfl, rfl⟩ := h
  exact T.degree ..

theorem EvaluatesTo.closedExpression {x' y' : MarkedObject E a} (h : T.EvaluatesTo x y P u)
    (l : x.closedExpression = x'.closedExpression) (r : y.closedExpression = y'.closedExpression) :
    T.EvaluatesTo x' y' P u :=
  MarkedObject.ext l ▸ MarkedObject.ext r ▸ h

variable {i j k : DecoratedTangle (site a.site)} {F : Movie K i j}

theorem EvaluatesTo.ends (h : T.EvaluatesTo x y F.val u) :
    decoratedTangle x.wire = i ∧ decoratedTangle y.wire = j := by
  obtain ⟨G, e, _⟩ := h
  exact (Movie.endCondition G).unique (Movie.endCondition F) (congrArg GermDiagram.field e)

theorem EvaluatesTo.via (h : T.EvaluatesTo x y F.val u) {G : Movie K i j}
    (e : classOf F = classOf G) :
    T.EvaluatesTo x y G.val u := by
  obtain ⟨rfl, rfl⟩ := h.ends
  exact ⟨G, rfl, (congrArg BundledDGHom.put (T.via x y e.symm)).trans h.eq⟩

theorem EvaluatesTo.splice {G : Movie K j k}
    (h : T.EvaluatesTo y z G.val v) (k : T.EvaluatesTo x y F.val u) :
    T.EvaluatesTo x z (CylinderMovie.splice G F).val (u.compTotal v) := by
  obtain ⟨rfl, rfl⟩ := h.ends
  obtain ⟨rfl, _⟩ := k.ends
  exact ⟨_, rfl, (T.baton_splice ..).trans (congrArg₂ BundledDGHom.compTotal k.eq h.eq)⟩

theorem evaluatesTo_motion (T : MovieEvaluation K E) (x y : MarkedObject E a)
    (p : ObjectPath i j) (hp : IsRealizedPath x.closedExpression y.closedExpression p.curve) :
    T.EvaluatesTo x y (p.trace K).val (.one _ x.label) := by
  have l : decoratedTangle x.wire = i := by rw [← x.wire_eq,hp.start,p.start]
  have r : decoratedTangle y.wire = j := by rw [← y.wire_eq,hp.finish,p.finish]
  subst i j
  exact ⟨_, rfl, T.baton_motion x y p hp⟩

end MovieEvaluation

end

end OAI.Geometry.Skein.Collar

/-! Small compressions from the identity. -/

namespace OAI.Geometry.Skein.Collar

noncomputable section

set_option backward.isDefEq.respectTransparency false

open Manifold.Gluing Manifold.Cutting Set Filter Function _root_.Topology
open EnhancedSewing PhasedTangle FramedFamily
open _root_.CategoryTheory OAI.CategoryTheory.DG

variable {W : CollaredRegion} {h : PhaseMode}

namespace CollaredRegion

abbrev freeCollar (W : CollaredRegion) :=
  W.slot '' freeInterior W.anchor ⟨0, by norm_num⟩

def fixedCore (W : CollaredRegion) (k : OpenUnit) : Set W.chamber.inside.X :=
  W.freeCollarᶜ ∪ (W.slot '' {z | |z.2.val| < k.val})

lemma fixedCore_slot (k x t) :
    W.slot (x, t) ∈ W.fixedCore k ↔
      (∃ b, W.anchor x b ∧ 0 < toward b t) ∨ |t.val| < k.val := by
  rw [fixedCore, mem_union, freeCollar, mem_compl_iff, W.inj.mem_set_image, W.inj.mem_set_image]
  simp only [freeInterior, mem_ofPred, not_forall, not_le, exists_prop]

lemma fixedCore_core (k) : W.core ⊆ W.fixedCore k :=
  fun _ hz => .inl (fun e => hz (image_subset_range _ _ e))

lemma fixedCore_mono : Monotone W.fixedCore :=
  fun _ _ e => union_subset_union Subset.rfl (image_mono (fun _ h => lt_of_lt_of_le (α := ℝ) h e))

lemma fixedCore_open (k) : IsOpen (W.fixedCore k) :=
  have slot := isOpenMap_iff_nhds_le.mpr fun z => (W.localDiffeo z).map.ge
  (W.proper _).isOpen_compl.union (slot _
    (isOpen_lt (continuous_subtype_val.comp continuous_snd).abs continuous_const))

lemma kept {K : Set W.chamber.inside.X} (hc : IsCompact K) :
    ∃ k, K ⊆ W.fixedCore k := by
  let k : OpenUnit := ⟨1/2, by norm_num⟩
  have : Nonempty OpenUnit := ⟨k⟩
  refine hc.elim_directed_cover _ fixedCore_open ?_ fixedCore_mono.directed_le
  intro z _
  by_cases e : z ∈ range W.slot
  · obtain ⟨⟨x, t⟩, rfl⟩ := e
    obtain ⟨r, h, h'⟩ := exists_between (abs_lt.mpr t.2)
    exact mem_iUnion.mpr ⟨⟨r, (abs_nonneg _).trans_lt h, h'⟩, (fixedCore_slot ..).mpr (.inr h)⟩
  exact mem_iUnion.mpr ⟨k, fixedCore_core k e⟩

end CollaredRegion

/-- A compression at cutoff k. -/
def FixesCore (W : CollaredRegion) (k : OpenUnit) (f : W.chamber.inside.X → W.chamber.inside.X) :
    Prop :=
  EqOn f id (W.fixedCore k)

variable {k : OpenUnit}

namespace FixesCore

variable {a : Embedding W W} (ha : FixesCore W k a.ambient.f)
include ha

lemma preimage {x t} (h : W.slot (x, t) ∈ W.fixedCore k) :
    a.base x = x ∧ (a.profile x).mapBand t = t :=
  Prod.mk.inj (W.inj ((a.slot x t).symm.trans (ha h)))

lemma zero (x) : a.base x = x ∧ (a.profile x).mapBand 0 = 0 :=
  ha.preimage ((CollaredRegion.fixedCore_slot ..).mpr (.inr (abs_zero.trans_lt k.2.1)))

lemma rev (x) : (a.profile x).rev = false := by
  obtain ⟨t, l, r⟩ := exists_between k.2.1
  let y : Band := ⟨t, by linarith, r.trans k.2.2⟩
  have e : (a.profile x).mapBand y = y :=
    (ha.preimage ((CollaredRegion.fixedCore_slot ..).mpr (.inr ((abs_of_pos l).trans_lt r)))).2
  have q := (a.profile x).strict
  split at q
  · apply False.elim
    have k' := q (show (0 : Band) < y from l)
    rw [e, (ha.zero x).2] at k'
    exact not_lt_of_gt (show (0 : Band) < y from l) k'
  · rename_i h
    simpa using h

lemma equivalent : (Embedding.refl W).Equivalent a where
  f := funext fun x => (ha.zero x).1.symm
  core _ hz := (ha (CollaredRegion.fixedCore_core k hz)).symm
  rev x := (ha.rev x).symm
  germ x b hb := by
    have ev : ∀ᶠ t in endFilter b, 0 < toward b t := by
      cases b
      · exact (eventually_lt_atBot (0 : Band)).mono fun _ h => neg_pos.mpr h
      exact eventually_gt_atTop (0 : Band)
    exact ev.mono fun _ h => (ha.preimage ((CollaredRegion.fixedCore_slot ..).mpr
          (.inl ⟨b, hb, h⟩))).2.symm

lemma mix {b : Embedding W W} (hb : FixesCore W k b.ambient.f)
    (e : a.Equivalent b) (p : Align a b a b) (r : unitInterval) :
    FixesCore W k (Interpolation.interpolate e p r).ambient.f := by
  intro z hz
  have e' := Interpolation.equivalent_mix e p r
  by_cases mem : z ∈ range W.slot
  · obtain ⟨⟨x, t⟩, rfl⟩ := mem
    rw [Embedding.slot, Interpolation.fiberLabels_mix, (ha.preimage hz).2, (hb.preimage hz).2,
        lerpBand_refl,
      ← e'.f, (ha.zero x).1]
    rfl
  exact (e'.core mem).symm.trans (ha hz)

end FixesCore

def StandardOutsideCore {a : BoundaryData h W} (k : OpenUnit) (x : DecoratedTangle a.background) :
    Prop :=
  EqOn x.field (W.baseline a.sideLabels) (W.fixedCore k)ᶜ

variable {a : BoundaryData h W}

lemma StandardOutsideCore.exists_k (x : DecoratedTangle a.background) :
    ∃ k, StandardOutsideCore k x := by
  obtain ⟨K, hK, h⟩ := mem_cocompact.mp
    ((SmoothBoundaryData.const a).agree (DecoratedTangleFamilyOn.const (P := R) (s := univ) x))
  obtain ⟨k, hk⟩ := CollaredRegion.kept hK
  exact ⟨k, fun _ hz => h (fun hj => hz (hk hj)) (0 : ℝ) trivial⟩

namespace CompatibleEmbeddings

variable {ι : Type} [Finite ι] {r : CompatibleEmbeddings (fun _ : ι => a) a}
variable (hr : ∀ i, FixesCore W k (r.embeddings i).ambient.f)
include hr

lemma fixesCore_gapLabel (y t) :
    r.gapLabel y t = labelField (a.sideLabels (side t)) y := by
  have h (l : r.Fiber y) : l ∈ r.below y t ↔ side t = true := by
    change (((r.embeddings l.i).profile l.x).mapBand 0 < t ∨
      (((r.embeddings l.i).profile l.x).mapBand 0 = t ∧ ((r.embeddings l.i).profile l.x).rev = false)) ↔ _
    rw [((hr _).zero _).2, (hr _).rev]
    simp [side, ← le_iff_lt_or_eq]
  apply r.gapLabel_eq
  cases e : side t
  · rw [show r.below y t = ∅ from eq_empty_of_forall_notMem
      (fun l hl => by simpa [e] using (h l).mp hl)]
    exact FiberLabels.west _
  rw [eq_univ_of_forall (fun l => (h l).mpr e)]
  exact FiberLabels.east _

lemma fixesCore_gapField : r.gapField = W.baseline a.sideLabels :=
  congrArg W.extendByZero (funext fun _ => fixesCore_gapLabel hr ..)

lemma actOnField_of_fixesCore [Nonempty ι] (x : DecoratedTangle a.background)
    (hx : StandardOutsideCore k x) :
    r.actOnField (fun _ => x.field) = x.field := by
  let step := W.baseline a.sideLabels
  have through :=
    (r.actOnField_eq_iff (fun _ => step) step).mp (r.actOnField_baseline.trans (fixesCore_gapField hr))
  rw [r.actOnField_eq_iff]
  constructor
  · intro i
    funext z
    by_cases h : z ∈ W.fixedCore k
    · have eg : (r.embeddings i).ambient.f =ᶠ[𝓝 z] id :=
        mem_of_superset ((CollaredRegion.fixedCore_open k).mem_nhds h) (fun _ hz => hr i hz)
      exact (gaugePull_germ _ eg rfl).trans (congrFun (gaugePull_id _) z)
    have h' : (r.embeddings i).ambient.f z ∉ W.fixedCore k := fun hh =>
      h (((r.embeddings i).ambient.inj ((hr i) hh)) ▸ hh)
    exact (gaugePull_mono (hx h')).trans ((congrFun (through.1 i) z).trans (hx h).symm)
  · rw [fixesCore_gapField hr]
    intro z hz
    inhabit ι
    exact hx (fun h => hz (mem_iUnion.mpr ⟨default, z, (hr _) h⟩))

end CompatibleEmbeddings

namespace Compression

variable {a : BoundaryColor h}

abbrev Index := ↥(univ : Set Unit)

abbrev CompatibleEmbeddingsM (a : BoundaryColor h) := ActivePlacement (fun _ : Index => a) a

def placement (r : CompatibleEmbeddingsM a) : Placement (fun _ : Unit => a) a :=
  ⟨univ, r⟩

def compress (r : CompatibleEmbeddingsM a) (x : ClosedExpression a) : ClosedExpression a :=
  (placement r).expression.sub (fun _ => x) (fun {_ _ i} => Fin.elim0 i)

def identityCompression (a : BoundaryColor h) : CompatibleEmbeddingsM a :=
  CompatibleEmbeddings.unit (fun _ : Index => a.boundaryData) ⟨(), trivial⟩

lemma hum_fixesCore (i) : FixesCore a.region k ((identityCompression a).embeddings i).ambient.f :=
  fun _ _ => rfl

variable {Z : Type}

lemma quiet_steps (r : CompatibleEmbeddingsM a) (x : ClosedExpression a) (l) (f : _ → Z) :
    Expression.restrictionsAlong (compress r x) l f =
      Expression.restrictionsAlong x l (f ∘ (r.embeddings ⟨(), trivial⟩).ambient.f) := by
  rw [compress, Expression.steps_sub]
  exact le_antisymm (iUnion_subset (fun i => subset_rfl))
    (fun _ h => mem_iUnion.mpr ⟨⟨(), trivial⟩, h⟩)

lemma quiet_hum (x : ClosedExpression a) : compress (identityCompression a) x = x :=
  Expression.ext_steps (fun l => quiet_steps _ _ l id)

variable {r : CompatibleEmbeddingsM a}

lemma quiet_act {x : ClosedExpression a} (hx : StandardOutsideCore (a := a.boundaryData) k
      (decoratedTangle x.wire))
    (hr : ∀ i, FixesCore a.region k (r.embeddings i).ambient.f) :
    decoratedTangle (compress r x).wire = decoratedTangle x.wire := by
  apply DecoratedTangle.ext
  let : IsEmpty (Fin (ctx⟦⟧ : TermContext (BoundaryColor h)).len) := ⟨fun i => Fin.elim0 i⟩
  change (Expression.configuration (compress r x)).field = _
  rw [Expression.configuration_field, compress, Expression.sub_actOnField, Expression.expression_actOnField]
  refine Eq.trans ?_ (CompatibleEmbeddings.actOnField_of_fixesCore hr _ hx)
  exact congrArg r.actOnField (funext fun _ => (Expression.configuration_field x).symm)

variable {j : Embedding a.region a.region}

def ofSmallEmbedding (hj : FixesCore a.region k j.ambient.f) : CompatibleEmbeddingsM a where
  embeddings _ := j
  disjoint_ranges _ _ h := (h (Subsingleton.elim ..)).elim
  flow y := by
    refine FiberLabels.consistent_single ⟨⟨(), trivial⟩, y, (hj.zero y).1⟩ ?_ ?_
    · rintro ⟨i, x, e⟩
      have : x = y := (hj.zero x).1.symm.trans e
      subst x
      rfl
    exact fun s => (hj.equivalent.endpointMark a.boundaryData y s).symm.trans
      (Embedding.endpointMark_refl ..)

lemma bundled (hr : ∀ i, FixesCore a.region k (r.embeddings i).ambient.f) :
    (identityCompression a).Equivalent r :=
  ⟨fun i => (hr i).equivalent,
    fun i j x y h => by change x = y at h; subst y; cases Subsingleton.elim i j; simp ⟩

lemma smoothlyRealizable {P : Topology.Prism} {r : P → CompatibleEmbeddingsM a}
    (hr : PiecewiseActive r) (x : ClosedExpression a) :
    Expression.SmoothlyRealizable (fun p => compress (r p) x) :=
  Expression.SmoothlyRealizable.sub (t := fun p => (placement (r p)).expression)
    ⟨Placement.frame _ univ, r, hr, rfl⟩ (fun _ _ => x) (fun _ _ _ i => Fin.elim0 i)
      (fun _ => .const x)

lemma isRealizedPath {x : ClosedExpression a} (hx : StandardOutsideCore (a := a.boundaryData) k
      (decoratedTangle x.wire))
    (hr : ∀ i, FixesCore a.region k (r.embeddings i).ambient.f) :
    IsRealizedPath x (compress r x) (fun _ => decoratedTangle x.wire) := by
  have e := bundled hr
  have pp : PiecewiseActive (P := Topology.Prism.interval) (fun t => e.interpolate t) :=
    PiecewiseActive.dub (.const (identityCompression a)) (.const r) (fun _ => e) (𝟙 _)
  refine ⟨_, smoothlyRealizable pp x, by rw [e.dub_zero, quiet_hum], by rw [e.dub_one], fun t => ?_⟩
  exact quiet_act hx (fun i =>
    FixesCore.mix (hum_fixesCore i) (hr i) (e.g i) (e.align i i) t)

end Compression

def TransportsInputs {a : BoundaryColor h} (x y : ClosedExpression a)
    (f : a.region.chamber.inside.X → a.region.chamber.inside.X) :=
  ∀ {Z : Type} l (g : _ → Z), Expression.restrictionsAlong y l g = Expression.restrictionsAlong x l
    (g ∘ f)

lemma muffled {a : BoundaryColor h} {j : Embedding a.region a.region}
    {x : ClosedExpression a} (hx : StandardOutsideCore (a := a.boundaryData) k
        (decoratedTangle x.wire))
    (hj : FixesCore a.region k j.ambient.f) :
    ∃ y, TransportsInputs x y j.ambient.f ∧ IsRealizedPath x y (fun _ => decoratedTangle x.wire) :=
  ⟨Compression.compress (Compression.ofSmallEmbedding hj) x,
      fun l g => Compression.quiet_steps _ _ l g,
    Compression.isRealizedPath hx (fun _ => hj)⟩

end

end OAI.Geometry.Skein.Collar

namespace OAI.Geometry.Skein.Collar

noncomputable section

set_option backward.isDefEq.respectTransparency false

open _root_.CategoryTheory OAI.Algebra.BigradedComplex OAI.CategoryTheory.BigradedDG
  OAI.CategoryTheory.DG
open Skein EnhancedSewing PhasedTangle BallGerm CylinderMovie OAI.CategoryTheory.DG.BarGluing

variable {h : PhaseMode} {a b c : BoundaryColor h}

def HasConstantLift (x y : ClosedExpression a) :=
  IsRealizedPath x y (fun _ => decoratedTangle x.wire)

variable {x x' : ClosedExpression a} {y y' : ClosedExpression b}

lemma HasConstantLift.wire (hx : HasConstantLift x x') : x.wire = x'.wire :=
  (basedTangleEquiv _).injective (IsRealizedPath.finish hx).symm

lemma HasConstantLift.act (hx : HasConstantLift x x') (f : UnaryExpression a b) :
    HasConstantLift (f.act x) (f.act x') := by
  obtain ⟨p, hp, rfl, rfl, h⟩ := hx
  refine ⟨fun t => f.act (p t), ?_, rfl, rfl, ?_⟩
  · refine Expression.SmoothlyRealizable.sub (.const f.expression) _ _ ?_
    intro i
    obtain rfl := Subsingleton.elim (α := Fin 1) i 0
    exact hp
  · intro t
    rw [UnaryExpression.act_wire, UnaryExpression.act_wire, (basedTangleEquiv _).injective (h t)]

lemma HasConstantLift.double (hx : HasConstantLift x x') (hy : HasConstantLift y y')
    (f : BinaryExpression a b c) :
    HasConstantLift (f.act x y) (f.act x' y') := by
  obtain ⟨p, hp, rfl, rfl, h⟩ := hx
  obtain ⟨q, hq, rfl, rfl, k⟩ := hy
  refine ⟨fun t => f.act (p t) (q t), ?_, rfl, rfl, ?_⟩
  · refine Expression.SmoothlyRealizable.sub (.const f.expression) _ _ ?_
    intro i
    fin_cases i
    · exact hp
    exact hq
  intro t
  rw [BinaryExpression.act_wire, BinaryExpression.act_wire,
    (basedTangleEquiv _).injective (h t), (basedTangleEquiv _).injective (k t)]

variable {K : BallOperations} {E : SplitDiagram (TermContext (BoundaryColor h)) DGCat}

lemma HasConstantLift.tags {x y : MarkedObject E a}
    (hx : HasConstantLift x.closedExpression y.closedExpression) :
    x.wire = y.wire ∧ x.label = y.label :=
  ⟨x.wire_eq.symm.trans (hx.wire.trans y.wire_eq),
   MarkedObject.label_congr (IsRealizedPath.erase hx)⟩

namespace MovieEvaluation

variable [HasMovieOperations] {A : CylinderAlgebra h} {T : MovieEvaluation K E}
variable {x y z : MarkedObject E a}

lemma EvaluatesTo.soften (S : SkeinPresentation K A)
    (s : HasConstantLift x.closedExpression y.closedExpression)
    {P : Picture K a.site.piece} {u} (hP : T.EvaluatesTo y z P u) :
    T.EvaluatesTo x z P u := by
  let c := ObjectPath.constant (decoratedTangle y.wire)
  have r := T.evaluatesTo_motion x y c
    (IsRealizedPath.congr s (fun _ _ => congrArg decoratedTangle (s.wire.trans y.wire_eq)))
  have l := s.tags.2.trans hP.src.symm
  rw [l] at r

  obtain ⟨F, rfl, p⟩ := hP
  have g := (show T.EvaluatesTo y z F.val u from ⟨F, rfl, p⟩).splice r
  rw [BundledDGHom.one_compTotal] at g
  refine g.via (S.homologyEquiv.injective ?_)
  rw [S.class_eq, S.class_eq, S.splice, S.trace, A.constant, Morita.cohomComp_id]

lemma spacer (T : MovieEvaluation K E) (e : x.closedExpression.erase = y.closedExpression.erase) :
    ∃ F : WireMovie K x.wire y.wire, F.val.labeledGerms = [] ∧ T.evaluatedArrow x y F =
      .one _ x.label := by
  obtain ⟨j, hj⟩ := ClosedExpression.isRealizedPath e
  obtain ⟨F, r, p⟩ := T.evaluatesTo_motion x y j hj
  exact ⟨F, by rw [r]; exact (ObjectPath.run_spec ..).pins, p⟩

end MovieEvaluation

end

end OAI.Geometry.Skein.Collar
