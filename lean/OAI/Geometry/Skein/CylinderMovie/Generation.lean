import OAI.Geometry.Skein.CylinderMovie.LocalExtension
import OAI.Geometry.Skein.CylinderMovie.PlacementNaturality
import OAI.Geometry.Skein.CylinderMovie.RestrictionToSlots

/-!
Traces, composition and local placements generate movies up to motion and reordering of marks.
-/

/-! ## Generation and raw extension -/

namespace OAI.Geometry.Skein.CylinderMovie

open scoped OAI.CategoryTheory.BigradedDG.Morita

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

/-- Generated on a fixed site. -/
inductive LocallyGenerated (S : Domain h) :
    {x y : DecoratedTangle b} → Movie K x y → Prop where
  | trace {x y : DecoratedTangle b} (j : ObjectPath x y) : LocallyGenerated @S (j.trace K)
  | localize {N : Manifold.Collars.CollaredPiece 2} {c : Background h N} {p q : DecoratedTangle c}
      (hc : S c) (F : Unary c b) (a : Movie K p q) : LocallyGenerated @S (placeUnary F a)
  | join {x y z : DecoratedTangle b} {a : Movie K y z} {g : Movie K x y}
      (ha : LocallyGenerated @S a) (hg : LocallyGenerated @S g) : LocallyGenerated @S (splice a g)
  | via {x y : DecoratedTangle b} {a v : Movie K x y}
      (h : Isotopic a v) (g : LocallyGenerated @S v) : LocallyGenerated @S a
  | order {x y : DecoratedTangle b} {a v : Movie K x y} {r}
      (h : SignedPermutation a.val r v.val) (g : LocallyGenerated @S v) : LocallyGenerated @S a

lemma placeUnary_reordersPins {a v : Movie K x y} {r}
    (h : SignedPermutation a.val r v.val) (F : Unary b c) :
    SignedPermutation (placeUnary F a).val r (placeUnary F v).val :=
  (placeUnary_spec F a).placedAlong.send_reorderPins (InsertionFamilyOn.const F)
    (placeUnary_spec F v).placedAlong h

omit [HasMovieOperations] in
lemma joint_pair {B : Bool → Manifold.Collars.CollaredPiece 2} {e : ∀ i, Background h (B i)}
    {J : Insertion e b} (hj : J.CoversTarget) (w : ∀ i, DecoratedTangle (e i))
      (x : DecoratedTangle b) :
    ∃ p q, applyBinary J p q = x := by
  obtain ⟨u, rfl⟩ := hj.surjective w x
  exact ⟨u false, u true, by rw [applyBinary, both_eta]⟩

namespace LocallyGenerated
variable {a : Movie K x y}

lemma congr {x' y' : DecoratedTangle b} {v : Movie K x' y'}
    (h : LocallyGenerated S a) (e : a.val = v.val) : LocallyGenerated S v := by
  obtain ⟨rfl, rfl⟩ := a.endCondition.unique v.endCondition (congrArg GermDiagram.field e)
  rwa [← show a = v from Subtype.ext e]

lemma carry (h : LocallyGenerated S a) (F : Unary b c) :
    LocallyGenerated S (placeUnary F a) := by
  induction h with
  | trace => rw [placeUnary_trace]; exact .trace _
  | localize hc F a =>
    rw [← placeUnary_nest]
    exact .localize hc _ _
  | join _ _ i j => rw [placeUnary_splice]; exact .join i j
  | via h _ i => exact .via (h.placeUnary F) i
  | order h _ i => exact .order (placeUnary_reordersPins h F) i

lemma transport (h : LocallyGenerated S a) {F G : Unary b c} (r : OperationPath F G)
    (hr : ConstantNearEnds r.curve) :
    LocallyGenerated S (placeAlong r hr a) :=
  .via (placeAlong_finalSlice ..) (.join (.trace _) (h.carry _))

lemma disk (hb : DomainPairs S b) (a : Movie K x y) :
    LocallyGenerated S a := by
  cases hb with
  | basic hb =>
    rw [← placeUnary_self a]
    exact .localize hb _ _
  | empty e =>
    exact (trace (.constant x)).congr (picture_void e _ _)
  | pair he w J hj =>
    obtain ⟨_, _, rfl⟩ := joint_pair hj w x
    obtain ⟨_, _, rfl⟩ := joint_pair hj w y
    exact .order (restriction_pair hj a)
      (.via (placeBinary_left ..) (.join (.localize (he false) _ _) (.localize (he true) _ _)))

lemma locallyGenerated_clip (hc : Centers S) (ta : AtMostTwoSingular a.val)
    (hl : CylinderMovie.Regular a.val l) (hu : CylinderMovie.Regular a.val u) (lt : l < u) :
    LocallyGenerated S (clip a hl hu lt.le) := by
  refine via_window hc.locallyCovered ta _ hl hu lt ?_ ?_
  · intro l m u hl hm hu lt gt i j
    obtain ⟨v, e, r⟩ := (view_self ..).cleave
      (carriesOn_self a hl hu (lt.trans gt).le)
      (carriesOn_self a hl hm lt.le)
      (carriesOn_self a hm hu gt.le)
    exact .via e (.order r (.join j i))
  · intro l u hl hu lt _ _ N c hd f w
    obtain ⟨x, y, v, hv⟩ := w.has_clip hl hu lt.le
    exact ((LocallyGenerated.disk hd v).transport _ _).congr (hv.restrictMovingSlot_eq w.wide)

lemma of_atMostTwoSingular (hc : Centers S) (ta : AtMostTwoSingular a.val) :
    LocallyGenerated S a := by
  obtain ⟨l, u, e⟩ := endTimes a
  apply via (v := Movie.cast (clip a e.left e.right e.lt.le) e.initialSlice.start
      e.finalSlice.finish)
    (motion_clip e.initialSlice e.finalSlice e.lt.le)
  exact (locallyGenerated_clip hc ta e.left e.right e.lt).congr rfl

end LocallyGenerated

/-- Raw generation. -/
theorem Centers.locallyGenerated (hc : Centers S) (a : Movie K x y) : LocallyGenerated S a :=
  let ⟨_, t, h⟩ := atMostTwoSingular_motion a
  .via h (.of_atMostTwoSingular hc t)

namespace LocalExtension
variable (C : LocalExtension K S A)

def evaluatePerturbation (a : Movie K x y) :=
  C.extendedValue (atMostTwoSingular_motion a).choose

lemma evaluatePerturbation_eq {a v : Movie K x y}
    (tv : AtMostTwoSingular v.val) (m : Isotopic a v) :
    C.evaluatePerturbation a = C.extendedValue v :=
  C.extendedValue_motion (atMostTwoSingular_motion a).choose_spec.1 tv
    (Isotopic.trans (Isotopic.symm (atMostTwoSingular_motion a).choose_spec.2) m)

def globalEvaluations : CompatibleEvaluations K anywhere A where
  fiber _ := {
    toArrow := C.evaluatePerturbation
    hasEnds := fun a => C.extendedValue_hasEnds (atMostTwoSingular_motion a).choose_spec.1
    eval_traceMovie := fun j hj => (C.evaluatePerturbation_eq (C.extendedValue_traceMovie j hj).1 (.refl _)).trans (C.extendedValue_traceMovie j hj).2
    join := by
      intro x y z a g
      obtain ⟨v, t, m⟩ := atMostTwoSingular_motion a
      obtain ⟨w, s, n⟩ := atMostTwoSingular_motion g
      obtain ⟨h, e⟩ := C.extendedValue_splice t s
      rw [C.evaluatePerturbation_eq h (Isotopic.splice m n),
        C.evaluatePerturbation_eq t m, C.evaluatePerturbation_eq s n, e]
    motion := by
      intro x y a v e
      obtain ⟨w, t, m⟩ := atMostTwoSingular_motion v
      rw [C.evaluatePerturbation_eq t m, C.evaluatePerturbation_eq t (Isotopic.trans e m)]
    reorderPins := by
      intro x y a v c e
      obtain ⟨w, t, m⟩ := atMostTwoSingular_motion a
      obtain ⟨w', r, n⟩ := m.signedPermutation e
      let u := SignedPermutation.generator w r
      have h : SignedPermutation w.val c u.val := r
      rw [C.evaluatePerturbation_eq t m, C.evaluatePerturbation_eq (t.reorderPins h) (v := u) n,
          C.extendedValue_evaluate t h]
  }
  carry _ _ F a := by
    change C.evaluatePerturbation _ = A.carry F (C.evaluatePerturbation _)
    obtain ⟨v, t, m⟩ := atMostTwoSingular_motion a
    obtain ⟨h, e⟩ := C.extendedValue_placeUnary t F
    rw [C.evaluatePerturbation_eq h (Isotopic.placeUnary F m), C.evaluatePerturbation_eq t m, e]

lemma globalEvaluations_localDiffeo (hb : S b) (a : Movie K x y) :
    (C.globalEvaluations.fiber trivial).toArrow a = (C.fiber hb).toArrow a := by
  obtain ⟨v, t, m⟩ := atMostTwoSingular_motion a
  change C.evaluatePerturbation a = _
  rw [C.evaluatePerturbation_eq t m, C.extendedValue_localDiffeo t hb, (C.fiber hb).motion m]

end LocalExtension

open OAI.Algebra.BigradedComplex OAI.CategoryTheory.BigradedDG

namespace FiberEvaluation
variable (C : FiberEvaluation K A b)

def value (a : Movie K x y) : A.Hom x y :=
  (C.hasEnds a).packs.choose

lemma pack (a : Movie K x y) : A.pack (C.value a) = C.toArrow a :=
  (C.hasEnds a).packs.choose_spec

lemma toArrow_trace (j : ObjectPath x y) :
    C.toArrow (j.trace K) = A.pack (A.trace j) :=
  (C.eval_traceMovie ..).trans ((A.pathArrow_eq j.flattenEnds).trans (congrArg A.pack (A.flattenEnds j)))

lemma value_trace (j : ObjectPath x y) :
    C.value (j.trace K) = A.trace j :=
  A.pack_inj ((C.pack _).trans (C.toArrow_trace j))

lemma value_join (a : Movie K y z) (g : Movie K x y) :
    C.value (splice a g) = C.value a ⋄ C.value g := by
  apply A.pack_inj
  rw [← pack_mul, C.pack, C.join, C.pack, C.pack]

lemma steady : IsotopyAndSwapInvariant (C.value (x := x) (y := y)) := by
  constructor
  · intro a g h
    apply A.pack_inj
    rw [C.pack, C.motion h, C.pack]
  · intro a g s h
    apply A.pack_inj
    rw [← smul_pack, C.pack, C.pack, C.reorderPins h.signedPermutation]

end FiberEvaluation

namespace CompatibleEvaluations

variable (D : CompatibleEvaluations K S A)

lemma tone_placeUnary (hb : S b) (hc : S c) (F : Unary b c) (a : Movie K x y) :
    (D.fiber hc).value (placeUnary F a) = A.send F ((D.fiber hb).value a) := by
  apply A.pack_inj
  rw [← carry_pack, FiberEvaluation.pack, FiberEvaluation.pack, D.carry hb]

lemma evaluate_placeAlong (hb : S b) (hc : S c)
    {F G : Unary b c} (r : OperationPath F G) (hr : ConstantNearEnds r.curve) (a : Movie K x y) :
    (D.fiber hc).toArrow (placeAlong r hr a) =
      A.transportedArrow r.curve ((D.fiber hb).toArrow a) := by
  rw [(D.fiber hc).motion (placeAlong_finalSlice ..), (D.fiber hc).join,
    D.carry hb, FiberEvaluation.toArrow_trace, ← pathArrow_eq, CylinderAlgebra.transportedArrow, r.start, ((D.fiber hb).hasEnds a).dst]
  rfl

def Fits (C : FiberEvaluation K A b) : Prop :=
  ∀ {N : Manifold.Collars.CollaredPiece 2} {c : Background h N} (hc : S c) {p q : DecoratedTangle c}
    (F : Unary c b)
    (a : Movie K p q), C.toArrow (placeUnary F a) = A.carry F ((D.fiber hc).toArrow a)

lemma fits (hb : S b) : D.Fits (D.fiber hb) :=
  fun hc _ _ => D.carry hc hb

variable {D} {B : FiberEvaluation K A b} {C : FiberEvaluation K A c}

lemma Fits.localDiffeo (h : D.Fits B) (hb : S b) (a : Movie K x y) :
    B.toArrow a = (D.fiber hb).toArrow a := by
  have i := h hb (selfOp b) a
  rw [placeUnary_self, carry_self] at i
  exact i

lemma Fits.carry (hb : D.Fits B) (hc : D.Fits C) (F : Unary b c)
    {a : Movie K x y} (h : LocallyGenerated S a) :
    C.toArrow (placeUnary F a) = A.carry F (B.toArrow a) := by
  induction h with
  | trace =>
    rw [placeUnary_trace, FiberEvaluation.toArrow_trace, FiberEvaluation.toArrow_trace, carry_pack,
        A.apply_trace]
  | localize h G a =>
    rw [← placeUnary_nest, hc h, hb h, carry_nest]
  | join _ _ i j =>
    rw [placeUnary_splice, C.join, i, j, B.join, carry_mul]
  | via h _ i =>
    rw [C.motion (h.placeUnary F), i, B.motion h]
  | order h _ i =>
    rw [C.reorderPins (placeUnary_reordersPins h F), i, B.reorderPins h, carry_smul]

end CompatibleEvaluations

namespace Evaluation

variable (D : Evaluation K S A)

lemma eval_traceMovie (hb : S b) (j : ObjectPath x y) (hj : ConstantNearEnds j.curve) :
    D.value hb (j.traceMovie K hj) = A.trace j :=
  ((D.respectsRelations hb).motion (run_trace K j hj)).trans (D.trace hb j)

lemma still (hb : S b) (x : DecoratedTangle b) :
    D.value hb (idle K x) = A.one x := by
  rw [← run_constant, D.eval_traceMovie]
  exact A.constant x

def compatibleEvaluations : CompatibleEvaluations K S A where
  fiber hb := {
    toArrow := fun a => A.pack (D.value hb a)
    hasEnds := fun _ => ⟨rfl, rfl⟩
    eval_traceMovie := fun j hj => by rw [D.eval_traceMovie,A.pathArrow_eq]
    join := fun a g => by rw [D.splice,pack_mul]
    motion := fun m => congrArg A.pack ((D.respectsRelations hb).motion m)
    reorderPins := fun e => by rw [(D.respectsRelations hb).toIsotopyAndSwapInvariant.signedPermutation e]; rfl
  }
  carry hb hc F a := congrArg A.pack (D.placeUnary hb hc F a)

section
variable {B : Bool → Manifold.Collars.CollaredPiece 2} {e : ∀ i, Background h (B i)}
  (he : ∀ i, S (e i))
    (w : ∀ i, DecoratedTangle (e i)) {J : Insertion e b} (hj : J.CoversTarget)
variable {p q r : DecoratedTangle (e false)} {g k n : DecoratedTangle (e true)}

private def slotGrade (a : Movie K (applyBinary J p g) (applyBinary J q k)) :=
  slotDegree J true a.val • A.send₂ J
    (D.value (he false) (CylinderMovie.restriction false hj a))
    (D.value (he true) (CylinderMovie.restriction true hj a))

omit [HasMovieOperations] in
private lemma separate (i : applyBinary J p g = applyBinary J q k) : p = q ∧ g = k :=
  ⟨congrFun (J.decoratedTangle_injective i) false, congrFun (J.decoratedTangle_injective i) true⟩

include w in
private lemma entry_exists (a : Movie K x y) :
    ∃ s, ∀ p q g k (v : Movie K (applyBinary J p g) (applyBinary J q k)), v.val = a.val →
      s = A.pack (D.slotGrade he hj v) := by
  obtain ⟨_, _, rfl⟩ := joint_pair hj w x
  obtain ⟨_, _, rfl⟩ := joint_pair hj w y
  refine ⟨A.pack (D.slotGrade he hj a), fun p q g k v i => ?_⟩
  obtain ⟨u, j⟩ := v.endCondition.unique a.endCondition (congrArg GermDiagram.field i)
  obtain ⟨rfl, rfl⟩ := separate u
  obtain ⟨rfl, rfl⟩ := separate j
  rw [show v = a from Subtype.ext i]

private def binaryArrow (a : Movie K x y) :=
  (D.entry_exists he w hj a).choose

private lemma binaryEvaluation_eq (a : Movie K (applyBinary J p g) (applyBinary J q k)) :
    D.binaryArrow he w hj a = A.pack (D.slotGrade he hj a) :=
  (D.entry_exists he w hj a).choose_spec p q g k a rfl

private lemma binaryEvaluation_mul (a : Movie K (applyBinary J q k) (applyBinary J r n))
    (v : Movie K (applyBinary J p g) (applyBinary J q k)) :
    D.slotGrade he hj (CylinderMovie.splice a v) = D.slotGrade he hj a ⋄ D.slotGrade he hj v := by
  unfold slotGrade
  have helper {x y z : DecoratedTangle b} {i j k : ℂ} {f : A.Hom y z} {g : A.Hom x y}
      {r : A.Hom x z}
      (e : f ⋄ g = k • r) :
      (i * j * k) • r = (i • f) ⋄ (j • g) := by
    rw [mul_smul, ← e, mul_smul, map_smul _ i f, LinearMap.smul_apply, map_smul]
  rw [restriction_splice false hj a v, restriction_splice true hj a v,
    restriction_evaluate_splice hj a v, D.splice, D.splice]
  exact helper (A.send₂_mul J _ _ (D.gr (he true) _) (D.gr (he false) _))

private lemma binaryEvaluation_plays (j : ObjectPath (applyBinary J p g) (applyBinary J q k))
    (s : ConstantNearEnds j.curve)
    (w : ∀ i, DecoratedTangle (e i)) :
    D.slotGrade he hj (j.traceMovie K s) = A.trace j := by
  choose u hu using fun t => hj.surjective w (j.curve t)
  have d : (fun t => J.insert (u t)) = j.curve := funext hu
  let L (i) :
      ObjectPath (@both (fun i => DecoratedTangle (e i)) p g i)
        (@both (fun i => DecoratedTangle (e i)) q k i) :=
    ⟨fun t => u t i,
      congrFun (J.decoratedTangle_injective ((hu 0).trans j.start)) i,
      congrFun (J.decoratedTangle_injective ((hu 1).trans j.finish)) i,
      hj.pull (P := R) (s := unitIntervalSet) (x := u) (d.symm ▸ j.smoothFamily) i⟩
  have sit (i) : ConstantNearEnds (L i).curve :=
    ⟨s.1.mono fun t h => congrFun (J.decoratedTangle_injective ((hu t).trans (h.trans (hu _).symm))) i,
      s.2.mono fun t h => congrFun (J.decoratedTangle_injective ((hu t).trans (h.trans (hu _).symm))) i⟩
  have r := j.run_spec K s
  have l (i) :
      CylinderMovie.restriction i hj (j.traceMovie K s) = (L i).traceMovie K (sit i) := by
    apply eq_run
    exact restriction_trace i (j.traceMovie K s) (u ∘ Subtype.val)
      (show Traces ((fun t => J.insert (u t)) ∘ Subtype.val) _ by rw [d]; exact r)
  rw [slotGrade, evaluate_nil r.pins, one_smul, l, l, D.eval_traceMovie, D.eval_traceMovie]
  apply A.send₂_trace
  intro t _
  rw [← hu]
  change _ = applyBinary J (u t false) (u t true)
  rw [applyBinary, both_eta]

private lemma binaryEvaluation_evaluate
    (a v : Movie K (applyBinary J p g) (applyBinary J q k)) {s}
      (m : SignedPermutation a.val s v.val) :
    D.slotGrade he hj a = s • D.slotGrade he hj v := by
  obtain ⟨i, j, l, r, t⟩ := restriction_reorderPins hj m
  unfold slotGrade
  rw [(D.respectsRelations (he false)).toIsotopyAndSwapInvariant.signedPermutation l,
    (D.respectsRelations (he true)).toIsotopyAndSwapInvariant.signedPermutation r, map_smul _ i,
    LinearMap.smul_apply, map_smul]
  simp only [smul_smul, ←mul_assoc]
  rw [mul_assoc, t]

private lemma binaryEvaluation_motion (a v : Movie K (applyBinary J p g) (applyBinary J q k))
    (m : Isotopic a v) :
    D.slotGrade he hj a = D.slotGrade he hj v := by
  have d (i) :
      D.value (he i) (CylinderMovie.restriction i hj a) = D.value (he i)
        (CylinderMovie.restriction i hj v) :=
    (D.respectsRelations _).motion (restriction_motion i hj m).1
  unfold slotGrade
  rw [(restriction_motion true hj m).2, d, d]

private def binaryEvaluation : FiberEvaluation K A b where
  toArrow := D.binaryArrow he w hj
  hasEnds {x y} a := by
    obtain ⟨_, _, rfl⟩ := joint_pair hj w x
    obtain ⟨_, _, rfl⟩ := joint_pair hj w y
    rw [binaryEvaluation_eq]
    exact ⟨rfl, rfl⟩
  eval_traceMovie {x y} j s := by
    obtain ⟨_, _, rfl⟩ := joint_pair hj w x
    obtain ⟨_, _, rfl⟩ := joint_pair hj w y
    rw [binaryEvaluation_eq, A.pathArrow_eq, D.binaryEvaluation_plays he hj j s w]

  join {x y z} a g := by
    obtain ⟨_, _, rfl⟩ := joint_pair hj w x
    obtain ⟨_, _, rfl⟩ := joint_pair hj w y
    obtain ⟨_, _, rfl⟩ := joint_pair hj w z
    rw [binaryEvaluation_eq, binaryEvaluation_eq, binaryEvaluation_eq, binaryEvaluation_mul,
        pack_mul]
  motion {x y a v} m := by
    obtain ⟨_, _, rfl⟩ := joint_pair hj w x
    obtain ⟨_, _, rfl⟩ := joint_pair hj w y
    rw [binaryEvaluation_eq, binaryEvaluation_eq, D.binaryEvaluation_motion he hj a v m]
  reorderPins {x y a v} _ m := by
    obtain ⟨_, _, rfl⟩ := joint_pair hj w x
    obtain ⟨_, _, rfl⟩ := joint_pair hj w y
    rw [binaryEvaluation_eq, binaryEvaluation_eq, D.binaryEvaluation_evaluate he hj a v m]
    rfl

private lemma binaryEvaluation_pair (a : Movie K p q) (v : Movie K g k) :
    (D.binaryEvaluation he w hj).toArrow (placeBinary J a v) =
      A.pack (A.send₂ J (D.value (he false) a) (D.value (he true) v)) := by
  have h := placeBinary_spec J a v
  have l : CylinderMovie.restriction false hj (placeBinary J a v) = a :=
    Subtype.ext h.restrict_slots.1
  have r : CylinderMovie.restriction true hj (placeBinary J a v) = v :=
    Subtype.ext h.restrict_slots.2
  change D.binaryArrow he w hj _ = _
  rw [binaryEvaluation_eq, slotGrade, h.evaluate, one_smul, l, r]

private lemma binaryEvaluation_l (a : Movie K p q) (g : DecoratedTangle (e true)) :
    (D.binaryEvaluation he w hj).toArrow (CylinderMovie.placeUnary (slotL J g) a) =
      A.carry (slotL J g) ((D.compatibleEvaluations.fiber (he false)).toArrow a) := by
  rw [placeUnary_slotL, binaryEvaluation_pair, D.still, A.send₂_one]
  rfl

private lemma binaryEvaluation_r (a : Movie K g k) (p : DecoratedTangle (e false)) :
    (D.binaryEvaluation he w hj).toArrow (CylinderMovie.placeUnary (slotR J p) a) =
      A.carry (slotR J p) ((D.compatibleEvaluations.fiber (he true)).toArrow a) := by
  rw [placeUnary_slotR, binaryEvaluation_pair, D.still, A.one_send₂]
  rfl

private lemma binaryEvaluation_fits (connected :
    ∀ {N : Manifold.Collars.CollaredPiece 2} (c : Background h N), S c → PreconnectedSpace N.inside.X) :
    D.compatibleEvaluations.Fits (D.binaryEvaluation he w hj) := by
  intro N c hc x y F a
  let := connected c hc
  rcases factor_pair hj w F x with ⟨_,_,rfl⟩|⟨_,_,rfl⟩
  · rw [placeUnary_nest, binaryEvaluation_l, D.compatibleEvaluations.carry hc, carry_nest]
  · rw [placeUnary_nest, binaryEvaluation_r, D.compatibleEvaluations.carry hc, carry_nest]

end

private def identityEvaluation (e : IsEmpty M.inside.X) : FiberEvaluation K A b where
  toArrow {x} _ _ := A.identityArrow x
  hasEnds {x y} _ := ⟨rfl, act_void e x y⟩
  eval_traceMovie {x y} j _ :=
    (A.pathArrow_const x).symm.trans (A.pathArrow_congr fun _ _ => act_void e _ _)
  motion _ := rfl
  reorderPins {x y a v r} m := by
    have g := picture_void e v.val a.val
    rw [g] at m
    rw [m.2.unique (.refl _) a.admissible.nodup, one_smul]
  join {x y z} _ _ := (A.identityArrow_mul (act_void e x y)).symm

private lemma identityEvaluation_fits (e : IsEmpty M.inside.X) :
    D.compatibleEvaluations.Fits (identityEvaluation (b := b) e) := by
  intro N c hc x y F a
  have d : IsEmpty N.inside.X := ⟨fun q => e.false (frameMap F q)⟩
  change A.pack (A.one (applyUnary F x)) = _
  rw [(D.compatibleEvaluations.fiber hc).toArrow_eq (g := idle K x) (picture_void d _ _)]
  change _ = A.carry _ (A.pack (D.value hc _))
  rw [D.still, carry_pack, A.send_one]

theorem records (connected :
    ∀ {N : Manifold.Collars.CollaredPiece 2} (c : Background h N), S c → PreconnectedSpace N.inside.X) :
    ∃ R : CompatibleEvaluations K (DomainPairs S) A,
      ∀ {M : Manifold.Collars.CollaredPiece 2} {b : Background h M} (hb : S b)
        {x y : DecoratedTangle b} (a : Movie K x y),
        (R.fiber (.basic hb)).toArrow a = A.pack (D.value hb a) := by
  have f {M : Manifold.Collars.CollaredPiece 2} {b : Background h M} (hb : DomainPairs S b) :
      ∃ C : FiberEvaluation K A b, D.compatibleEvaluations.Fits C := by
    cases hb with
    | basic h => exact ⟨_,D.compatibleEvaluations.fits h⟩
    | empty e => exact ⟨_,D.identityEvaluation_fits e⟩
    | pair he w J hj => exact ⟨_,D.binaryEvaluation_fits he w hj connected⟩
  refine ⟨{
    fiber := fun hb => (f hb).choose
    carry := fun hb hc F a =>
      CompatibleEvaluations.Fits.carry (f hb).choose_spec (f hc).choose_spec F (LocallyGenerated.disk hb a)
  }, ?_⟩
  intro M b hb x y a
  exact CompatibleEvaluations.Fits.localDiffeo (f (.basic hb)).choose_spec hb a

end Evaluation

end

end OAI.Geometry.Skein.CylinderMovie
