import OAI.Geometry.Skein.WeightedTangle.Realization.Evaluation
import OAI.Geometry.Skein.WeightedTangle.Realization.EvaluationTransport

/-!
Transformations on the input labels extend to evaluations, context actions and transport along paths
of closed terms.
-/

namespace OAI.Geometry.Skein.WeightedTangle.Realization

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option genInjectivity false

open Manifold.Gluing Set Function PhasedTangle FramedFamily

open _root_.CategoryTheory OAI.CategoryTheory.DG PortAction

universe w w' w''
variable {P Q : Topology.Prism} {M N : Manifold.Collars.CollaredPiece 2} {n m : ℕ}
  {L : Fin n → Manifold.Collars.CollaredPiece 2}
    {R : Fin m → Manifold.Collars.CollaredPiece 2} {s : Site M} {t : ∀ i, Site (L i)}
    {v : ∀ i, Site (R i)} {X Y : Labels} {d : Prop}

open OAI.CategoryTheory.DG.BarGluing
open OAI.CategoryTheory.DG.CoherentSections hiding Component

section
variable {A : DGCat}

lemma peel {u v w a b c d : BundledGrassmannHom A} (h : CommSquare u v a b)
    (k : CommSquare u w (a.compTotal c) (b.compTotal d))
    (l : Invertible a)
    (i : a.dst = c.src) (j : b.dst = d.src) :
    CommSquare v w c d := by
  refine ⟨i.symm.trans h.bottomLeft, k.bottomLeft, j.symm.trans h.bottomRight, k.bottomRight,
    l.solve_left _ _ i h.bottomLeft ?_⟩
  rw [← BundledGrassmannHom.assoc i k.bottomLeft, k.w, ← BundledGrassmannHom.assoc h.bottomLeft
      (h.bottomRight.symm.trans j),
    h.w, BundledGrassmannHom.assoc h.topRight.symm j]

lemma facing_link (r : Bool) (a b c d : BundledGrassmannHom A) :
    chooseDirection r (a.compTotal c) (b.compTotal d) =
      (chooseDirection r a b).compTotal (chooseDirection r c d) := by
  cases r <;> rfl

end

variable {S : SectionSystem.{w} SiteContexts} {T : SectionSystem.{w'} SiteContexts}
  {E : TermEvaluation S X} {F : TermEvaluation T Y}
  {q : OperationEvaluation E True} {k : OperationEvaluation F True}
  {g : SiteTransformation} {r : Bool} {f : SystemMap r g.move S T} {w : LabelAction g X Y}

abbrev movedLine (w : LabelAction g X Y) (x : inputTerms X t) :
    inputTerms Y (fun i => g.site (t i)) :=
  fun i => w.closedTerm (x i)

variable (ε : EvaluationTransformation q k f w)

abbrev EvaluationTransformation.frame (x y : ClosedTerm X True s)
    (a : BundledGrassmannHom (categoryAt S s))
    (b : BundledGrassmannHom (categoryAt T (g.site s))) :=
  CommSquare (imageHom f a) b
    (chooseDirection r (ε.mark x) (ε.mark y)) (chooseDirection r (ε.mark y) (ε.mark x))

lemma EvaluationTransformation.frame_one {x : ClosedTerm X True s} (hx : x.HasFiniteFibers True) :
    ε.frame x x (.one (E.eval x)) (.one (F.eval (w.closedTerm x))) := by
  rw [EvaluationTransformation.frame, imageHom_one, ← (ε.isoFromTo hx).src, ← (ε.isoFromTo hx).dst]
  cases r <;> exact CommSquare.identity _

lemma EvaluationTransformation.frame_spans {x y : ClosedTerm X True s} {a b}
    (h : Spans E True x y a) (p : ε.frame x y a b) :
    Spans F True (w.closedTerm (chooseDirection r x y)) (w.closedTerm (chooseDirection r y x))
      b := by
  have l := ε.isoFromTo h.left
  have u := ε.isoFromTo h.right
  cases r
  · exact ⟨w.hasFiniteFibers h.left, w.hasFiniteFibers h.right, p.bottomLeft.symm.trans l.dst,
        p.bottomRight.symm.trans u.dst⟩
  · exact ⟨w.hasFiniteFibers h.right, w.hasFiniteFibers h.left, p.bottomLeft.symm.trans u.dst,
        p.bottomRight.symm.trans l.dst⟩

abbrev EvaluationTransformation.mapMarkedInput (x : inputTerms X t) (u : InputArrows S t) :=
  composeComparisons f (fun i => ε.mark (x i)) u

variable {x y : inputTerms X t} {a : InputArrows S t}
    {b : InputArrows T (fun i => g.site (t i))}

lemma EvaluationTransformation.frame_inputSquares {e u e' u'} {c : S.LiftedArrow (inputContext t)}
    (h : E.Up True x e u) (k : E.Up True y e' u')
    (l : InputSquares a e u e' u' c)
    (p : ∀ i, ε.frame (x i) (y i) (a i) (b i)) :
    InputSquares b (f.castLiftedObject (chooseDirection r e e'))
      (ε.mapMarkedInput (chooseDirection r x y) (chooseDirection r u u'))
      (f.castLiftedObject (chooseDirection r e' e)) (ε.mapMarkedInput (chooseDirection r y x)
          (chooseDirection r u' u)) (f.castLiftedArrow c) where
  src := by rw [f.cast_src,l.src,l.dst]
  dst := by rw [f.cast_dst,l.src,l.dst]
  slot i := by
    rw [cast_slotHom]
    have t := (imageNaturality f (l.slot i) (h.leg i).invertible (k.leg i).invertible).stack (p i)
    cases r <;> exact t

lemma EvaluationTransformation.frame_outputArrow (A : StationaryOp t s)
    (g' : RealizesInputs E x y a)
    (p : ∀ i, ε.frame (x i) (y i) (a i) (b i)) :
    ε.frame (A.join x) (A.join y)
      (q.outputArrow A x y a)
      (k.outputArrow (g.stationaryOp A)
        (movedLine w (chooseDirection r x y)) (movedLine w (chooseDirection r y x)) b) := by
  obtain ⟨e, u, d, v, c, h, j, l⟩ := InputSquares.has g'

  have l₁ := q.isoFromTo A h
  have l₂ := q.isoFromTo A j
  have x₁ := ε.isoFromTo (A.join_hasFiniteFibers h.hasFiniteFibers)
  have x₂ := ε.isoFromTo (A.join_hasFiniteFibers j.hasFiniteFibers)
  have m₁ := (l₁.mapOrOpposite f).facing r (l₂.mapOrOpposite f)
  have m₂ := (l₂.mapOrOpposite f).facing r (l₁.mapOrOpposite f)
  refine peel (imageNaturality f (q.outputArrow_spec A h j l) l₁.invertible l₂.invertible) ?_
    m₁.invertible (m₁.meet (x₁.facing r x₂)) (m₂.meet (x₂.facing r x₁))
  rw [← facing_link, ← facing_link, ε.opIso A h, ε.opIso A j, ← cast_leg_arrow]
  have attack := ε.frame_inputSquares h j l p
  cases r
  · exact k.outputArrow_spec _ (ε.up h) (ε.up j) attack
  · exact k.outputArrow_spec _ (ε.up j) (ε.up h) attack

abbrev LabelAction.contextLift (w : LabelAction g X Y)
    {t : Site N} (C : Context X True t s) :
    Context Y True (g.site t) (g.site s) :=
  w.term C

variable {t : Site N} {x y : ClosedTerm X True t}
    {a : BundledGrassmannHom (categoryAt S t)}
    {b : BundledGrassmannHom (categoryAt T (g.site t))}

lemma EvaluationTransformation.frame_unaryAction {C : Context X True t s}
    (g' : C.HasFiniteFibers True)
    (h : Spans E True x y a) (p : ε.frame x y a b) :
    ε.frame (C.fill x) (C.fill y) (q.unaryAction C x y a)
      (k.unaryAction (w.contextLift C)
        (w.closedTerm (chooseDirection r x y)) (w.closedTerm (chooseDirection r y x)) b) := by
  obtain ⟨d, A, u, m⟩ := exists_stationaryOp_of_context g'
  let β : InputArrows T (fun i => g.site (addSite t d.site i)) :=
    Fin.cases b (fun i => .one (F.eval (w.closedTerm (d.line i))))
  have e (x y : ClosedTerm X True t) :
      chooseDirection r (addLine x d.line) (addLine y d.line) =
        addLine (chooseDirection r x y) d.line := by cases r <;> rfl
  have frame := ε.frame_outputArrow A
    (h.prepend (RealizesInputs.identityInputs d.line_hasFiniteFibers))
    (b := β) (Fin.cases p (fun i => ε.frame_one (d.line_hasFiniteFibers i)))
  rw [(m x).1, (m y).1, e x y, e y x] at frame
  let L (z : ClosedTerm X True t) := movedLine w (addLine z d.line)
  let i : (g.stationaryOp A).dom := ⟨0, u 0⟩
  have cue : w.contextLift C = (g.stationaryOp A).partialContext (L (chooseDirection r x y)) i := by
    rw [← (m (chooseDirection r x y)).2]
    exact w.term_partialContext ..

  have k' : RealizesInputs F (L (chooseDirection r x y)) (L (chooseDirection r y x)) β :=
    Fin.cases (ε.frame_spans h p)
      (fun i => Spans.one F (w.hasFiniteFibers (d.line_hasFiniteFibers i)))
  have e' : k.unaryAction ((g.stationaryOp A).partialContext (L (chooseDirection r x y)) i)
        (w.closedTerm (chooseDirection r x y)) (w.closedTerm (chooseDirection r y x)) b =
      k.outputArrow (g.stationaryOp A) (L (chooseDirection r x y)) (L (chooseDirection r y x)) β :=
    k.unaryAction_partialContext _ i k'
      (Fin.cases (fun ne => (ne rfl).elim) (fun _ _ => rfl))
      (Fin.cases (fun ne => (ne rfl).elim) (fun _ _ => rfl))
  rw [q.unaryAction_first d A (u 0) (m x).2 h, cue, e']
  exact frame

end

end OAI.Geometry.Skein.WeightedTangle.Realization

namespace OAI.Geometry.Skein.WeightedTangle.Realization

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option genInjectivity false

open Manifold.Gluing Set Function PhasedTangle FramedFamily

open _root_.CategoryTheory OAI.CategoryTheory.DG PortAction

universe w w' w''
variable {P Q : Topology.Prism} {M N : Manifold.Collars.CollaredPiece 2} {n m : ℕ}
  {L : Fin n → Manifold.Collars.CollaredPiece 2}
    {R : Fin m → Manifold.Collars.CollaredPiece 2} {s : Site M} {t : ∀ i, Site (L i)}
    {v : ∀ i, Site (R i)} {X Y : Labels} {d : Prop}

open OAI.CategoryTheory.DG.BarGluing
open OAI.CategoryTheory.DG.CoherentSections hiding Component

lemma SiteTransformation.map_step (g : SiteTransformation) (t : Fin n → SiteFamily P) (j : Q ⟶ P) :
    g.move.map (Families.step t j) = Families.step (fun i => g.siteFamily (t i)) j := by
  refine Grothendieck.ext rfl ?_
  let a := Families.bundleSites (fun i => (t i).pull j)
  let F := g.sub.change.fiberMap (Opposite.op Q)
  exact (F.map_id a).trans (Category.id_comp (𝟙 (F.obj a))).symm

variable {S : SectionSystem.{w} SiteContexts} {T : SectionSystem.{w'} SiteContexts}
  {E : TermEvaluation S X} {F : TermEvaluation T Y}
  {q : OperationEvaluation E True} {k : OperationEvaluation F True}
  {g : SiteTransformation} {r : Bool} {f : SystemMap r g.move S T} {w : LabelAction g X Y}
variable {s : SiteFamily P} {x y : TermFamily X s}

lemma imageHom_face (f : SystemMap r g.move S T)
    (u : poolBundledHom S s) (p : P) :
    imageHom f (u.map (face S s p)) =
      (imageHom f u).map (face T (g.siteFamily s) p) := by
  have h := Families.active_here (fun _ : Fin 1 => s) p
  have k : T.activeMap (f.preservesSlots.active h) = face T (g.siteFamily s) p :=
    activeMap_congr _ _ (g.map_step _ _)
  rw [imageHom, face, ← BundledGrassmannHom.map_comp, f.natural h, k, BundledGrassmannHom.map_comp,
      orientArrow_map]

abbrev LabelAction.termFamily (w : LabelAction g X Y) (x : TermFamily X s) :
    TermFamily Y (g.siteFamily s) :=
  fun p => w.closedTerm (x p)

abbrev LabelAction.finiteLabels (w : LabelAction g X Y) (d : FiniteLabels X) : FiniteLabels Y :=
  ⟨d.arity, _, fun i => g.site (d.site i), fun i => w.label (d.name i)⟩

lemma LabelAction.line_finiteLabels (w : LabelAction g X Y) (d : FiniteLabels X) :
    (w.finiteLabels d).line = movedLine w d.line :=
  funext fun i => (w.atom (d.name i)).symm

namespace EvaluationTransformation

variable (ε : EvaluationTransformation q k f w)

def movingPresentation (a : MovingPresentation E s x) :
    MovingPresentation F (g.siteFamily s) (w.termFamily x) where
  finiteLabels := w.finiteLabels a.finiteLabels
  op := g.movingOp a.op
  shape p := by
    rw [w.line_finiteLabels, LabelAction.termFamily, ← a.shape, w.closedTerm_join]; rfl
  entry := f.castLiftedObject a.entry
  inputs := ε.mapMarkedInput a.finiteLabels.line a.inputs
  up := by rw [w.line_finiteLabels]; exact ε.up a.up

lemma contextMap (a : MovingPresentation E s x) :
    g.move.map a.contextMap = (ε.movingPresentation a).contextMap := by
  rw [MovingPresentation.contextMap, Families.into, g.move.map_comp, g.map_step]
  rfl

lemma value (a : MovingPresentation E s x) :
    (ε.movingPresentation a).value = imageVal f a.value := by
  unfold MovingPresentation.value imageVal
  rw [← f.cast_objectVal, f.cast_push, ε.contextMap]
  rfl

lemma at_face (a : MovingPresentation E s x) (p) :
    (ε.movingPresentation a).atFace k p =
      (mapOrOpposite f (a.atFace q p)).compTotal (ε.mark (x p)) := by
  unfold MovingPresentation.atFace
  rw [← a.shape, ε.opIso _ a.up]
  have e : (ε.movingPresentation a).finiteLabels.line = movedLine w a.finiteLabels.line :=
    w.line_finiteLabels _
  rw [e]
  rfl

def side (r : Bool) (a : MovingPresentation E s x) (b : MovingPresentation E s y) :
    MovingPresentation E s (chooseDirection r x y) := by
  cases r
  · exact a
  · exact b

lemma frame_specializesTo {p : P} {a : MovingPresentation E s x} {b : MovingPresentation E s y}
    {u v v'}
    (h : SpecializesTo q a b u p v) (g : ε.frame (x p) (y p) v v') :
    SpecializesTo k (ε.movingPresentation (side r a b)) (ε.movingPresentation (side r b a))
      (imageHom f u) p v' where
  src := by rw [imageHom_src,h.src,h.dst,ε.value]; cases r <;> rfl
  dst := by rw [imageHom_dst,h.src,h.dst,ε.value]; cases r <;> rfl
  sq := by
    rw [← imageHom_face, ε.at_face, ε.at_face]
    have e :=
      (imageNaturality f h.sq (a.isoFromTo q p).invertible (b.isoFromTo q p).invertible).stack g
    cases r <;> exact e

lemma frame_parallelEvaluation {p p' : P} {u v u' v'}
    (h : ParallelEvaluation q p p' x y u v)
    (g : ε.frame (x p) (y p) u u')
    (g' : ε.frame (x p') (y p') v v') :
    ParallelEvaluation k p p' (w.termFamily (chooseDirection r x y))
      (w.termFamily (chooseDirection r y x)) u' v' := by
  obtain ⟨_, _, _, a, b⟩ := h
  exact ⟨_, _, _, ε.frame_specializesTo a g, ε.frame_specializesTo b g'⟩

end EvaluationTransformation

end

end OAI.Geometry.Skein.WeightedTangle.Realization

namespace OAI.Geometry.Skein.WeightedTangle.Realization

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option genInjectivity false

open Manifold.Gluing Set Function PhasedTangle FramedFamily

open _root_.CategoryTheory OAI.CategoryTheory.DG PortAction

universe w w' w''
variable {P Q : Topology.Prism} {M N : Manifold.Collars.CollaredPiece 2} {n m : ℕ}
  {L : Fin n → Manifold.Collars.CollaredPiece 2}
    {R : Fin m → Manifold.Collars.CollaredPiece 2} {s : Site M} {t : ∀ i, Site (L i)}
    {v : ∀ i, Site (R i)} {X Y : Labels} {d : Prop}

open OAI.CategoryTheory.DG.BarGluing
open OAI.CategoryTheory.DG.CoherentSections hiding Component

variable {S : SectionSystem.{w} SiteContexts} {T : SectionSystem.{w'} SiteContexts}
  {E : TermEvaluation S X} {F : TermEvaluation T Y}
  {q : OperationEvaluation E True} {k : OperationEvaluation F True}
  {g : SiteTransformation} {r : Bool} {f : SystemMap r g.move S T} {w : LabelAction g X Y}

namespace OperationEvaluation

lemma Valid.captures {W : ContextAction E.interpretation} (h : q.Valid W) :
    q.Captures W := by
  intro M N t s C g x y hx hy a
  obtain ⟨d, A, m, u⟩ := exists_stationaryOp_of_context g
  let X' := addLine x d.line
  let Y' := addLine y d.line
  let B := prependArrow (E.bundledHom x y a) (identityInputs E d.line)
  have p := E.spans hx hy a
  rw [q.unaryAction_first d A (m 0) (u x).2 p]
  have w : RealizesInputs E X' Y' B :=
    p.prepend (RealizesInputs.identityInputs d.line_hasFiniteFibers)
  obtain ⟨_, v, _, w, b, l, r, t⟩ := InputSquares.has w
  rcases t with ⟨rfl, rfl, slot⟩
  have g' := q.outputArrow_spec A l r (b := b) (a := B) ⟨rfl, rfl, slot⟩
  let i : A.dom := ⟨0, m 0⟩
  have fixed (j) (ne : j ≠ i.val) :
      CommutesAtSource (slotHom S b j) (v j) (w j) := by
    have e : B j = .one (E.eval (X' j)) :=
      prependArrow_eq_id x d.line (E.bundledHom x y a) j ne
    rw [CommutesAtSource, (l.leg j).dst, ← e]
    exact slot j

  rw [← (u x).2]
  exact (h A i (addLine_rest x y _) b l r fixed a (slot i)).unique_bottom g'
    (q.isoFromTo A l).invertible

namespace Apt

variable {D : RestrictedTransport E.interpretation True} (hh : q.Apt D)

include hh

lemma captures : q.Captures D.toContextAction :=
  Valid.captures hh.valid

lemma chooseOpposite_contextAction
    {t : Site N} {C : Context X True t s} (hc : C.HasFiniteFibers True)
    {x y : ClosedTerm X True t} (hx : x.HasFiniteFibers True) (hy : y.HasFiniteFibers True)
    (r : Bool) (a) :
    E.chooseOppositeBundledHom r (C.fill x) (C.fill y)
      (GrassmannH.map ((E.chooseOppositeOp r D).act (x := x) (y := y) C) a) =
    q.unaryAction C (chooseDirection r x y) (chooseDirection r y x)
      (E.chooseOppositeBundledHom r x y a) := by
  cases r
  · exact hh.captures hc hx hy a
  · exact hh.captures hc hy hx a

variable {s : SiteFamily P} {p l : P}

lemma constantIndex (ff : FullyFaithfulFaces S) (x y : ClosedPath X True s.s p l)
    (hx : x.HasFiniteFibers True) (hy : y.HasFiniteFibers True) (v) :
    ParallelEvaluation q (s := s) p l x.atP y.atP (E.bundledHom x.lo y.lo v)
      (E.bundledHom x.hi y.hi (GrassmannH.map (D.move x y) v)) := by
  obtain ⟨w, a⟩ :=
    SpecializesTo.enter q (chosenPresentation E x hx) (chosenPresentation E y hy) p ff v
  exact ⟨_, _, w, a, a.src, a.dst,
    hh.evaluationTransport x y _ _ w a.src a.dst v a.sq⟩

lemma computes (x y : ClosedPath X True s.s p l) (v) {b}
    (h : ParallelEvaluation q (s := s) p l x.atP y.atP (E.bundledHom x.lo y.lo v) b) :
    E.bundledHom x.hi y.hi (GrassmannH.map (D.move x y) v) = b := by
  obtain ⟨i, j, w, a, c⟩ := h
  exact (hh.evaluationTransport x y i j w a.src a.dst v a.sq).unique_bottom c.sq
    (i.isoFromTo q l).invertible

lemma chooseOpposite_move (x y : ClosedPath X True s.s p l) (r : Bool) (v) {b}
    (h : ParallelEvaluation q (s := s) p l (chooseDirection r x.atP y.atP)
        (chooseDirection r y.atP x.atP)
      (E.chooseOppositeBundledHom r x.lo y.lo v) b) :
    E.chooseOppositeBundledHom r x.hi y.hi (GrassmannH.map ((E.chooseOppositeOp r D).move x y) v) =
      b := by
  cases r
  · exact hh.computes (s := s) x y v h
  · exact hh.computes (s := s) y x v h

end Apt
end OperationEvaluation

namespace EvaluationTransformation

variable {D : RestrictedTransport E.interpretation True}
  {G : RestrictedTransport F.interpretation True}
  (a : q.Apt D) (b : k.Apt G)
  (ε : EvaluationTransformation q k f w)
  (R : RestrictedHomMap E.interpretation (F.chooseOpposite r) w.termMap True) (c : ε.Conjugates R)

include a b ε c

lemma action {t : Site N} (C : Context X True t s) (u : WeightedTangle.Arrow E.interpretation t)
    (h : C.HasFiniteFibers True) (hu : u.HasFiniteFibers True) :
    R.mapArrow (D.applyContext C u) =
      (F.chooseOppositeOp r G).applyContext (w.termMap.context C) (R.mapArrow u) := by

  let x := u.src
  let y := u.tgt
  let C' := w.contextLift C
  have fill (z) : w.closedTerm (C.fill z) = C'.fill (w.closedTerm z) :=
    w.plug C (fun _ => z)
  refine F.fold_chooseOpposite r _ _ _ _ (fill x) (fill y)
    ((R.map (x := C.fill x) (y := C.fill y)).comp
      (D.act (x := x) (y := y) C))
    (((F.chooseOppositeOp r G).act (x := w.closedTerm x) (y := w.closedTerm y) C').comp
      (R.map (x := x) (y := y))) ?_ u.val
  intro v
  rw [GrassmannH.map_comp, GrassmannH.map_comp]
  have hx := h.fill hu.1
  have hy := h.fill hu.2
  apply (c hx hy _).unique_bottom _ ((ε.isoFromTo hx).facing r (ε.isoFromTo hy)).invertible
  have hc : C'.HasFiniteFibers True := w.hasFiniteFibers_term h
  rw [a.captures h hu.1 hu.2, b.chooseOpposite_contextAction hc (w.hasFiniteFibers hu.1)
      (w.hasFiniteFibers hu.2)]
  have sym (x y : ClosedTerm X True t) :
      chooseDirection r (w.closedTerm x) (w.closedTerm y) = w.closedTerm (chooseDirection r x y) := by cases r <;> rfl
  rw [sym x y, sym y x]
  exact ε.frame_unaryAction h (E.spans hu.1 hu.2 v) (c hu.1 hu.2 v)

lemma closedPath (ff : FullyFaithfulFaces S)
    {s : P → Site M} {p l : P} (x y : ClosedPath X True s p l)
    (u : E.interpretation.homology x.lo y.lo)
    (hx : x.HasFiniteFibers True) (hy : y.HasFiniteFibers True) :
    R.map (x := x.hi) (y := y.hi) (D.move x y u) =
      (F.chooseOppositeOp r G).move (w.termMap.closedPath x) (w.termMap.closedPath y)
        (R.map (x := x.lo) (y := y.lo) u) := by
  refine fold ((R.map (x := x.hi) (y := y.hi)).comp (D.move x y))
    (((F.chooseOppositeOp r G).move (w.termMap.closedPath x) (w.termMap.closedPath y)).comp
      (R.map (x := x.lo) (y := y.lo))) ?_ u
  intro v
  rw [GrassmannH.map_comp, GrassmannH.map_comp]
  symm
  apply F.chooseOpposite_inj (w.closedTerm x.hi) (w.closedTerm y.hi) r
  refine b.chooseOpposite_move (s := g.siteFamily (siteOver x))
    (w.termMap.closedPath x) (w.termMap.closedPath y) r _ ?_
  have p := ε.frame_parallelEvaluation (a.constantIndex (s := siteOver x) ff x y hx hy v)
    (c hx.lo hy.lo v) (c hx.hi hy.hi (GrassmannH.map (D.move x y) v))
  cases r <;> exact p

theorem sets (ff : FullyFaithfulFaces S) :
    PreservesRestrictedTransport R D (F.chooseOppositeOp r G) where
  preservesFiniteness := w.hasFiniteFibers
  context := w.hasFiniteFibers_term
  action := action a b ε R c
  closedPath := closedPath a b ε R c ff

end EvaluationTransformation

end

end OAI.Geometry.Skein.WeightedTangle.Realization

/-! Supply `EvaluationPrinciple` and `ExtensionPrinciple` (use as local instances). -/

namespace OAI.Geometry.Skein.WeightedTangle.Realization

noncomputable section

theorem evaluationPrinciple : EvaluationPrinciple where
  realize := realize
  restrictedTransport h _ _ q := q.has_restrictedTransport h

theorem extensionPrinciple : ExtensionPrinciple where
  extend q k _ _ f := extend_evaluationTransformation q k f
  action h _ _ _ _ _ _ _ _ _ a b _ _ _ _ m R c := EvaluationTransformation.sets a b m R c h

end

end OAI.Geometry.Skein.WeightedTangle.Realization
