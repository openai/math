import OAI.Geometry.Skein.WeightedTangle.Realization.InputSquares
import OAI.Geometry.Skein.WeightedTangle.Realization.LabelRestriction

/-!
Substitution in moving presentations carries parallel systems of input arrows to parallel arrows on
the outputs.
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

variable {S : SectionSystem.{w} SiteContexts} {E : TermEvaluation S X}

section
variable {t : Fin n → SiteFamily P} {s : SiteFamily P}

lemma MovingOp.eq_spot {A B : MovingOp t s} (h : ∀ p, A.spot p = B.spot p) : A = B := by
  have g := congrArg PartialOp.dom (h P.point)
  refine PartialOp.ext A B g ?_
    (fun p => congrArg (fun C => (C.admissibleOp Topology.Prism.unit.point).profile) (h p))
  intro p i
  change ∀ (l : i ∈ (A.spot p).dom) (r : i ∈ (B.spot p).dom),
    (A.spot p).leg Topology.Prism.unit.point l = (B.spot p).leg Topology.Prism.unit.point r
  rw [h p]; intros; rfl

lemma MovingOp.plot_join (A : MovingOp t s) (x : ∀ i p, ClosedTerm X True ((t i).s p))
    (pp : ∀ i, TermPlot (x i)) :
    TermPlot (fun p => (A.spot p).join (fun i => x i p)) :=
  (TermPlot.pure X (g := True) A.plot).plug (fun i => pp i)

namespace Families

lemma step_castList {v : Fin m → SiteFamily P}
    (A : ∀ i, MovingOp v (t i)) (g) (j : Q ⟶ P) :
    step v j ≫ Families.castList (fun i => (A i).pull j) g =
      Families.castList A g ≫ step t j :=
  (Grothendieck.lift_nat (IndexedSubstitution.indexedCat SitePresheaf) j.op
    (show bundleSites v ⟶ bundleSites t from ⟨A, g⟩)).symm

end Families
end

variable {s : SiteFamily P} {x : ∀ p, ClosedTerm X True (s.s p)}

abbrev MovingOp.horizontalDegreeZero (A : MovingOp (fun i => .const (t i)) s) :
    inputContext t ⟶ Families.oneSite s :=
  Families.into t P ≫ Families.operationArrow A

lemma horizontalDegreeZero_rule {ρ : Fin m → Fin n} (inj : Function.Injective ρ)
    (A : MovingOp (fun i => .const (t i)) s)
    (B : MovingOp (fun i => .const (t (ρ i))) s)
    (k : ∀ p, A.spot p = (B.spot p).send inj) :
    A.horizontalDegreeZero = projection t inj ≫ B.horizontalDegreeZero := by
  let j := Topology.Prism.const P Topology.Prism.unit.point
  let g := separate_var t inj
  have e : A = B.sub (fun i => (StationaryOp.var t (ρ i)).pull j) g :=
    MovingOp.eq_spot k
  rw [e, MovingOp.horizontalDegreeZero, ← Families.cast_operationArrow, ← Category.assoc]
  exact (congrArg (· ≫ Families.operationArrow B) (Families.step_castList _ g j)).trans
    (Category.assoc _ _ _)

namespace MovingPresentation
variable (q : OperationEvaluation E True)

lemma plot (a : MovingPresentation E s x) : TermPlot x := by
  rw [← funext a.shape]
  exact a.op.plot_join _ (fun _ => .const _)

lemma hasFiniteFibers (a : MovingPresentation E s x) (p) : (x p).HasFiniteFibers True :=
  a.shape p ▸ (a.op.spot p).join_hasFiniteFibers a.finiteLabels.line_hasFiniteFibers

private lemma inputIsos (a : MovingPresentation E s x) (d : FiniteLabels X)
    (A : MovingOp (d.constantSite P) s)
    (k : ∀ p, (A.spot p).join d.line = x p)
    (full : ∀ i, i ∈ A.dom) :
    ∃ e u, E.Up True d.line e u ∧
      a.value = S.objectVal (S.push e A.horizontalDegreeZero) ∧
      ∀ p, a.atFace q p = q.opIso (A.spot p) d.line e u := by
  obtain ⟨c, h⟩ := align_movingOp (d := a.finiteLabels) (e := d) a.op A full
    (fun p => (a.shape p).trans (k p).symm)
  induction d, c using LabelRestriction.byTake
  rename_i n ρ inj
  refine ⟨_, _, a.up.pick inj, ?_, fun p => ?_⟩
  · rw [← S.push_comp, ← horizontalDegreeZero_rule inj a.op A h]
  · rw [atFace, h p, LabelRestriction.push_take, q.opIso_send inj _ a.up]

lemma bridge (a b : MovingPresentation E s x) :
    ∃ w : BundledGrassmannHom (S.dgFiber (Families.oneSite s)), w.src = a.value ∧ w.dst = b.value ∧
      ∀ p, CommutesAtSource (w.map (face S s p)) (a.atFace q p) (b.atFace q p) := by
  obtain ⟨d, A, full, k⟩ := exists_presentation (s := s) a.plot a.hasFiniteFibers
  obtain ⟨e, u, h, l, m⟩ := a.inputIsos q d A k full
  obtain ⟨f, v, g, r, n⟩ := b.inputIsos q d A k full
  obtain ⟨c, swing⟩ := compare_up h g
  refine ⟨leg S c A.horizontalDegreeZero, ?_, ?_, fun p => ?_⟩
  · rw [l, leg, S.leg_src, swing.src]
  · rw [r, leg, S.leg_dst, swing.dst]
  · have t : A.horizontalDegreeZero ≫ Families.restrictAt _ p = (A.spot p).arrow :=
      (show MovingPresentation E s x from ⟨d, A, k, e, u, h⟩).contextMap_here p
    rw [leg, face, ← S.send_arrowVal, ← S.send_comp, t, m, n]
    exact q.placementMap _ h g swing

end MovingPresentation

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

open OAI.Algebra.BigradedComplex OAI.CategoryTheory.BigradedDG

abbrev poolBundledHom (S : SectionSystem.{w} SiteContexts) (s : SiteFamily P) :=
  BundledGrassmannHom (S.dgFiber (Families.oneSite s))

abbrev TermFamily (X : Labels) (s : SiteFamily P) :=
  ∀ p, ClosedTerm X True (s.s p)

variable {S : SectionSystem.{w} SiteContexts} {E : TermEvaluation S X}
  {s : SiteFamily P} {p r : P} {x y z : TermFamily X s}

structure SpecializesTo (q : OperationEvaluation E True) (a : MovingPresentation E s x)
    (b : MovingPresentation E s y)
    (w : poolBundledHom S s) (p : P) (v : BundledGrassmannHom (categoryAt S (s.s p))) : Prop where
  src : w.src = a.value
  dst : w.dst = b.value
  sq : CommSquare (w.map (face S s p)) v (a.atFace q p) (b.atFace q p)

namespace SpecializesTo
variable {q : OperationEvaluation E True}
    {a : MovingPresentation E s x} {b : MovingPresentation E s y} {c : MovingPresentation E s z}
    {w w' : poolBundledHom S s}
    {u v : BundledGrassmannHom (categoryAt S (s.s p))}

lemma single (h : SpecializesTo q a b w p u) (k : SpecializesTo q a b w p v) : u = v :=
  h.sq.unique_bottom k.sq (a.isoFromTo q p).invertible

lemma same (h : SpecializesTo q a b w p u) (k : SpecializesTo q a b w' p u)
    (ff : FullyFaithfulFaces S) :
    w = w' :=
  BundledGrassmannHom.same (ff s p) (h.src.trans k.src.symm) (h.dst.trans k.dst.symm)
    (h.sq.unique_top k.sq (b.isoFromTo q p).invertible)

lemma left (h : SpecializesTo q a b w p u) :
    u.src = E.eval (x p) :=
  h.sq.bottomLeft.symm.trans (a.isoFromTo q p).dst

lemma right (h : SpecializesTo q a b w p u) :
    u.dst = E.eval (y p) :=
  h.sq.bottomRight.symm.trans (b.isoFromTo q p).dst

lemma link (h : SpecializesTo q a b w p u) (k : SpecializesTo q b c w' p v) :
    SpecializesTo q a c (w.compTotal w') p (u.compTotal v) :=
  ⟨h.src, k.dst, by rw [BundledGrassmannHom.map_compTotal _ (h.dst.trans k.src.symm)]; exact h.sq.chain k.sq⟩

variable (q) (a : MovingPresentation E s x) (b : MovingPresentation E s y) (p : P)

lemma one :
    SpecializesTo q a a (.one a.value) p (.one (E.eval (x p))) := by
  refine ⟨rfl, rfl, ?_⟩
  rw [BundledGrassmannHom.map_one, ← (a.isoFromTo q p).src, ← (a.isoFromTo q p).dst]
  exact CommSquare.identity _

lemma fill (l : w.src = a.value) (r : w.dst = b.value) :
    ∃ u, SpecializesTo q a b w p u := by
  obtain ⟨u, g⟩ := CommSquare.fill_bottom (a.isoFromTo q p).invertible (u := w.map (face S s p))
    ((a.isoFromTo q p).src.trans (congrArg (face S s p).obj l.symm))
    ((b.isoFromTo q p).src.trans (congrArg (face S s p).obj r.symm))
  exact ⟨u, l, r, g⟩

lemma hop (ff : FullyFaithfulFaces S)
    (u : BundledGrassmannHom (categoryAt S (s.s p))) (l : u.src = E.eval (x p))
      (r : u.dst = E.eval (y p)) :
    ∃ w, SpecializesTo q a b w p u := by
  obtain ⟨v, g⟩ := CommSquare.fill_top (b.isoFromTo q p).invertible
    ((a.isoFromTo q p).dst.trans l.symm)
    ((b.isoFromTo q p).dst.trans r.symm)
  refine ⟨BundledGrassmannHom.lift (ff s p) a.value b.value v
    ((a.isoFromTo q p).src.symm.trans g.topLeft)
    ((b.isoFromTo q p).src.symm.trans g.topRight), rfl, rfl, ?_⟩
  rw [BundledGrassmannHom.lift_map]
  exact g

lemma enter (ff : FullyFaithfulFaces S) (v : GrassmannH (E.interpretation.complex (x p) (y p))) :
    ∃ w, SpecializesTo q a b w p (E.bundledHom (x p) (y p) v) :=
  hop q a b p ff _ rfl rfl

lemma placementMap (a' : MovingPresentation E s x) :
    ∃ w, ∀ p, SpecializesTo q a a' w p (.one (E.eval (x p))) := by
  obtain ⟨w, l, r, k⟩ := a.bridge q a'
  exact ⟨w, fun p => ⟨l, r, (a.isoFromTo q p).dst ▸ k p⟩⟩

end SpecializesTo

variable {q : OperationEvaluation E True}

lemma transfer {a a' : MovingPresentation E s x} {b b' : MovingPresentation E s y}
    {u : BundledGrassmannHom (categoryAt S (s.s p))} {v : BundledGrassmannHom
        (categoryAt S (s.s r))}
    {w w' : poolBundledHom S s}
    (ff : FullyFaithfulFaces S)
    (from_p : SpecializesTo q a b w p u) (from_r : SpecializesTo q a b w r v)
    (to_p : SpecializesTo q a' b' w' p u) :
    SpecializesTo q a' b' w' r v := by
  obtain ⟨i, g⟩ := SpecializesTo.placementMap q a' a
  obtain ⟨j, k⟩ := SpecializesTo.placementMap q b b'
  have wrap {p : P} {u} (h : SpecializesTo q a b w p u) :
      SpecializesTo q a' b' ((i.compTotal w).compTotal j) p u := by
    have t := ((g p).link h).link (k p)
    rwa [← h.left, BundledGrassmannHom.one_compTotal, ← h.right,
        BundledGrassmannHom.compTotal_one] at t
  exact (to_p.same (wrap from_p) ff) ▸ (wrap from_r)

structure EvaluationTransport (q : OperationEvaluation E True) where
  parallel {P : Topology.Prism} {s : SiteFamily P} (x y : TermFamily X s) (p r : P) :
    Morita.CohomologyMap (E.interpretation.complex (x p) (y p)) (E.interpretation.complex (x r) (y r))
  compatible {P : Topology.Prism} {s : SiteFamily P} {x y : TermFamily X s}
    {a : MovingPresentation E s x} {b : MovingPresentation E s y} {p : P}
    {w v}
    (h : SpecializesTo q a b w p (E.bundledHom (x p) (y p) v)) (r : P) :
    SpecializesTo q a b w r (E.bundledHom (x r) (y r) (GrassmannH.map (parallel x y p r) v))

lemma has_evaluationTransport (q : OperationEvaluation E True) (ff : FullyFaithfulFaces S) :
    Nonempty (EvaluationTransport q) := by
  have make {P : Topology.Prism} {s : SiteFamily P} (x y : TermFamily X s) (p r : P) :
      ∃ m : Morita.CohomologyMap (E.interpretation.complex (x p) (y p)) (E.interpretation.complex (x r) (y r)),
        ∀ (a : MovingPresentation E s x) (b : MovingPresentation E s y) (w v),
        SpecializesTo q a b w p (E.bundledHom (x p) (y p) v) →
        SpecializesTo q a b w r (E.bundledHom (x r) (y r) (GrassmannH.map m v)) := by
    by_cases h : Nonempty (MovingPresentation E s x) ∧ Nonempty (MovingPresentation E s y)
    swap
    · exact ⟨emptyMap, fun a b => (h ⟨⟨a⟩, ⟨b⟩⟩).elim⟩
    obtain ⟨⟨a⟩, ⟨b⟩⟩ := h
    choose w start using SpecializesTo.enter q a b p ff
    choose u stop using (fun v => SpecializesTo.fill q a b r (start v).src (start v).dst)
    have top : InducedByHomology w :=
      InducedByHomology.of_pushforward ((E.coefficientwise _ _).top (fun v => (start v).sq)
        (a.isoFromTo q p).invertible (b.isoFromTo q p).invertible)
        (ff s p) _ _ (fun v => (start v).src) (fun v => (start v).dst)
    have bot : InducedByHomology u :=
      (top.pushforward _).bottom (fun v => (stop v).sq)
        (a.isoFromTo q r).invertible (b.isoFromTo q r).invertible

    obtain ⟨m, e⟩ := bot.at_endpoints (stop 0).left (stop 0).right
    exact ⟨m, fun _ _ _ v => transfer ff (start v) (by rw [TermEvaluation.bundledHom, ← e]; exact stop v)⟩
  choose roll goes using @make
  exact ⟨⟨roll, fun h r => goes _ _ _ r _ _ _ _ h⟩⟩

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

variable {S : SectionSystem.{w} SiteContexts} {E : TermEvaluation S X}
    {s : SiteFamily P} {p r : P}

def ParallelEvaluation (q : OperationEvaluation E True) (p r : P)
    (x y : TermFamily X s)
    (u : BundledGrassmannHom (categoryAt S (s.s p))) (v : BundledGrassmannHom
        (categoryAt S (s.s r))) : Prop :=
  ∃ (a : MovingPresentation E s x) (b : MovingPresentation E s y) (w : poolBundledHom S s),
    SpecializesTo q a b w p u ∧ SpecializesTo q a b w r v

variable {q : OperationEvaluation E True}

namespace ParallelEvaluation
variable {x y : TermFamily X s}

lemma left {u v} (h : ParallelEvaluation q p r x y u v) : Nonempty (MovingPresentation E s x) :=
  ⟨h.choose⟩

lemma right {u v} (h : ParallelEvaluation q p r x y u v) : Nonempty (MovingPresentation E s y) :=
  ⟨h.choose_spec.choose⟩

lemma lift {u v} (h : ParallelEvaluation q p r x y u v)
    (ff : FullyFaithfulFaces S) (a : MovingPresentation E s x) (b : MovingPresentation E s y) :
    ∃ w, SpecializesTo q a b w p u ∧ SpecializesTo q a b w r v := by
  obtain ⟨_, _, _, g, k⟩ := h
  obtain ⟨w, e⟩ := SpecializesTo.hop q a b p ff u g.left g.right
  exact ⟨w, e, transfer ff g k e⟩

lemma one (a : MovingPresentation E s x) :
    ParallelEvaluation q p r x x (.one (E.eval (x p))) (.one (E.eval (x r))) :=
  ⟨a, a, _, SpecializesTo.one q a p, SpecializesTo.one q a r⟩

lemma spans {u v} (h : ParallelEvaluation q p r x y u v) :
    Spans E True (x p) (y p) u ∧ Spans E True (x r) (y r) v := by
  obtain ⟨a, b, _, g, k⟩ := h
  exact ⟨⟨a.hasFiniteFibers p, b.hasFiniteFibers p, g.left, g.right⟩,
      ⟨a.hasFiniteFibers r, b.hasFiniteFibers r, k.left, k.right⟩⟩

lemma along (ff : FullyFaithfulFaces S) (G : EvaluationTransport q)
    (a : MovingPresentation E s x) (b : MovingPresentation E s y) (p r : P) (v) :
    ParallelEvaluation q p r x y (E.bundledHom (x p) (y p) v)
      (E.bundledHom (x r) (y r) (GrassmannH.map (G.parallel x y p r) v)) := by
  obtain ⟨w, h⟩ := SpecializesTo.enter q a b p ff v
  exact ⟨a, b, w, h, G.compatible h r⟩

lemma determines (G : EvaluationTransport q) {u v}
    (h : ParallelEvaluation q p r x y (E.bundledHom (x p) (y p) u) v) :
    E.bundledHom (x r) (y r) (GrassmannH.map (G.parallel x y p r) u) = v := by
  obtain ⟨_, _, _, g, k⟩ := h
  exact (G.compatible g r).single k

end ParallelEvaluation

abbrev InputFamilies (X : Labels) (t : Fin n → SiteFamily P) :=
  ∀ p, inputTerms X (fun i => (t i).s p)

variable {t : Fin n → SiteFamily P} {x y : InputFamilies X t}

abbrev MovingOp.hit (A : MovingOp t s) (x : InputFamilies X t) : TermFamily X s :=
  fun p => (A.spot p).join (x p)

private structure MovingSubstitution (q : OperationEvaluation E True) (A : MovingOp t s)
    (x : InputFamilies X t) where
  slot (i) : MovingPresentation E (t i) (fun p => x p i)
  movingPresentation : MovingPresentation E s (A.hit x)
  e : S.LiftedObject (Families.inputContext t)
  pick (i) : Families.val S e i = (slot i).value
  outputIso : S.objectVal (S.push e (Families.operationArrow A)) = movingPresentation.value
  opIso (p : P) :
    q.opIso (A.spot p) (x p) (S.push e (Families.restrictAt t p))
      (fun i => (slot i).atFace q p) = movingPresentation.atFace q p

namespace MovingSubstitution

private lemma exists_for (q : OperationEvaluation E True) (A : MovingOp t s)
    (hx : ∀ i, Nonempty (MovingPresentation E (t i) (fun p => x p i))) :
    Nonempty (MovingSubstitution q A x) := by
  obtain ⟨d, B, sep, _, k⟩ := shared_finiteLabels (x := t) (fun i p => x p i)
    (fun i => (hx i).some.plot) (fun i => (hx i).some.hasFiniteFibers)
  obtain ⟨e, u, h⟩ := exists_up E d.line d.line_hasFiniteFibers

  have lift (p) : (fun i => ((B i).spot p).join d.line) = x p :=
    funext fun i => k i p
  refine ⟨⟨fun i => ⟨d, B i, k i, e, u, h⟩, ⟨d, A.sub B sep, ?_, e, u, h⟩,
    S.push e (Families.into d.site P ≫ Families.castList B sep), ?_, ?_, ?_⟩⟩
  · intro p
    exact ((A.spot p).sub_join (fun i => (B i).spot p) sep d.line).trans
      (congrArg _ (lift p))
  · intro i
    rw [Families.val, ← S.push_comp, Category.assoc, Families.cast_slotAt]
  · rw [← S.push_comp, Category.assoc, Families.cast_operationArrow]
  · intro p
    have eq : (Families.into d.site P ≫ Families.castList B sep) ≫ Families.restrictAt _ p =
        castList (fun i => (B i).spot p) sep := by
      rw [Category.assoc, Families.restrictAt, ← Families.step_castList, ← Category.assoc]
      erw [Families.into_here, Category.id_comp]
    change q.opIso (A.spot p) (x p) (S.push _ _)
      (fun i => q.opIso ((B i).spot p) d.line e u) = _
    have k' := q.sub (A.spot p) (fun i => (B i).spot p) sep h
    rw [lift] at k'
    rw [← S.push_comp, eq]
    exact k'.symm

variable {A : MovingOp t s}

private lemma here_slot (t : Fin n → SiteFamily P) (p : P) (i : Fin n) :
    Families.restrictAt t p ≫ slotAt _ i = Families.slotAt t i ≫ Families.restrictAt _ p :=
  Families.step_slotAt ..

private lemma up (a : MovingSubstitution q A x) (p : P) :
    E.Up True (x p) (S.push a.e (Families.restrictAt t p))
      (fun i => (a.slot i).atFace q p) where
  hasFiniteFibers i := (a.slot i).hasFiniteFibers p
  leg i := by
    have h := (a.slot i).isoFromTo q p
    rw [← a.pick, Families.val, face, ← S.push_objectVal, ← S.push_comp] at h
    rw [slotVal, ← S.push_comp, here_slot]
    exact h

private lemma outputArrow (a : MovingSubstitution q A x) (b : MovingSubstitution q A y)
    (c : S.LiftedArrow (Families.inputContext t)) (l : S.src c = a.e) (r : S.dst c = b.e)
    {u : InputArrows S (fun i => (t i).s p)}
    (k : ∀ i, SpecializesTo q (a.slot i) (b.slot i) (Families.arrowAt S c i) p (u i)) :
    SpecializesTo q a.movingPresentation b.movingPresentation (leg S c (Families.operationArrow A))
      p
      (q.outputArrow (A.spot p) (x p) (y p) u) := by
  refine ⟨by rw [leg, S.leg_src, l, a.outputIso], by rw [leg, S.leg_dst, r, b.outputIso], ?_⟩
  rw [leg, face, ← S.send_arrowVal, ← S.send_comp, Families.restrictAt,
      ← Families.step_operationArrow, S.send_comp,
    ← a.opIso, ← b.opIso]

  refine q.outputArrow_spec (A.spot p) (a.up p) (b.up p)
    (b := S.send c (Families.restrictAt t p))
    ⟨by rw [S.send_src, l], by rw [S.send_dst, r], fun i => ?_⟩
  rw [slotHom, ← S.send_comp, here_slot, S.send_comp, S.send_arrowVal _ (Families.active_here _ _)]
  exact (k i).sq

end MovingSubstitution

lemma ParallelEvaluation.outputArrow (ff : FullyFaithfulFaces S) (A : MovingOp t s)
    {u : InputArrows S (fun i => (t i).s p)}
    {v : InputArrows S (fun i => (t i).s r)}
    (k : ∀ i, ParallelEvaluation q (s := t i) p r (fun p => x p i) (fun p => y p i) (u i) (v i)) :
    ParallelEvaluation q p r (A.hit x) (A.hit y)
      (q.outputArrow (A.spot p) (x p) (y p) u)
      (q.outputArrow (A.spot r) (x r) (y r) v) := by
  obtain ⟨a⟩ := MovingSubstitution.exists_for q A (x := x) (fun i => (k i).left)
  obtain ⟨b⟩ := MovingSubstitution.exists_for q A (x := y) (fun i => (k i).right)
  choose w start stop using (fun i => (k i).lift ff (a.slot i) (b.slot i))
  obtain ⟨c, l, r, d⟩ := Families.lift_inputs S t a.e b.e w
    (fun i => (start i).src.trans (a.pick i).symm)
    (fun i => (start i).dst.trans (b.pick i).symm)

  exact ⟨a.movingPresentation, b.movingPresentation, _, a.outputArrow b c l r
      (fun i => d i ▸ start i),
    a.outputArrow b c l r (fun i => d i ▸ stop i)⟩

end

end OAI.Geometry.Skein.WeightedTangle.Realization
