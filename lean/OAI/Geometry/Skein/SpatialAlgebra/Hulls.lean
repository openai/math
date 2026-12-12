import OAI.CategoryTheory.DG.WeightedArrow
import OAI.Geometry.Skein.SpatialAlgebra.ActionOnObjects

/-!
Hulls of the chamber fibers extend the spatial action and its phase-forgetting map.
-/

namespace OAI.Geometry.Skein.SpatialAlgebra.PhasePair

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option genInjectivity false

open _root_.CategoryTheory Category MonoidalCategory
open EnhancedSewing PhasedTangle OAI.CategoryTheory.DG
open OAI.CategoryTheory.DG.MarkedDG (strict)
open scoped OAI.CategoryTheory.BigradedDG.Morita

variable {S : PhasePair} {h : PhaseMode} {L N : Manifold.Collars.CollaredPiece 2} {I : Type}
  [Finite I]
variable {M : I → Manifold.Collars.CollaredPiece 2}

structure Hulls (S : PhasePair) where
  hullCategory {h : PhaseMode} {M : Manifold.Collars.CollaredPiece 2} (i : TangleOperad.Color h M) : CategoryTheory.BigradedDG.Morita.BundledCategory
  complete {h : PhaseMode} {M : Manifold.Collars.CollaredPiece 2} (i : TangleOperad.Color h M) : (hullCategory i).IsComplete
  obj {h : PhaseMode} {M : Manifold.Collars.CollaredPiece 2} (i : TangleOperad.Color h M) : DecoratedTangle i.background → hullCategory i
  includeInHull {h : PhaseMode} {M : Manifold.Collars.CollaredPiece 2} (i : TangleOperad.Color h M) :
    (S.on i.background).indexed ⟶ (hullCategory i).marked
  includeInHull_obj {h : PhaseMode} {M : Manifold.Collars.CollaredPiece 2} (i : TangleOperad.Color h M) :
    (includeInHull i).obj = obj i
  morita {h : PhaseMode} {M : Manifold.Collars.CollaredPiece 2} (i : TangleOperad.Color h M) :
    MarkedDG.Morita (includeInHull i)
  forgetPhase {M : Manifold.Collars.CollaredPiece 2} (i : TangleOperad.Color .lifted M) :
    hullCategory i ⥤ₕ hullCategory i.forgetPhase
  forgetPhase_includeInHull {M : Manifold.Collars.CollaredPiece 2} (i : TangleOperad.Color .lifted M) :
    MarkedDG.EquivalentArrows (includeInHull i ≫ (forgetPhase i).marked)
      (strict (S.forgetPhaseBackground i.background) ≫ includeInHull i.forgetPhase)

namespace Hulls
variable (D : Hulls S)

section
variable (i : ∀ t, TangleOperad.Color h (M t)) (k : TangleOperad.Color h N)
variable (p : Insertion (fun t => (i t).background) k.background)

/-- Enhanced action. -/
def action : Multimap (fun t => (D.hullCategory (i t)).marked) (D.hullCategory k).marked :=
  (Multimap.CommutesUpToIso.extend ((S.isLocal h).extendedAction p)
    (fun t => D.morita (i t)) (D.includeInHull k) (D.complete k)).choose

lemma arrowEquivalenceSq :
    ((S.isLocal h).extendedAction p).CommutesUpToIso (D.action i k p)
      (fun t => D.includeInHull (i t)) (D.includeInHull k) :=
  (Multimap.CommutesUpToIso.extend _ (fun t => D.morita (i t))
    (D.includeInHull k) (D.complete k)).choose_spec

lemma unique {q : Multimap (fun t => (D.hullCategory (i t)).marked) (D.hullCategory k).marked}
    (e : ((S.isLocal h).extendedAction p).CommutesUpToIso q (fun t => D.includeInHull (i t))
        (D.includeInHull k)) :
    (D.action i k p).EquivalentArrows q :=
  (D.arrowEquivalenceSq i k p).unique e fun _ => D.morita _

lemma unit [Subsingleton I] (t : I) :
    (D.action i (i t) (.unit _ t)).EquivalentArrows (.var _ t) := by
  apply unique
  rw [IsLocal.extendedAction_unit]
  exact Multimap.CommutesUpToIso.var _ _

lemma subst {K : Type} [Finite K] {T : K → Manifold.Collars.CollaredPiece 2}
    {J : I → Type} [∀ t, Finite (J t)] {r : ∀ t, J t → K}
    (j : ∀ t, TangleOperad.Color h (T t)) (hr : InputPartition r)
    (q : ∀ t, Insertion (fun u => (j (r t u)).background) (i t).background) :
    (D.action j k (p.subst _ hr q)).EquivalentArrows
      ((D.action i k p).subst r
        (fun t => D.action (fun u => j (r t u)) (i t) (q t)) hr) := by
  apply unique
  rw [IsLocal.extendedAction_subst]
  exact (D.arrowEquivalenceSq i k p).subst (fun _ => D.arrowEquivalenceSq ..) hr

lemma path (p : unitInterval → Insertion (fun t => (i t).background) k.background)
    (hp : InsertionFamily FramedFamily.R (s := unitInterval) p) :
    (D.action i k (p 0)).EquivalentArrows (D.action i k (p 1)) :=
  D.unique i k (p 0)
    ((((S.isLocal h).extendedAction_path p hp).post (.refl _)).trans
        (D.arrowEquivalenceSq i k (p 1)))

end

lemma forgetPhase_sq (i : ∀ t, TangleOperad.Color .lifted (M t)) (k : TangleOperad.Color .lifted N)
    (p : Insertion (fun t => (i t).background) k.background) :
    (D.action i k p).CommutesUpToIso
      (D.action (fun t => (i t).forgetPhase) k.forgetPhase p.forget)
      (fun t => (D.forgetPhase (i t)).marked) (D.forgetPhase k).marked := by
  apply (D.arrowEquivalenceSq i k p).descend (fun _ => D.morita _)
  have h :=
    (Multimap.CommutesUpToIso.of_commSquare (S.forgetPhase.extendedAction_sq (S.isLocal _)
          (S.isLocal _) p)).comp
    (D.arrowEquivalenceSq (fun t => (i t).forgetPhase) k.forgetPhase p.forget)
  exact h.congr (fun _ => (D.forgetPhase_includeInHull _).symm) (D.forgetPhase_includeInHull _).symm

lemma actual (i : ∀ t, TangleOperad.Color h (M t)) (k : TangleOperad.Color h N)
    (p : Insertion (fun t => (i t).background) k.background) (x : ∀ t,
        DecoratedTangle (i t).background) :
    (D.hullCategory k).Isomorphic ((D.action i k p).obj (fun t => D.obj (i t) (x t)))
      (D.obj k (p.insert x)) := by
  have e := (D.arrowEquivalenceSq i k p).obj_iso x
  rw [IsLocal.extendedAction_obj] at e
  simp_rw [D.includeInHull_obj] at e
  exact e.symm

lemma forgetPhase_actual (i : TangleOperad.Color .lifted N) (x : DecoratedTangle i.background) :
    (D.hullCategory i.forgetPhase).Isomorphic ((D.forgetPhase i).obj (D.obj i x))
      (D.obj i.forgetPhase x.forget) := by
  rw [← D.includeInHull_obj, ← D.includeInHull_obj]
  exact (D.forgetPhase_includeInHull i).obj_iso x

lemma actual_like (i : TangleOperad.Color h N)
    (a : unitInterval → DecoratedTangle i.background) (ha : DecoratedTangleFamily FramedFamily.R
        (s := unitInterval) a) :
    (D.hullCategory i).Isomorphic (D.obj i (a 0)) (D.obj i (a 1)) := by
  rw [← D.includeInHull_obj]
  exact CategoryTheory.BigradedDG.Morita.BundledCategory.Isomorphic.map (D.includeInHull i).modelOp
    ((S.isLocal _).actual_like a ha)

def tangleOperad : TangleOperad where
  category := D.hullCategory
  closedUnderConesAndRetracts := D.complete
  objectOfTangle := D.obj
  insertion i k p := (D.action i k p).obj
  forgetPhase := D.forgetPhase

lemma gen (i : TangleOperad.Color h N) : (D.hullCategory i).Generates (D.obj i) := by
  rw [← D.includeInHull_obj]
  exact (D.morita i).generates

def pack : D.tangleOperad.OperadLaws where
  generates := D.gen
  onMorphisms i k p := (D.action i k p).gradedOperation
  binary i k p := (D.action i k p).gradedOperationPair
  compatible_objects := D.actual
  unit i t := (D.unit i t).compareActions (Multimap.compatibleEvaluation _) (Multimap.compatibleEvaluation_var _)
  subst i k p _ _ _ j _ _ r hr q := by
    let b := (D.action i k p).compatibleEvaluation.subst (D := fun t => (D.hullCategory (j t)).marked) r hr
      (fun t => (D.action (fun u => j (r t u)) (i t) (q t)).compatibleEvaluation)
    let m := (D.subst i k p j hr q).compareActions (Multimap.compatibleEvaluation _) b
    exact m
  forget_compatible i k p := by
    let b := (D.action (fun t => (i t).forgetPhase) k.forgetPhase p.forget).compatibleEvaluation.pre
      (T := fun t => (D.hullCategory (i t)).marked) (fun t => D.forgetPhase (i t))
    let a :=
      (D.action i k p).compatibleEvaluation.post (Z := (D.hullCategory k.forgetPhase).marked)
        (D.forgetPhase k)
    let m := Multimap.EquivalentArrows.compareActions (D.forgetPhase_sq i k p) a b
    exact m
  erase_actual := D.forgetPhase_actual
  path i k p hp := (D.path i k p hp).compareActions (Multimap.compatibleEvaluation _) (Multimap.compatibleEvaluation _)
  compatible_paths := D.actual_like

lemma one (i : TangleOperad.Color h L) (k : TangleOperad.Color h N)
    (p : PhasedTangle.Unary i.background k.background) :
    (D.pack.one i k p).marked = (D.action (fun _ => i) k p).unary :=
  Multimap.gradedOperation_unary (D.action (fun _ => i) k p)

lemma extend_one (i : TangleOperad.Color h L) (k : TangleOperad.Color h N)
    (p : PhasedTangle.Unary i.background k.background) :
    MarkedDG.EquivalentArrows (D.includeInHull i ≫ (D.pack.one i k p).marked)
      (strict (push (S.globalDiagram h) p) ≫ D.includeInHull k) := by
  rw [one, ← (S.isLocal h).extendedAction_unary]
  exact (D.arrowEquivalenceSq (fun _ => i) k p).unary.symm

lemma two {B : Bool → Manifold.Collars.CollaredPiece 2} (i : ∀ t, TangleOperad.Color h (B t))
    (k : TangleOperad.Color h N)
    (p : Insertion (fun t => (i t).background) k.background) :
    (D.pack.two i k p).underlying.markedMap = (D.action i k p).binary :=
  Multimap.gradedOperationPair_marked (D.action i k p)

lemma extend_two {B : Bool → Manifold.Collars.CollaredPiece 2} (i : ∀ t, TangleOperad.Color h (B t))
    (k : TangleOperad.Color h N)
    (p : Insertion (fun t => (i t).background) k.background) :
    MarkedDG.EquivalentArrows
      ((D.includeInHull (i false) ⊗ₘ D.includeInHull (i true)) ≫
          (D.pack.two i k p).underlying.markedMap)
      ((S.isLocal h).pair p ≫ D.includeInHull k) := by
  rw [two, ← (S.isLocal h).extendedAction_binary]
  exact (D.arrowEquivalenceSq i k p).binary.symm

lemma ff_forgetPhase (i : TangleOperad.Color .lifted N) (h : DGCat.QuasiFullyFaithful
      (S.forgetPhaseBackground i.background)) :
    (D.forgetPhase i).underlying.FullyFaithful :=
  show MarkedDG.QuasiFullyFaithful (D.forgetPhase i).marked from
    (D.morita i).qff_right ((D.forgetPhase_includeInHull i).symm.qff
      (((MarkedDG.Q_qff _).mpr h).comp (D.morita _).qff))

variable (g : S.Covered) (i : ∀ t, TangleOperad.Color h (M t)) (k : TangleOperad.Color h N)
variable (p : Insertion (fun t => (i t).background) k.background)
include g

lemma cover_ff (c : ∀ z, ∃ t, z ∈ Set.range (p.placements t).f) :
    MarkedDG.QuasiFullyFaithful (D.action i k p).hom :=
  (Multimap.morita_tensorMap (fun t => D.morita (i t))).qff_right
    (MarkedDG.EquivalentArrows.qff (D.arrowEquivalenceSq i k p)
      ((CoverGeneratedLocal.extendedAction_ff (g h) (S.isLocal h) p c).comp (D.morita _).qff))

lemma cover_morita (o : ∀ t, Nonempty (DecoratedTangle (i t).background))
    (c : ∀ z, ∃ t, z ∈ Set.range (p.placements t).f) :
    MarkedDG.Morita (D.action i k p).hom :=
  (Multimap.morita_tensorMap (fun t => D.morita (i t))).of_comp_right
    (MarkedDG.EquivalentArrows.morita (D.arrowEquivalenceSq i k p)
      ((CoverGeneratedLocal.extendedAction_dk (g h) (S.isLocal h) p o c).morita.comp (D.morita _)))

lemma cover_gen (o : ∀ t, Nonempty (DecoratedTangle (i t).background))
    (c : ∀ z, ∃ t, z ∈ Set.range (p.placements t).f) :
    (D.hullCategory k).Generates (D.action i k p).obj := by
  intro R h
  apply (D.cover_morita g i k p o c).generates
  intro x
  obtain ⟨y, rfl⟩ := Multimap.tensorObject_bijective.2 x
  exact h y

lemma scalar (a : DecoratedTangle k.background) (c : IsEmpty N.inside.X) :
    MarkedDG.HasScalarEnd (D.hullCategory k).marked (D.obj k a) := by
  rw [← D.includeInHull_obj]
  exact (CoverGeneratedLocal.hasScalarEnd_of_empty (g h) (S.isLocal h) a c).map (D.morita k).qff

lemma full : D.pack.Full where
  ff_one i k p c := by
    change MarkedDG.QuasiFullyFaithful (D.pack.one i k p).marked
    rw [one, Multimap.unary]
    exact (MarkedDG.dk_of_iso _).qff.comp
      (D.cover_ff g (fun _ => i) k p (fun z => ⟨(), c z⟩))
  ff_two i k p c := by
    change MarkedDG.QuasiFullyFaithful (D.pack.two i k p).underlying.markedMap
    rw [two, Multimap.binary]
    exact (MarkedDG.dk_of_iso _).qff.comp (D.cover_ff g i k p c)
  gen := D.cover_gen g
  scalar := D.scalar g

end Hulls

end

end OAI.Geometry.Skein.SpatialAlgebra.PhasePair
