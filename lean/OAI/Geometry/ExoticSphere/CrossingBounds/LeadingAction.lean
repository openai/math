import OAI.Geometry.ExoticSphere.CrossingBounds.SeamFilling
import OAI.Geometry.ExoticSphere.CrossingBounds.StationMotions
import OAI.Geometry.Skein.WeightedTangle.CrossingTriangles

/-!
Modules vanishing on lower through degrees detect the leading crossing action. Factoring consecutive
crossings into projections and inclusions gives invertible transition maps.
-/

namespace OAI.Geometry.ExoticSphere

open scoped OAI.CategoryTheory.BigradedDG.Morita

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option genInjectivity false

namespace CrossingBounds
open OAI.Algebra.BigradedComplex OAI.CategoryTheory.BigradedDG
attribute [local irreducible] Morita.QuasiFunctor.mapCohomology Morita.QuasiFunctor.compose
  Morita.QuasiFunctor.tensor Morita.Bimodule.comp
open Skein.EnhancedSewing Skein.PhasedTangle Skein.WeightedTangle

variable (O : OrdinaryTheory)

abbrev crossingCategory := O.tangleCategory Crossing.straight

abbrev throughLabel : crossingCategory O := O.tangleObj Crossing.straight

abbrev entry (b : Bool) : crossingCategory O := O.tangleObj (Crossing.resolution (some b))

abbrev CrossingTriangle (j : crossingCategory O) :=
  (crossingCategory O).Crossing (entry O false) (entry O true) (throughLabel O) j

def Role : Bool → crossingCategory O → Prop
  | false, z => z = throughLabel O
  | true, z => Nonempty (CrossingTriangle O z)

/-- Input up to change of degree. -/
def AdmissibleInput (b : Bool) (x : crossingCategory O) : Prop :=
  ∃ y, Role O b y ∧ ∃ d, Nonempty ((crossingCategory O).ShiftedIso y x d)

namespace AdmissibleInput

variable {O} {b : Bool} {x y : crossingCategory O}

lemma role (h : Role O b x) : AdmissibleInput O b x :=
  ⟨x, h, _, ⟨.refl ..⟩⟩

lemma through (O : OrdinaryTheory) : AdmissibleInput O false (throughLabel O) := role rfl

lemma crossingTriangle (h : CrossingTriangle O y) : AdmissibleInput O true y := role ⟨h⟩

end AdmissibleInput

variable (M : AnnularWords.Models) (m : ℕ) [EvenSize m]

abbrev ambientCategory := O.interpretation.category (ambientBoundary M m)

variable {m}

lemma halfBig : NondegenerateInputs (fun _ : Bool => M.torus.cylinder) M.torus.cylinder :=
  fun _ => Or.inl ⟨((1, 1), ⟨0, by constructor <;> norm_num⟩)⟩

abbrev HasIntermediateObjects (i : Fin m) :=
  ∀ b, Nonempty (DecoratedTangle (intermediateBoundary M i b).signature)

variable {M}

abbrev intermediateCategory {i : Fin m} (h : HasIntermediateObjects M i) (b : Bool) :=
  O.interpretation.category (Site.weightZero _ (h b))

abbrev halfTwoSlotProfile {i : Fin m} (h : HasIntermediateObjects M i) :
    (intermediateCategory O h false).tensorProduct (intermediateCategory O h true) ⥤ₕ
      ambientCategory O M m :=
  (O.binary (.weightZero O.labels h ⟨through M m⟩ (joinOperation M i) (halfBig M))).op

def FactorsThroughFewer (i : Fin m) (x : ambientCategory O M m) : Prop :=
  ∃ h : HasIntermediateObjects M i, ∃ z,
    (ambientCategory O M m).Isomorphic x ((halfTwoSlotProfile O h).obj z)

lemma FactorsThroughFewer.like {O : OrdinaryTheory} {i : Fin m} {x y : ambientCategory O M m}
    (h : FactorsThroughFewer O i x) (l : (ambientCategory O M m).Isomorphic x y) :
      FactorsThroughFewer O i y := by
  obtain ⟨a, z, k⟩ := h
  exact ⟨a, z, l.symm.trans k⟩

variable (t : CrossingCircuit M m)

abbrev middle (i : Fin m) :
    (crossingCategory O).tensorProduct (crossingCategory O) ⥤ₕ ambientCategory O M m :=
  (O.binary (.pure O.labels (t.transition i).centerOp.forgetWeights)).op

def MixedReductionBounds : Prop :=
  ∀ (i : Fin m) (b : Bool) {x y : crossingCategory O}, AdmissibleInput O b x →
    AdmissibleInput O b y →
    FactorsThroughFewer O i ((middle O t i).obj (x, y))

end CrossingBounds

end

end OAI.Geometry.ExoticSphere

namespace OAI.Geometry.ExoticSphere

open scoped OAI.CategoryTheory.BigradedDG.Morita

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option genInjectivity false

namespace CrossingBounds

open Manifold.Gluing Set Function Skein.PhasedTangle Skein.WeightedTangle
open OAI.Algebra.BigradedComplex OAI.CategoryTheory.BigradedDG
attribute [local irreducible] Morita.QuasiFunctor.mapCohomology Morita.QuasiFunctor.compose
  Morita.QuasiFunctor.tensor Morita.Bimodule.comp

variable {M : AnnularWords.Models} {m : ℕ} [EvenSize m]

abbrev startT (X : Labels) (t : CrossingCircuit M m) :=
  (t.station (first m)).source X true

open OAI.CategoryTheory.BigradedDG.Morita.BundledCategory.Crossing (smoothingShift)

def crossingDegree (i : Fin m) : Degree := if oddIndex i then smoothingShift + smoothingShift else 0

structure AdmissibleCrossing (O : OrdinaryTheory) (i : Fin m)
    (u : Arrow O.interpretation (CrossingBounds.site i).forgetWeights) :
    Prop where
  route : u.Route (inputLabel O.labels true i) (outputLabel O.labels true i)
  grade : u.grade (crossingDegree i)
  ne : u.val ≠ 0

structure ReducedEvaluation (O : OrdinaryTheory) (t : CrossingCircuit M m)
    (x : ClosedTerm O.labels True (ambientBoundary M m).forgetWeights)
    (f : Arrow O.interpretation (ambientBoundary M m).forgetWeights) where
  enter : Arrow O.interpretation (ambientBoundary M m).forgetWeights
  exit : Arrow O.interpretation (ambientBoundary M m).forgetWeights
  enter_route : enter.Route x (startT O.labels t)
  exit_route : exit.Route (startT O.labels t) x
  enter_degree : enter.grade 0
  cancel : enter * exit = O.interpretation.idArrow (startT O.labels t)
  factors : (i : Fin m) → Arrow O.interpretation (CrossingBounds.site i).forgetWeights
  admissibleCrossing : ∀ i, AdmissibleCrossing O i (factors i)
  partialProduct : ℕ → Arrow O.interpretation (ambientBoundary M m).forgetWeights
  zero : partialProduct 0 = enter
  succ (i : Fin m) : partialProduct (i.val+1) = (t.transition i).span true O.transport *
    (t.station i).pushCrossing true O.transport (factors i) * partialProduct i.val
  finish : f = exit * partialProduct m

variable {G : BareTheory}

/-- Weak lower-factor test on modules. -/
def VanishesOnLowerings {A : Morita.IndexedCategory (DecoratedTangle (stage M (m := m)))} (N : Morita.RightModule A) : Prop :=
  ∀ (i : Fin m) (x : ∀ b, DecoratedTangle (intermediateBoundary M i b).signature),
    Subsingleton (N.cohomology () ((joinOperation M i).insert x))

def LeadingFactorization {A : Morita.IndexedCategory (DecoratedTangle (stage M (m := m)))}
    {x : DecoratedTangle (stage M (m := m))} (f : A.cohomHom x x) : Prop :=
  ∃ (y : DecoratedTangle (stage M (m := m))) (p : A.cohomHom x y) (q : A.cohomHom y x),
    y.flat.Transverse ∧ Morita.Homogeneous 0 p ∧ q ⋄ p = f ∧
    ∀ N : Morita.RightModule A, VanishesOnLowerings N → Bijective (N.rightEndAction () (p ⋄ q))

def LeadingTermCriterion (O : OrdinaryTheory) (T : DenseEmbedding G O) (t : CrossingCircuit M m) :
    Prop :=
  ∀ (x : DecoratedTangle (stage M (m := m))) (f : (G.dg _).cohomHom x x),
    ReducedEvaluation O t (ClosedTerm.weightZero O.labels x) (T.mapArrow f) → LeadingFactorization f

end CrossingBounds

end

end OAI.Geometry.ExoticSphere

namespace OAI.Geometry.ExoticSphere

open scoped OAI.CategoryTheory.BigradedDG.Morita

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option genInjectivity false

namespace CrossingBounds

open Manifold.Gluing Set Function Skein.PhasedTangle Skein.WeightedTangle
open OAI.Algebra.BigradedComplex OAI.CategoryTheory.BigradedDG
attribute [local irreducible] Morita.QuasiFunctor.mapCohomology Morita.QuasiFunctor.compose
  Morita.QuasiFunctor.tensor Morita.Bimodule.comp

/-! Module tests on leading classes. -/

section
variable {I J : Type} {A : Morita.IndexedCategory I} {B : Morita.IndexedCategory J}
  {N : Morita.RightModule A}
  {x y z : I} {u : A.cohomHom x y} {v : A.cohomHom y z}

def VanishesAt (N : Morita.RightModule A) (x : I) := Subsingleton (N.cohomology () x)

def actOn (N : Morita.RightModule A) (u : A.cohomHom x y) (a : N.cohomology () y) := a ◁ u

def BijectiveAction (N : Morita.RightModule A) (u : A.cohomHom x y) := Bijective (actOn N u)

lemma actOn_mul (u : A.cohomHom x y) (v : A.cohomHom y z) :
    actOn N (v ⋄ u) = actOn N u ∘ actOn N v :=
  funext fun _ => (Morita.rightAction_assoc _ v u).symm

namespace BijectiveAction

lemma mul (b : BijectiveAction N v) (a : BijectiveAction N u) : BijectiveAction N (v ⋄ u) := by
  rw [BijectiveAction, actOn_mul]
  exact Bijective.comp a b

lemma left (a : BijectiveAction N u) (b : BijectiveAction N (v ⋄ u)) : BijectiveAction N v :=
  (Bijective.of_comp_iff' a _).mp (actOn_mul u v ▸ show Bijective _ from b)

lemma right (a : BijectiveAction N v) (b : BijectiveAction N (v ⋄ u)) : BijectiveAction N u :=
  (Bijective.of_comp_iff _ a).mp (actOn_mul u v ▸ show Bijective _ from b)

lemma smul (a : BijectiveAction N u) {c : ℂ} (ne : c ≠ 0) : BijectiveAction N (c • u) := by
  let t := LinearEquiv.smulOfNeZero ℂ (N.cohomology () x) c ne
  have : actOn N (c • u) = t ∘ actOn N u :=
    funext fun _ => map_smul _ _ _
  rw [BijectiveAction, this]
  exact t.bijective.comp a

lemma invert (N : Morita.RightModule A) {w : A.cohomHom y x} (h : Morita.AreInverses u w) :
    BijectiveAction N u := by
  have l : LeftInverse (actOn N w) (actOn N u) := fun a => by
    unfold actOn
    rw [Morita.rightAction_assoc, h.1, Morita.rightAction_one]
  have r : RightInverse (actOn N w) (actOn N u) := fun a => by
    unfold actOn
    rw [Morita.rightAction_assoc, h.2, Morita.rightAction_one]
  exact ⟨l.injective, r.surjective⟩

variable {f : I → J} {F : Morita.QuasiFunctor A B f}

lemma descend (ff : F.FullyFaithful) (h : BijectiveAction (N ⊚ F.bimodule) (F.mapCohomology u)) :
    BijectiveAction N u := by
  apply (Bijective.of_comp_iff' ((ff.corep x).barPairing_bij N ()) _).mp
  change Bijective fun a => (a ◁ u) ⋈ F.mark x
  simp only [Morita.barPairing_balance, ← F.lift_mark, ← Morita.barPairing_rightAction]
  exact Bijective.comp h ((ff.corep y).barPairing_bij N ())

end BijectiveAction

lemma VanishesAt.ascend {f : I → J} {F : Morita.QuasiFunctor A B f} (h : VanishesAt N x)
    (ff : F.FullyFaithful) :
    VanishesAt (N ⊚ F.bimodule) (f x) :=
  (Morita.subsingleton_iff_of_bijective ((ff.corep x).barPairing_bij N ())).mp h

end

section
variable {S T U : Morita.BundledCategory}

namespace VanishesAt
variable {x y : S} {N : Morita.RightModule S.underlying}

lemma change (h : VanishesAt N x) {d} (p : S.ShiftedIso x y d) : VanishesAt N y :=
  (Morita.subsingleton_iff_of_bijective (BijectiveAction.invert N p.cancel)).mpr h

lemma like (h : VanishesAt N x) (p : S.Isomorphic x y) : VanishesAt N y := h.change p.some.change

variable {I J : Type} {r : I → S} {s : J → T}

lemma gen (gen : S.Generates r) (F : S ⥤ₕ U) {L : Morita.RightModule U.underlying}
    (h : ∀ i, VanishesAt L (F.obj (r i))) (x : S) : VanishesAt L (F.obj x) :=
  (Morita.subsingleton_iff_of_bijective (F.underlying.rightAdjointData.enter_bij L () x)).mpr <|
    gen (L ⊚ F.underlying.rightAdjointData.bimodule)
      (fun i => (Morita.subsingleton_iff_of_bijective (F.underlying.rightAdjointData.enter_bij L ()
              (r i))).mp (h i)) x

lemma binary (g : S.Generates r) (g' : T.Generates s) (F : S.Bifunctor T U)
    {L : Morita.RightModule U.underlying} (h : ∀ i j, VanishesAt L (F.obj (r i, s j)))
      (z : S.tensorProduct T) :
    VanishesAt L (F.obj z) :=
  gen g (F.left z.2) (fun i => gen g' (F.right (r i)) (h i) z.2) z.1

end VanishesAt

namespace BijectiveAction
variable {x y z : S} {N : Morita.RightModule S.underlying} {f : S.cohomology x y}
  {g : S.cohomology y z} {h : S.cohomology z x}

lemma first (t : S.PerfectTriangle f g h) (d : VanishesAt N z) : BijectiveAction N f :=
  (t.right N ()).bijective_iff.mpr d

lemma second (t : S.PerfectTriangle f g h) (d : VanishesAt N x) : BijectiveAction N g :=
  (t.right N ()).rotate.rotate.bijective_iff.mpr d

end BijectiveAction
end

variable {X : Labels} {C : Interpretation X}
    {M : Manifold.Collars.CollaredPiece 2} {s : Site M} {N : Morita.RightModule
        (C.category s).underlying}

def ActsBijectively (N : Morita.RightModule (C.category s).underlying) (u : Arrow C s) :=
  BijectiveAction N u.val

namespace ActsBijectively

variable {u v : Arrow C s}

lemma mul (a : ActsBijectively N u) (b : ActsBijectively N v) (e : u.src = v.tgt) :
    ActsBijectively N (u * v) := by
  obtain ⟨x, y, g⟩ := u
  obtain ⟨z, _, f⟩ := v
  cases e
  rw [show C.arrow x y g * C.arrow z x f = _ from (Interpretation.arrow_mul g f).symm]
  exact BijectiveAction.mul a b

lemma smul (a : ActsBijectively N u) {c : ℂ} (ne : c ≠ 0) : ActsBijectively N (c • u) :=
  BijectiveAction.smul a ne

lemma run {W : FunctorialAction C} {g} (D : Transport W g) {P : Topology.Prism} {p q : P}
    (x : ClosedPath X g (fun _ => s) p q) (N : Morita.RightModule (C.category s).underlying) :
    ActsBijectively N (D.transportId x) :=
  BijectiveAction.invert N (D.transportArrow_inverts x)

end ActsBijectively

end CrossingBounds

end

end OAI.Geometry.ExoticSphere

namespace OAI.Geometry.ExoticSphere

open scoped OAI.CategoryTheory.BigradedDG.Morita

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option genInjectivity false

namespace CrossingBounds

open Manifold.Gluing Set Function Skein.PhasedTangle Skein.WeightedTangle
open OAI.Algebra.BigradedComplex OAI.CategoryTheory.BigradedDG
attribute [local irreducible] Morita.QuasiFunctor.mapCohomology Morita.QuasiFunctor.compose
  Morita.QuasiFunctor.tensor Morita.Bimodule.comp

namespace BijectiveAction

variable {S T : Morita.BundledCategory} {a b i j : S}
    (w : S.Crossing a b i j)
    (P : S ⥤ₕ T) {N : Morita.RightModule T.underlying}

lemma forward (h : VanishesAt N (P.obj j)) :
    BijectiveAction N (P.mapCohomology w.a) ∧ BijectiveAction N (P.mapCohomology w.i) := by
  obtain ⟨_, e, m⟩ := w.minus
  obtain ⟨_, f, p⟩ := w.plus
  exact ⟨second (m.map P) (h.change (e.map P)), BijectiveAction.first (p.map P) (h.change (f.map P))⟩

lemma reverse (h : VanishesAt N (P.obj i)) :
    BijectiveAction N (P.mapCohomology w.j) ∧ BijectiveAction N (P.mapCohomology w.k) := by
  obtain ⟨_, e, m⟩ := w.minus
  obtain ⟨_, f, p⟩ := w.plus
  have x := second (p.map P) h
  have y := BijectiveAction.first (m.map P) h
  rw [P.underlying.mapCohomology_mul] at x y
  exact ⟨(invert N (f.map P).cancel).right x, (invert N (e.map P).symm.cancel).left y⟩

end BijectiveAction

variable {O : OrdinaryTheory}
section
variable {A B : Manifold.Collars.CollaredPiece 2} {s : Site A} {t : Site B}
    {x y : ClosedTerm O.labels True s}
    (c : Context O.labels True s t)
    {N : Morita.RightModule (O.interpretation.category t).underlying}

lemma VanishesAt.unary (h : VanishesAt N (O.interpretation.eval (c.fill x))) :
    VanishesAt N ((O.unary c).op.obj (O.interpretation.eval x)) :=
  h.like ⟨((O.unary c).app x).symm⟩

lemma ActsBijectively.draw {f : O.interpretation.homology x y}
    (h : BijectiveAction N ((O.unary c).op.mapCohomology f)) :
    ActsBijectively N (O.action.applyContext c (O.interpretation.arrow x y f)) := by
  change BijectiveAction N (O.action.act (x := x) (y := y) c f)
  apply (BijectiveAction.invert N ((O.unary c).app x).inverse_laws).left
  rw [(O.unary c).square]
  exact (BijectiveAction.invert N ((O.unary c).app y).inverse_laws).mul h

end

variable {m : ℕ}

abbrev throughObject (X : Labels) (i : Fin m) :
    ClosedTerm X True (CrossingBounds.site i).forgetWeights :=
  ClosedTerm.weightZero X Crossing.straight

def halfDegree (i : Fin m) : Degree :=
  if oddIndex i then Morita.BundledCategory.Crossing.smoothingShift else 0

structure CrossingSplit (O : OrdinaryTheory) (i : Fin m)
    (u : Arrow O.interpretation (CrossingBounds.site i).forgetWeights) where
  joint : ClosedTerm O.labels True (CrossingBounds.site i).forgetWeights
  alt : ClosedTerm O.labels True (CrossingBounds.site i).forgetWeights
  proj : Arrow O.interpretation (CrossingBounds.site i).forgetWeights
  incl : Arrow O.interpretation (CrossingBounds.site i).forgetWeights
  proj_route : proj.Route (inputLabel O.labels true i) joint
  incl_route : incl.Route joint (outputLabel O.labels true i)
  proj_grade : proj.grade (halfDegree i)
  incl_grade : incl.grade (halfDegree i)
  split : u = incl * proj
  long : oddIndex i = false → joint = throughObject O.labels i
  admissible : AdmissibleInput O (oddIndex i) (O.interpretation.eval joint)
  alternate_admissible : AdmissibleInput O (!oddIndex i) (O.interpretation.eval alt)

  test {A : Manifold.Collars.CollaredPiece 2} {s : Site A} (c : Context O.labels True (CrossingBounds.site i).forgetWeights s)
      {N : Morita.RightModule (O.interpretation.category s).underlying} (h : VanishesAt N (O.interpretation.eval (c.fill alt))) :
      ActsBijectively N (O.action.applyContext c proj) ∧ ActsBijectively N (O.action.applyContext c incl)

abbrev crossingObject (X : Labels) (i : Fin m) (b : Bool) :
    ClosedTerm X True (CrossingBounds.site i).forgetWeights := ClosedTerm.weightZero X
      (Crossing.resolution (some b))

lemma beforeT_eq (X : Labels) (i : Fin m) :
    inputLabel X true i = crossingObject X i (oddIndex i) := by
  let k (y : DecoratedTangle (CrossingBounds.site i).boundary) :
      ClosedTerm X True (CrossingBounds.site i).forgetWeights :=
    ClosedTerm.weightZero X y
  suffices (before i).all = Crossing.resolution (some (oddIndex i)) from
    congrArg k this
  rw [before, Crossing.regularCrossing_all]
  generalize_proofs h
  revert h
  unfold incomingResolution
  cases oddIndex i <;> intro <;> rfl

lemma afterT_eq (X : Labels) (i : Fin m) :
    outputLabel X true i = crossingObject X i (!oddIndex i) := by
  let k (y : DecoratedTangle (CrossingBounds.site i).boundary) :
      ClosedTerm X True (CrossingBounds.site i).forgetWeights :=
    ClosedTerm.weightZero X y
  suffices (after i).all = Crossing.resolution (some (!oddIndex i)) from
    congrArg k this
  rw [after, Crossing.regularCrossing_all]
  generalize_proofs h
  revert h
  unfold outgoingResolution
  cases oddIndex i <;> intro <;> rfl

namespace AdmissibleCrossing

variable {i : Fin m} {u : Arrow O.interpretation (CrossingBounds.site i).forgetWeights}
  (h : AdmissibleCrossing O i u)
include h

lemma compare {b : Bool} (e : oddIndex i = b) (x : ClosedTerm O.labels True
      (CrossingBounds.site i).forgetWeights)
    (p : O.interpretation.homology (crossingObject O.labels i b) x) (q : O.interpretation.homology x
        (crossingObject O.labels i (!b)))
    (r : Morita.BundledCategory.Crossing.LeadingClass (crossingDegree i) (q ⋄ p)) :
    ∃ c : ℂ, c ≠ 0 ∧ u =
      (c • O.interpretation.arrow x (crossingObject O.labels i (!b)) q) * O.interpretation.arrow
        (crossingObject O.labels i b) x p := by
  have a := h.route
  rw [beforeT_eq, afterT_eq, e] at a
  obtain ⟨v, rfl⟩ := a.write
  obtain ⟨c, ev⟩ := r.spans h.grade
  have cn : c ≠ 0 := by
    rintro rfl
    rw [zero_smul] at ev
    exact h.ne ev
  refine ⟨c, cn, ?_⟩
  change v = _ at ev
  rw [ev, Interpretation.arrow_smul, Interpretation.arrow_mul, Arrow.smul_left]

variable {x : ClosedTerm O.labels True (CrossingBounds.site i).forgetWeights}
    (w : CrossingTriangle O (O.interpretation.eval x))
include w

lemma forward (e : oddIndex i = false) : Nonempty (CrossingSplit O i u) := by
  obtain ⟨c, n, r⟩ := h.compare e (throughObject O.labels i) w.a w.i (by
    simp only [crossingDegree, e, Bool.false_eq_true, ↓reduceIte]
    exact w.leadingClassF)
  refine ⟨{
    joint := throughObject O.labels i
    alt := x
    proj := O.interpretation.arrow (crossingObject O.labels i false) (throughObject O.labels i) w.a
    incl := c • O.interpretation.arrow (throughObject O.labels i) (crossingObject O.labels i true) w.i
    proj_route := by rw [beforeT_eq,e]; exact O.interpretation.route_arrow ..
    incl_route := by rw [afterT_eq,e]; exact (O.interpretation.route_arrow ..).smul c
    proj_grade := by rw [halfDegree,e]; exact w.gr_a
    incl_grade := by rw [halfDegree,e]; exact Arrow.grade_smul _ w.gr_i
    split := r
    long := fun _ => rfl
    admissible := by rw [e]; exact AdmissibleInput.through O
    alternate_admissible := by rw [e]; exact AdmissibleInput.crossingTriangle w
    test K N d := ?_
  }⟩
  obtain ⟨f, g⟩ := BijectiveAction.forward w (O.unary K).op (d.unary K)
  rw [ContextAction.applyContext_smul]
  exact ⟨ActsBijectively.draw K f, (ActsBijectively.draw K g).smul n⟩

lemma reverse (e : oddIndex i = true) : Nonempty (CrossingSplit O i u) := by
  obtain ⟨c, n, r⟩ := h.compare e x w.j w.k (by
    rw [crossingDegree, e]
    exact w.leadingClassG)
  refine ⟨{
    joint := x
    alt := throughObject O.labels i
    proj := O.interpretation.arrow (crossingObject O.labels i true) x w.j
    incl := c • O.interpretation.arrow x (crossingObject O.labels i false) w.k
    proj_route := by rw [beforeT_eq,e]; exact O.interpretation.route_arrow ..
    incl_route := by rw [afterT_eq,e]; exact (O.interpretation.route_arrow ..).smul c
    proj_grade := by rw [halfDegree,e]; exact w.gr_j
    incl_grade := by rw [halfDegree,e]; exact Arrow.grade_smul _ w.gr_k
    split := r
    long := by rw [e]; simp
    admissible := by rw [e]; exact AdmissibleInput.crossingTriangle w
    alternate_admissible := by rw [e]; exact AdmissibleInput.through O
    test K N d := ?_
  }⟩
  obtain ⟨f, g⟩ := BijectiveAction.reverse w (O.unary K).op (d.unary K)
  rw [ContextAction.applyContext_smul]
  exact ⟨ActsBijectively.draw K f, (ActsBijectively.draw K g).smul n⟩

omit w in
theorem crossingSplit (orchard : O.CrossingTriangles) : Nonempty (CrossingSplit O i u) := by
  obtain ⟨j, ⟨c⟩⟩ := orchard.standardCrossing _ _ Crossing.minus_neg Crossing.plus_pos
  obtain ⟨y, ⟨q⟩⟩ := O.labelSurjective (CrossingBounds.site i).forgetWeights j
  let w := c.iso (.refl ..) (.refl ..) (.refl ..) q
  cases e : oddIndex i with
  | false => exact h.forward w e
  | true => exact h.reverse w e

end AdmissibleCrossing
end CrossingBounds

end

end OAI.Geometry.ExoticSphere

namespace OAI.Geometry.ExoticSphere

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option genInjectivity false

namespace CrossingBounds

open Manifold.Gluing Set Function Skein.PhasedTangle Skein.WeightedTangle
open OAI.Algebra.BigradedComplex OAI.CategoryTheory.BigradedDG
attribute [local irreducible] Morita.QuasiFunctor.mapCohomology Morita.QuasiFunctor.compose
  Morita.QuasiFunctor.tensor Morita.Bimodule.comp

variable {O : OrdinaryTheory}

section
variable {X : Labels} {C : Interpretation X}
    {A B : Manifold.Collars.CollaredPiece 2} {s : Site A} {t : Site B}
      {N : Morita.RightModule (C.category s).underlying}

structure FactorsAlong (N : Morita.RightModule (C.category s).underlying) (u : Arrow C s)
    (x y : ClosedTerm X True s) : Prop where
  route : u.Route x y
  actsBijectively : ActsBijectively N u

lemma FactorsAlong.mul {u v : Arrow C s} {x y z}
    (h : FactorsAlong N u y z) (k : FactorsAlong N v x y) : FactorsAlong N (u * v) x z :=
  ⟨h.route.mul k.route, h.actsBijectively.mul k.actsBijectively (h.route.join k.route)⟩

variable {g : Prop} {P : Topology.Prism} {p q : P} {W : FunctorialAction C}
    (D : Transport W g)

lemma FactorsAlong.run (v : ClosedPath X g (fun _ => s) p q) :
    FactorsAlong N (D.transportId v) v.lo v.hi :=
  ⟨D.route_transportId v, .run ..⟩

variable (m : MovingContext X g (fun _ => t) (fun _ => s) p q)

def evaluateFilling (x : ClosedTerm X True t) := D.transportId (m.fill (.const _ _ x))

lemma FactorsAlong.outsideSlots (x : ClosedTerm X True t) :
    FactorsAlong N (evaluateFilling D m x) (Context.fill m.lo x) (Context.fill m.hi x) :=
  .run D (m.fill (.const _ _ x))

lemma outsideSlots_draw {x y} {u : Arrow C t} (h : u.Route x y) :
    evaluateFilling D m y * W.applyContext m.lo u = W.applyContext m.hi u *
      evaluateFilling D m x := by
  rw [← h.1, ← h.2]
  exact D.transportId_movingContext m u

lemma carry_eq {x y} {u : Arrow C t} (h : u.Route x y) :
    D.carry m u = W.applyContext m.hi u * evaluateFilling D m x := by
  rw [← h.1]
  exact D.carry_eq' m u

end

section
variable {X : Labels} {C : Interpretation X}
    {K : Bool → Manifold.Collars.CollaredPiece 2} {A : Manifold.Collars.CollaredPiece 2}
      {s : Site A}
    {t : ∀ i, Site (K i)}
    (W : FunctorialAction C) (a : Term X True t s)

lemma drill_high (x : ClosedTerm X True (t false)) (y : ClosedTerm X True (t true)) :
    a.partialSubstitution (both x y) true = a.high x :=
  (a.test_partialSubstitution (both x y) true _ (a.partialSubstitution_placements ..)
      (a.fill_high x y)).symm

lemma drill_low (x : ClosedTerm X True (t false)) (y : ClosedTerm X True (t true)) :
    a.partialSubstitution (both x y) false = a.low y :=
  (a.test_partialSubstitution (both x y) false _ (a.partialSubstitution_placements ..)
      (a.fill_low x y)).symm

lemma interchange {x x' y y'}
    {u : Arrow C (t false)} {v : Arrow C (t true)} {d e : Degree}
    (uR : u.Route x x') (vR : v.Route y y')
    (gu : u.grade d) (gv : v.grade e) (zero : d = 0 ∨ e = 0) :
    W.applyContext (a.high x') v * W.applyContext (a.low y) u =
      W.applyContext (a.low y') u * W.applyContext (a.high x) v := by
  have h := W.swap a (both x y) (both x' y') (i := true) (j := false) (by decide)
    (by rintro (_|_) <;> simp) v u vR.1 vR.2 uR.1 uR.2 gv gu
  have k : koszulSign e d = 1 := by
    rcases zero with h | h <;> simp [h, koszulSign]
  rwa [drill_high, drill_low, drill_low, drill_high, k, Arrow.one_action] at h

end

variable {M : AnnularWords.Models} {m : ℕ} [EvenSize m]
  {i : Fin m} {u : Arrow O.interpretation (CrossingBounds.site i).forgetWeights}
    (p : CrossingSplit O i u)

namespace Station
variable (s : Station M i)

def resolvedObject := Context.fill (s.air O.labels true).lo p.joint

def projection := O.action.applyContext (s.air O.labels true).lo p.proj

def inclusion := O.transport.carry (s.air O.labels true) p.incl

lemma projection_route : (s.projection p).Route (s.source O.labels true) (s.resolvedObject p) :=
  p.proj_route.applyContext _ _

lemma projection_grade : (s.projection p).grade (halfDegree i) :=
  O.action.grade_applyContext _ p.proj_grade

lemma inclusion_route : (s.inclusion p).Route (s.resolvedObject p) (s.target O.labels true) :=
  p.incl_route.carry _ _

lemma periodOffset_split : s.pushCrossing true O.transport u = s.inclusion p * s.projection p :=
  (congrArg (s.pushCrossing true O.transport) p.split).trans
    (O.transport.carry_mul _ _ _ (p.incl_route.join p.proj_route))

end Station

variable {v : Arrow O.interpretation (CrossingBounds.site (successor i)).forgetWeights}
  (q : CrossingSplit O (successor i) v)
  {N : Morita.RightModule (ambientCategory O M m).underlying}

def VanishesOnLowerObjects (O : OrdinaryTheory) (N : Morita.RightModule
      (ambientCategory O M m).underlying) :
    Prop :=
  ∀ (i : Fin m) (x : ambientCategory O M m), FactorsThroughFewer O i x → VanishesAt N x

namespace Transition
variable {s : Station M i} {r : Station M (successor i)} (a : Transition s r)

local notation "A" => a.pair O.labels true

local notation "B" => inputLabel O.labels true (successor i)
local notation "C" => outputLabel O.labels true i

/-- Consecutive segment, from knot to knot. -/
def transitionMap :=
  r.projection q * (a.span true O.transport * s.inclusion p)

def inward :=
  evaluateFilling O.transport (a.left O.labels true) p.joint * evaluateFilling O.transport
    (s.air O.labels true) p.joint

def outward := evaluateFilling O.transport (a.right O.labels true) q.joint

lemma inward_factorsAlong :
    FactorsAlong N (a.inward p) (s.resolvedObject p) ((A).binaryFunctor p.joint B) := by
  have h := FactorsAlong.outsideSlots (N := N) O.transport (a.left O.labels true) p.joint
  rw [a.left_lo, a.left_hi, Term.fill_low] at h
  exact h.mul (FactorsAlong.outsideSlots O.transport (s.air O.labels true) p.joint)

lemma outward_factorsAlong :
    FactorsAlong N (a.outward q) ((A).binaryFunctor C q.joint) (r.resolvedObject q) := by
  have h := FactorsAlong.outsideSlots (N := N) O.transport (a.right O.labels true) q.joint
  rw [a.right_lo, a.right_hi, Term.fill_high] at h
  exact h

lemma inward_eq :
    O.transport.transportId (a.leftTrail O.labels true) * s.inclusion p =
      O.action.applyContext ((A).low B) p.incl * a.inward p := by
  have h := outsideSlots_draw O.transport (a.left O.labels true) p.incl_route
  rw [a.left_lo, a.left_hi] at h
  change evaluateFilling O.transport (a.left O.labels true) C * O.transport.carry
    (s.air O.labels true) p.incl = _
  rw [carry_eq _ _ p.incl_route, ← mul_assoc, h, mul_assoc]; rfl

lemma outward_eq :
    r.projection q * O.transport.transportId (a.rightTrail O.labels true) =
      a.outward q * O.action.applyContext ((A).high C) q.proj := by
  have h := outsideSlots_draw O.transport (a.right O.labels true) q.proj_route
  rw [a.right_lo, a.right_hi] at h
  exact h.symm

lemma transitionMap_eq :
    a.transitionMap p q =
      a.outward q *
      (O.action.applyContext ((A).low q.joint) p.incl * O.action.applyContext
          ((A).high p.joint) q.proj)
      * a.inward p := by
  have z : halfDegree i = 0 ∨ halfDegree (successor i) = 0 := by
    rw [halfDegree, halfDegree, oddIndex_successorIndex]; cases oddIndex i <;> simp
  have h := interchange O.action A p.incl_route q.proj_route p.incl_grade q.proj_grade z
  rw [transitionMap, span, mul_assoc, a.inward_eq, ← mul_assoc, a.outward_eq, ← h]
  simp only [mul_assoc]

def ReducesBoth (O : OrdinaryTheory) (N : Morita.RightModule (ambientCategory O M m).underlying)
    (a : Transition s r) :=
  ∀ b (x : ClosedTerm O.labels True (CrossingBounds.site i).forgetWeights)
      (y : ClosedTerm O.labels True (CrossingBounds.site (successor i)).forgetWeights),
    AdmissibleInput O b (O.interpretation.eval x) → AdmissibleInput O b (O.interpretation.eval y) →
    VanishesAt N (O.interpretation.eval (((a.pair O.labels true)).binaryFunctor x y))

lemma transitionMap_factorsAlong (d : a.ReducesBoth O N) :
    FactorsAlong N (a.transitionMap p q) (s.resolvedObject p) (r.resolvedObject q) := by
  have l : FactorsAlong N (O.action.applyContext ((A).low q.joint) p.incl)
      ((A).binaryFunctor p.joint q.joint) ((A).binaryFunctor C q.joint) := by
    constructor
    · rw [← Term.fill_low, ← Term.fill_low]
      exact p.incl_route.applyContext _ _
    refine (p.test ((A).low q.joint) ?_).2
    rw [Term.fill_low]
    exact d _ _ _ (by rw [oddIndex_successorIndex]; exact p.alternate_admissible) q.admissible
  have r' : FactorsAlong N (O.action.applyContext ((A).high p.joint) q.proj)
      ((A).binaryFunctor p.joint B) ((A).binaryFunctor p.joint q.joint) := by
    constructor
    · rw [← Term.fill_high, ← Term.fill_high]
      exact q.proj_route.applyContext _ _
    refine (q.test ((A).high p.joint) ?_).1
    rw [Term.fill_high]
    exact d _ _ _ p.admissible
      (by simpa only [oddIndex_successorIndex, Bool.not_not] using q.alternate_admissible)
  rw [a.transitionMap_eq]
  exact ((a.outward_factorsAlong q).mul (l.mul r')).mul (a.inward_factorsAlong p)

end Transition

lemma MixedReductionBounds.silts {t : CrossingCircuit M m} (h : MixedReductionBounds O t)
    (d : VanishesOnLowerObjects O N) (i : Fin m) :
    (t.transition i).ReducesBoth O N := by
  intro b x y p q
  exact (d _ _ (h i b p q)).like ⟨(O.binary ((t.transition i).pair O.labels true)).app x y⟩

end CrossingBounds

end

end OAI.Geometry.ExoticSphere
