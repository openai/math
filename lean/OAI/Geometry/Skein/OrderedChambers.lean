import OAI.Geometry.ExoticSphere.Excision.ChamberOverlap
import OAI.Geometry.Skein.SpatialAlgebra.PhasePair
import OAI.Geometry.Skein.VacuumPlacement.Operations

/-!
Finite enumerations realize placements as morphisms of ordered diagrams, compatibly with change of
action.
-/

namespace OAI.Geometry.Skein.VacuumPlacement

noncomputable section

set_option backward.isDefEq.respectTransparency false

open _root_.CategoryTheory Category Function Set
open EnhancedSewing SpatialAlgebra ExoticSphere.Holonomy PhasedTangle OAI.CategoryTheory.DG
open Placement

variable {X Y Z : ChamberFamily} {n m k : ℕ}
variable {x : Fin n → Manifold.Collars.CollaredPiece 2}
  {y : Fin m → Manifold.Collars.CollaredPiece 2} {z : Fin k → Manifold.Collars.CollaredPiece 2}

namespace Realization

variable (h : PhaseMode)

open SpatialAlgebra.Index

lemma project (x : Fin n → Manifold.Collars.CollaredPiece 2) (d : Fin m → Fin n) (hd : Function.Injective d)
    (i : Fin m) :
    expression h (of_inj (.ofFamily x) d hd) (d i) = Operation.var (pointRow h (.ofFamily (x ∘ d)))
      i := by
  apply outputOperation_eq
  · intro j; exact hd.eq_iff.symm
  · rfl
  · rintro t j g
    cases (show j = i from g)
    rfl

lemma imprint (x : Fin n → Manifold.Collars.CollaredPiece 2) (d : Fin m → Fin n)
    (hd : Function.Injective d) :
    operationMap h (of_inj (.ofFamily x) d hd) ≫ (context h x).pick d hd = 𝟙 (context h (x ∘ d)) :=
  Index.ext rfl (fun i =>
    (Operation.var_sub (d i) _ (gap h (of_inj (.ofFamily x) d hd))).trans (project h x d hd i))

lemma operationMap_id (x : Fin n → Manifold.Collars.CollaredPiece 2) :
    operationMap h (.id _) = 𝟙 (context h x) :=
  Index.ext rfl (project h x _ injective_id)

lemma operationMap_seq (p : Placement (.ofFamily x) (.ofFamily y))
    (q : Placement (.ofFamily y) (.ofFamily z)) :
    operationMap h (p.seq q) = operationMap h p ≫ operationMap h q :=
  Index.ext rfl (expression_seq h p q)

lemma wire_operationMap (p : Placement (.ofFamily x) (.ofFamily y)) (i : Fin n) :
    slotMap (operationMap h p) i = some (p.route i) :=
  (routes ..).mpr ((used_expression h p i _).mpr rfl)

end Realization

open Realization
variable {h : PhaseMode}

structure Enumeration (X : ChamberFamily) where
  n : ℕ
  chambers : Fin n → Manifold.Collars.CollaredPiece 2
  toOrdered : Placement X (.ofFamily chambers)
  fromOrdered : Placement (.ofFamily chambers) X
  fromOrdered_toOrdered : fromOrdered.seq toOrdered = .id _
  toOrdered_fromOrdered : toOrdered.seq fromOrdered = .id _

namespace Enumeration

instance (X : ChamberFamily) : Nonempty (Enumeration X) := by
  obtain ⟨_, _, _, _, e, f⟩ := has_list X
  exact ⟨_, _, _, _, e, f⟩

def chosen (X : ChamberFamily) : Enumeration X := Classical.ofNonempty

abbrev index (h : PhaseMode) (R : Enumeration X) := context h R.chambers

def orderedPlacement (R : Enumeration X) (S : Enumeration Y) (p : Placement X Y) :
    Placement (.ofFamily R.chambers) (.ofFamily S.chambers) :=
  R.fromOrdered.seq (p.seq S.toOrdered)

abbrev line (h : PhaseMode) (R : Enumeration X) (S : Enumeration Y) (p : Placement X Y) :
    index h R ⟶ index h S :=
  operationMap h (orderedPlacement R S p)

lemma duty (h : PhaseMode) (R : Enumeration X) (S : Enumeration Y) (p : Placement X Y) :
    Active (Enumeration.line h R S p) := active h (orderedPlacement R S p)

lemma covers (h : PhaseMode) (R : Enumeration X) (S : Enumeration Y) {p : Placement X Y}
    (c : p.Surjective) :
    Covers (Enumeration.line h R S p) Topology.Prism.unit.point :=
  Realization.covers h ((surjective_of_left R.toOrdered_fromOrdered).seq
      (c.seq (surjective_of_left S.fromOrdered_toOrdered)))

lemma wire_line (h : PhaseMode) (R : Enumeration X) (S : Enumeration Y) (p : Placement X Y)
    (i : Fin R.n) :
    slotMap (Enumeration.line h R S p) i =
      some (S.toOrdered.route (p.route (R.fromOrdered.route i))) :=
  wire_operationMap ..

lemma left (R : Enumeration X) (i : X.ι) :
    R.fromOrdered.route (R.toOrdered.route i) = i :=
  congrArg (·.route i) R.toOrdered_fromOrdered

lemma right (R : Enumeration X) (i : Fin R.n) :
    R.toOrdered.route (R.fromOrdered.route i) = i :=
  congrArg (·.route i) R.fromOrdered_toOrdered

lemma line_id (h : PhaseMode) (R : Enumeration X) : Enumeration.line h R R (.id X) = 𝟙 _ :=
  (congrArg (operationMap h) R.fromOrdered_toOrdered).trans (operationMap_id ..)

lemma line_seq (h : PhaseMode) (R : Enumeration X) (S : Enumeration Y) (T : Enumeration Z)
    (p : Placement X Y) (q : Placement Y Z) :
    Enumeration.line h R T (p.seq q) = Enumeration.line h R S p ≫ Enumeration.line h S T q := by
  unfold Enumeration.line
  rw [← operationMap_seq]
  exact congrArg
    (fun v => operationMap h (orderedPlacement R T (p.seq (v.seq q)))) S.toOrdered_fromOrdered.symm

/-- Projection cutting out indicated summand. -/
structure Projection (h : PhaseMode) (R : Enumeration X) (S : Enumeration Y)
    (i : Placement X Y) where
  proj : index h S ⟶ index h R
  projects : Projects proj
  section_proj : Enumeration.line h R S i ≫ proj = 𝟙 _
  shape (j : Fin S.n) : j ∈ live proj ↔ S.fromOrdered.route j ∈ range i.route

private theorem factors {J : Type*} [Category* J] [HasProjections J]
    {a b c : J} {p : a ⟶ b} (hp : Projects p) {f : a ⟶ c}
    (e : live f = live p) :
    ∃ g, f = p ≫ g := by
  obtain ⟨_, q, g, hq, hg, rfl⟩ := HasProjections.factor f
  rw [hg.live_comp] at e
  obtain ⟨rfl, k⟩ := HasProjections.proj_unique hq hp e
  exact ⟨g, by rw [← k]; simp⟩

variable {X' Y' : ChamberFamily} {R : Enumeration X} {S : Enumeration Y} {R' : Enumeration X'}
  {S' : Enumeration Y'}

theorem Projection.natural {i : Placement X Y} {i' : Placement X' Y'}
    (l : Projection h R S i) (l' : Projection h R' S' i')
    (p : Placement X X') (q : Placement Y Y') (e : i.seq q = p.seq i')
    (r : ∀ j, q.route j ∈ range i'.route ↔ j ∈ range i.route) :
    Enumeration.line h S S' q ≫ l'.proj = l.proj ≫ Enumeration.line h R R' p := by
  have u : live (Enumeration.line h S S' q ≫ l'.proj) = live l.proj := by
    ext j
    rw [mem_live_comp (wire_line ..), l'.shape, left, r, l.shape]
  obtain ⟨g, hg⟩ := factors l.projects u
  have eq := congrArg (Enumeration.line h R S i ≫ ·) hg
  rw [← Category.assoc, ← line_seq, e, line_seq h R R',
    Category.assoc, l'.section_proj, Category.comp_id,
    ← Category.assoc, l.section_proj, Category.id_comp] at eq
  rwa [eq]

structure SumEnumeration (h : PhaseMode) (R : Enumeration X) (S : Enumeration Y) where
  table : Enumeration (X.pair Y)
  leftProjection : Projection h R table (.inl X Y)
  rightProjection : Projection h S table (.inr X Y)

theorem SumEnumeration.cuts (g : SumEnumeration h R S) :
    Cuts g.leftProjection.proj g.rightProjection.proj :=
  ⟨g.leftProjection.projects, g.rightProjection.projects, by
    ext i
    rw [g.rightProjection.shape, mem_compl_iff, g.leftProjection.shape]
    cases g.table.fromOrdered.route i with
    | inl j => exact iff_of_false (by rintro ⟨_,⟨⟩⟩) (not_not.mpr ⟨j,rfl⟩)
    | inr j => exact iff_of_true ⟨j,rfl⟩ (by rintro ⟨_,⟨⟩⟩)⟩

theorem SumEnumeration.left_proj (g : SumEnumeration h R S) (g' : SumEnumeration h R' S')
    (p : Placement X X') (q : Placement Y Y') :
    Enumeration.line h g.table g'.table (p.pair q) ≫ g'.leftProjection.proj =
      g.leftProjection.proj ≫ Enumeration.line h R R' p :=
  Projection.natural _ _ _ _ rfl (by
    rintro (i|i)
    · exact iff_of_true ⟨_, rfl⟩ ⟨_, rfl⟩
    · exact iff_of_false (by rintro ⟨_,⟨⟩⟩) (by rintro ⟨_,⟨⟩⟩))

theorem SumEnumeration.right_proj (g : SumEnumeration h R S) (g' : SumEnumeration h R' S')
    (p : Placement X X') (q : Placement Y Y') :
    Enumeration.line h g.table g'.table (p.pair q) ≫ g'.rightProjection.proj =
      g.rightProjection.proj ≫ Enumeration.line h S S' q :=
  Projection.natural _ _ _ _ rfl (by
    rintro (i|i)
    · exact iff_of_false (by rintro ⟨_, ⟨⟩⟩) (by rintro ⟨_, ⟨⟩⟩)
    · exact iff_of_true ⟨_, rfl⟩ ⟨_, rfl⟩)

private theorem shape_of (R : Enumeration X) (S : Enumeration Y) (i : Placement X Y) (j : Fin S.n) :
    j ∈ range (orderedPlacement R S i).route ↔ S.fromOrdered.route j ∈ range i.route := by
  constructor
  · rintro ⟨k, rfl⟩
    exact ⟨R.fromOrdered.route k, (left S _).symm⟩
  · rintro ⟨k, e⟩
    refine ⟨R.toOrdered.route k, ?_⟩
    change S.toOrdered.route (i.route (R.fromOrdered.route (R.toOrdered.route k))) = j
    rw [left, e, right]

private theorem getProjection (h : PhaseMode) (S : Enumeration Y) (i : Placement X Y)
    (d : Fin n → Fin S.n) (sd : StrictMono d)
    {p : Placement X (.ofFamily (S.chambers ∘ d))} {q : Placement (.ofFamily (S.chambers ∘ d)) X}
    {qp : q.seq p = .id _} {pq : p.seq q = .id _}
    (e : i.seq S.toOrdered = p.seq (of_inj (.ofFamily S.chambers) d sd.injective)) :
    Nonempty (Projection h (Enumeration.mk _ _ p q qp pq) S i) := by
  let R := Enumeration.mk _ _ p q qp pq
  have k : orderedPlacement R S i = of_inj (.ofFamily S.chambers) d sd.injective := by
    unfold orderedPlacement
    rw [e]
    exact congrArg (fun a => a.seq (of_inj (.ofFamily S.chambers) d sd.injective)) qp
  refine ⟨Index.pick (index h S) d sd.injective, Index.projects_pick (index h S) d sd, ?_,
      fun j => ?_⟩
  · unfold Enumeration.line
    rw [k]
    exact imprint ..
  rw [Index.hasField_pick, ← shape_of R, k]; rfl

private theorem getSumEnumeration (h : PhaseMode) (z : Fin (n+m) → Manifold.Collars.CollaredPiece 2)
    (e : z ∘ Fin.castAdd m = x) (f : z ∘ Fin.natAdd n = y)
    {p : Placement X (.ofFamily x)} {q : Placement (.ofFamily x) X}
    {r : Placement Y (.ofFamily y)} {s : Placement (.ofFamily y) Y}
    (qp : q.seq p = .id _) (pq : p.seq q = .id _)
    (sr : s.seq r = .id _) (rs : r.seq s = .id _) :
    Nonempty (SumEnumeration h (Enumeration.mk _ _ p q qp pq) (Enumeration.mk _ _ r s sr rs)) := by
  subst x y
  let l := of_inj (.ofFamily z) (Fin.castAdd m) (Fin.strictMono_castAdd m).injective
  let u := of_inj (.ofFamily z) (Fin.natAdd n) (Fin.strictMono_natAdd n).injective
  let a := join (p.seq l) (r.seq u) (disjoint_left.mpr (by
    rintro _ ⟨x, rfl⟩ ⟨y, e⟩
    have g : Fin.natAdd n (r.route y.1) = Fin.castAdd m (p.route x.1) :=
      congrArg Sigma.fst e
    have : n + (r.route y.1).val = (p.route x.1).val := congrArg Fin.val g
    have := (p.route x.1).isLt
    omega))
  let w : ∀ i, Component (z i) (X.pair Y) :=
    Fin.addCases (q.seq (.inl X Y)).component (s.seq (.inr X Y)).component
  let b : Placement (.ofFamily z) (X.pair Y) := ⟨w, LeftInverse.injective (g := a.pt) (by
    rintro ⟨i, d⟩
    dsimp only [w]
    cases i using Fin.addCases with
    | left i =>
      rw [Fin.addCases_left]
      exact congrArg (fun t => (t.seq l).pt ⟨i, d⟩) qp
    | right i =>
      rw [Fin.addCases_right]
      exact congrArg (fun t => (t.seq u).pt ⟨i, d⟩) sr)⟩
  have lb : l.seq b = q.seq (.inl X Y) := Placement.ext (fun i =>
    show w (Fin.castAdd m i) = _ from Fin.addCases_left i)
  have ub : u.seq b = s.seq (.inr X Y) := Placement.ext (fun i =>
    show w (Fin.natAdd n i) = _ from Fin.addCases_right i)
  have ab : a.seq b = .id _ := by
    apply Placement.ext
    rintro (i|i)
    · change (p.seq (l.seq b)).component i = _
      rw [lb]
      exact congrArg (fun t => (t.seq (.inl X Y)).component i) pq
    · change (r.seq (u.seq b)).component i = _
      rw [ub]
      exact congrArg (fun t => (t.seq (.inr X Y)).component i) rs
  have ba : b.seq a = .id _ := by
    apply Placement.ext
    intro i
    cases i using Fin.addCases with
    | left i =>
      change ((l.seq b).seq a).component i = _
      rw [lb]
      exact congrArg (fun t => (t.seq l).component i) qp
    | right i =>
      change ((u.seq b).seq a).component i = _
      rw [ub]
      exact congrArg (fun t => (t.seq u).component i) sr
  let T := Enumeration.mk _ _ a b ba ab
  exact ⟨T,
    (getProjection h T (.inl X Y) _ (Fin.strictMono_castAdd m) rfl).some,
    (getProjection h T (.inr X Y) _ (Fin.strictMono_natAdd n) rfl).some⟩

instance (h : PhaseMode) (R : Enumeration X) (S : Enumeration Y) :
    Nonempty (SumEnumeration h R S) :=
  getSumEnumeration h (Fin.addCases R.chambers S.chambers)
    (by ext i; simp) (by ext i; simp)
    R.fromOrdered_toOrdered R.toOrdered_fromOrdered S.fromOrdered_toOrdered S.toOrdered_fromOrdered

def sumEnumeration (h : PhaseMode) (R : Enumeration X) (S : Enumeration Y) : SumEnumeration h R S :=
  Classical.ofNonempty

def singleton (M : Manifold.Collars.CollaredPiece 2) : Enumeration (.one M) :=
  ⟨1, fun _ => M, Placement.inclusion (.ofFamily (fun _ : Fin 1 => M)) (0 : Fin 1),
    of_inj (.one M) (fun _ : Fin 1 => ()) (injective_of_subsingleton _),
    Placement.ext (fun i => by cases (show i = (0 : Fin 1) from Subsingleton.elim _ _); rfl), rfl⟩

lemma line_singleton (h : PhaseMode) (M N : Manifold.Collars.CollaredPiece 2)
    (p : Manifold.Collars.OrientedEmbedding M.inside N.inside) :
    Enumeration.line h (Enumeration.singleton M) (Enumeration.singleton N) (.one M N p) =
      (vertexUnary (unaryExpression h M N p)).toArrow := by
  refine Index.ext rfl ?_
  intro j
  have : j = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
  subst j
  let v := vertexUnary (unaryExpression h M N p)
  change expression h (orderedPlacement (Enumeration.singleton M) (Enumeration.singleton N)
      (.one M N p)) (0 : Fin 1) =
    v.atInput (pointRow h (.ofFamily (Enumeration.singleton M).chambers)) (0 : Fin 1)
  refine outputOperation_eq _ _ _ (fun i => iff_of_true ?_ rfl) ?_ ?_
  · cases (Subsingleton.elim (α := Fin 1) i 0); exact Unary.mem_atInput ..
  · exact ObjectFamily.ext fun _ => congrArg decoratedTangle (emptyInsertions.unary_empty h M N p)
  · intro t i
    cases (Subsingleton.elim (α := Fin 1) i 0)
    have e :=
      Unary.leg_atInput (u := pointRow h (.ofFamily (Enumeration.singleton M).chambers))
        (0 : Fin 1) v t
    intro _
    exact congrArg (Component.mk (M := M) (Y := .ofFamily (Enumeration.singleton N).chambers)
        (0 : Fin 1)) (congrArg Leg.embedding e.symm)

end Enumeration

end

end OAI.Geometry.Skein.VacuumPlacement

namespace OAI.Geometry.Skein.VacuumPlacement.ChangeOfAction

noncomputable section

set_option backward.isDefEq.respectTransparency false

open _root_.CategoryTheory Category MonoidalCategory
open EnhancedSewing SpatialAlgebra ExoticSphere.Holonomy PhasedTangle OAI.CategoryTheory.DG
open Enumeration

attribute [local instance] DGCat.relativeDK

variable {X Y Z : ChamberFamily} {h : PhaseMode} (F : GlobalDiagram h)

abbrev orderedCategory (R : Enumeration X) : DGCat := (labelledDiagram F).obj (index h R)

def realize (R : Enumeration X) (S : Enumeration Y) (p : Placement X Y) :
    orderedCategory F R ⟶ orderedCategory F S :=
  (labelledDiagram F).map (duty h R S p)

private lemma relate {x y : Index (allSignatures h)} {f g : x ⟶ y} (e : f = g)
    (hf : Active f) (hg : Active g) :
    (labelledDiagram F).map hf = (labelledDiagram F).map hg :=
  by cases e; rfl

lemma realize_id (R : Enumeration X) : ChangeOfAction.realize F R R (.id _) = 𝟙 _ :=
  (relate F (line_id h R) _ _).trans ((labelledDiagram F).map_id _)

lemma realize_seq (R : Enumeration X) (S : Enumeration Y) (T : Enumeration Z) (p : Placement X Y)
    (q : Placement Y Z) :
    ChangeOfAction.realize F R S p ≫ ChangeOfAction.realize F S T q = ChangeOfAction.realize F R T
      (p.seq q) :=
  ((labelledDiagram F).map_comp _ _).symm.trans (relate F (line_seq h R S T p q).symm _ _)

def reindexIso (R S : Enumeration X) : orderedCategory F R ≅ orderedCategory F S where
  hom := ChangeOfAction.realize F R S (.id X)
  inv := ChangeOfAction.realize F S R (.id X)
  hom_inv_id := (realize_seq ..).trans (realize_id ..)
  inv_hom_id := (realize_seq ..).trans (realize_id ..)

lemma reindexIso_nat (R R' : Enumeration X) (S S' : Enumeration Y) (p : Placement X Y) :
    ChangeOfAction.realize F R S p ≫ (reindexIso F S S').hom =
      (reindexIso F R R').hom ≫ ChangeOfAction.realize F R' S' p :=
  (realize_seq ..).trans (realize_seq F R R' S' (.id X) p).symm

lemma dk_realize (s : IsLocal F) (k : CoverGeneratedLocal F) (R : Enumeration X) (S : Enumeration Y)
    (p : Placement X Y) (c : p.Surjective) : DGCat.DKEquivalence (ChangeOfAction.realize F R S p) :=
  k.labelledDiagram s _ (covers h R S c)

def restrict (T : Enumeration (X.pair Y)) (R : Enumeration X) (S : Enumeration Y) :
    orderedCategory F T ⟶ orderedCategory F R ⊗ orderedCategory F S :=
  (reindexIso F T (sumEnumeration h R S).table).hom ≫ (labelledDiagram F).split
    (sumEnumeration h R S).cuts

lemma dk_restrict (s : IsLocal F) (T : Enumeration (X.pair Y)) (R : Enumeration X)
    (S : Enumeration Y) :
    DGCat.DKEquivalence (restrict F T R S) :=
  WeakEq.comp (WeakEq.iso _) (s.labelledDiagram.segal _)

lemma restrict_nat {X' Y' : ChamberFamily}
    (T : Enumeration (X.pair Y)) (R : Enumeration X) (S : Enumeration Y)
    (T' : Enumeration (X'.pair Y')) (R' : Enumeration X') (S' : Enumeration Y')
    (p : Placement X X') (q : Placement Y Y') :
    ChangeOfAction.realize F T T' (p.pair q) ≫ restrict F T' R' S' =
      restrict F T R S ≫ (ChangeOfAction.realize F R R' p ⊗ₘ ChangeOfAction.realize F S S' q) := by
  rw [restrict, restrict, ← assoc, reindexIso_nat F T (sumEnumeration h R S).table, assoc, assoc]
  exact congrArg (_ ≫ ·)
    ((labelledDiagram F).natural _ _ _ _ _ (SumEnumeration.left_proj ..) (SumEnumeration.right_proj ..))

variable (M N K : Manifold.Collars.CollaredPiece 2)

abbrev singletonCategory (M : Manifold.Collars.CollaredPiece 2) :=
  (phasedFiber F (nil h M)).toCategory

def compare : singletonCategory F M ≅ orderedCategory F (Enumeration.singleton M) :=
  asIso (enterPhasedFiber F _) ≪≫ asIso (toVertexFiber F _) ≪≫ asIso (enterFiber F _)

lemma compare_hom :
    (compare F M).hom =
      enterPhasedFiber F (nil h M) ≫ toVertexFiber F _ ≫ enterFiber F _ :=
  rfl

abbrev mapUnary (p : Manifold.Collars.OrientedEmbedding M.inside N.inside) :
    singletonCategory F M ⟶ singletonCategory F N :=
  SpatialAlgebra.phasedUnary F (emptyInsertions.one h M N p)

lemma compare_nat (p : Manifold.Collars.OrientedEmbedding M.inside N.inside) :
    mapUnary F M N p ≫ (compare F N).hom =
      (compare F M).hom ≫ ChangeOfAction.realize F (Enumeration.singleton M)
        (Enumeration.singleton N) (.one M N p) := by
  rw [mapUnary, compare_hom, compare_hom, phasedUnary_enter_assoc,
    push_enter_assoc, fiberUnary_enter, assoc, assoc]
  exact congrArg (fun f => _ ≫ _ ≫ _ ≫ f) (relate F (line_singleton h M N p).symm _ _)

def singleMap : singletonCategory F M ≅ orderedCategory F (chosen (.one M)) :=
  compare F M ≪≫ reindexIso F _ _

lemma singleMap_nat (p : Manifold.Collars.OrientedEmbedding M.inside N.inside) :
    mapUnary F M N p ≫ (singleMap F N).hom =
      (singleMap F M).hom ≫ ChangeOfAction.realize F _ _ (.one M N p) := by
  unfold singleMap
  rw [Iso.trans_hom, Iso.trans_hom, ← assoc, compare_nat, assoc, assoc,
    reindexIso_nat F (Enumeration.singleton M) (chosen _)]

lemma mapUnary_refl : mapUnary F M M (.refl _) = 𝟙 _ := by
  apply (cancel_mono (compare F M).hom).mp
  rw [compare_nat]
  change _ ≫ ChangeOfAction.realize F _ _ (.id _) = _
  rw [realize_id, comp_id, id_comp]

lemma mapUnary_then (p : Manifold.Collars.OrientedEmbedding M.inside N.inside)
    (q : Manifold.Collars.OrientedEmbedding N.inside K.inside) :
    mapUnary F M N p ≫ mapUnary F N K q = mapUnary F M K (p.comp q) := by
  apply (cancel_mono (compare F K).hom).mp
  rw [assoc, compare_nat, ← assoc, compare_nat, compare_nat, assoc, realize_seq]
  rfl

end

end OAI.Geometry.Skein.VacuumPlacement.ChangeOfAction

namespace OAI.Geometry.Skein.SpatialAlgebra.PhasePair

noncomputable section

set_option backward.isDefEq.respectTransparency false

open _root_.CategoryTheory OAI.CategoryTheory.DG VacuumPlacement
  OAI.CategoryTheory.BigradedDG.Morita.DerivedBasis VacuumPlacement.Enumeration VacuumPlacement.ChangeOfAction EnhancedSewing

def disjointPlacements (S : PhasePair) (h : PhaseMode) :
    ExoticSphere.Excision.ChamberOverlap.ChamberDiagram where
  body := singletonCategory (S.globalDiagram h)
  placementMap := mapUnary (S.globalDiagram h)
  refl := mapUnary_refl _
  comp := mapUnary_then _

def ability (S : PhasePair) (k : S.Covered) (h : PhaseMode) :
    (S.disjointPlacements h).MonoidalExtension where
  category X := orderedCategory (S.globalDiagram h) (chosen X)
  move := realize (S.globalDiagram h) _ _
  seq := realize_seq _ _ _ _
  cover p c := (dk_realize _ (S.isLocal h) (k h) _ _ p c).morita
  unaryComparison M := (singleMap (S.globalDiagram h) M).hom
  unaryComparison_we _ := (DGCat.dk_iso _).morita
  unaryComparison_nat := singleMap_nat _
  breakUp _ _ := restrict _ _ _ _
  break_we _ _ := (dk_restrict _ (S.isLocal h) _ _ _).morita
  break_nat := restrict_nat _ _ _ _ _ _ _

end

end OAI.Geometry.Skein.SpatialAlgebra.PhasePair
