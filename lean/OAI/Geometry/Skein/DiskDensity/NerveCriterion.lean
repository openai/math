import OAI.CategoryTheory.DG.NerveCocone
import OAI.Geometry.Skein.DiskDensity.KanExtension

/-!
A weak equivalence on nerves of factorization categories implies surjectivity on markings.
-/

/-! ## Tests for disk density -/

namespace OAI.Geometry.Skein.DiskDensity

noncomputable section

set_option backward.isDefEq.respectTransparency false

open _root_.CategoryTheory Category OAI.CategoryTheory.DG
open EnhancedSewing PhasedTangle Cylinder SpatialAlgebra

variable {D I : Type}

open _root_.CategoryTheory.Functor

variable {h : PhaseMode} {Y : I → Manifold.Collars.OrientedManifold 2}

abbrev StageEnvelope (h : PhaseMode) := ActiveCat (Index (allSignatures h))

def diskInputs {n : ℕ} (c : Fin n → Background h diskCylinder) : StageEnvelope h :=
  ⟨Index.atCell (P := Topology.Prism.unit)
    ⟨n, fun i => ⟨diskCylinder, fun _ => c i, fun _ => trivial, .const (c i)⟩⟩⟩

abbrev origin (h : PhaseMode) : StageEnvelope h :=
  ⟨SpatialAlgebra.origin (allSignatures h)⟩

lemma origin_diskInputs :
    DiskDensity.origin h = diskInputs (fun i : Fin 0 => Fin.elim0 i) := by
  refine congrArg (fun c : Fin 0 → Color (allSignatures h) Topology.Prism.unit =>
    (⟨Index.atCell ⟨0, c⟩⟩ : StageEnvelope h)) ?_
  exact funext (fun i => Fin.elim0 i)

abbrev labelFunctor (b : StageEnvelope h) : Envelope h Y ⥤ Type :=
  contextProjection h Y ⋙ coyoneda.obj (.op b)

variable (d : D → I) (x : PointContext h Y) (b : StageEnvelope h)

abbrev observed : Topology.Prismᵒᵖ ⥤ Type :=
  sectionAt x ⋙ labelFunctor b

abbrev samples : KanIndex d x ⥤ Type :=
  KanIndex.sourceFunctor d x ⋙ labelFunctor b

abbrev assemble :
    samples d x b ⟶ KanIndex.project d x ⋙ observed x b :=
  whiskerRight (KanIndex.triangle d x) (labelFunctor b)

abbrev LiftedElements := (samples d x b).Elements

abbrev Elements := (observed x b).Elements

abbrev forgetLift : LiftedElements d x b ⥤ Elements x b :=
  mapElements (KanIndex.project d x) (assemble d x b)

def NerveEquivalence (h : PhaseMode) (Y : I → Manifold.Collars.OrientedManifold 2) (d : D → I) :
    Prop :=
  ∀ (x : PointContext h Y) {n : ℕ} (c : Fin n → Background h diskCylinder),
    (∀ i, DecoratedTangle (c i)) → WeakEq (nerveMap (forgetLift d x (diskInputs c)))

section
variable [SmallCategory I]

open SSet Simplicial Opposite MonoidalCategory OAI.AlgebraicTopology.SimplicialSet
variable {T : Type}

private theorem vert_cons (i : I) {f g : nerve I ⟶ nerve (Discrete T)}
    (h : SSet.Homotopy f g) :
    nerveEquiv (f.app (Opposite.op ⦋0⦌) (nerveEquiv.symm i)) =
      nerveEquiv (g.app (Opposite.op ⦋0⦌) (nerveEquiv.symm i)) := by
  rw [← h.h₀]
  conv_rhs => rw [← h.h₁]
  let x := nerveEquiv.symm i
  let e : (nerve I ⊗ Δ[1]).Edge (ι₀.app (Opposite.op ⦋0⦌) x) (ι₁.app (Opposite.op ⦋0⦌) x) :=
    SSet.Edge.mk ⟨(CategoryTheory.Functor.const _).obj i, stdSimplex.edge 1 0 1 (by decide)⟩
      (by refine Prod.ext rfl ?_; apply SSet.stdSimplex.ext; intro j; fin_cases j; rfl)
      (by refine Prod.ext rfl ?_; apply SSet.stdSimplex.ext; intro j; fin_cases j; rfl)
  exact Discrete.ext (Discrete.eq_of_hom (nerve.homEquiv (e.map h.h)))

private def vert_i (i : I) : HomotopyClasses (nerve I) (nerve (Discrete T)) → Discrete T :=
  Quot.lift (fun f => nerveEquiv (f.app (Opposite.op ⦋0⦌) (nerveEquiv.symm i)))
    (fun _ _ h => DiskDensity.vert_cons i h.some)

lemma spread {J : Type} [SmallCategory J] (u : J ⥤ I) (h : WeakEq (nerveMap u))
    (P : I → Prop) (hp : ∀ {i j}, (i ⟶ j) → (P i ↔ P j))
    (hi : ∀ j, P (u.obj j)) : ∀ i, P i := by
  let : Groupoid (Discrete Prop) := Groupoid.ofIsGroupoid
  let f : I ⥤ Discrete Prop :=
    { obj := fun i => .mk (P i)
      map := fun g => Discrete.eqToHom (propext (hp g)) }
  let g : I ⥤ Discrete Prop := (CategoryTheory.Functor.const _).obj (.mk True)
  have he : u ⋙ f = u ⋙ g := CategoryTheory.Functor.ext
    (fun j => Discrete.ext (propext (iff_true_intro (hi j))))
    (fun _ _ _ => Subsingleton.elim _ _)
  have e : (Quot.mk _ (nerveMap f) : HomotopyClasses _ _) = Quot.mk _ (nerveMap g) := by
    apply (h _ (Lifting.GroupoidNerve.kanComplex_nerve (Discrete Prop))).1
    change Quot.mk _ (nerveMap (u ⋙ f)) = Quot.mk _ (nerveMap (u ⋙ g))
    rw [he]
  intro i
  have : P i = True := congrArg Discrete.as (congrArg (DiskDensity.vert_i i) e)
  exact this.symm ▸ trivial

end

private lemma throw_comp {y z w : Envelope h Y} (f : y ⟶ z) (g : z ⟶ w) (m : Marks y) :
    mapMark (f ≫ g) m = mapMark g (mapMark f m) := by
  rw [mapMark, map_comp]
  rfl

private lemma throw_id {y : Envelope h Y} (m : Marks y) :
    mapMark (𝟙 y) m = m := by
  rw [mapMark, CategoryTheory.Functor.map_id]
  rfl

private def hasLift {z : Envelope h Y} (m : Marks z) : Prop :=
  ∃ (y : Envelope h (Y ∘ d)) (u : (mapEnvelope h Y d).obj y ⟶ z) (n : Marks y),
    y.underlying.base = pointBase ∧ Relation.EqvGen RetractionRelated (mapMark u n) m

private lemma retractionRelated_hasLift {z : Envelope h Y} {m m' : Marks z}
    (e : RetractionRelated m m') :
    hasLift d m ↔ hasLift d m' := by
  have k : Relation.EqvGen RetractionRelated m m' := .rel _ _ e
  constructor
  · rintro ⟨y, u, n, r, k'⟩
    exact ⟨y, u, n, r, .trans _ _ _ k' k⟩
  · rintro ⟨y, u, n, r, k'⟩
    exact ⟨y, u, n, r, .trans _ _ _ k' (.symm _ _ k)⟩

private abbrev terminalMap (p : Topology.Prismᵒᵖ) : p ⟶ pointBase :=
  (Topology.Prism.const Topology.Prism.unit p.unop.point).op

variable {x}

private abbrev label (k : Elements x (DiskDensity.origin h)) :
    Marks ((sectionAt x).obj k.1) :=
  assigned k.2.underlying

private lemma overDiagram {k l : Elements x (DiskDensity.origin h)} (f : k ⟶ l) :
    mapMark ((sectionAt x).map f.hom) (label k) = label l :=
  congrArg (fun g : (observed x (DiskDensity.origin h)).obj l.1 => assigned g.underlying) f.map_val

private abbrev evalAtPoint (k : Elements x (DiskDensity.origin h)) :
    Marks ((sectionAt x).obj pointBase) :=
  mapMark ((sectionAt x).map (terminalMap k.1)) (label k)

lemma retraction (w : PointContext h Y) {p : Topology.Prismᵒᵖ} (s : p ⟶ pointBase) :
    (sectionAt w).map (pointArrow p) ≫ (sectionAt w).map s = 𝟙 _ := by
  rw [← map_comp, ((pointArrow_unique (pointArrow p ≫ s)).symm.trans
        (pointArrow_unique (𝟙 pointBase))), CategoryTheory.Functor.map_id]

private lemma retractionRelated_evalAtPoint {k l : Elements x (DiskDensity.origin h)} (f : k ⟶ l) :
    RetractionRelated (evalAtPoint k) (evalAtPoint l) := by
  refine ⟨_, (sectionAt x).map (pointArrow k.1), (sectionAt x).map (terminalMap k.1),
    (sectionAt x).map (f.hom ≫ terminalMap l.1), label k, ?_, retraction .., retraction .., rfl, ?_⟩
  · change IsIso (𝟙 _)
    infer_instance
  · rw [map_comp, throw_comp, overDiagram]

private lemma hasLift_evalAtPoint (j : LiftedElements d x (DiskDensity.origin h)) :
    hasLift d (evalAtPoint ((forgetLift d x (DiskDensity.origin h)).obj j)) := by
  let r := terminalMap j.1.grade
  let k := j.1.cocartesianLift r
  let n : Marks j.1.edge := assigned j.2.underlying
  change hasLift d (mapMark ((sectionAt x).map k.leg.underlying.base) (mapMark j.1.structureMap n))
  rw [← throw_comp, ← k.law, throw_comp]
  exact ⟨_, (j.1.baseChange r).structureMap, mapMark k.leg n, rfl, .refl _⟩

private lemma at_vertex (x : PointContext h Y) (m : Marks ((sectionAt x).obj pointBase)) :
    ∃ k : Elements x (DiskDensity.origin h), evalAtPoint k = m := by
  refine ⟨.mk (obj := pointBase) ⟨ofObjects m, active_ofObjects _⟩, ?_⟩
  have : terminalMap pointBase = 𝟙 _ :=
    (pointArrow_unique _).symm.trans (pointArrow_unique (𝟙 pointBase))
  change mapMark ((sectionAt x).map (terminalMap pointBase)) (assigned (ofObjects m)) = m
  rw [this, CategoryTheory.Functor.map_id, throw_id, assigned_ofObjects]

variable {d}

theorem NerveEquivalence.surjectiveOnMarks (a : NerveEquivalence h Y d) :
    SurjectiveOnMarks h Y d := by
  intro y hy
  obtain ⟨x, rfl⟩ := vertex y hy
  have w : WeakEq (nerveMap (forgetLift d x (DiskDensity.origin h))) := by
    rw [origin_diskInputs]
    exact a x _ (fun i => Fin.elim0 i)
  intro m
  obtain ⟨k, rfl⟩ := at_vertex x m
  exact spread _ w (fun i => hasLift d (evalAtPoint i))
    (fun f => retractionRelated_hasLift d (retractionRelated_evalAtPoint f)) (hasLift_evalAtPoint d) k

end

end OAI.Geometry.Skein.DiskDensity
