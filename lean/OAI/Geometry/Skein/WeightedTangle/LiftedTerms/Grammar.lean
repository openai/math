import OAI.Geometry.Skein.WeightedTangle.DecoratedOperations

/-!
Enhanced boundary data and operations form a grammar with a forgetful map to ordinary operations.
Marked inputs can be restricted and reinserted.
-/

namespace OAI.Geometry.Skein.WeightedTangle.LiftedTerms

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option genInjectivity false

open Manifold.Gluing Set Function Filter _root_.Topology PhasedTangle FramedFamily
open TangleCategory (Frame support pullFrame)
open _root_.CategoryTheory OAI.CategoryTheory.DG PortAction Realization

variable {M N : Manifold.Collars.CollaredPiece 2} {P Q : Topology.Prism} {I : Type}
  {L : I → Manifold.Collars.CollaredPiece 2}

structure EnhancedBoundary where
  chamber : Manifold.Collars.CollaredPiece 2
  boundary : Background .lifted chamber
  nonempty : Nonempty (DecoratedTangle boundary)

namespace EnhancedBoundary

def lit (c : EnhancedBoundary) :
    SpatialAlgebra.Color (SpatialAlgebra.allSignatures .lifted) Topology.Prism.unit :=
  ⟨c.chamber, fun _ => c.boundary, fun _ => trivial, .const _⟩

lemma forgetWeights_nonempty (c : EnhancedBoundary) :
    Nonempty (DecoratedTangle c.boundary.forget) :=
  c.nonempty.map DecoratedTangle.forget

abbrev profile (c : EnhancedBoundary) : WeightedTangle.Site c.chamber :=
  Site.weightZero c.boundary.forget c.forgetWeights_nonempty

abbrev window (c : EnhancedBoundary) : SiteFamily Topology.Prism.unit := .const c.profile

end EnhancedBoundary

structure EnhancedOp (x : I → EnhancedBoundary) (c : EnhancedBoundary) where
  family : SpatialAlgebra.Operation (fun i => (x i).lit) c.lit
  nondegenerateInputs : NondegenerateInputs (fun i : family.used => (x i).chamber) c.chamber

namespace EnhancedOp
variable {x : I → EnhancedBoundary} {c : EnhancedBoundary} {J : Type} {y : J → EnhancedBoundary}

abbrev used (W : EnhancedOp x c) := W.family.used

lemma ext {W V : EnhancedOp x c} (e : W.family = V.family) : W = V := by
  cases W; cases V; cases e; rfl

def var (x : I → EnhancedBoundary) (i : I) : EnhancedOp x (x i) where
  family := .var _ i
  nondegenerateInputs := by
    rintro ⟨j, (rfl : j = i)⟩
    rcases isEmpty_or_nonempty (x j).chamber.inside.X with h | h
    · right
      exact ⟨h, inferInstanceAs (Subsingleton ({j} : Set I))⟩
    exact .inl h

section
variable [Finite I] (W : EnhancedOp x c)

def forgetOnIndices : MovingOp (fun i => (x i).window) c.window where
  dom := W.used
  admissibleOp p := RegularOp.weightZero (fun i : W.used => (x i).forgetWeights_nonempty) c.forgetWeights_nonempty (W.family.op p).forget W.nondegenerateInputs
  plot := RegularOpPlot.weightZero (fun _ (i : W.used) => (x i).forgetWeights_nonempty) (fun _ => c.forgetWeights_nonempty) _ W.family.operationFamily.pp.forget
    (x := fun _ i => (x i).forgetWeights_nonempty.some) (fun _ => .const _)
  finiteNonzeroFibers p := fun k hk => by
    rw [RegularOp.weightZero_weightZero (fun i : W.used => (x i).forgetWeights_nonempty)
        c.forgetWeights_nonempty _ _ k hk, support_zero]
    exact finite_empty

def allAllowed := SpatialAlgebra.ForgetfulDomain.all (SpatialAlgebra.ambient .lifted)

lemma erase : W.forgetOnIndices.operationFamily = allAllowed.operation W.family := by
  refine congrArg (SpatialAlgebra.Operation.mk W.used) (SpatialAlgebra.OperationFamily.ext ?_
      (by rfl))
  intro p
  exact RegularOp.pack_weightZero (fun i : W.used => (x i).forgetWeights_nonempty)
    c.forgetWeights_nonempty _ W.nondegenerateInputs

lemma weightZero (p : Topology.Prism.unit) :
    WeightZero (W.forgetOnIndices.admissibleOp p).profile :=
  RegularOp.weightZero_weightZero (fun i : W.used => (x i).forgetWeights_nonempty)
    c.forgetWeights_nonempty _ W.nondegenerateInputs

lemma forgetOnIndices_unique (A : MovingOp (fun i => (x i).window) c.window)
    (e : A.operationFamily = allAllowed.operation W.family) (h : ∀ p,
        WeightZero (A.admissibleOp p).profile) :
    W.forgetOnIndices = A := by
  have aux (A B : MovingOp (fun i => (x i).window) c.window)
      (e : B.operationFamily = A.operationFamily) (h : ∀ p, WeightZero (B.admissibleOp p).profile) (k : ∀ p, WeightZero (A.admissibleOp p).profile) :
      A = B := by
    rcases A with ⟨a, f, _⟩
    rcases B with ⟨b, g, _⟩
    obtain rfl : a = b := congrArg SpatialAlgebra.Operation.used e.symm
    have fixed :
        ∀ {z z' : SpatialAlgebra.OperationFamily (fun i : a => (x i).window.asPlot.showColor)
        c.window.asPlot.showColor},
        SpatialAlgebra.Operation.mk (b:=fun i => (x i).window.asPlot.showColor) a z = SpatialAlgebra.Operation.mk a z' → z = z' := by intro _ _ q; injection q
    have eq := fixed e.symm
    obtain rfl : f = g := funext fun p =>
      RegularOp.by_pack (k p) (h p) (congrArg (fun z => z.op p) eq)
    rfl
  exact aux _ _ (e.trans W.erase.symm) h W.weightZero

lemma forgetOnIndices_var (x : I → EnhancedBoundary) (i : I) :
    (var x i).forgetOnIndices = PartialOp.var _ i := by
  refine forgetOnIndices_unique _ _ ?_ (fun _ _ _ => rfl)
  exact (PartialOp.operationFamily_var ..).trans (allAllowed.var (fun i => (x i).lit) i).symm

variable [Finite J] (V : ∀ i, EnhancedOp y (x i)) (h : DisjointSupports fun i => (V i).used)

def sub : EnhancedOp y c where
  family := W.family.sub (fun i => (V i).family) h
  nondegenerateInputs := ((W.forgetOnIndices.sub (fun i => (V i).forgetOnIndices) h).admissibleOp Topology.Prism.unit.point).nondegenerateInputs

lemma forgetOnIndices_sub :
    (W.sub V h).forgetOnIndices = W.forgetOnIndices.sub (fun i => (V i).forgetOnIndices) h := by
  apply forgetOnIndices_unique
  · exact (PartialOp.operationFamily_sub ..).trans (by
      change _ = allAllowed.operation (W.family.sub (fun i => (V i).family) h)
      rw [allAllowed.sub]
      simp only [erase]
    )
  · intro p
    exact ColoredOp.supportedAt_graft _ _ (W.weightZero p) (fun i => (V i).weightZero p)

end

lemma focus [Finite I] [Finite J] (W : EnhancedOp x c)
    (r : J → I) (hr : Injective r) (h : W.used ⊆ range r) (hc) :
    ∃! V : EnhancedOp (x ∘ r) c, V.sub (fun i => var x (r i)) hc = W := by
  obtain ⟨z,e,u⟩ := W.family.focus r hr h
  have eq : W.used = r '' z.used :=
    (congrArg SpatialAlgebra.Operation.used e.symm).trans (SpatialAlgebra.Operation.used_shift
        (b := fun i => (x i).lit) r hr z)
  let inc (i : z.used) : W.used := ⟨r i, eq.symm ▸ mem_image_of_mem r i.prop⟩
  have b (i : z.used) := W.nondegenerateInputs (inc i)
  refine ⟨⟨z, fun i => (b i).imp_right ?_⟩, ext e, fun V k =>
    ext (u V.family (congrArg family k))⟩
  rintro ⟨h, h'⟩
  exact ⟨h, ⟨fun j k => Subtype.ext (hr (congrArg Subtype.val (h'.elim (inc j) (inc k))))⟩⟩

end EnhancedOp

instance : SubstitutionSystem EnhancedBoundary where
  Term x := EnhancedOp x.color
  used := EnhancedOp.used
  var _ := EnhancedOp.var _
  sub W := EnhancedOp.sub W
  used_var _ _ := rfl
  used_sub W V h := W.family.used_sub (fun i => (V i).family) h
  var_sub i V h := EnhancedOp.ext (SpatialAlgebra.Operation.var_sub i (fun i => (V i).family) h)
  sub_vars W _ := EnhancedOp.ext W.family.sub_var
  sub_sub W V h X k e := EnhancedOp.ext
    (W.family.sub_sub (fun i => (V i).family) h (fun j => (X j).family) k e)
  restrictSupport _ {_} r hr _ W := W.focus r hr

def enhancedOps : SubstitutionMap EnhancedBoundary.lit where
  term := EnhancedOp.family
  support _ := rfl
  variable_eq _ _ := rfl
  substitution _ _ _ _ := rfl

def forgetEnhancement : SubstitutionMap EnhancedBoundary.window where
  term := EnhancedOp.forgetOnIndices
  support _ := rfl
  variable_eq _ := EnhancedOp.forgetOnIndices_var _
  substitution W V h _ := W.forgetOnIndices_sub V h

abbrev EnhancedInputs := TermContext EnhancedBoundary

def enhancedFunctor :
    EnhancedInputs ⥤ SpatialAlgebra.Index (SpatialAlgebra.allSignatures .lifted) :=
  enhancedOps.raw ⋙ Grothendieck.fiberInclusion (IndexedSubstitution.indexedCat
      (SpatialAlgebra.ColorsOverPrism (SpatialAlgebra.allSignatures .lifted)))
    (Opposite.op Topology.Prism.unit)

def forgetfulFunctor : EnhancedInputs ⥤ SiteContexts :=
  forgetEnhancement.raw ⋙ Grothendieck.fiberInclusion (IndexedSubstitution.indexedCat
      Realization.SitePresheaf) (Opposite.op Topology.Prism.unit)

lemma enhancedFunctor_tight : PreservesSlots enhancedFunctor :=
  enhancedOps.preservesSlots_raw.comp (Grothendieck.strictOnSlots_fiberInclusion
      (IndexedSubstitution.indexedCat (SpatialAlgebra.ColorsOverPrism
          (SpatialAlgebra.allSignatures .lifted))) (Opposite.op Topology.Prism.unit)).preservesSlots

lemma forgetfulFunctor_tight : PreservesSlots forgetfulFunctor :=
  forgetEnhancement.preservesSlots_raw.comp (Grothendieck.strictOnSlots_fiberInclusion
      (IndexedSubstitution.indexedCat Realization.SitePresheaf)
      (Opposite.op Topology.Prism.unit)).preservesSlots

lemma balance :
    enhancedFunctor ⋙ SpatialAlgebra.dim .lifted = forgetfulFunctor ⋙
      Realization.project.totalMap := by
  unfold enhancedFunctor forgetfulFunctor SpatialAlgebra.dim IndexedSubstitution.Map.totalMap
  rw [CategoryTheory.Functor.assoc, CategoryTheory.Functor.assoc forgetEnhancement.raw,
    IndexedCat.Change.totalMap_fiberInclusion, IndexedCat.Change.totalMap_fiberInclusion,
    ← CategoryTheory.Functor.assoc enhancedOps.raw,
    ← CategoryTheory.Functor.assoc forgetEnhancement.raw]
  congr 1
  refine CategoryTheory.Functor.ext (fun _ => rfl) ?_
  intro x y f
  rw [eqToHom_refl, eqToHom_refl, Category.comp_id, Category.id_comp]
  exact TermContext.hom_ext fun i => (EnhancedOp.erase (f.term i)).symm

lemma balance_map {x y : EnhancedInputs} (f : x ⟶ y) :
    (SpatialAlgebra.dim .lifted).map (enhancedFunctor.map f) = Realization.project.totalMap.map
      (forgetfulFunctor.map f) := by
  have e := CategoryTheory.Functor.congr_hom balance f
  rw [eqToHom_refl, eqToHom_refl, Category.comp_id, Category.id_comp] at e
  exact e

namespace EnhancedOp
variable {x : I → EnhancedBoundary} {c : EnhancedBoundary} {J : Type} {y : J → EnhancedBoundary}

abbrev op (W : EnhancedOp x c) : Insertion (fun i : W.used => (x i).boundary) c.boundary :=
  W.family.op Topology.Prism.unit.point

def evaluate (W : EnhancedOp x c) (a : ∀ i, DecoratedTangle (x i).boundary) :
    DecoratedTangle c.boundary :=
  W.op.insert (fun i => a i)

def leg (W : EnhancedOp x c) {i} (hi : i ∈ W.used) :
    Manifold.Collars.OrientedEmbedding (x i).chamber.inside c.chamber.inside :=
      W.op.placements ⟨i, hi⟩

lemma separates (W : EnhancedOp x c) {i j} (hi : i ∈ W.used) (hj : j ∈ W.used)
    (hne : i ≠ j) :
    Disjoint (range (W.leg hi).f) (range (W.leg hj).f) :=
  W.op.disjoint_ranges (fun e => hne (congrArg Subtype.val e))

lemma test {W V : EnhancedOp x c} (d : W.used = V.used)
    (l : ∀ i h k, W.leg (i := i) h = V.leg k)
    (a : ∀ i, DecoratedTangle (x i).boundary) (e : W.evaluate a = V.evaluate a) : W = V := by
  apply ext
  rcases W with ⟨⟨u, m⟩, _⟩; rcases V with ⟨⟨v, n⟩, _⟩; cases d
  refine congrArg (SpatialAlgebra.Operation.mk u) (SpatialAlgebra.OperationFamily.ext (fun p => ?_) (by funext i p; rfl))
  rw [Topology.Prism.unit_eq p Topology.Prism.unit.point]
  exact Insertion.insertionSample_ext (funext fun i => l i i.prop i.prop) (fun i => a i) e

section sub
variable [Finite I] [Finite J] (W : EnhancedOp x c) (V : ∀ i, EnhancedOp y (x i)) (h)

lemma mem_sub {j} :
    j ∈ (W.sub V h).used ↔ ∃ i ∈ W.used, j ∈ (V i).used :=
  Set.ext_iff.mp (W.family.used_sub (fun i => (V i).family) h) j

lemma in_sub {i j} (hi : i ∈ W.used) (hj : j ∈ (V i).used) :
    j ∈ (W.sub V h).used := ⟨⟨i, hi⟩, hj⟩

lemma leg_sub {i j} (hi : i ∈ W.used) (hj : j ∈ (V i).used) :
    (W.sub V h).leg (W.in_sub V h hi hj) = ((V i).leg hj).comp (W.leg hi) :=
  congrArg SpatialAlgebra.Leg.embedding (W.family.leg_sub (fun i => (V i).family) h
      Topology.Prism.unit.point hi hj)

end sub

variable [Finite I] (y) (r : I → J) (hr : Injective r)
  (f : Insertion (fun i => (y (r i)).boundary) c.boundary) (big : NondegenerateInputs
      (fun i => (y (r i)).chamber) c.chamber)

private def clip :
    SpatialAlgebra.OperationFamily (fun i => (y (r i)).lit) c.lit :=
  SpatialAlgebra.plainOperationFamily (fun _ => f) (InsertionFamily.const f).plot

def extendInputs : EnhancedOp y c where
  family := (clip y r f).operation (fun j => (y j).lit) r hr
  nondegenerateInputs := by
    rw [SpatialAlgebra.OperationFamily.used_operation]
    rintro ⟨j, i, rfl⟩
    refine (big i).imp_right ?_
    rintro ⟨a, b⟩
    refine ⟨a, ⟨?_⟩⟩
    rintro ⟨_, i, rfl⟩ ⟨_, j, rfl⟩
    cases b.elim i j; rfl

lemma used_mount : (extendInputs y r hr f big).used = range r :=
  SpatialAlgebra.OperationFamily.used_operation (fun j => (y j).lit) r hr (clip y r f)

lemma in_mount (i) : r i ∈ (extendInputs y r hr f big).used := ⟨i, rfl⟩

lemma leg_mount (i) :
    (extendInputs y r hr f big).leg (in_mount y r hr f big i) = f.placements i :=
  congrArg SpatialAlgebra.Leg.embedding
    ((clip y r f).leg_operation (fun j => (y j).lit) r hr Topology.Prism.unit.point i)

end EnhancedOp

end

end OAI.Geometry.Skein.WeightedTangle.LiftedTerms
