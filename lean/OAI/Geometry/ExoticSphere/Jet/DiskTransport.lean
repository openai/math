import OAI.CategoryTheory.DG.MatchingReplacement
import OAI.Geometry.ExoticSphere.Holonomy.SurfacePathModels
import OAI.Geometry.ExoticSphere.Jet.MarkedGap
import OAI.Geometry.ExoticSphere.JetRealization.PositiveModel
import OAI.RepresentationTheory.Graded.SlotIsomorphisms

/-!
The prism maps transport disk diagrams and lift labels across binary cuts while preserving the Segal
structure.
-/

namespace OAI.Geometry.ExoticSphere

noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace Jet.MarkedComparison
open Function (Injective Surjective Bijective)
open _root_.CategoryTheory Category
open OAI.Algebra.BigradedComplex OAI.CategoryTheory.BigradedDG
open OAI.CategoryTheory.DG OAI.CategoryTheory.DG.MarkedDG

attribute [local instance] DGCat.relativeDK
attribute [local irreducible] Cochain.coh

open OAI.RepresentationTheory.Graded Holonomy
open OAI.CategoryTheory.GroupoidCoefficients AnnularWords Skein.EnhancedSewing

open OAI.RepresentationTheory.Algebraic

variable {N : Type} [Group N] {R : DilationGroup N}
variable (K : ReductiveAction R (wordCoordinates .lifted))

universe u v
variable {J : Type u} [Category.{v} J] [HasProjections J]

theorem filteredDiagram_segal (t : DilationCharacter J) :
    ((slotIndices J).exteriorDiagram K t (JetRealization.diskMatrixLabels J)).Segal :=
  ((slotIndices J).formsCommutativeCoefficientsAction K t).segal (JetRealization.diskMatrixLabels J)
    (fun _ _ _ _ _ => LabelledWord.tag_surjective (slotIndices J) .lifted)

theorem filteredDiagram_strictSplit (t : DilationCharacter J) :
    ∀ ⦃x a b : J⦄ ⦃p : x ⟶ a⦄ ⦃q : x ⟶ b⦄ (d : Cuts p q) i j,
      IsIso (C := Cochain) ((((slotIndices J).exteriorDiagram K t
              (JetRealization.diskMatrixLabels J)).split d).map i j) :=
  fun _ _ _ _ _ d =>
    (((slotIndices J).formsCommutativeCoefficientsAction K t).split_full
        (JetRealization.diskMatrixLabels _) d).iso_on

open Skein.FramedFamily Skein.Cylinder

lemma prismMap_bij {A : Atlas} {g : Bool}
    (x : ActiveCat (AtlasContexts A g)) {P : Topology.Prism} (r : P ⟶ x.underlying.prism) :
    Bijective ((slotIndices (AtlasContexts A g)).targetSlot
        (AtlasContexts.reparametrize x r).active) := by
  let L := slotIndices (AtlasContexts A g)
  have e : L.targetSlot (AtlasContexts.reparametrize x r).active = id :=
    funext fun i => Option.some.inj <|
      (L.loc_active _ i).symm.trans ((AtlasContexts.wire_eq_some_iff_hits (x.underlying.step r) i i).mpr rfl)
  rw [show slotIndices (AtlasContexts A g) = L from rfl, e]
  exact Function.bijective_id

local notation "Yo" => (ReflectionContexts diskReflections)
local notation "loc" => (slotIndices Yo)

lemma prismMap_moon_bij
    (x : ActiveCat (AtlasContexts diskAtlas)) {P : Topology.Prism} (r : P ⟶ x.underlying.prism) :
    Bijective ((loc).targetSlot (ReflectionContexts.includeDirectPart.map
          (AtlasContexts.reparametrize x r)).active) :=
  prismMap_bij x r

lemma jetSlots_prismMap_iso {A : Atlas} (x : ActiveCat (AtlasContexts A)) {P : Topology.Prism}
    (r : P ⟶ x.underlying.prism) :
    IsIso ((jetSlots A).map (AtlasContexts.reparametrize x r).active) :=
  (slotIndices (AtlasContexts A)).exteriorDiagram_map_iso jetGroupSplitting.reductiveAction
    (DilationCharacter.none _)
    _ (prismMap_bij _ _) (NowhereZero.none _ _)

lemma jetSlots_prismMap {A : Atlas} (x : ActiveCat (AtlasContexts A)) {P : Topology.Prism}
    (r : P ⟶ x.underlying.prism) :
    WeakEq ((jetSlots A).map (AtlasContexts.reparametrize x r).active) := by
  have := jetSlots_prismMap_iso x r
  exact WeakEq.iso _

end Jet.MarkedComparison

end

end OAI.Geometry.ExoticSphere

namespace OAI.Geometry.ExoticSphere

noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace Jet.MarkedComparison
open _root_.CategoryTheory Category MonoidalCategory Limits
open Function (Surjective)
open OAI.CategoryTheory.DG

section

variable {I : Type} [Finite I] {x a b c d : Set I}

private lemma sub (h : x.ncard = 2) (ha : a ⊂ x) : a.Subsingleton := by
  apply Set.ncard_le_one_iff_subsingleton.mp
  have := Set.ncard_lt_ncard ha
  omega

private lemma labels_eq (h : x.ncard = 2) (p : ProperSplit x a b) (q : ProperSplit x c d)
    {i : I} (ia : i ∈ a) (ic : i ∈ c) : c = a ∧ d = b := by
  obtain rfl : c = a := Set.Subset.antisymm
    (fun _ j => sub h q.left_ssub ic j ▸ ia)
    (fun _ j => sub h p.left_ssub ia j ▸ ic)
  refine ⟨rfl, Set.Subset.antisymm (fun j jd => ?_) (fun j jb => ?_)⟩
  · have : j ∈ c ∪ b := p.union_eq.symm ▸ q.right_sub jd
    exact this.resolve_left (Set.disjoint_right.mp q.disj jd)
  · have : j ∈ c ∪ d := q.union_eq.symm ▸ p.right_sub jb
    exact this.resolve_left (Set.disjoint_right.mp p.disj jb)

variable {R S : SubsetDiagram I DGCat}

private theorem hom_ext (h : x.ncard = 2) (p : ProperSplit x a b) {Z : DGCat}
    (f g : Z ⟶ R.matching x) (e : f ≫ R.leg p = g ≫ R.leg p) :
    f = g := by
  apply R.hom_ext
  intro c d q
  obtain ⟨i, hi⟩ := p.left
  have : i ∈ c ∪ d := q.union_eq.symm ▸ p.left_sub hi
  rcases this with hc | hd
  · obtain ⟨rfl, rfl⟩ := labels_eq h p q hi hc
    exact e
  · obtain ⟨rfl, rfl⟩ := labels_eq h p q.flip hi hd
    rw [R.leg_flip p, ← assoc, ← assoc, e]

private theorem surj_leg (h : x.ncard = 2) (p : ProperSplit x a b) :
    Surjective (R.leg p).obj := by
  refine ((DGCat.trivialFib_iff _).mp (R.leg_trivialFib p ?_)).1
  intro y yx n
  obtain ⟨_, hy, _, hy', ne⟩ := n
  exact False.elim (ne (sub h yx hy hy'))

private lemma binary {f : R ⟶ S} (cf : f.matchingTrivialFib) (h : x.ncard = 2)
    (p : ProperSplit x a b)
    (s : (S.obj x).Obj) (t : (R.obj a ⊗ R.obj b).Obj)
    (e : (f.app a ⊗ₘ f.app b).obj t = (S.split p).obj s) :
    ∃ r, (f.app x).obj r = s ∧ (R.split p).obj r = t := by
  obtain ⟨m, rfl⟩ := surj_leg (R := R) h p t
  have compat : DGCat.point m ≫ f.matching x = DGCat.point s ≫ S.toMatching x := by
    refine hom_ext h p _ _ ?_
    rw [assoc, assoc, S.toMatching_leg, f.matching_leg]
    exact DGCat.unit_ext e
  let g := pullback.lift _ _ compat
  obtain ⟨r, er⟩ := ((DGCat.trivialFib_iff _).mp (cf x)).1 (g.obj ())
  have eq : DGCat.point r ≫ f.relMatching x = g := DGCat.unit_ext er
  refine ⟨r, ?_, ?_⟩
  · have k : DGCat.point r ≫ f.app x = DGCat.point s := by
      rw [← f.relMatching_snd, ← assoc, eq]
      exact pullback.lift_snd ..
    exact congrArg (fun u => u.obj ()) k
  · have k : DGCat.point r ≫ R.toMatching x = DGCat.point m := by
      rw [← f.relMatching_fst, ← assoc, eq]
      exact pullback.lift_fst ..
    rw [← R.toMatching_leg]
    have ht : (R.toMatching x).obj r = m := congrArg (fun u => u.obj ()) k
    exact congrArg (R.leg p).obj ht

end

universe u v
variable {J : Type u} [Category.{v} J] [HasProjections J]
variable {X Y : SplitDiagram J DGCat} {f : X ⟶ Y}

theorem pair_lift (cf : f.matchingTrivialFib)
    {x a b : J} {l : x ⟶ a} {r : x ⟶ b}
    (p : Cuts l r) (ha : arity a = 1) (hb : arity b = 1)
    (s : (Y.obj x).Obj) (t : (X.obj a ⊗ X.obj b).Obj)
    (e : (f.app a ⊗ₘ f.app b).obj t = (Y.split p).obj s) :
    ∃ i, (f.app x).obj i = s ∧ (X.split p).obj i = t := by
  induction p using SubsetProbe.cutInduction with
  | step I P p =>
    rename_i a b
    rw [P.arity_obj] at ha hb
    have hc : (Set.univ : Set I).ncard = 2 := by
      rw [← p.union_eq, Set.ncard_union_eq p.disj, ha, hb]
    let q : ProperSplit _ a b := ⟨p, Set.nonempty_of_ncard_ne_zero (by omega),
      Set.nonempty_of_ncard_ne_zero (by omega)⟩
    rw [← P.apart Y p, (P.subsetDiagram Y).decompose_parts q] at e
    rw [← P.apart X p, (P.subsetDiagram X).decompose_parts q]
    exact binary (cf P) hc q s t e

theorem surj_lift (cf : f.matchingTrivialFib) (x : J) :
    Surjective (f.app x).obj :=
  ((DGCat.trivialFib_iff _).mp (SplitDiagram.matchingTrivialFib_trivialFib_app cf x)).1

end Jet.MarkedComparison

end

end OAI.Geometry.ExoticSphere

/-! Marked span to `JetRealization.PositiveModel`. -/

namespace OAI.Geometry.ExoticSphere

noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace Jet.MarkedComparison
open Function (Injective Surjective Bijective)
open _root_.CategoryTheory Category
open OAI.Algebra.BigradedComplex OAI.CategoryTheory.BigradedDG
open OAI.CategoryTheory.DG OAI.CategoryTheory.DG.MarkedDG

attribute [local instance] DGCat.relativeDK
attribute [local irreducible] Cochain.coh

open OAI.RepresentationTheory.Graded
variable {J : Type} [SmallCategory J] [HasProjections J] {P : JetRealization.DiskOperations J}
variable {A B : MarkedDiagram P}

open AnnularWords OAI.CategoryTheory.GroupoidCoefficients MonoidalCategory

section
variable {X Y : SplitDiagram J DGCat} {f : X ⟶ Y}

lemma segal_back (s : Y.Segal) (w : WeakEq f) : X.Segal := by
  intro x a b _ _ c
  rw [← WeakEq.left ((w a).tensor (w b)), ← f.split]
  exact (w x).comp (s c)

def DiskComparison.left (k : DiskComparison Y) (w : WeakEq f) : DiskComparison X where
  weakSegal := k.weakSegal.back w
  segal := segal_back k.segal w
  diskComparison := Truncation.zeroCohomologyDiagram.map f ≫ k.diskComparison
  weakEquivalence := (Truncation.ZeroCohomologyDiagram.we w k.weakSegal.cohomologicallySupported).comp k.weakEquivalence

lemma labelLifts_left (w : WeakEq f) (c : f.matchingTrivialFib)
    {k : DiskComparison Y} (a : LabelLifts P k) :
    ∃ b : LabelLifts P (k.left w),
      Aligns ⟨X, k.left w, b⟩ ⟨Y, k, a⟩ f := by
  classical
  have pick (x : JetRealization.PhasedWord) :
      ∃ t, (f.app P.one).obj t = a.label x ∧ (x = Word.nil → t = P.blankObj X) := by
    by_cases e : x = Word.nil
    · subst x
      exact ⟨_, (vacuum_image P f).trans a.vacuum.symm, fun _ => rfl⟩
    · obtain ⟨t, h⟩ := surj_lift c P.one (a.label x)
      exact ⟨_, h, fun he => (e he).elim⟩
  choose t ht hb using pick
  have one : arity P.one = 1 := by
    have := P.slot
    simp [arity]
  choose s hs pair using fun x y => pair_lift c P.cut one one
    (a.pairLabel x y) (t x, t y) ((Prod.ext (ht x) (ht y)).trans (a.pair x y).symm)
  exact ⟨{
    label := t
    vacuum := hb _ rfl
    single := fun x => (congrArg (k.diskComparison.app P.one).obj (ht x)).trans (a.single x)
    pairLabel := s
    pair := pair
    double := fun x y => (congrArg (k.diskComparison.app P.two).obj (hs x y)).trans (a.double x y)
  }, rfl, ht, hs⟩

end

open Skein.EnhancedSewing Holonomy

variable {Q : JetRealization.DiskOperations (ReflectionContexts diskReflections)}
    {R : PhasedCategories} {b : CylinderOps} {D : AnnularModel R b}
    {Y : SplitDiagram (ReflectionContexts diskReflections) DGCat} {F : Q.DiskDiagram D Y}

def ofSpan (p : JetRealization.PositiveModel Q) : ScalarComparison p.relabeled where
  weakSegal := p.lowerSupported
  segal := p.segal
  diskComparison := p.scalarProjection
  weakEquivalence := WeakEq.iso _
  iso := p.scalarProjection_iso
  dry := p.strictlySupported
  scalarInclusion := p.scalarInclusion
  spec := p.scalarProjection_inclusion

lemma comparisonSpan_segalComparison (S : JetRealization.PositiveModelSpan F) : SegalComparison F :=
  ⟨S.lowerSupported, S.scalarProjection_we⟩

lemma comparisonSpan_span (S : JetRealization.PositiveModelSpan F) :
    Nonempty (Zigzag ((ofSpan S.positiveModel).markedDiagram Q)
        (comparisonSpan_segalComparison S).actual) := by
  let target := (comparisonSpan_segalComparison S).actual
  obtain ⟨u, h⟩ := labelLifts_left S.left S.matchingTrivialFib target.labelLifts
  exact ⟨.comp (B := ⟨_, _, u⟩) (.rev S.g
    ((ofSpan S.positiveModel).aligns_of_diskComparison (A := ⟨_, _, u⟩) (f := S.g) S.square.symm) S.right)
    (.fwdWeakEquivalence S.f h S.left)⟩

end Jet.MarkedComparison

end

end OAI.Geometry.ExoticSphere

namespace OAI.Geometry.ExoticSphere

noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace Jet.MarkedComparison
open Function (Injective Surjective Bijective)
open _root_.CategoryTheory Category
open OAI.Algebra.BigradedComplex OAI.CategoryTheory.BigradedDG
open OAI.CategoryTheory.DG OAI.CategoryTheory.DG.MarkedDG

attribute [local instance] DGCat.relativeDK
attribute [local irreducible] Cochain.coh

open OAI.RepresentationTheory.Graded
variable {J : Type} [SmallCategory J] [HasProjections J] {P : JetRealization.DiskOperations J}
variable {A B : MarkedDiagram P}

open OAI.CategoryTheory.DG.Truncation.SupportCone

section

open OAI.CategoryTheory.DG.Truncation.ZeroCohomology

variable {C D : DGCat}

lemma lexNonnegative_of_concentrated (p : zeroCone.Supported C) : lexNonnegative.Supported C :=
  p.mono (by rintro i (rfl : i = 0); exact lexNonnegative.zero)

lemma iso_seed (p : zeroCone.Supported C) :
    IsIso (inclusion (lexNonnegative_of_concentrated p)) := by
  refine DGCat.iso_of _ Function.bijective_id ?_
  rintro i j _ _ rfl rfl
  refine (Chains.iso_iff _).mpr ⟨spur_inj, ?_⟩
  intro x
  let z := projectionH C ((C.homComplex i j).cl x (p.differential_eq_zero x))
  exact ⟨z, (representative_representsAtZero z).unique (lexNonnegative_of_concentrated p)
      ⟨p.zeroCone x, _, rfl⟩⟩

structure WeightZeroEmbedding (f : C ⟶ D) : Prop where
  labels : Bijective f.obj
  inj (i j) : Injective (chainMap (f.map i j))
  zero (i j) (x) : x ∈ (D.homComplex (f.obj i) (f.obj j)).G 0 →
    ∃ y, chainMap (f.map i j) y = x

lemma WeightZeroEmbedding.iso_blip {f : C ⟶ D} (h : WeightZeroEmbedding f)
    (p : zeroCone.Supported C) (q : lexNonnegative.Supported D) :
    IsIso (Truncation.zeroCohomology.map f) := by
  refine DGCat.iso_of _ h.labels ?_
  rintro i j _ _ rfl rfl
  refine (Chains.iso_iff _).mpr ⟨?_, ?_⟩
  · intro x y e
    have a := (representative_representsAtZero x).map f
    have b := (representative_representsAtZero y).map f
    change chainMap ((Truncation.zeroCohomology.map f).map i j) x =
      chainMap ((Truncation.zeroCohomology.map f).map i j) y at e
    rw [e] at a
    exact spur_inj (h.inj i j (a.unique q b))
  · intro x
    obtain ⟨y, r⟩ := h.zero i j _ (representative_representsAtZero x).1
    have a :=
      (show RepresentsAtZero y (projectionH C ((C.homComplex i j).cl y
              (p.differential_eq_zero y))) from
      ⟨p.zeroCone y, _, rfl⟩).map f
    rw [r] at a
    exact ⟨_, a.eq.symm.trans (representative_representsAtZero x).eq⟩

end

local notation "Pal" => (JetRealization.diskMatrixLabels J)

section

lemma scalarDiagram_dry : Truncation.StrictlySupported (Pal).scalarDiagram :=
  fun x => lexNonnegative_of_concentrated ((Pal).concentrated x)

lemma iso_scalarDiagram_seed :
    IsIso (Truncation.ZeroCohomologyDiagram.inclusion (scalarDiagram_dry (J := J))) :=
  SplitDiagram.iso_of_app _ fun x => iso_seed ((Pal).concentrated x)

def ofScalarMap {X : SplitDiagram J DGCat} (d : (Pal).scalarDiagram ⟶ X) (seg : X.Segal)
    (h : ∀ x, WeightZeroEmbedding (d.app x)) (p : ∀ x, Truncation.PositiveRegion.low.cone.Supported
        (X.obj x)) : ScalarComparison X :=
  have r : Truncation.StrictlySupported X :=
    fun x => (p x).mono Truncation.PositiveRegion.low.cone_lexNonnegative
  have i : IsIso (Truncation.zeroCohomologyDiagram.map d) := SplitDiagram.iso_of_app _ fun x =>
    (h x).iso_blip ((Pal).concentrated x) (r x)
  have := iso_scalarDiagram_seed (J := J)
  {
    weakSegal := fun x => (p x).cohomologicallySupported
    dry := r
    segal := seg
    scalarInclusion := d
    diskComparison := inv (Truncation.zeroCohomologyDiagram.map d) ≫
      Truncation.ZeroCohomologyDiagram.inclusion scalarDiagram_dry
    weakEquivalence := WeakEq.iso _
    iso := inferInstance
    spec := by
      rw [assoc, Truncation.ZeroCohomologyDiagram.natural d scalarDiagram_dry r]
      exact IsIso.inv_hom_id_assoc _ _
  }

end

open OAI.RepresentationTheory.Algebraic

variable {N : Type} [Group N] {R : DilationGroup N}

section

variable {G : Type} [Group G] {O : CoordinateRing G} (K : ReductiveAction R O)
variable (p : Prop) (X Y : MatrixModule O)

/-- Matrix sector support for forms with positive ray. -/
lemma here_positive {d : Degree} {x : X.hom Y (K.forms p)}
    (hx : x ∈ (X.cx Y (K.equivariantDGA p).equivariantComplex).component d) (e : x ≠ 0) :
      Truncation.PositiveRegion.low.cone.contains d := by
  by_contra h
  apply e
  ext i j
  by_contra z
  obtain ⟨a, b, rfl, lt, _⟩ :=
    RepresentationTheory.CurrentAlgebra.positive_component K.positive p
      ((MatrixModule.mem ..).mp hx i j) z
  apply h
  obtain rfl|bpos := Nat.eq_zero_or_pos b
  · obtain rfl : a = 0 := by omega
    exact Or.inl rfl
  · exact Or.inr (by change (0 : ℤ) < 2*(b : ℤ); omega)

lemma scalarInclusion_inj : Injective (X.includeScalar Y (K.equivariantDGA p)) := by
  suffices Function.LeftInverse (X.coeff Y (K.gradedAugmentation p).maps)
      (X.includeScalar Y (K.equivariantDGA p)) from this.injective
  intro x
  ext i j
  exact (R.aug p).commutes _

lemma scalarInclusion_zero {x : X.hom Y (K.forms p)}
    (hx : x ∈ (X.cx Y (K.equivariantDGA p).equivariantComplex).component 0) :
    ∃ y, X.includeScalar Y (K.equivariantDGA p) y = x :=
  ⟨_, X.includeScalar_clear Y (K.gradedAugmentation p) hx⟩

end

open AnnularWords OAI.CategoryTheory.GroupoidCoefficients Holonomy

variable (K : ReductiveAction R (wordCoordinates .lifted)) (t : DilationCharacter J)

local notation "Loc" => (SlotSystem.slots J)

lemma includeScalars_scalarInclusion (p : Prop) (x : J) (i j : (Pal).Label x)
    (w : ((Pal).scalarDiagram.obj x).homComplex i j) :
    chainMap ((((Pal).includeScalars ((Loc).formsAction K t p)).app x).map i j) w =
      ((Pal).matrixModule i).includeScalar ((Pal).matrixModule j)
        (((Loc).reductiveAction K x).equivariantDGA p) w := by
  refine Subtype.ext (Matrix.ext fun a b => ?_)
  exact (Pal).includeScalars_entry ((Loc).formsAction K t p) w b a

lemma ceModel_here (p : Prop) (x : J) :
    Truncation.PositiveRegion.low.cone.Supported ((((Loc).formsAction K t p).matrixDiagram Pal).obj
        x) :=
  fun i j _ _ hx e => here_positive ((Loc).reductiveAction K x) p ((Pal).matrixModule i)
    ((Pal).matrixModule j) hx e

lemma ceModel_weightZeroEmbedding (p : Prop) (x : J) :
    WeightZeroEmbedding (((Pal).includeScalars ((Loc).formsAction K t p)).app x) where
  labels := Function.bijective_id
  inj i j w v e := by
    rw [includeScalars_scalarInclusion, includeScalars_scalarInclusion] at e
    exact scalarInclusion_inj _ _ _ _ e
  zero i j y hy := by
    obtain ⟨w, r⟩ :=
      scalarInclusion_zero ((Loc).reductiveAction K x) p ((Pal).matrixModule i)
        ((Pal).matrixModule j) hy
    exact ⟨w, (includeScalars_scalarInclusion K t p x ..).trans r⟩

lemma coefficientDiagram_segal : ((Loc).cobarDiagram K t Pal).Segal :=
  segal_back (filteredDiagram_segal K t) ((Loc).cobarProjection_we K t Pal)

def cobar : ScalarComparison ((Loc).cobarDiagram K t Pal) :=
  ofScalarMap ((Pal).includeScalars ((Loc).formsAction K t False)) (coefficientDiagram_segal K t)
    (ceModel_weightZeroEmbedding K t False) (ceModel_here K t False)

def filteredComparison : ScalarComparison ((Loc).exteriorDiagram K t Pal) :=
  ofScalarMap ((Pal).includeScalars ((Loc).formsCommutativeCoefficientsAction K
        t).tensorCoefficients) (filteredDiagram_segal K t)
    (ceModel_weightZeroEmbedding K t True) (ceModel_here K t True)

def comparisonZigzag (P : JetRealization.DiskOperations J) :
    Zigzag ((filteredComparison K t).markedDiagram P) ((cobar K t).markedDiagram P) :=
  .rev ((Loc).cobarProjection K t Pal)
    ((cobar K t).aligns _ (MatrixLabels.includeScalars_seq ((Loc).compareForms R t)
          ((Loc).compareForms_equivariant K t)))
    ((Loc).cobarProjection_we K t Pal)

end Jet.MarkedComparison

end

end OAI.Geometry.ExoticSphere
