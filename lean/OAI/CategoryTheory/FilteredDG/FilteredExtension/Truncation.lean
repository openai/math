import OAI.CategoryTheory.FilteredDG.ComparisonDiagram

/-!
Truncation to first weight at most one commutes with collapse and the second associated grading
through compatible comparison maps.
-/

/-! ## Disk and passage criterion -/

namespace OAI.CategoryTheory.FilteredDG.FilteredExtension

noncomputable section

set_option backward.isDefEq.respectTransparency false

open _root_.CategoryTheory MonoidalCategory DG FilteredCat OAI.Algebra.BigradedComplex BigradedDG

lemma trunc_tighter (c : GradingBounds) : c.truncateFirst.Tighter c :=
  ⟨fun _ h => h.1, fun _ h => h⟩

abbrev truncateFirst (c : GradingBounds) := reflect c c.truncateFirst

lemma truncateFirst_tensorCompatible (c : GradingBounds) : c.TensorCompatible c.truncateFirst :=
  (trunc_tighter c).tensorCompatible

open Category Functor Functor.LaxMonoidal

private lemma isMonoidal_of_comp_mono {A B : Type*} [Category* A] [MonoidalCategory A]
    [Category* B] [MonoidalCategory B]
    {F G H : A ⥤ B} [F.LaxMonoidal] [G.LaxMonoidal] [H.LaxMonoidal]
    (i : G ⟶ H) [NatTrans.IsMonoidal i] (mono : ∀ x, Mono (i.app x)) {j : F ⟶ G}
    (comp : NatTrans.IsMonoidal (j ≫ i)) : NatTrans.IsMonoidal j := by
  constructor
  · let := mono (𝟙_ A)
    apply (cancel_mono (i.app (𝟙_ A))).mp
    rw [assoc, NatTrans.IsMonoidal.unit]
    exact comp.unit
  intro x y
  let := mono (x ⊗ y)
  apply (cancel_mono (i.app (x ⊗ y))).mp
  rw [assoc, assoc, NatTrans.IsMonoidal.tensor,
    tensorHom_comp_tensorHom_assoc]
  exact comp.tensor x y

private abbrev truncTotal (c : GradingBounds) :
    total c ⟶ truncateFirst c ⋙ total c.truncateFirst :=
  whiskerRight (reflectAdj (trunc_tighter c)).unit (total c)

local instance truncTotal_isMonoidal (c : GradingBounds) :
    NatTrans.IsMonoidal (truncTotal c) where
  unit := rfl
  tensor x y := (reflect_μ x y c.truncateFirst).symm

private abbrev into (c : GradingBounds) : weightZero c ⟶ total c :=
  (HomSubcategory.weightZero c).incl

private abbrev fromZeroPiece (c : GradingBounds) : zeroPiece c ⟶ total c :=
  (HomSubcategory.zeroPiece c).incl

local instance (c : GradingBounds) : NatTrans.IsMonoidal (into c) := weightZero_isMonoidal
local instance (c : GradingBounds) : NatTrans.IsMonoidal (fromZeroPiece c) := zeroPiece_isMonoidal

abbrev truncWeightZero (c : GradingBounds) :
    weightZero c ⟶ truncateFirst c ⋙ weightZero c.truncateFirst :=
  whiskerRight (reflectAdj (trunc_tighter c)).unit (weightZero c)

lemma truncWeightZero_isMonoidal (c : GradingBounds) : NatTrans.IsMonoidal (truncWeightZero c) := by
  apply isMonoidal_of_comp_mono (whiskerLeft (truncateFirst c) (into c.truncateFirst))
    (fun _ => (HomSubcategory.weightZero c.truncateFirst).incl_mono _)
  exact inferInstanceAs (NatTrans.IsMonoidal (into c ≫ truncTotal c))

lemma truncWeightZero_iso (c : GradingBounds) (A : FilteredCat c) :
    IsIso ((truncWeightZero c).app A) :=
  DGCat.iso_of _ Function.bijective_id (by
    rintro a b _ _ rfl rfl
    exact (A.reflectFiber c.truncateFirst a b).weight_iso c.truncateFirst.zero_mem)

abbrev truncZeroPiece (c : GradingBounds) :
    zeroPiece c ⟶ truncateFirst c ⋙ zeroPiece c.truncateFirst :=
  whiskerRight (reflectAdj (trunc_tighter c)).unit (zeroPiece c)

lemma truncZeroPiece_isMonoidal (c : GradingBounds) : NatTrans.IsMonoidal (truncZeroPiece c) := by
  apply isMonoidal_of_comp_mono (whiskerLeft (truncateFirst c) (fromZeroPiece c.truncateFirst))
    (fun _ => (HomSubcategory.zeroPiece c.truncateFirst).incl_mono _)
  exact inferInstanceAs (NatTrans.IsMonoidal (fromZeroPiece c ≫ truncTotal c))

lemma truncZeroPiece_iso {c : GradingBounds} (hc : ¬ c.AtCutoff 0)
    (A : FilteredCat c) : IsIso ((truncZeroPiece c).app A) :=
  DGCat.iso_of _ Function.bijective_id (by
    rintro a b _ _ rfl rfl
    exact (A.reflectFiber c.truncateFirst a b).piece_iso c.truncateFirst.zero_mem hc)

open DG.SplitDiagram
attribute [local instance] DGCat.relativeDK
attribute [local instance] truncWeightZero_isMonoidal truncZeroPiece_isMonoidal

variable {J : Type} [SmallCategory J] [HasProjections J]

section
attribute [local instance] truncateFirst_tensorCompatible

def truncWeightZeroMap {c : GradingBounds} (X : SplitDiagram J (FilteredCat c)) :
    postObj (weightZero c) X ⟶ postObj (weightZero c.truncateFirst) (postObj (truncateFirst c) X) :=
  postNatComp (truncWeightZero c) X

def truncZeroPieceMap {c : GradingBounds} (X : SplitDiagram J (FilteredCat c)) :
    postObj (zeroPiece c) X ⟶ postObj (zeroPiece c.truncateFirst) (postObj (truncateFirst c) X) :=
  postNatComp (truncZeroPiece c) X

end

lemma shortSecondShift :
    ShiftAllowed GradingBounds.gradedFiltered.truncateFirst GradingBounds.bigraded.truncateFirst
      (0, 1) := by
  intro w hw n
  refine ⟨Set.mem_univ _, ?_⟩
  simpa using hw.2

abbrev UnaryPoints (C : SplitDiagram J DG.DGCat) :=
  (x : J) → arity x = 1 → (C.obj x).Obj

variable {C Y : SplitDiagram J DG.DGCat}

/-- Singleton bounds, requested for any strict representative out of C. -/
def UnaryGap (ν : UnaryPoints C) (w : DerivedHom C Y) : Prop :=
  ∀ {Z} (f : C ⟶ Z) (g : DerivedHom Y Z) [IsIso g], w ≫ g = ho f →
  ∀ x (hx : arity x = 1),
    DGCat.EssSurjH₀ (f.app x) ∧
    (∀ a b, Morita.ConeBound 2 (Morita.CohomologyMap.ofMap ((f.app x).map a b))) ∧
    Morita.ConeBound 3 (Morita.CohomologyMap.ofMap ((f.app x).map (ν x hx) (ν x hx)))

/-- All split maps are strictly full+faithful as dg functors. -/
def FullyFaithfulSplits (C : SplitDiagram J DG.DGCat) : Prop :=
  ∀ ⦃x a b : J⦄ ⦃p : x ⟶ a⦄ ⦃q : x ⟶ b⦄ (d : Cuts p q) i j,
    IsIso (C := Cochain) ((C.split d).map i j)

/-- Width one on singleton slots. -/
def UnaryWidthOne {c : GradingBounds} (X : SplitDiagram J (FilteredCat c)) : Prop :=
  ∀ x, arity x = 1 → ∀ i j (w : Weight), 1 < w.1 →
    Chains.Acyclic ((((X.obj x).filtration i j).weight w).S)

abbrev TruncatedModel (J : Type) [SmallCategory J] [HasProjections J] :=
  SplitDiagram J (FilteredCat GradingBounds.gradedFiltered.truncateFirst.unfiltered)

/-- Strict identification of classical base. -/
abbrev WeightZeroIso (C : SplitDiagram J DG.DGCat) (M : TruncatedModel J) :=
  C ≅ postObj (weightZero _) M

def WeightZeroIso.place {M : TruncatedModel J} (g : WeightZeroIso C M) (x : J) :
    (C.obj x).Obj → (M.obj x).Obj :=
  (g.hom.app x).obj

structure FirstLayerBounds (ν : UnaryPoints C) (Y : SplitDiagram J DG.DGCat) {M : TruncatedModel J}
    (g : WeightZeroIso C M) :
    Prop where
  segal : M.Segal
  vanishesBelow : ∀ x, arity x = 1 → ∀ i j,
    Morita.VanishesBelow ((((M.obj x).filtration i j).weight (1, 0)).S) 2
  markedBound : ∀ x (hx : arity x = 1),
    Morita.VanishesBelow ((((M.obj x).filtration (WeightZeroIso.place g x (ν x hx))
      (WeightZeroIso.place g x (ν x hx))).weight (1, 0)).S) 3
  preservesUnaryEq : ∀ {x y : J} {f : x ⟶ y} (a : Active f), arity x = 1 → arity y = 1 →
    WeakEq (C.map a) → WeakEq (Y.map a) → WeakEq (M.map a)

abbrev BigradedTarget (J : Type) [SmallCategory J] [HasProjections J] :=
  SplitDiagram J (FilteredCat .bigraded)

abbrev WeightZeroMap (C : SplitDiagram J DG.DGCat) (T : BigradedTarget J) :=
  DerivedHom C (postObj (weightZero _) T)

scoped instance : GradingBounds.gradedFiltered.truncateFirst.TensorCompatible GradingBounds.gradedFiltered.truncateFirst.unfiltered :=
  (GradingBounds.unfiltered_tighter _).tensorCompatible

set_option genInjectivity false in
structure SecondLift {M : TruncatedModel J} (g : WeightZeroIso C M) {T : BigradedTarget J}
    (r : WeightZeroMap C T) where
  segal : T.Segal
  unaryWidthOne : UnaryWidthOne T
  filteredLift : SplitDiagram J (FilteredCat GradingBounds.gradedFiltered.truncateFirst)
  zeroPieceMap : DerivedHom C (postObj (zeroPiece _) filteredLift)
  collapseMap : DerivedHom M (postObj (collapse GradingBounds.gradedFiltered.truncateFirst) filteredLift)
  gradedMap : DerivedHom (postObj (truncateFirst _) T) (postObj secondGrTrunc filteredLift)
  [collapseMap_iso : IsIso collapseMap]
  [gradedMap_iso : IsIso gradedMap]
  below : ho g.hom ≫ (homotopical_weightZero _).hoPostSplit collapseMap = zeroPieceMap ≫ ho (FilteredCat.collapseMap filteredLift)
  graded_comm : r ≫ ho (truncWeightZeroMap T) ≫ (homotopical_weightZero _).hoPostSplit gradedMap = zeroPieceMap ≫ ho (leadMap shortSecondShift filteredLift)

attribute [instance] SecondLift.collapseMap_iso SecondLift.gradedMap_iso

def HasComparisonExtension : Prop :=
  ∀ (J : Type) [SmallCategory J] [HasProjections J]
    (C Y : SplitDiagram J DG.DGCat) (ν : UnaryPoints C) (w : DerivedHom C Y),
    FullyFaithfulSplits C → C.Segal → Y.Segal → UnaryGap ν w →
    ∃ (M : TruncatedModel J) (g : WeightZeroIso C M), FirstLayerBounds ν Y g ∧
      ∀ {T : BigradedTarget J} {r : WeightZeroMap C T}, SecondLift g r →
        Nonempty (ComparisonFactorization w r)

end

end OAI.CategoryTheory.FilteredDG.FilteredExtension

namespace OAI.CategoryTheory.FilteredDG.FilteredExtension

noncomputable section

set_option backward.isDefEq.respectTransparency false

open _root_.CategoryTheory MonoidalCategory Category DG FilteredCat DG.SplitDiagram

attribute [local instance] DGCat.relativeDK truncateFirst_tensorCompatible

variable {J : Type} [SmallCategory J] [HasProjections J] {c d : GradingBounds}

lemma weakEq_arity_one {C : Type*} [Category* C] [MonoidalCategory C] [SymmetricCategory C]
    [Relative C] [RelativeTensor C] {X Y : SplitDiagram J C} (hx : X.Segal) (hy : Y.Segal)
    {f : X ⟶ Y} (h : ∀ x, arity x = 1 → WeakEq (f.app x)) : WeakEq f := by
  intro x
  induction n : arity x using Nat.strong_induction_on generalizing x with
  | h n' ih =>
    rcases lt_trichotomy (arity x) 1 with e | e | e
    · have b := arity_eq_zero.mp (show arity x = 0 by omega)
      rw [← WeakEq.left (WeakEq.iso (Y.unit b).hom), f.unit]
      exact WeakEq.iso _
    · exact h x e
    obtain ⟨s⟩ : Nonempty (Slot x) := by
      by_contra! hs
      have := arity_eq_zero.mpr hs
      omega
    obtain ⟨l, el⟩ := ProjectionFrom.exists_live {s}
    obtain ⟨r, er⟩ := ProjectionFrom.exists_live {s}ᶜ
    have a : Cuts l.map r.map := ⟨l.good, r.good, by rw [el, er]⟩
    have al : arity l.obj = 1 := by rw [← l.inert.ncard_live,el,Set.ncard_singleton]
    rw [← (hy a).left, f.split]
    refine (hx a).comp ((h _ al).tensor (ih (arity r.obj) ?_ _ rfl))
    have := a.arity
    omega

abbrev inclShort (c : GradingBounds) := loosen (trunc_tighter c)

abbrev truncAdj (c : GradingBounds) := reflectAdj (trunc_tighter c)

lemma homotopical_truncateFirst (c : GradingBounds) : Homotopical (truncateFirst c) :=
  homotopical_reflect _ _

structure StableUnderTruncation {c : GradingBounds} (X : SplitDiagram J (FilteredCat c)) :
    Prop where
  segal : X.Segal
  unaryWeakEq : ∀ x, arity x = 1 → WeakEq ((truncAdj c).unit.app (X.obj x))

structure AdmitsProlongation (J : Type) [SmallCategory J] [HasProjections J] : Prop where
  widen {c : GradingBounds} {Y : SplitDiagram J (FilteredCat c.truncateFirst)} (hy : Y.Segal) :
    ∃ X : SplitDiagram J (FilteredCat c), StableUnderTruncation X ∧
      ∃ i : DerivedHom (postObj (truncateFirst c) X) Y, IsIso i
  liftIso {c : GradingBounds} {X Z : SplitDiagram J (FilteredCat c)} (hx : StableUnderTruncation X) (hz : StableUnderTruncation Z)
    (f : DerivedHom (postObj (truncateFirst c) X) (postObj (truncateFirst c) Z)) [IsIso f] :
    ∃ g : DerivedHom X Z, IsIso g ∧ (homotopical_truncateFirst c).hoPostSplit g = f

lemma weakEq_truncWeightZeroMap {c : GradingBounds} (X : SplitDiagram J (FilteredCat c)) :
    WeakEq (truncWeightZeroMap X) :=
  fun _ => @WeakEq.iso _ _ _ _ _ _ (truncWeightZero_iso _ _)

scoped instance {c : GradingBounds} (X : SplitDiagram J (FilteredCat c)) : IsIso (ho (truncWeightZeroMap X)) :=
  (weakEq_truncWeightZeroMap X).isIso

attribute [local instance] truncWeightZero_isMonoidal

lemma truncWeightZeroMap_derivedPost {c : GradingBounds} {X Y : SplitDiagram J (FilteredCat c)}
    (f : DerivedHom X Y) :
    (homotopical_weightZero c).hoPostSplit f ≫ ho (truncWeightZeroMap Y) =
    ho (truncWeightZeroMap X) ≫ (homotopical_weightZero c.truncateFirst).hoPostSplit
      ((homotopical_truncateFirst c).hoPostSplit f) :=
  postNatComp_derivedPost (truncWeightZero c) _ _ _ _

open Functor

section
variable {A B : Type*} [Category* A] [MonoidalCategory A] [SymmetricCategory A]
  [Category* B] [MonoidalCategory B] [SymmetricCategory B]
open ChangeBounds

def BraidedCompatible (F : A ⥤ B) [b : F.Braided] (l : F.LaxBraided := by infer_instance) : Prop :=
  b.toLaxBraided = l

lemma braidedCompatible_toBraided (F : A ⥤ B) [l : F.LaxBraided]
    (e : InverseData (LaxMonoidal.ε F))
    (m : ∀ X Y, InverseData (LaxMonoidal.μ F X Y)) :
    letI := toBraided F e m
    BraidedCompatible F :=
  rfl

lemma braidedCompatible_monoidalChange [c.TensorCompatible d] {E : TruncationFamily c d}
    (T : MonoidalChange E) :
    letI := T.lax
    letI := T.strong
    BraidedCompatible E.cast :=
  letI := T.lax
  braidedCompatible_toBraided E.cast (MonoidalChange.unitInverseData E)
    (fun X Y => T.mulInverseData X Y)

lemma braidedCompatible_collapse (c : GradingBounds) : BraidedCompatible (collapse c) :=
  braidedCompatible_monoidalChange (MonoidalChange.cut (c := c) (d := c.unfiltered) (fun _ h => h))

lemma braidedCompatible_grading {u : Weight} [GradingBounds.UnboundedOrZero c.cutoff]
    [c.TensorCompatible d] (m : ShiftAllowed c d u) :
    BraidedCompatible (grading c d u m) :=
  braidedCompatible_toBraided _ (GradingTensor.unitInverseData m)
    (fun X Y => GradingTensor.mulInverseData m X Y)

end

lemma braidedCompatible_truncateFirst (c : GradingBounds) : BraidedCompatible (truncateFirst c) :=
  braidedCompatible_monoidalChange (ChangeBounds.MonoidalChange.reflect _ _)

section
variable {F : FilteredCat c ⥤ FilteredCat d} {G : FilteredCat c.truncateFirst ⥤ FilteredCat
    d.truncateFirst}
  {U : FilteredCat c ⥤ FilteredCat c.truncateFirst} {V : FilteredCat d ⥤ FilteredCat
      d.truncateFirst}
  [F.Braided] [G.Braided] [U.Braided] [V.Braided]

private abbrev MonoidalSquare (m : F ⋙ V ⟶ U ⋙ G) :=
  NatTrans.IsMonoidal m

private lemma mono {lU : U.LaxBraided} {lV : V.LaxBraided}
    (hu : BraidedCompatible U lU) (hv : BraidedCompatible V lV)
    (m : F ⋙ V ⟶ U ⋙ G) [NatTrans.IsMonoidal m] :
    MonoidalSquare m := by cases hu; cases hv; assumption

end

set_option genInjectivity false in

structure TruncationSquare (long : FilteredCat c ⥤ FilteredCat d)
    (brief : FilteredCat c.truncateFirst ⥤ FilteredCat d.truncateFirst)
    [long.Braided] [brief.Braided] where
  homotopical_long : Homotopical long
  homotopical_brief : Homotopical brief
  inclComparison : inclShort c ⋙ long ⟶ brief ⋙ inclShort d
  [inclComparison_monoidal : NatTrans.IsMonoidal inclComparison]
  inclComparison_weakEq : ∀ A, WeakEq (inclComparison.app A)
  fullLead : zeroPiece c ⟶ long ⋙ weightZero d
  truncatedLead : zeroPiece c.truncateFirst ⟶ brief ⋙ weightZero d.truncateFirst
  [fullLead_monoidal : NatTrans.IsMonoidal fullLead]
  [truncatedLead_monoidal : NatTrans.IsMonoidal truncatedLead]
  compatible : ∀ A, fullLead.app ((inclShort c).obj A) ≫ (weightZero d).map (inclComparison.app A) = truncatedLead.app A

namespace TruncationSquare
attribute [instance] inclComparison_monoidal fullLead_monoidal truncatedLead_monoidal

variable {long : FilteredCat c ⥤ FilteredCat d} {brief : FilteredCat c.truncateFirst ⥤ FilteredCat
    d.truncateFirst}
    [long.Braided] [brief.Braided] (W : TruncationSquare long brief)
include W

def comparisonAdjunct : long ⟶ (truncateFirst c ⋙ brief) ⋙ inclShort d :=
  long.leftUnitor.inv ≫ whiskerRight (truncAdj c).unit long ≫
  (Functor.associator ..).hom ≫ whiskerLeft (truncateFirst c) W.inclComparison ≫
  (Functor.associator ..).inv

def mate : long ⋙ truncateFirst d ⟶ truncateFirst c ⋙ brief :=
  whiskerRight W.comparisonAdjunct (truncateFirst d) ≫
    (Functor.associator ..).hom ≫
    whiskerLeft (truncateFirst c ⋙ brief) (truncAdj d).counit ≫
    (truncateFirst c ⋙ brief).rightUnitor.hom

attribute [local instance] reflectAdj_unit_isMonoidal reflectAdj_counit_isMonoidal

local instance : NatTrans.IsMonoidal W.comparisonAdjunct := by unfold comparisonAdjunct; infer_instance

instance : NatTrans.IsMonoidal W.mate := by unfold mate; infer_instance

lemma comparisonAdjunct_app (A : FilteredCat c) : W.comparisonAdjunct.app A =
    long.map ((truncAdj c).unit.app A) ≫ W.inclComparison.app _ := by
  simp only [comparisonAdjunct, NatTrans.comp_app, leftUnitor_inv_app, Functor.associator_hom_app,
    Functor.associator_inv_app, id_comp, comp_id]
  rfl

lemma mate_app (A : FilteredCat c) : W.mate.app A =
    (truncateFirst d).map (W.comparisonAdjunct.app A) ≫ (truncAdj d).counit.app _ := by
  simp only [mate, NatTrans.comp_app, rightUnitor_hom_app, Functor.associator_hom_app, id_comp]
  rfl

lemma mate_unit (A : FilteredCat c) :
    (truncAdj d).unit.app (long.obj A) ≫ (inclShort d).map (W.mate.app A) =
      W.comparisonAdjunct.app A := by
  erw [← (truncAdj d).homEquiv_unit (long.obj A) ((truncateFirst c ⋙ brief).obj A),
    W.mate_app, ← (truncAdj d).homEquiv_counit _ ((truncateFirst c ⋙ brief).obj A), Equiv.apply_symm_apply]

lemma mate_weakEq (A : FilteredCat c) (h : WeakEq ((truncAdj c).unit.app A)) :
    WeakEq (W.mate.app A) ∧ WeakEq ((truncAdj d).unit.app (long.obj A)) := by
  have hl : WeakEq (W.comparisonAdjunct.app A) := by
    rw [comparisonAdjunct_app]
    exact (W.homotopical_long h).comp (W.inclComparison_weakEq _)
  have hl' : WeakEq (W.mate.app A) := by
    rw [mate_app]
    exact (homotopical_truncateFirst d hl).comp (WeakEq.iso _)
  refine ⟨hl', ?_⟩
  rw [← W.mate_unit] at hl
  exact (WeakEq.left ((weakEq_loosen_iff _ _).mpr hl')).mp hl

lemma stableUnderTruncation {X : SplitDiagram J (FilteredCat c)} (hx : StableUnderTruncation X) :
    StableUnderTruncation (postObj long X) where
  segal := hx.segal.post W.homotopical_long
  unaryWeakEq x e := (W.mate_weakEq _ (hx.unaryWeakEq x e)).2

lemma commute_app (A : FilteredCat c) :
    W.fullLead.app A ≫
       (truncWeightZero d).app (long.obj A) ≫
       (weightZero d.truncateFirst).map (W.mate.app A) =
      (truncZeroPiece c).app A ≫ W.truncatedLead.app ((truncateFirst c).obj A) := by
  change W.fullLead.app A ≫
      (weightZero d).map ((truncAdj d).unit.app (long.obj A)) ≫
      (weightZero d).map ((inclShort d).map (W.mate.app A)) =
    (zeroPiece c).map ((truncAdj c).unit.app A) ≫ _
  rw [← (weightZero d).map_comp, mate_unit, comparisonAdjunct_app, (weightZero d).map_comp]
  erw [← W.fullLead.naturality_assoc ((truncAdj c).unit.app A), W.compatible]

def compareDiagram (X : SplitDiagram J (FilteredCat c)) :
    postObj (truncateFirst d) (postObj long X) ⟶ postObj brief (postObj (truncateFirst c) X) :=
  letI := mono (braidedCompatible_truncateFirst c) (braidedCompatible_truncateFirst d) W.mate
  postCompMap W.mate X

lemma compareDiagram_weakEq [RelativeTensor (FilteredCat d.truncateFirst)]
    {X : SplitDiagram J (FilteredCat c)} (hx : StableUnderTruncation X) :
    WeakEq (W.compareDiagram X) :=
  weakEq_arity_one ((W.stableUnderTruncation hx).segal.post (homotopical_truncateFirst d))
    ((hx.segal.post (homotopical_truncateFirst c)).post W.homotopical_brief)
    (fun x e => (W.mate_weakEq _ (hx.unaryWeakEq x e)).1)

lemma commute (X : SplitDiagram J (FilteredCat c)) :
    ho (postNatComp W.fullLead X) ≫ ho (truncWeightZeroMap (postObj long X)) ≫
        (homotopical_weightZero _).hoPostSplit (ho (W.compareDiagram X)) =
      ho (truncZeroPieceMap X) ≫ ho (postNatComp W.truncatedLead
          (postObj (truncateFirst c) X)) := by
  rw [Homotopical.hoPostSplit_ho]
  simp only [← ho_comp]
  exact congrArg ho (SplitDiagram.Hom.ext (funext fun x => W.commute_app (X.obj x)))

variable {C : SplitDiagram J DG.DGCat}
  {X : SplitDiagram J (FilteredCat c)} {Y : SplitDiagram J (FilteredCat c.truncateFirst)}
  {Z : SplitDiagram J (FilteredCat d)}

lemma comparison_natural (i : DerivedHom (postObj (truncateFirst c) X) Y) :
    ho (postNatComp W.fullLead X) ≫ ho (truncWeightZeroMap (postObj long X)) ≫
        (homotopical_weightZero _).hoPostSplit (ho (W.compareDiagram X) ≫
            W.homotopical_brief.hoPostSplit i) =
      ho (truncZeroPieceMap X) ≫ (homotopical_zeroPiece _).hoPostSplit i ≫
        ho (postNatComp W.truncatedLead Y) := by
  rw [HoAction.comp, postNatComp_derivedPost W.truncatedLead (homotopical_zeroPiece _)
      W.homotopical_brief (homotopical_weightZero _) i]
  simp only [← assoc]
  rw [← W.commute, ← assoc]

lemma lift_comparison [RelativeTensor (FilteredCat d.truncateFirst)] (reach : AdmitsProlongation J)
    (hx : StableUnderTruncation X) (hz : StableUnderTruncation Z)
    (i : DerivedHom (postObj (truncateFirst c) X) Y) [IsIso i]
    (f : DerivedHom (postObj (truncateFirst d) Z) (postObj brief Y)) [IsIso f]
    (x : DerivedHom C (postObj (zeroPiece c) X)) (y : DerivedHom C
        (postObj (zeroPiece c.truncateFirst) Y))
    (z : DerivedHom C (postObj (weightZero d) Z))
    (hi : x ≫ ho (truncZeroPieceMap X) ≫ (homotopical_zeroPiece _).hoPostSplit i = y)
    (r : postObj (zeroPiece c) X ⟶ postObj (weightZero d) (postObj long X))
    (s : postObj (zeroPiece c.truncateFirst) Y ⟶ postObj (weightZero d.truncateFirst)
        (postObj brief Y))
    (er : ∀ j, r.app j = W.fullLead.app (X.obj j))
    (es : ∀ j, s.app j = W.truncatedLead.app (Y.obj j))
    (hf : z ≫ ho (truncWeightZeroMap Z) ≫ (homotopical_weightZero _).hoPostSplit f =
      y ≫ ho s) :
    ∃ g : DerivedHom Z (postObj long X), IsIso g ∧
      z ≫ (homotopical_weightZero _).hoPostSplit g = x ≫ ho r := by
  rw [show r = postNatComp W.fullLead X from SplitDiagram.Hom.ext (funext er)]
  rw [show s = postNatComp W.truncatedLead Y from SplitDiagram.Hom.ext (funext es)] at hf
  let k := ho (W.compareDiagram X) ≫ W.homotopical_brief.hoPostSplit i
  have : IsIso k := by
    have := (W.compareDiagram_weakEq hx).isIso
    unfold k
    infer_instance
  obtain ⟨g, hg, eq⟩ := reach.liftIso hz (W.stableUnderTruncation hx) (f ≫ inv k)
  refine ⟨g, hg, ?_⟩
  rw [← cancel_mono (ho (truncWeightZeroMap _) ≫ (homotopical_weightZero _).hoPostSplit k),
    assoc, assoc, ← assoc _ (ho (truncWeightZeroMap _)), truncWeightZeroMap_derivedPost,
    assoc (ho (truncWeightZeroMap Z)), ← HoAction.comp, (IsIso.eq_comp_inv k).mp eq, hf,
    W.comparison_natural, ← hi]
  simp only [assoc]

end TruncationSquare

abbrev inclCollapse (c : GradingBounds) :
    inclShort c ⋙ collapse c ⟶ collapse c.truncateFirst ⋙ inclShort c.unfiltered :=
  𝟙 _

lemma underlyingTensorMap_collapse (A B : FilteredCat c) :
    underlyingTensorMap (collapse c) A B = tensorComparison A B :=
  cut_μ ..

lemma inclCollapse_monoidal (c : GradingBounds) :
    NatTrans.IsMonoidal (inclCollapse c) := by
  apply isMonoidal_of_underlyingTensorMap _ rfl
  intro A B
  rw [underlyingTensorMap_comp_loosen, underlyingTensorMap_collapse, underlyingTensorMap_comp,
      underlyingTensorMap_collapse]
  change (𝟙 _ ⊗ₘ 𝟙 _) ≫ tensorComparison A B = _ ≫ 𝟙 _
  rw [id_tensorHom_id, id_comp, comp_id]
  exact (underlyingTensorMap_loosen (trunc_tighter c) A B).symm

def TruncationSquare.build (F : FilteredCat c ⥤ FilteredCat d)
    (G : FilteredCat c.truncateFirst ⥤ FilteredCat d.truncateFirst)
    [F.Braided] [G.Braided] {lF : F.LaxBraided} {lG : G.LaxBraided}
    (hf : BraidedCompatible F lF) (hg : BraidedCompatible G lG)
    (df : Homotopical F) (dg : Homotopical G)
    (t : inclShort c ⋙ F ⟶ G ⋙ inclShort d) (ht : NatTrans.IsMonoidal t)
    (tw : ∀ A, WeakEq (t.app A))
    (r : zeroPiece c ⟶ F ⋙ weightZero d) (s : zeroPiece c.truncateFirst ⟶
        G ⋙ weightZero d.truncateFirst)
    (hr : NatTrans.IsMonoidal r) (hs : NatTrans.IsMonoidal s)
    (due : ∀ A, r.app ((inclShort c).obj A) ≫ (weightZero d).map (t.app A) = s.app A) :
    TruncationSquare F G where
  homotopical_long := df
  homotopical_brief := dg
  inclComparison := t
  inclComparison_monoidal := by cases hf; cases hg; exact ht
  inclComparison_weakEq := tw
  fullLead := r
  truncatedLead := s
  fullLead_monoidal := by cases hf; exact hr
  truncatedLead_monoidal := by cases hg; exact hs
  compatible := due

local instance (c : GradingBounds) : c.truncateFirst.TensorCompatible c.unfiltered.truncateFirst :=
  (GradingBounds.unfiltered_tighter c.truncateFirst).tensorCompatible

def collapseTruncationSquare (c : GradingBounds) :
    TruncationSquare (collapse c) (collapse c.truncateFirst) :=
  TruncationSquare.build (collapse c) (collapse c.truncateFirst)
    (braidedCompatible_collapse _) (braidedCompatible_collapse _)
    (homotopical_collapse _) (homotopical_collapse _)
    (inclCollapse _) (inclCollapse_monoidal _) (fun _ => WeakEq.id _)
    (zeroToCollapse _) (zeroToCollapse c.truncateFirst) zeroToCollapse_isMonoidal
      zeroToCollapse_isMonoidal
    (fun _ => rfl)

def gradeTruncationSquare : TruncationSquare secondGr secondGrTrunc :=
  TruncationSquare.build secondGr secondGrTrunc
    (braidedCompatible_grading _) (braidedCompatible_grading _)
    (homotopical_grading ..) (homotopical_grading ..)
    (grLoosen (trunc_tighter _) (trunc_tighter _) shortSecondShift IndexedFiltered.secondShift).hom
      (grLoosen_isMonoidal ..)
    (fun _ => WeakEq.id _)
    (leadZero _) (leadZero shortSecondShift) (leadZero_isMonoidal _) (leadZero_isMonoidal _)
    (fun _ => rfl)

/-! ## Knotting two walls -/

variable {C Y : SplitDiagram J DG.DGCat} {w : DerivedHom C Y}

abbrev firstGraded (X : SplitDiagram J (FilteredCat .filtered)) :=
  postObj firstGr X

abbrev truncatedFirstGr (X : SplitDiagram J (FilteredCat .filtered)) : TruncatedModel J :=
  postObj (truncateFirst .graded) (firstGraded X)

set_option genInjectivity false in

structure FirstPresentation (w : DerivedHom C Y) where
  filteredDiagram : SplitDiagram J (FilteredCat .filtered)
  start : DerivedHom C (postObj (zeroPiece _) filteredDiagram)
  weightZeroIso : WeightZeroIso C (truncatedFirstGr filteredDiagram)
  stableUnderTruncation : StableUnderTruncation (firstGraded filteredDiagram)
  totalMap : DerivedHom (postObj (total _) filteredDiagram) Y
  [iso : IsIso totalMap]
  lead_eq : start ≫ ho (leadMap IndexedFiltered.firstShift filteredDiagram) ≫ ho (truncWeightZeroMap (firstGraded filteredDiagram)) = ho weightZeroIso.hom
  represents : start ≫ ho (zeroInclusion filteredDiagram) ≫ totalMap = w

attribute [instance] FirstPresentation.iso

namespace FirstPresentation
variable (p : FirstPresentation w)

def firstLead : DerivedHom C (postObj (weightZero .graded) (firstGraded p.filteredDiagram)) :=
  p.start ≫ ho (leadMap IndexedFiltered.firstShift p.filteredDiagram)

variable {T : BigradedTarget J} {r : WeightZeroMap C T}
  (K : SecondLift p.weightZeroIso r)
  (reach : AdmitsProlongation J)
  {X : SplitDiagram J (FilteredCat .gradedFiltered)} (hx : StableUnderTruncation X)
  (i : DerivedHom (postObj (truncateFirst _) X) K.filteredLift) [IsIso i]
  (x : DerivedHom C (postObj (zeroPiece _) X))
  (e : x ≫ ho (truncZeroPieceMap X) ≫ (homotopical_zeroPiece _).hoPostSplit i = K.zeroPieceMap)

include K reach hx i e

lemma find_gradedMap [RelativeTensor (FilteredCat GradingBounds.bigraded.truncateFirst)]
    (hT : StableUnderTruncation T) :
    ∃ panel : DerivedHom T (postObj secondGr X), IsIso panel ∧
      r ≫ (homotopical_weightZero _).hoPostSplit panel =
        x ≫ ho (leadMap IndexedFiltered.secondShift X) :=
  gradeTruncationSquare.lift_comparison reach hx hT i K.gradedMap x K.zeroPieceMap r e
    (leadMap IndexedFiltered.secondShift X) (leadMap shortSecondShift K.filteredLift) (fun _ => rfl)
      (fun _ => rfl)
    K.graded_comm

lemma find_weightZeroIso [RelativeTensor (FilteredCat GradingBounds.graded.truncateFirst)] :
    ∃ g : DerivedHom (firstGraded p.filteredDiagram) (postObj (collapse _) X), IsIso g ∧
      p.firstLead ≫ (homotopical_weightZero _).hoPostSplit g =
        x ≫ ho (collapseMap X) := by
  have eq : p.firstLead ≫ ho (truncWeightZeroMap (firstGraded p.filteredDiagram)) ≫
      (homotopical_weightZero _).hoPostSplit K.collapseMap = K.zeroPieceMap ≫ ho (collapseMap K.filteredLift) := by
    rw [firstLead, ← assoc, assoc p.start _ (ho (truncWeightZeroMap _)), p.lead_eq]
    exact K.below
  exact (collapseTruncationSquare .gradedFiltered).lift_comparison reach hx p.stableUnderTruncation
    i K.collapseMap x K.zeroPieceMap p.firstLead e
    (collapseMap X) (collapseMap K.filteredLift) (fun _ => rfl) (fun _ => rfl) eq

end FirstPresentation

variable {T : BigradedTarget J} {r : WeightZeroMap C T}

lemma assembleFactorization (R : ComparisonDiagram J)
    (x1 : DerivedHom C (postObj (zeroPiece _) R.first))
    (x2 : DerivedHom C (postObj (zeroPiece _) R.second))
    (chip : DerivedHom R.totalDiagram Y) [IsIso chip]
    (panel : DerivedHom T R.secondGraded) [IsIso panel]
    (down : x1 ≫ ho (zeroInclusion R.first) ≫ chip = w)
    (side : (x1 ≫ R.firstLead) ≫ (homotopical_weightZero _).hoPostSplit R.firstComparison =
      x2 ≫ ho (collapseMap R.second))
    (up : r ≫ (homotopical_weightZero _).hoPostSplit panel = x2 ≫ R.secondLead) :
    Nonempty (ComparisonFactorization w r) := by
  have b : (x2 ≫ R.secondLead) ≫ R.toFirstZeroPiece = x1 := by
    rw [ComparisonDiagram.toFirstZeroPiece, assoc, IsIso.hom_inv_id_assoc,
      ← assoc, ← side, assoc, IsIso.hom_inv_id_assoc,
      assoc, IsIso.hom_inv_id, comp_id]
  refine ⟨{ toComparisonDiagram := R, totalMap := chip, gradedMap := panel, factors := ?_ }⟩
  rw [← assoc, up, ComparisonDiagram.compare, assoc R.toFirstZeroPiece, ← assoc, b, down]

lemma isIso_truncZeroPieceMap (X : SplitDiagram J (FilteredCat .gradedFiltered)) :
    IsIso (ho (truncZeroPieceMap X)) := by
  have h : ¬ GradingBounds.gradedFiltered.AtCutoff 0 := by
    rintro ⟨n, e, -⟩
    cases e
  have : WeakEq (truncZeroPieceMap X) := fun _ => @WeakEq.iso _ _ _ _ _ _ (truncZeroPiece_iso h _)
  exact this.isIso

variable [RelativeTensor (FilteredCat GradingBounds.graded.truncateFirst)]
  [RelativeTensor (FilteredCat GradingBounds.bigraded.truncateFirst)]

/-- Continue across both walls. -/
lemma FirstPresentation.constructFactorization (p : FirstPresentation w)
    (K : SecondLift p.weightZeroIso r)
    (reach : AdmitsProlongation J) (hT : StableUnderTruncation T) (hn : K.filteredLift.Segal) :
    Nonempty (ComparisonFactorization w r) := by
  obtain ⟨X, hx, i, iso⟩ := reach.widen hn
  have := isIso_truncZeroPieceMap X
  let x := K.zeroPieceMap ≫ inv (ho (truncZeroPieceMap X) ≫ (homotopical_zeroPiece _).hoPostSplit i)
  have e :
      x ≫ ho (truncZeroPieceMap X) ≫ (homotopical_zeroPiece _).hoPostSplit i = K.zeroPieceMap :=
    (IsIso.eq_comp_inv _).mp rfl
  obtain ⟨panel, hpanel, up⟩ := p.find_gradedMap K reach hx i x e hT
  obtain ⟨gate, hgate, side⟩ := p.find_weightZeroIso K reach hx i x e
  let R : ComparisonDiagram J := { first := p.filteredDiagram, second := X, firstComparison := gate }
  exact assembleFactorization R p.start x p.totalMap panel p.represents side up

end

end OAI.CategoryTheory.FilteredDG.FilteredExtension
