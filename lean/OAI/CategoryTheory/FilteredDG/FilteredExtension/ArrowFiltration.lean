import OAI.CategoryTheory.DG.PointedDiagrams
import OAI.CategoryTheory.DG.SplitDiagram.MatchingResolution
import OAI.CategoryTheory.DG.SplitRightAdjoint
import OAI.CategoryTheory.FilteredDG.FilteredExtension.Truncation
import OAI.CategoryTheory.FilteredDG.HomotopyColimits

/-!
A map injective on Hom complexes gives a two-stage filtration with the source at stage zero.
Prolongation lifts comparisons from truncated diagrams.
-/

namespace OAI.CategoryTheory.FilteredDG.FilteredExtension

noncomputable section

set_option backward.isDefEq.respectTransparency false

open _root_.CategoryTheory Limits MonoidalCategory Category DG FilteredCat DG.SplitDiagram

attribute [local instance] DGCat.relativeDK truncateFirst_tensorCompatible

variable {J : Type} [SmallCategory J] [HasProjections J]

section
variable {A : Type*} [Category* A] [MonoidalCategory A] [SymmetricCategory A]
  [Relative A] [RelativeTensor A]
  {X Y : SplitDiagram J A}

lemma segal_weakEq {f : X ⟶ Y} (hf : WeakEq f) : X.Segal ↔ Y.Segal :=
  ⟨fun h => ((segalBelow_iff_weakEq hf _).mp (h.below _)).segal,
   fun h => ((segalBelow_iff_weakEq hf _).mpr (h.below _)).segal⟩

variable [HasLimitsOfSize.{0, 0} A] [HasColimitsOfSize.{0, 0} A] [HasCofFactorization A]
  [MatchingAcyclicity A] [CofCategory A]

lemma segal_iso (f : DerivedHom X Y) [IsIso f] : X.Segal ↔ Y.Segal := by
  obtain ⟨X', p, Z, g, i, hp, hi, e⟩ := SplitDiagram.cofibrationAxioms.zig f
  have := hp.isIso
  have := hi.isIso
  have hg := saturated g (by rw [← e]; infer_instance)
  rw [← segal_weakEq hp, segal_weakEq hg, segal_weakEq hi]

variable [PreservesFiniteLimits (colim (J := ℕ) (C := A))]
  [PreservesColimitsOfShape ℕ (tensor A)]

lemma exists_acyclicMatchingReplacement (hx : X.Segal) :
    ∃ W : SplitDiagram J A, W.AcyclicMatching ∧ ∃ v : X ⟶ W, underlyingCof J A v ∧ WeakEq v :=
  ⟨_, acyclicMatching_resolveMatching X, _, underlyingCof_matchingUnit .., hx.weakEq_matchingUnit⟩

lemma exists_acyclicMatchingRoof (hx : X.UnderlyingCofibrant) (hy : Y.Segal) (f : DerivedHom X Y) :
    ∃ W : SplitDiagram J A, W.AcyclicMatching ∧ ∃ g : X ⟶ W, ∃ i : Y ⟶ W,
      WeakEq i ∧ f ≫ ho i = ho g := by
  obtain ⟨Z, g, i, -, hi, e⟩ := SplitDiagram.cofibrationAxioms.roof hx f
  obtain ⟨W, hw, v, -, hv⟩ := exists_acyclicMatchingReplacement ((segal_weakEq hi).mp hy)
  exact ⟨W, hw, g ≫ v, i ≫ v, hi.comp hv, by rw [ho_comp, ← assoc, e, ho_comp]⟩

open MorphismProperty

lemma exists_acyclicMatchingRep [LeftProper A] (hy : Y.Segal) (f : DerivedHom X Y) :
    ∃ W : SplitDiagram J A, W.AcyclicMatching ∧ ∃ g : X ⟶ W, underlyingCof J A g ∧
      ∃ i : DerivedHom Y W, IsIso i ∧ f ≫ i = ho g := by
  obtain ⟨X', p, Z, g, i, hp, hi, e⟩ := SplitDiagram.cofibrationAxioms.zig f
  let := (SplitDiagram.cofibrationAxioms (C := A) (J := J)).factor
  obtain ⟨U, m, q, rfl, hm, hq⟩ := factorizationData (underlyingCof J A) (equivs _) g
  change WeakEq q at hq
  have hl := underlyingCof_clean (IsPushout.of_hasPushout m p) hm hp
  have su := (segal_weakEq hl).mp ((segal_weakEq hq).mpr ((segal_weakEq hi).mp hy))
  obtain ⟨W, hw, v, mv, hv⟩ := exists_acyclicMatchingReplacement su
  have := hp.isIso
  have := hq.isIso
  have := hi.isIso
  have := hl.isIso
  have := hv.isIso

  refine ⟨W, hw, pushout.inr m p ≫ v,
    (underlyingCof J A).comp_mem _ _ ((underlyingCof J A).pushout_inr _ _ hm) mv,
    ho i ≫ inv (ho q) ≫ ho (pushout.inl m p) ≫ ho v, inferInstance, ?_⟩
  rw [← cancel_epi (ho p), ← assoc f, ← assoc, e, ho_comp, assoc,
    IsIso.hom_inv_id_assoc, ← assoc, ← ho_comp, pushout.condition,
    ho_comp, assoc, ho_comp]

end

lemma underlyingCofibrant_post {A B : Type*} [Category* A] [MonoidalCategory A]
    [SymmetricCategory A]
    [HasLimitsOfSize.{0, 0} A] [HasColimitsOfSize.{0, 0} A] [HasCofFactorization A]
    [Category* B] [MonoidalCategory B] [SymmetricCategory B]
    [HasLimitsOfSize.{0, 0} B] [HasColimitsOfSize.{0, 0} B] [HasCofFactorization B]
    {L : A ⥤ B} [L.Braided] {R : B ⥤ A} (a : L ⊣ R)
    (t : DG.trivialFib B ≤ (DG.trivialFib A).inverseImage R)
    {X : SplitDiagram J A} (hx : X.UnderlyingCofibrant) : (postObj L X).UnderlyingCofibrant := by
  let := a.isLeftAdjoint
  have push : PreservesCof L := by
    intro U V i hi _ _ p hp
    exact (a.hasLiftingProperty_iff i p).mpr (hi _ (t _ hp))
  apply (underlyingCofibrant_initial (initialIsInitial.isInitialObj (post J L) _)).target
    (f := (post J L).map (initial.to X))
  exact (push.post (fun _ _ _ => inferInstance)).map
    (f := (SplitDiagram.forget J A).map (initial.to X)) hx

variable {c : GradingBounds}

local instance : (truncateFirst c).IsLeftAdjoint := (truncAdj c).isLeftAdjoint

lemma trivialFib_inclShort (c : GradingBounds) :
    DG.trivialFib (FilteredCat c.truncateFirst) ≤ (DG.trivialFib (FilteredCat c)).inverseImage
      (inclShort c) :=
  fun _ _ _ h => h

abbrev prolongAdj (J : Type) [SmallCategory J] [HasProjections J] (c : GradingBounds) :=
  Adjunction.ofIsLeftAdjoint (post J (truncateFirst c))

abbrev prolong (J : Type) [SmallCategory J] [HasProjections J] (c : GradingBounds) :=
  (post J (truncateFirst c)).rightAdjoint

variable {Y : SplitDiagram J (FilteredCat c.truncateFirst)}

abbrev prolongCounit (Y : SplitDiagram J (FilteredCat c.truncateFirst)) :
    postObj (truncateFirst c) ((prolong J c).obj Y) ⟶ Y :=
  (prolongAdj J c).counit.app Y

local instance (Y : SplitDiagram J (FilteredCat c.truncateFirst)) : IsIso (prolongCounit Y) :=
  letI := matchingPullback_counit_iso (truncAdj c) (prolongAdj J c)
  inferInstanceAs (IsIso ((prolongAdj J c).counit.app Y))

lemma stableUnderTruncation_prolong (hy : Y.AcyclicMatching) :
    StableUnderTruncation ((prolong J c).obj Y) where
  segal := (hy.pullRight (truncAdj c) (prolongAdj J c) (trivialFib_inclShort c)).segal
  unaryWeakEq x e := by
    erw [← WeakEq.left ((weakEq_loosen_iff (trunc_tighter c) _).mpr
      ((WeakEq.iso (prolongCounit Y)) x)), ← (truncAdj c).homEquiv_unit (((prolong J c).obj Y).obj x) (Y.obj x)]
    exact @WeakEq.iso _ _ _ _ _ _ (matchingPullback_iso (truncAdj c) (prolongAdj J c) Y x e)

lemma truncUnit_weakEq_of_target {A B : FilteredCat c} {f : A ⟶ B} (hf : WeakEq f)
    (h : WeakEq ((truncAdj c).unit.app B)) :
    WeakEq ((truncAdj c).unit.app A) := by
  have n := hf.comp h
  erw [(truncAdj c).unit.naturality f] at n
  exact (WeakEq.left ((weakEq_loosen_iff (trunc_tighter c) _).mpr
        (homotopical_truncateFirst c hf))).mp n

variable {X Z : SplitDiagram J (FilteredCat c)}

lemma stableUnderTruncation_of_target {f : X ⟶ Z} (hf : WeakEq f) (hz : StableUnderTruncation Z) :
    StableUnderTruncation X where
  segal := (segal_weakEq hf).mpr hz.segal
  unaryWeakEq x e := truncUnit_weakEq_of_target (hf x) (hz.unaryWeakEq x e)

lemma reflect_weakEq (hx : StableUnderTruncation X) (hz : StableUnderTruncation Z) {f : X ⟶ Z}
    (hf : WeakEq ((post J (truncateFirst c)).map f)) : WeakEq f := by
  apply weakEq_arity_one hx.segal hz.segal
  intro x e
  erw [← (hz.unaryWeakEq x e).left, (truncAdj c).unit.naturality (f.app x)]
  exact (hx.unaryWeakEq x e).comp ((weakEq_loosen_iff (trunc_tighter c) _).mpr (hf x))

lemma iso_prolongation (hx : StableUnderTruncation X) (hy : Y.AcyclicMatching)
    (f : postObj (truncateFirst c) X ⟶ Y) (hf : WeakEq f) :
    ∃ g : DerivedHom X ((prolong J c).obj Y), IsIso g ∧
      (homotopical_truncateFirst c).hoPostSplit g ≫ ho (prolongCounit Y) = ho f := by
  let u : X ⟶ (prolong J c).obj Y := (prolongAdj J c).homEquiv _ _ f
  have eq : (post J (truncateFirst c)).map u ≫ prolongCounit Y = f := by
    erw [← (prolongAdj J c).homEquiv_counit X Y]
    exact Equiv.symm_apply_apply _ _
  have hu : WeakEq u := by
    apply reflect_weakEq hx (stableUnderTruncation_prolong hy)
    rw [← (WeakEq.iso (prolongCounit Y)).left, eq]
    exact hf
  exact ⟨ho u, hu.isIso, by rw [Homotopical.hoPostSplit_ho]; exact (ho_comp ..).symm.trans (congrArg ho eq)⟩

lemma lift_iso_underlyingCofibrant (hx : StableUnderTruncation X) (hz : StableUnderTruncation Z)
    (fresh : X.UnderlyingCofibrant)
    (f : DerivedHom (postObj (truncateFirst c) X) (postObj (truncateFirst c) Z)) [IsIso f] :
    ∃ g : DerivedHom X Z, IsIso g ∧ (homotopical_truncateFirst c).hoPostSplit g = f := by
  obtain ⟨W, hw, k, i, hi, e⟩ := exists_acyclicMatchingRoof
    (underlyingCofibrant_post (truncAdj c) (trivialFib_inclShort c) fresh) (hz.segal.post (homotopical_truncateFirst c)) f
  have := hi.isIso
  have hk := saturated k (by rw [← e]; infer_instance)
  obtain ⟨a, ha, ea⟩ := iso_prolongation hx hw k hk
  obtain ⟨b, hb, eb⟩ := iso_prolongation hz hw i hi
  refine ⟨a ≫ inv b, inferInstance, ?_⟩
  rw [← cancel_mono (ho i), e, ← ea, ← eb, ← assoc, ← HoAction.comp, assoc,
    IsIso.inv_hom_id, comp_id]

lemma admitsProlongation : AdmitsProlongation J where
  widen {c} {Y} hy := by
    obtain ⟨W, hw, v, -, hv⟩ := exists_acyclicMatchingReplacement hy
    have := hv.isIso
    have := (WeakEq.iso (prolongCounit W)).isIso
    exact ⟨_, stableUnderTruncation_prolong hw, ho (prolongCounit W) ≫ inv (ho v), inferInstance⟩
  liftIso {c} {X} {Z} hx hz f _ := by
    have hf := weakEq_augmentation X
    have := hf.isIso
    obtain ⟨g, hg, e⟩ :=
      lift_iso_underlyingCofibrant (stableUnderTruncation_of_target hf hx) hz
        (underlyingCofibrant_replacement X)
      ((homotopical_truncateFirst c).hoPostSplit (ho (augmentation.app X)) ≫ f)
    refine ⟨inv (ho (augmentation.app X)) ≫ g, inferInstance, ?_⟩
    rw [← cancel_epi ((homotopical_truncateFirst c).hoPostSplit (ho (augmentation.app X))), ← e,
        ← HoAction.comp,
      IsIso.hom_inv_id_assoc]

open OAI.Algebra.BigradedComplex BigradedDG

def fullStageWeight {V : Cochain} (P : WeightFiltration V) (n : ℕ) (h : ∀ x, x ∈ P.F n)
    (w : Weight) :
    (P.piece n w).S ≅ (P.weight w).S where
  hom := DGCat.Subcomplexes.submap _ _ (𝟙 _) (fun _ hx => hx.2)
  inv := DGCat.Subcomplexes.submap _ _ (𝟙 _) (fun _ hx => ⟨h _, hx⟩)
  hom_inv_id := rfl
  inv_hom_id := rfl

lemma fullStageWeight_trivialFib {A B : FilteredCat c} (f : A ⟶ B) (e : c.cutoff = some 0)
    (labels : Function.Surjective f.underlying.obj)
    (h : ∀ a b w, DG.trivialFib Cochain ((f.filteredMap a b).weight w)) :
    DG.trivialFib (FilteredCat c) f := by
  refine ⟨labels, ?_⟩
  intro a b n
  apply (f.filteredMap a b).trivialFib_stage
  intro w
  have all (D : FilteredCat c) (a b : D.Obj) (x) : x ∈ (D.filtration a b).F n := by
    apply (D.filtration a b).F_mono (Nat.zero_le n)
    rw [(D.fits a b).cut 0 e]
    exact Submodule.mem_top
  rw [← (DG.trivialFib Cochain).cancel_right_of_respectsIso _
    (fullStageWeight _ n (all B _ _) w).hom]
  exact ((DG.trivialFib Cochain).cancel_left_of_respectsIso (fullStageWeight _ n (all A a b) w).hom
    ((f.filteredMap a b).weight w)).mpr (h a b w)

lemma nil_weight (A : FilteredCat c) (a b : A.Obj) {w : Weight} (hw : w ∉ c.weights) :
    IsZero ((A.filtration a b).weight w).S := by
  rw [IsZero.iff_id_eq_zero]
  refine DFunLike.ext _ _ (fun x => Subtype.ext ?_)
  have : x.val ∈ (A.filtration a b).weightSpace w := x.property
  rw [(A.fits a b).mask _ hw] at this
  exact this

lemma stableUnderTruncation_of_unaryWidthOne (e : c.cutoff = some 0) (hx : X.Segal)
    (tiny : UnaryWidthOne X) :
    StableUnderTruncation X where
  segal := hx
  unaryWeakEq x one := by
    apply DG.trivialFib_weakEq
    apply fullStageWeight_trivialFib _ e Function.surjective_id
    intro a b w
    by_cases h : w ∈ c.truncateFirst.weights
    · let : IsIso ((((truncAdj c).unit.app (X.obj x)).filteredMap a b).weight w) :=
        ((X.obj x).reflectFiber c.truncateFirst a b).weight_iso h
      rw [Chains.trivialFib_iff]
      exact ⟨inferInstance, WeakEq.iso _⟩
    have z := nil_weight ((truncateFirst c).obj (X.obj x)) a b h
    rw [Chains.trivialFib_iff]
    refine ⟨z.epi _, Chains.weakEq_of_acyclic _ ?_ (Chains.acyclic_of_zero z)⟩
    by_cases low : w.1 ≤ 1
    · exact Chains.acyclic_of_zero (nil_weight _ _ _ (fun k => h ⟨k, low⟩))
    · exact tiny x one a b w (not_le.mp low)

lemma segal_before {A B : Type*} [Category* A] [MonoidalCategory A] [SymmetricCategory A]
    [Category* B] [MonoidalCategory B] [SymmetricCategory B] [Relative A] [Relative B]
    {F : A ⥤ B} [F.Braided] (detect : ∀ ⦃x y : A⦄ (f : x ⟶ y), WeakEq (F.map f) ↔ WeakEq f)
    {X : SplitDiagram J A} (h : ((post J F).obj X).Segal) : X.Segal := by
  intro _ _ _ _ _ d
  have w := h d
  rw [post_obj_split, (WeakEq.iso _).left, detect] at w
  exact w

variable {C D : SplitDiagram J DG.DGCat} {w : DerivedHom C D}
  {T : BigradedTarget J} {r : WeightZeroMap C T}

lemma FirstPresentation.extendFactorization (p : FirstPresentation w)
    (K : SecondLift p.weightZeroIso r) :
    Nonempty (ComparisonFactorization w r) :=
  p.constructFactorization K admitsProlongation (stableUnderTruncation_of_unaryWidthOne rfl K.segal
      K.unaryWidthOne)
    (segal_before (F := secondGrTrunc) (fun _ _ _ => weakEq_grading _ _)
      ((segal_iso K.gradedMap).mp (K.segal.post (homotopical_truncateFirst _))))

end

end OAI.CategoryTheory.FilteredDG.FilteredExtension

/-! ## Arrow filtration -/

namespace OAI.CategoryTheory.FilteredDG.FilteredExtension

noncomputable section

set_option backward.isDefEq.respectTransparency false

open _root_.CategoryTheory MonoidalCategory Category DG FilteredCat DG.SplitDiagram
  OAI.Algebra.BigradedComplex BigradedDG

lemma mem_weightZero {V : Cochain} {P : WeightFiltration V} {c : GradingBounds} (fit : P.Fits c)
    (hc : c.weights ⊆ {0}) (x : V) : x ∈ P.weightSpace 0 := by
  induction x using P.induction with
  | zero => exact zero_mem _
  | add x y hx hy => exact add_mem hx hy
  | weight w x hx =>
    by_cases h : w ∈ c.weights
    · rwa [show w = 0 from hc h] at hx
    rw [fit.mask w h] at hx
    rw [show x = 0 from hx]; exact zero_mem _

lemma mem_succStage {V : Cochain} {P : WeightFiltration V} {c : GradingBounds} (fit : P.Fits c)
    (e : c.AtCutoff 1) (n : ℕ) (x : V) : x ∈ P.F (n+1) := by
  obtain ⟨k, eq, hk⟩ := e
  apply P.F_mono (show k ≤ n+1 by omega)
  rw [fit.cut k eq]
  exact Submodule.mem_top

namespace ArrowFiltration
open Functor Functor.LaxMonoidal

abbrev zeroFunctor := zeroPiece GradingBounds.arrow

abbrev totalFunctor := total GradingBounds.arrow

lemma zero_eigenspace (A : FilteredCat GradingBounds.arrow) (a b : A.Obj) (x) :
    x ∈ (A.filtration a b).weightSpace 0 :=
  mem_weightZero (A.fits a b) (fun _ h => h) x

lemma weightOperator (A : FilteredCat GradingBounds.arrow) (a b : A.Obj) (x) :
    (A.filtration a b).weightOperator x = x := by
  rw [mem_eigenspace.mp (zero_eigenspace A a b x), eigenvalue_zero, one_smul]

abbrev inc (A : FilteredCat GradingBounds.arrow) : zeroFunctor.obj A ⟶ A.underlying :=
  (zeroIncl GradingBounds.arrow).app A

local instance (A : FilteredCat GradingBounds.arrow) : Mono (inc A) :=
  (HomSubcategory.zeroPiece GradingBounds.arrow).incl_mono _

lemma preservesStage {D : DG.DGCat} (B : FilteredCat GradingBounds.arrow)
    (f : D ⟶ zeroFunctor.obj B)
    (g : D ⟶ B.underlying) (e : f ≫ inc B = g)
    (a b : D.Obj) (x) :
    g.map a b x ∈ (B.filtration (g.obj a) (g.obj b)).F 0 := by
  subst g
  exact (f.map a b x).property.1

def lift {A B : FilteredCat GradingBounds.arrow} (f : zeroFunctor.obj A ⟶ zeroFunctor.obj B)
    (g : A.underlying ⟶ B.underlying)
    (e : f ≫ inc B = inc A ≫ g) : A ⟶ B where
  underlying := g
  filteredMap a b := {
    weightOperator := by intro x; rw [weightOperator,weightOperator]
    mem := by
      rintro (_|n) x hx
      · exact preservesStage B f _ e a b ⟨x, hx, zero_eigenspace A _ _ _⟩
      · exact mem_succStage (B.fits _ _) ⟨1, rfl, le_rfl⟩ n _
  }

lemma lift_low {A B : FilteredCat GradingBounds.arrow} (f : zeroFunctor.obj A ⟶ zeroFunctor.obj B)
    (g : A.underlying ⟶ B.underlying)
    (e : f ≫ inc B = inc A ≫ g) : zeroFunctor.map (lift f g e) = f :=
  (cancel_mono (inc B)).mp e.symm

open Functor.Monoidal

abbrev SourceIso (C : DG.DGCat) (A : FilteredCat GradingBounds.arrow) := C ≅ zeroFunctor.obj A

variable {C D : DG.DGCat} {A B : FilteredCat GradingBounds.arrow}

def toTotal (i : SourceIso C A) : C ⟶ A.underlying :=
  i.hom ≫ inc A

def pairSourceIso (i : SourceIso C A) (j : SourceIso D B) :
    SourceIso (C ⊗ D) (A ⊗ B) :=
  tensorIso i j ≪≫ μIso zeroFunctor A B

def oneSourceIso : SourceIso (𝟙_ DG.DGCat) (𝟙_ (FilteredCat GradingBounds.arrow)) :=
  εIso zeroFunctor

lemma pair_toTotal (i : SourceIso C A) (j : SourceIso D B) :
    toTotal (pairSourceIso i j) = toTotal i ⊗ₘ toTotal j := by
  have h : (μIso zeroFunctor A B).hom ≫ inc (A ⊗ B) =
      (inc A ⊗ₘ inc B) ≫ 𝟙 (A.underlying ⊗ B.underlying) :=
    zeroPiece_isMonoidal.tensor A B
  change ((i.hom ⊗ₘ j.hom) ≫ (μIso zeroFunctor A B).hom) ≫ _ = _
  rw [assoc, h, comp_id, tensorHom_comp_tensorHom]
  rfl

lemma one_toTotal : toTotal oneSourceIso = 𝟙 (𝟙_ DG.DGCat) :=
  zeroPiece_isMonoidal.unit

def inducedMap (i : SourceIso C A) (j : SourceIso D B) (f : C ⟶ D) (g : A.underlying ⟶ B.underlying)
    (e : f ≫ toTotal j = toTotal i ≫ g) : A ⟶ B :=
  lift (i.inv ≫ f ≫ j.hom) g (by
    unfold toTotal at e
    rw [assoc, assoc, e, assoc, Iso.inv_hom_id_assoc])

lemma inducedMap_low (i : SourceIso C A) (j : SourceIso D B) (f : C ⟶ D)
    (g : A.underlying ⟶ B.underlying)
    (e : f ≫ toTotal j = toTotal i ≫ g) :
    i.hom ≫ zeroFunctor.map (inducedMap i j f g e) = f ≫ j.hom := by
  rw [inducedMap, lift_low, Iso.hom_inv_id_assoc]

def inducedMapIso (i : SourceIso C A) (j : SourceIso D B) (f : C ≅ D)
    (g : A.underlying ≅ B.underlying)
    (e : f.hom ≫ toTotal j = toTotal i ≫ g.hom) :
    A ≅ B where
  hom := inducedMap i j f.hom g.hom e
  inv := inducedMap j i f.inv g.inv (by
    rw [Iso.inv_comp_eq, ← assoc, e, assoc, g.hom_inv_id, comp_id])
  hom_inv_id := FilteredCat.hom_ext g.hom_inv_id
  inv_hom_id := FilteredCat.hom_ext g.inv_hom_id

def imageFiltration {V W : Cochain} (f : V ⟶ W) : WeightFiltration W where
  weightOperator := 𝟙 _
  span := (WeightFiltration.plain W).span
  F
  | 0 => LinearMap.range f.map
  | _+1 => ⊤
  F_mono := by
    rintro a (_|b) e
    · obtain rfl := Nat.eq_zero_of_le_zero e
      exact le_rfl
    exact le_top
  exhaustive _ := ⟨1, Submodule.mem_top⟩
  weightOperator_mem _ _ h := h
  stable := by
    rintro (_|n) i y
    · rintro ⟨x, rfl⟩
      exact ⟨_, hom_proj f i x⟩
    exact fun _ => Submodule.mem_top
  diff_mem := by
    rintro (_|n) y
    · rintro ⟨x, rfl⟩; exact ⟨_, f.comm x⟩
    exact fun _ => Submodule.mem_top

def arrowModel (f : C ⟶ D) : FilteredCat GradingBounds.arrow where
  underlying := DG.relabel (objectsFunctor.map f)
  filtration a b := imageFiltration (f.map a b)
  weightOperator_comp _ _ _ _ _ := rfl
  weightOperator_unit _ := rfl
  unit_mem a := ⟨_, f.map_unit a⟩
  comp_mem := by
    rintro a b d m (_|n) x y hx hy
    · cases m with
      | succ => exact Submodule.mem_top
      | zero =>
        obtain ⟨s, rfl⟩ := hx
        obtain ⟨t, rfl⟩ := hy
        exact ⟨_, f.map_comp s t⟩
    exact Submodule.mem_top
  fits _ _ := {
    mask := (WeightFiltration.plain_fits GradingBounds.arrow).mask
    cut := by intro _ e; cases e; rfl
  }

def sourceMap (f : C ⟶ D) : C ⟶ zeroFunctor.obj (arrowModel f) :=
  ((HomSubcategory.zeroPiece GradingBounds.arrow).slice (arrowModel f)).lift
    (DG.relabelLift (objectsFunctor.map f) f (𝟙 _) (id_comp _)) id
    (fun _ => rfl) (fun a b x => ⟨⟨x, rfl⟩, zero_eigenspace (arrowModel f) a b _⟩)

lemma iso_sourceMap (f : C ⟶ D) (h : ∀ a b, Function.Injective (f.map a b)) :
    IsIso (sourceMap f) := by
  apply DGCat.iso_of _ Function.bijective_id
  rintro a b _ _ rfl rfl
  change IsIso (C := Cochain) ((sourceMap f).map a b)
  rw [Chains.iso_iff]
  constructor
  · exact fun x y e => h a b (congrArg Subtype.val e)
  · intro y
    obtain ⟨x, e⟩ := y.property.1
    exact ⟨x, Subtype.ext e⟩

variable {J : Type} [SmallCategory J] [HasProjections J]
  {X Z : SplitDiagram J DG.DGCat}
  (f : X ⟶ Z)
  (h : ∀ x a b, Function.Injective ((f.app x).map a b))

abbrev relabelTarget := Z.relabel ((SplitDiagram.objects J).map f)

abbrev liftSource : X ⟶ relabelTarget f :=
  Z.relabelLift _ f (𝟙 _) (id_comp _)

include h

def sourceIsoAt (x : J) : SourceIso (X.obj x) (arrowModel (f.app x)) :=
  letI := iso_sourceMap _ (h x)
  asIso (sourceMap (f.app x))

lemma sourceIsoAt_toTotal (x : J) : toTotal (sourceIsoAt f h x) = (liftSource f).app x := rfl

def activeMap {x y : J} {u : x ⟶ y} (a : Active u) : arrowModel (f.app x) ⟶ arrowModel (f.app y) :=
  inducedMap (sourceIsoAt f h x) (sourceIsoAt f h y) (X.map a) ((relabelTarget f).map a)
    ((liftSource f).natural a)

def unitIso {x : J} (b : IsEmpty (Slot x)) :
    arrowModel (f.app x) ≅ 𝟙_ (FilteredCat GradingBounds.arrow) :=
  inducedMapIso (sourceIsoAt f h x) oneSourceIso (X.unit b) ((relabelTarget f).unit b)
    (by rw [one_toTotal, comp_id]; exact ((liftSource f).unit b).symm)

def splitMap {x y z : J} {p : x ⟶ y} {q : x ⟶ z} (d : Cuts p q) :
    arrowModel (f.app x) ⟶ arrowModel (f.app y) ⊗ arrowModel (f.app z) :=
  inducedMap (sourceIsoAt f h x) (pairSourceIso (sourceIsoAt f h y) (sourceIsoAt f h z)) (X.split d)
    ((relabelTarget f).split d)
    (by rw [pair_toTotal]; exact ((liftSource f).split d).symm)

def arrows : SplitDiagram J (FilteredCat GradingBounds.arrow) where
  obj x := arrowModel (f.app x)
  map := activeMap f h
  unit := unitIso f h
  split := splitMap f h
  map_id x := FilteredCat.hom_ext ((relabelTarget f).map_id x)
  map_comp a b := FilteredCat.hom_ext ((relabelTarget f).map_comp a b)
  unit_natural a i j := FilteredCat.hom_ext ((relabelTarget f).unit_natural a i j)
  natural c d a l r i j := FilteredCat.hom_ext ((relabelTarget f).natural c d a l r i j)
  flip d := FilteredCat.hom_ext ((relabelTarget f).flip d)
  cons d e b := FilteredCat.hom_ext ((relabelTarget f).cons d e b)
  coassoc l r s t i j k := FilteredCat.hom_ext ((relabelTarget f).coassoc l r s t i j k)

def sourceComparison : X ⟶ (post J zeroFunctor).obj (arrows f h) where
  app x := (sourceIsoAt f h x).hom
  natural a := by
    change _ = _ ≫ zeroFunctor.map (activeMap f h a)
    rw [activeMap, inducedMap_low]
  unit {x} b := by
    rw [post_obj_unit, ← assoc]
    have e : (sourceIsoAt f h x).hom ≫ zeroFunctor.map (unitIso f h b).hom =
        (X.unit b).hom ≫ oneSourceIso.hom := by
      dsimp only [unitIso, inducedMapIso]
      rw [inducedMap_low]
    erw [e, assoc, show oneSourceIso.hom ≫ _ = _ from (εIso zeroFunctor).hom_inv_id, comp_id]
  split {x a b _ _} d := by
    rw [post_obj_split, ← assoc]
    have e : (sourceIsoAt f h x).hom ≫ zeroFunctor.map (splitMap f h d) =
        X.split d ≫ ((sourceIsoAt f h a).hom ⊗ₘ (sourceIsoAt f h b).hom) ≫
          (μIso zeroFunctor _ _).hom :=
      by rw [splitMap,inducedMap_low]; rfl
    erw [e, assoc, assoc,
      show (μIso zeroFunctor _ _).hom ≫ _ = _ from (μIso zeroFunctor _ _).hom_inv_id, comp_id]

lemma sourceComparison_iso : IsIso (sourceComparison f h) := by
  have (x : J) : IsIso ((sourceComparison f h).app x) :=
    inferInstanceAs (IsIso (sourceIsoAt f h x).hom)
  exact iso_of_iso_apps _

abbrev toTarget : relabelTarget f ⟶ Z :=
  Z.relabelMap _

def targetComparison : (post J totalFunctor).obj (arrows f h) ⟶ Z where
  app x := (toTarget f).app x
  natural a := (toTarget f).natural a
  unit b := by
    rw [post_obj_unit]
    change _ = ((relabelTarget f).unit b).hom ≫ 𝟙 _
    rw [comp_id]
    exact (toTarget f).unit b
  split d := by
    rw [post_obj_split]
    change _ = ((relabelTarget f).split d ≫ 𝟙 _) ≫ _
    rw [comp_id]
    exact (toTarget f).split d

lemma targetComparison_comp :
    sourceComparison f h ≫ zeroInclusion (arrows f h) ≫ targetComparison f h = f :=
  SplitDiagram.Hom.ext (funext fun x => by
    change (sourceIsoAt f h x).hom ≫ inc _ ≫ (toTarget f).app x = _
    rw [← assoc, ← toTotal, sourceIsoAt_toTotal]
    rfl)

lemma exists_arrowFiltration :
    ∃ (U : SplitDiagram J (FilteredCat .arrow))
      (i : X ≅ postObj (zeroPiece _) U)
      (j : postObj (total _) U ⟶ Z),
      (∀ x a b, IsIso (C := Cochain) ((j.app x).map a b)) ∧
      i.hom ≫ zeroInclusion U ≫ j = f := by
  let := sourceComparison_iso f h
  refine ⟨arrows f h, asIso (sourceComparison f h), targetComparison f h, ?_,
      targetComparison_comp f h⟩
  intro x a b
  change IsIso (C := Cochain) (𝟙 _)
  infer_instance

end ArrowFiltration

end

end OAI.CategoryTheory.FilteredDG.FilteredExtension
