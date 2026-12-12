import OAI.CategoryTheory.BigradedDG.SquareZero.GradedComparisons
import OAI.CategoryTheory.BigradedDG.SquareZero.MarkingTransport
import OAI.CategoryTheory.FilteredDG.FilteredExtension.Truncation

/-!
Passing to each square-zero component yields the graded realization of a filtered comparison.
-/

/-! ## Passing through square-zero -/

namespace OAI.CategoryTheory.BigradedDG.SquareZero

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option genInjectivity false

open DG _root_.CategoryTheory MonoidalCategory
open BigradedDG

variable {J : Type} [SmallCategory J] [HasProjections J]

open FilteredDG
variable {c : GradingBounds}

open Category
open Function (Bijective Injective Surjective)
open FilteredDG.FilteredExtension

attribute [local instance] DGCat.relativeDK
attribute [local instance] truncateFirst_tensorCompatible

variable {A : SplitDiagram J DG.DGCat}

lemma DescendsQuasiIso.post {V W X Y : Cochain} {f : V ⟶ W} {g : V ⟶ X}
    (h : DescendsQuasiIso f g) {e : X ⟶ Y} (w : e.QuasiIso) :
    DescendsQuasiIso f (g ≫ e) := by
  obtain ⟨s, q, b, rfl⟩ := h
  exact ⟨s, q ≫ e, (quasiIso_comp_left b _).mpr w, (assoc ..).symm⟩

section

variable {U V : SplitDiagram J (FilteredCat c)} {t : BaseMap A (filteredDiagram U)}
  {u : BaseMap A (filteredDiagram V)}
  {s s' : Extension A} {n : ℕ}

structure GradedRealization (t : BaseMap A (filteredDiagram U)) (s : Extension A) (n : ℕ) where
  marking : Marking t s
  weightOne : marking.HasWeight n
  gradedQuasiIso (x i j) : (marking.gradedMap n x i j).QuasiIso

def GradedRealization.prefixing (m : Marking t s) (p : m.HasWeight n) (r : GradedRealization u s' n)
    (f : s.Hom s')
    (h : ∀ x i j, DescendsQuasiIso (m.gradedMap n x i j) (f.app true x i j)) :
    GradedWitness t u n where
  s := s
  L := m
  R := r.marking.pre f
  left := p
  right x i j _ := r.weightOne x i j _
  descendsQuasiIso x i j := (h x i j).post (r.gradedQuasiIso x i j)

lemma RegularGrade.regularBase (r : RegularGrade t n) : RegularBase t :=
  ⟨fun _ => r.bij, fun _ => r.concentrated⟩

def RegularGrade.gradedRealization (r : RegularGrade t n) :
    GradedRealization t r.homogeneousExtension n where
  marking := r.marking
  weightOne _ _ _ v := v.2
  gradedQuasiIso x i j := by
    change (includeWeight (t.bifiltration i j) (idealGrade n) ≫ proj _ _).QuasiIso
    rw [includeWeight_proj]
    exact WeakEq.id (weightSpace (t.bifiltration i j) (idealGrade n))

lemma Marking.gradedMap_val {m : Marking t s} (h : m.HasWeight n) (x i j v) :
    (m.gradedMap n x i j v).val = m.realizeHom true x i j v :=
  Chains.app_eq v (m.gradedMap_includeWeight h x i j)

lemma Marking.gradedMap_zero {m : Marking t s} (h : m.HasWeight n) (x i j v) :
    m.gradedMap n x i j v = 0 ↔ m.realizeHom true x i j v = 0 := by
  rw [← Marking.gradedMap_val h]
  exact Subtype.ext_iff

lemma BaseMap.weightZeroMap_bij {x : J} {i j : Label A x}
    (h : ∀ v, t.homMap i j v = 0 → v = 0)
    (k : ∀ y, y ∈ (t.bifiltration i j).weightSpace 0 → ∃ v, t.homMap i j v = y) :
    Bijective (t.weightZeroMap i j) := by
  refine ⟨(injective_iff_map_eq_zero _).mpr
    (fun v e => h v (congrArg Subtype.val e)), fun y => ?_⟩
  obtain ⟨v, hv⟩ := k y.val y.property
  exact ⟨v, Subtype.ext hv⟩

end

variable {M : TruncatedModel J} {g : WeightZeroIso A M}
  {T : BigradedTarget J} {a : A ⟶ T.postObj (FilteredCat.weightZero _)} {h : BaseEquivalence a}

namespace FilteredRealization

variable {b : ExtensionFiltration A} (Y : FilteredRealization b)

abbrev orderZeroMap := Y.baseMap.orderZeroPart Y.orderZero

lemma fits (x i j) :
    (Y.baseMap.bifiltration (x := x) i j).Fits twoStepWeight :=
  (Y.filteredRealization.obj x).fits ..

lemma orderZero_weight (x i j z) (w : z ∈ (Y.baseMap.bifiltration (x := x) i j).weightSpace 0) :
    z ∈ (Y.baseMap.bifiltration i j).F 0 := by
  obtain ⟨v, rfl⟩ := Y.homMap_full x i j z w
  exact Y.orderZero ..

abbrev collapsedDiagram := Y.filteredRealization.postObj (FilteredCat.collapse twoStepWeight)

abbrev collapsedMap : A ⟶ Y.collapsedDiagram.postObj (FilteredCat.weightZero _) :=
  Y.orderZeroMap ≫ FilteredCat.collapseMap Y.filteredRealization

abbrev collapsedBase := SquareZero.baseMap Y.collapsedMap

lemma collapsedBase_bijectiveLabels : Y.collapsedBase.BijectiveLabels := Y.labels

lemma weightZero_homMap (x i j v) :
    Y.collapsedBase.homMap (x := x) i j v = Y.baseMap.homMap i j v :=
  rfl

lemma weightZero_regularBase : RegularBase Y.collapsedBase where
  bijectiveBase x i j := by
    apply BaseMap.weightZeroMap_bij
    · intro v e
      rw [weightZero_homMap] at e
      exact Y.homMap_mono x i j (e.trans (map_zero _).symm)
    · intro z w
      obtain ⟨v, e⟩ := Y.homMap_full x i j z w
      exact ⟨v, (Y.weightZero_homMap ..).trans e⟩
  concentrated x i j w fst ne :=
    (Y.fits x i j).mask _ (fun h => ne (Prod.ext fst h.1))

def collapsedTransfer :
    MarkingTransfer (ofWeightPreserving _ (collapseMap_preservesWeights twoStepWeight))
      Y.collapsedBase Y.marking 0 where
  labels_eq _ _ := rfl
  respectsBase x i j v := (Y.weightZero_homMap x i j v).symm
  realizeHom := Y.marking.realizeHom
  respectsRealization _ _ _ _ _ := rfl

def collapsedMarking : Marking Y.collapsedBase b.all :=
  Y.collapsedTransfer.transferMarking

lemma collapsedMarking_homMap : Y.collapsedMarking.HasWeight 0 := Y.weightOne

lemma collapsedMarking_full (x i j) :
    Bijective (Y.collapsedMarking.gradedMap 0 x i j) := by
  constructor
  · refine (injective_iff_map_eq_zero _).mpr (fun v e => ?_)
    have z : Y.marking.realizeHom true x i j v = 0 :=
      (Marking.gradedMap_zero Y.collapsedMarking_homMap ..).mp e
    exact Y.realizeHom_mono x i j (z.trans (map_zero _).symm)
  · intro y
    obtain ⟨v, hv⟩ := Y.realizeHom_full x i j y.val y.property
    exact ⟨v, Subtype.ext ((Marking.gradedMap_val Y.collapsedMarking_homMap x i j v).trans hv)⟩

abbrev gradedDiagram := Y.filteredRealization.postObj FilteredCat.secondGrTrunc

abbrev gradedMap : A ⟶ Y.gradedDiagram.postObj (FilteredCat.weightZero _) :=
  Y.orderZeroMap ≫ FilteredCat.leadMap shortSecondShift Y.filteredRealization

abbrev gradedBase := SquareZero.baseMap Y.gradedMap

lemma gradedBase_bijectiveLabels : Y.gradedBase.BijectiveLabels := Y.labels

lemma top_homMap (x i j v) :
    LeadingTerm (Y.baseMap.bifiltration (x := x) i j) 0 (Y.baseMap.homMap i j v)
      (Y.gradedBase.homMap i j v) :=
  ⟨Y.orderZero .., rfl⟩

lemma top_regularBase : RegularBase Y.gradedBase where
  bijectiveBase x i j := by
    apply BaseMap.weightZeroMap_bij
    · intro v e
      have z : Y.baseMap.homMap i j v = 0 := (Y.top_homMap ..).vanishes.mp e
      exact Y.homMap_mono x i j (z.trans (map_zero _).symm)
    · intro y w
      obtain ⟨z, h, k⟩ := LeadingTerm.lift (m := 0) (n := 0) (Y.fits x i j) w
      obtain ⟨v, rfl⟩ := Y.homMap_full x i j z k
      exact ⟨v, (Y.top_homMap x i j v).unique h⟩
  concentrated x i j := LeadingTerm.concentrated (Y.fits x i j) (Y.orderZero_weight x i j)

def gradedTransfer (n) :
    MarkingTransfer (leading shortSecondShift) Y.gradedBase (Y.filteredMarking n) n where
  labels_eq _ _ := rfl
  respectsBase := Y.top_homMap
  realizeHom w _ i j :=
    leadingPart (Y.baseMap.bifiltration i j) (componentOrder n w) _ (Y.filteredMarking_bounded n w i j)
  respectsRealization w _ i j v := leadingPart_spec _ _ _ (Y.filteredMarking_bounded n w i j) v

def gradedMarking (n) : Marking Y.gradedBase (b.part n) :=
  (Y.gradedTransfer n).transferMarking

lemma gradedDiagram_gradedMarking (n x i j v) :
    LeadingTerm (Y.baseMap.bifiltration i j) n ((Y.filteredMarking n).realizeHom true x i j v)
      ((Y.gradedMarking n).realizeHom true x i j v) :=
  (Y.gradedTransfer n).respectsRealization true x i j v

lemma gradedMarking_homMap (n) : (Y.gradedMarking n).HasWeight n :=
  fun _ i j v => (Y.gradedDiagram_gradedMarking ..).ofWeightPreserving
    (Y.filteredMarking_weightOne n i j v)

abbrev leadingMap (n x i j) :=
  (Y.gradedMarking n).gradedMap n x i j

lemma gradedMarking_full (n x i j) : Surjective (Y.leadingMap n x i j) := by
  intro y
  obtain ⟨z, f, w⟩ := LeadingTerm.lift (m := 1) (n := n) (Y.fits x i j) y.property
  obtain ⟨v, rfl⟩ := Y.filteredMarking_full n i j z w f.bounded
  exact ⟨v, Subtype.ext
    ((Marking.gradedMap_val (Y.gradedMarking_homMap n) x i j v).trans ((Y.gradedDiagram_gradedMarking ..).unique f))⟩

lemma leadingMap_zero (n x i j v) :
    Y.leadingMap n x i j v = 0 ↔
      (Y.filteredMarking n).realizeHom true x i j v ∈ ((Y.baseMap.bifiltration i j).below n).σ :=
  (Marking.gradedMap_zero (Y.gradedMarking_homMap n) ..).trans
    (Y.gradedDiagram_gradedMarking ..).vanishes

lemma gradedMarking_zero (x i j) : Bijective (Y.leadingMap 0 x i j) := by
  refine ⟨(injective_iff_map_eq_zero _).mpr (fun v e => ?_), Y.gradedMarking_full 0 x i j⟩
  have z : (Y.filteredMarking 0).realizeHom true x i j v = 0 := (Y.leadingMap_zero ..).mp e
  exact Y.filteredMarking_mono 0 i j (z.trans (map_zero _).symm)

lemma gradedMarking_succ (n x i j v) :
    Y.leadingMap (n+1) x i j v = 0 ↔ ∃ z, (b.up n).app true x i j z = v :=
  (Y.leadingMap_zero ..).trans (Y.filteredMarking_kernel ..)

end FilteredRealization

lemma Concentrated.shave {X Y : Cochain} {P : WeightFiltration X} {Q : WeightFiltration Y}
    (p : Concentrated P) (l : SplitTruncation c P Q) : Concentrated Q := by
  intro w h ne
  apply le_bot_iff.mp
  intro y hy
  have e : l.sectionMap y = 0 := (p w h ne).le (l.preservesWeights.eigenspace hy)
  change y = 0
  rw [← l.split y, e, map_zero]

namespace Restriction

variable {U : SplitDiagram J (FilteredCat c)} (f : A ⟶ U.postObj (FilteredCat.weightZero _))

abbrev span := f ≫ truncWeightZeroMap U

abbrev restrictedBase : BaseMap A (filteredDiagram (U.postObj (truncateFirst c))) :=
  baseMap (span f)

abbrev trim (x i j) : SplitTruncation c.truncateFirst
    ((baseMap f).bifiltration (x := x) i j)
    ((restrictedBase f).bifiltration i j) :=
  (U.obj x).reflectFiber c.truncateFirst _ _

abbrev gradeTransport (c : GradingBounds) : GradeTransport (truncateFirst c) :=
  ofWeightPreserving _ (reflectionMap_preservesWeights c c.truncateFirst)

lemma seen_weightZeroMap (x i j) :
    (restrictedBase f).weightZeroMap i j = (baseMap f).weightZeroMap i j ≫
      (trim f x i j).filteredMap.weight 0 :=
  DFunLike.ext _ _ fun _ => rfl

lemma regularBase (h : RegularBase (baseMap f)) : RegularBase (restrictedBase f) where
  concentrated x i j := (h.concentrated x i j).shave (trim f x i j)
  bijectiveBase x i j := by
    rw [seen_weightZeroMap]
    exact ((Chains.iso_iff _).mp ((trim f x i j).weight_iso c.truncateFirst.zero_mem)).comp
      (h.bijectiveBase x i j)

lemma dense (h : ∀ x, DGCat.EssSurjH₀ (f.app x)) : (restrictedBase f).EssentiallySurjective := by
  apply baseMap_dense
  intro x y
  obtain ⟨i, e⟩ := h x y
  exact ⟨i, e.map (DGCat.quasiFunctor ((truncWeightZeroMap U).app x))⟩

variable {s : Extension A} {n : ℕ} (m : GradedRealization (baseMap f) s n)

def markingTransfer : MarkingTransfer (gradeTransport c) (restrictedBase f) m.marking n where
  labels_eq _ _ := rfl
  respectsBase _ _ _ _ := rfl
  realizeHom w x i j := m.marking.realizeHom w x i j ≫ (trim f x i j).proj
  respectsRealization _ _ _ _ _ := rfl

def restrictedMarking : Marking (restrictedBase f) s := (markingTransfer f m).transferMarking

lemma weightOne : (restrictedMarking f m).HasWeight n :=
  fun x i j v => (trim f x i j).filteredMap.eigenspace (m.weightOne x i j v)

lemma gradedQuasiIso (x i j) :
    (restrictedMarking f m).gradedMap n x i j =
      m.marking.gradedMap n x i j ≫ (trim f x i j).filteredMap.weight (idealGrade n) := by
  refine DFunLike.ext _ _ (fun v => Subtype.ext
    ((Marking.gradedMap_val (weightOne f m) x i j v).trans ?_))
  exact congrArg (trim f x i j).proj (Marking.gradedMap_val m.weightOne x i j v).symm

def gradedRealization (w : idealGrade n ∈ c.truncateFirst.weights) :
    GradedRealization (restrictedBase f) s n where
  marking := restrictedMarking f m
  weightOne := weightOne f m
  gradedQuasiIso x i j := by
    rw [gradedQuasiIso]
    have := (trim f x i j).weight_iso w
    exact (quasiIso_comp_left (m.gradedQuasiIso x i j) _).mpr
      (WeakEq.iso ((trim f x i j).filteredMap.weight _))

end Restriction

lemma GradedComparison.exists_iso_over_base {U V : SplitDiagram J (FilteredCat c)}
    {a : A ⟶ U.postObj (FilteredCat.weightZero _)} {b : A ⟶ V.postObj (FilteredCat.weightZero _)}
    (k : GradedComparison (baseMap a) (baseMap b)) (p : (baseMap a).BijectiveLabels)
      (q : (baseMap b).EssentiallySurjective) :
    ∃ j : DerivedHom V U, IsIso j ∧ ho b ≫ (FilteredCat.homotopical_weightZero _).hoPostSplit j =
      ho a := by
  obtain ⟨f, w, e⟩ := k.comparison p q
  have := w.isIso
  refine ⟨inv (ho f), inferInstance, ?_⟩
  rw [← e, ho_comp, ← Homotopical.hoPostSplit_ho (FilteredCat.homotopical_weightZero _),
    assoc, ← HoAction.comp, IsIso.hom_inv_id, HoAction.id, comp_id]

lemma essentiallySurjective_baseMap (g : WeightZeroIso A M) : (baseMap g.hom).EssentiallySurjective :=
  baseMap_dense (fun x => by
    have := appIso g x
    exact (WeakEq.iso (g.hom.app x)).2)

namespace GradedComparisonLift
variable (b : GradedComparisonLift g h) (Y : FilteredRealization b.filtration)

def west : GradedComparison Y.collapsedBase (baseMap g.hom) where
  twoWeights := ⟨rfl, fun _ w => w.2⟩
  west := Y.weightZero_regularBase
  east := (regularGrade_zero_of_iso g).regularBase
  pair n fee := by
    have : n = 0 := fee.1
    subst n
    exact GradedRealization.prefixing Y.collapsedMarking Y.collapsedMarking_homMap
      (regularGrade_zero_of_iso g).gradedRealization b.totalMap
      (fun x i j => descendsQuasiIso (Y.collapsedMarking_full x i j) (b.quasiIso x i j))

lemma descendsQuasiIso_gradedMarking (n x i j) :
    DescendsQuasiIso (Y.leadingMap n x i j) ((b.stepMap n).app true x i j) := by
  cases n with
  | zero => exact descendsQuasiIso (Y.gradedMarking_zero x i j) (b.zero x i j)
  | succ n =>
    exact (b.succ n x i j).descendsQuasiIso (Y.gradedMarking_full (n+1) x i j)
      (Y.gradedMarking_succ n x i j)

def east : GradedComparison Y.gradedBase (Restriction.restrictedBase a) where
  twoWeights := ⟨rfl, fun _ w => w.2⟩
  west := Y.top_regularBase
  east := Restriction.regularBase a (h.level 0).regularBase
  pair n fee :=
    GradedRealization.prefixing (Y.gradedMarking n) (Y.gradedMarking_homMap n)
      (Restriction.gradedRealization a (h.level n).gradedRealization fee) (b.stepMap n) (descendsQuasiIso_gradedMarking b Y n)

include Y in
lemma has_passage (s : T.Segal) (t : FilteredExtension.UnaryWidthOne T) :
    Nonempty (FilteredExtension.SecondLift g (ho a)) := by
  obtain ⟨l, hl, lop⟩ :=
    (west b Y).exists_iso_over_base Y.collapsedBase_bijectiveLabels (essentiallySurjective_baseMap g)
  obtain ⟨r, hr, rop⟩ :=
    (east b Y).exists_iso_over_base Y.gradedBase_bijectiveLabels (Restriction.dense a h.ess)
  refine ⟨{ segal := s, unaryWidthOne := t, filteredLift := Y.filteredRealization
            zeroPieceMap := ho Y.orderZeroMap
            collapseMap := l, gradedMap := r, collapseMap_iso := hl, gradedMap_iso := hr
            below := ?_, graded_comm := ?_ }⟩
  · rw [← ho_comp]
    exact lop
  · rw [← assoc, ← ho_comp, ← ho_comp]
    exact rop

def passage (s : T.Segal) (t : FilteredExtension.UnaryWidthOne T) :
    FilteredExtension.SecondLift g (ho a) :=
  (has_passage b b.filtration.realization s t).some

end GradedComparisonLift

end

end OAI.CategoryTheory.BigradedDG.SquareZero
