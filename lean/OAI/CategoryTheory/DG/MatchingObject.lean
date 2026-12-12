import OAI.CategoryTheory.DG.SubsetDiagram.Factorization
import OAI.CategoryTheory.DG.SubsetProbe

/-!
Compatible values on proper binary cuts describe the matching object independently of the chosen
subset probe.
-/

namespace OAI.CategoryTheory.DG

noncomputable section

open _root_.CategoryTheory Category Functor MonoidalCategory Limits

universe v v' u u'

variable {J : Type u} [Category.{v} J] [HasProjections J]
variable {I : Type} [Finite I]

namespace SubsetProbe

variable (P : SubsetProbe I J)
variable {x a b : Set I}

lemma factors (ha : a ⊆ x) (hb : b ⊆ x) (f : P.obj b ⟶ P.obj a)
    (e : P.proj hb ≫ f = P.proj ha) :
    ∃ h : a ⊆ b, f = P.proj h := by
  have incl : a ⊆ b := by
    intro i hi
    rw [← P.proj_live hb ⟨i, ha hi⟩]
    exact live_comp_le _ f (e.symm ▸ (P.proj_live ha ⟨i, ha hi⟩).mpr hi)

  have := HasProjections.proj_epi (P.good hb)
  exact ⟨incl, (cancel_epi (P.proj hb)).mp (e.trans (P.proj_comp hb incl).symm)⟩

lemma ternary
    {motive : ∀ {a b c ab bc : J} {i : P.obj x ⟶ ab} {j : P.obj x ⟶ bc}
      {p : ab ⟶ a} {q : ab ⟶ b} {r : bc ⟶ b} {s : bc ⟶ c}
      {l : P.obj x ⟶ a} {h : P.obj x ⟶ c},
      Cuts i h → Cuts l j → Cuts p q → Cuts r s → Prop}
    (step : ∀ {a b c ab bc} (d : DisjointUnion x ab c) (e : DisjointUnion x a bc)
      (f : DisjointUnion ab a b) (g : DisjointUnion bc b c),
      motive (P.cuts d) (P.cuts e) (P.cuts f) (P.cuts g)) :
    ∀ {ab c} {i : P.obj x ⟶ ab} {h : P.obj x ⟶ c} (d : Cuts i h)
      {a b} {p : ab ⟶ a} {q : ab ⟶ b} (f : Cuts p q)
      {bc} {j : P.obj x ⟶ bc} {l : P.obj x ⟶ a}
      {r : bc ⟶ b} {s : bc ⟶ c}
      (e : Cuts l j) (g : Cuts r s),
      i ≫ p = l → i ≫ q = j ≫ r → j ≫ s = h → motive d e f g := by

  refine @cutCases _ _ _ _ _ P x _ ?_
  intro ab c d
  refine @cutCases _ _ _ _ _ P ab _ ?_
  intro a b f bc j l r s e g
  have hj := e.snd
  revert l r s
  revert bc j hj
  refine @projInduction _ _ _ _ _ P x _ ?_
  intro bc bcsub l r s e g ep eq es
  rw [P.proj_comp] at ep eq
  subst l
  obtain ⟨bsub, rfl⟩ := P.factors _ bcsub r eq.symm
  obtain ⟨csub, rfl⟩ := P.factors _ bcsub s es
  exact step d ((P.cuts_iff _ _).mp e) f ((P.cuts_iff _ _).mp g)

end SubsetProbe

structure ProperCuts {x a b : J} (p : x ⟶ a) (q : x ⟶ b) : Prop extends Cuts p q where
  left : 0 < arity a
  right : 0 < arity b

lemma ProperCuts.flip {x a b : J} {p : x ⟶ a} {q : x ⟶ b} (c : ProperCuts p q) :
    ProperCuts q p :=
  ⟨c.toCuts.flip, c.right, c.left⟩

namespace SubsetProbe

variable (P : SubsetProbe I J)
variable {x a b : Set I}

lemma proper_iff (h : a ⊆ x) (g : b ⊆ x) :
    ProperCuts (P.proj h) (P.proj g) ↔ ProperSplit x a b := by
  have pos (u : Set I) : 0 < arity (P.obj u) ↔ u.Nonempty := by
    rw [P.arity_obj]
    exact Set.ncard_pos
  exact ⟨fun c => ⟨(P.cuts_iff ..).mp c.toCuts, (pos _).mp c.left, (pos _).mp c.right⟩,
    fun q => ⟨P.cuts q.toDisjointUnion, (pos _).mpr q.left, (pos _).mpr q.right⟩⟩

lemma proper (p : ProperSplit x a b) :
    ProperCuts (P.proj p.left_sub) (P.proj p.right_sub) :=
  (P.proper_iff ..).mpr p

def properCases
    {motive : ∀ {a b} {p : P.obj x ⟶ a} {q : P.obj x ⟶ b}, ProperCuts p q → Sort*}
    (step : ∀ {a b} (d : ProperSplit x a b), motive (P.proper d)) :
    ∀ {a b} {p : P.obj x ⟶ a} {q : P.obj x ⟶ b} (d : ProperCuts p q), motive d :=
  fun d =>
    P.cutCases
      (motive := fun {_ _ p q} _ => ∀ d : ProperCuts p q, motive d)
      (fun t d => step ((P.proper_iff t.left_sub t.right_sub).mp d))
      d.toCuts d

lemma properCases_proper
    {motive : ∀ {a b} {p : P.obj x ⟶ a} {q : P.obj x ⟶ b}, ProperCuts p q → Sort*}
    (step : ∀ {a b} (d : ProperSplit x a b), motive (P.proper d))
    (d : ProperSplit x a b) :
    P.properCases (motive := motive) step (P.proper d) = step d := by
  unfold properCases
  rw [P.cutCases_cut (d := d.toDisjointUnion)]

end SubsetProbe

variable {C : Type u'} [Category.{v'} C] [MonoidalCategory C] [SymmetricCategory C]

/-- Compatible family to the proper-cut targets. -/
structure MatchingCone (x : J) (X : SplitDiagram J C) (z : C) where
  val {a b} {p : x ⟶ a} {q : x ⟶ b} (c : ProperCuts p q) :
    z ⟶ X.obj a ⊗ X.obj b
  flip {a b} {p : x ⟶ a} {q : x ⟶ b} (c : ProperCuts p q) :
    val c.flip = val c ≫ (β_ _ _).hom
  coassoc {a b c ab bc} {i : x ⟶ ab} {j : x ⟶ bc}
      {p : ab ⟶ a} {q : ab ⟶ b} {r : bc ⟶ b} {s : bc ⟶ c}
      {l : x ⟶ a} {h : x ⟶ c}
      (d : ProperCuts i h) (e : ProperCuts l j) (f : ProperCuts p q) (g : ProperCuts r s)
      (_ : i ≫ p = l) (_ : i ≫ q = j ≫ r) (_ : j ≫ s = h) :
    val d ≫ X.split f.toCuts ▷ X.obj c ≫ (α_ _ _ _).hom =
      val e ≫ X.obj a ◁ X.split g.toCuts

/-- A functorial choice of matching objects at x. -/
structure MatchingObject (x : J) (C : Type u') [Category.{v'} C]
    [MonoidalCategory C] [SymmetricCategory C] where
  matching : SplitDiagram J C ⥤ C
  cone (X) : MatchingCone x X (matching.obj X)
  comparison (X : SplitDiagram J C) : X.obj x ⟶ matching.obj X
  comparison_val (X) {a b} {p : x ⟶ a} {q : x ⟶ b} (c : ProperCuts p q) :
    comparison X ≫ (cone X).val c = X.split c.toCuts
  map_val {X Y} (g : X ⟶ Y) {a b} {p : x ⟶ a} {q : x ⟶ b} (c : ProperCuts p q) :
    matching.map g ≫ (cone Y).val c =
      (cone X).val c ≫ (g.app a ⊗ₘ g.app b)
  lift {X z} (f : MatchingCone x X z) : z ⟶ matching.obj X
  lift_val {X z} (f : MatchingCone x X z) {a b} {p : x ⟶ a} {q : x ⟶ b} (c : ProperCuts p q) :
    lift f ≫ (cone X).val c = f.val c
  hom_ext {X z} {f g : z ⟶ matching.obj X}
      (eq : ∀ {a b} {p : x ⟶ a} {q : x ⟶ b} (c : ProperCuts p q),
        f ≫ (cone X).val c = g ≫ (cone X).val c) :
      f = g

attribute [reassoc] MatchingCone.flip MatchingCone.coassoc
  MatchingObject.comparison_val MatchingObject.lift_val MatchingObject.map_val

variable {X Y : SplitDiagram J C}

namespace SubsetProbe
variable (P : SubsetProbe I J)
variable {x a b : Set I} {z : C}

def familyOfCone (f : MatchingCone (P.obj x) X z) :
    (P.subsetDiagram X).Family x z where
  val d := f.val (P.proper d)
  flip d := f.flip (P.proper d)
  coassoc d e a b :=
    f.coassoc (P.proper d) (P.proper e) (P.proper a) (P.proper b)
      (P.proj_comp ..)
      ((P.proj_comp ..).trans (P.proj_comp ..).symm)
      (P.proj_comp ..)

def cutMap (f : (P.subsetDiagram X).Family x z)
    {a b} {p : P.obj x ⟶ a} {q : P.obj x ⟶ b}
    (c : ProperCuts p q) : z ⟶ X.obj a ⊗ X.obj b :=
  P.properCases (motive := fun {a b _ _} _ => z ⟶ X.obj a ⊗ X.obj b) (fun d => f.val d) c

lemma cutMap_proper (f : (P.subsetDiagram X).Family x z) (d : ProperSplit x a b) :
    P.cutMap f (P.proper d) = f.val d :=
  P.properCases_proper (motive := fun {a b _ _} _ => z ⟶ X.obj a ⊗ X.obj b)
    (fun d => f.val d) d

lemma cutMap_flip (f : (P.subsetDiagram X).Family x z) :
    ∀ {a b} {p : P.obj x ⟶ a} {q : P.obj x ⟶ b} (c : ProperCuts p q),
      P.cutMap f c.flip = P.cutMap f c ≫ (β_ _ _).hom := by

  refine @properCases _ _ _ _ _ P x _ ?_
  intro a b d
  rw [P.cutMap_proper f d.flip, P.cutMap_proper f d]
  exact f.flip d

def coneOfFamily (v : (P.subsetDiagram X).Family x z) :
    MatchingCone (P.obj x) X z where
  val := P.cutMap v
  flip := P.cutMap_flip v
  coassoc := by
    intro a b c ab bc i j p q r s l h d e f g eq₁ eq₂ eq₃
    refine P.ternary (motive := fun {a b c ab bc i j p q r s l h} _ _ _ _ =>
      ∀ (d : ProperCuts i h) (e : ProperCuts l j) (f : ProperCuts p q) (g : ProperCuts r s),
        P.cutMap v d ≫ X.split f.toCuts ▷ X.obj c ≫ (α_ _ _ _).hom =
          P.cutMap v e ≫ X.obj a ◁ X.split g.toCuts)
      ?_ d.toCuts f.toCuts e.toCuts g.toCuts eq₁ eq₂ eq₃ d e f g
    intro a b c ab bc d e f g hd he hf hg
    let D := (P.proper_iff d.left_sub d.right_sub).mp hd
    let E := (P.proper_iff e.left_sub e.right_sub).mp he
    let F := (P.proper_iff f.left_sub f.right_sub).mp hf
    let G := (P.proper_iff g.left_sub g.right_sub).mp hg
    rw [P.cutMap_proper v D, P.cutMap_proper v E]
    exact v.coassoc D E F G

variable [HasLimitsOfSize.{0, 0} C]

def comparisonCone (x : Set I) (X : SplitDiagram J C) :
    MatchingCone (P.obj x) X ((P.subsetDiagram X).matching x) :=
  P.coneOfFamily {
    val := (P.subsetDiagram X).leg
    flip := (P.subsetDiagram X).leg_flip
    coassoc := (P.subsetDiagram X).leg_assoc
  }

lemma comparisonCone_val (X : SplitDiagram J C) (d : ProperSplit x a b) :
    (P.comparisonCone x X).val (P.proper d) = (P.subsetDiagram X).leg d :=
  P.cutMap_proper _ d

set_option backward.isDefEq.respectTransparency false in
variable (C) in
def matchingObject (x : Set I) : MatchingObject (P.obj x) C where
  matching := P.subsetDiagramFunctor C ⋙ SubsetDiagram.matchingFunctor x
  cone := P.comparisonCone x
  comparison X := (P.subsetDiagram X).toMatching x
  comparison_val X := by
    refine @properCases _ _ _ _ _ P x _ ?_
    intro a b d
    rw [P.comparisonCone_val X d]
    exact (P.subsetDiagram X).toMatching_leg d
  map_val f := by
    refine @properCases _ _ _ _ _ P x _ ?_
    intro a b d
    rw [P.comparisonCone_val _ d, P.comparisonCone_val _ d]
    exact SubsetDiagram.Hom.matching_leg ((P.subsetDiagramFunctor C).map f) d
  lift f := (P.subsetDiagram _).lift (P.familyOfCone f)
  lift_val f := by
    refine @properCases _ _ _ _ _ P x _ ?_
    intro a b d
    rw [P.comparisonCone_val _ d]
    exact (P.subsetDiagram _).lift_leg (P.familyOfCone f) d
  hom_ext eq := by
    refine (P.subsetDiagram _).hom_ext ?_
    intro a b d
    rw [← P.comparisonCone_val _ d]
    exact eq (P.proper d)

end SubsetProbe

namespace MatchingObject

set_option backward.isDefEq.respectTransparency false

variable {x : J}
variable (S T : MatchingObject x C)

@[reassoc]
lemma comparison_nat (f : X ⟶ Y) :
    S.comparison X ≫ S.matching.map f = f.app x ≫ S.comparison Y := by
  apply S.hom_ext
  intro a b p q c
  rw [assoc, assoc, map_val, comparison_val_assoc, comparison_val, f.split]

def comparisonIso (X) : S.matching.obj X ⟶ T.matching.obj X :=
  T.lift (S.cone X)

@[reassoc]
lemma comparisonIso_val (X) {a b} {p : x ⟶ a} {q : x ⟶ b} (c : ProperCuts p q) :
    S.comparisonIso T X ≫ (T.cone X).val c = (S.cone X).val c :=
  T.lift_val _ _

@[reassoc]
lemma comparison_comparisonIso (X) : S.comparison X ≫ S.comparisonIso T X = T.comparison X := by
  apply T.hom_ext
  intros
  rw [assoc, comparisonIso_val, comparison_val, comparison_val]

@[reassoc]
lemma map_comparisonIso (f : X ⟶ Y) :
    S.matching.map f ≫ S.comparisonIso T Y = S.comparisonIso T X ≫ T.matching.map f := by
  apply T.hom_ext
  intros
  rw [assoc, assoc, comparisonIso_val, map_val, map_val, comparisonIso_val_assoc]

@[reassoc]
lemma comparisonIso_cancel (X) : S.comparisonIso T X ≫ T.comparisonIso S X = 𝟙 _ := by
  apply S.hom_ext
  intros
  rw [assoc, comparisonIso_val, comparisonIso_val, id_comp]

instance (X) : IsIso (S.comparisonIso T X) :=
  ⟨T.comparisonIso S X, S.comparisonIso_cancel T X, T.comparisonIso_cancel S X⟩

variable [HasLimitsOfSize.{0, 0} C]

def relativeMap (f : X ⟶ Y) :
    X.obj x ⟶ pullback (S.matching.map f) (S.comparison Y) :=
  pullback.lift _ _ (S.comparison_nat f)

def relativeMapComparisonIso (f : X ⟶ Y) :
    pullback (S.matching.map f) (S.comparison Y) ⟶
    pullback (T.matching.map f) (T.comparison Y) :=
  pullback.lift (pullback.fst .. ≫ S.comparisonIso T X) (pullback.snd ..)
    (by rw [assoc, ← S.map_comparisonIso, pullback.condition_assoc, S.comparison_comparisonIso])

@[reassoc]
lemma relativeMapComparisonIso_cancel (f : X ⟶ Y) :
    S.relativeMapComparisonIso T f ≫ T.relativeMapComparisonIso S f = 𝟙 _ := by
  apply pullback.hom_ext <;> simp [relativeMapComparisonIso, comparisonIso_cancel]

instance (f : X ⟶ Y) : IsIso (S.relativeMapComparisonIso T f) :=
  ⟨T.relativeMapComparisonIso S f, S.relativeMapComparisonIso_cancel T f,
      T.relativeMapComparisonIso_cancel S f⟩

@[reassoc]
lemma relativeMap_relativeMapComparisonIso (f : X ⟶ Y) :
    S.relativeMap f ≫ S.relativeMapComparisonIso T f = T.relativeMap f := by
  apply pullback.hom_ext <;> simp [relativeMapComparisonIso, relativeMap, comparison_comparisonIso]

variable {y : J}

variable (W : MorphismProperty C) [W.RespectsIso]

omit [HasLimitsOfSize.{0, 0} C] in
lemma comparison_iff (T : MatchingObject y C) (e : x = y) (X : SplitDiagram J C) :
    W (S.comparison X) ↔ W (T.comparison X) := by
  subst y
  rw [← W.cancel_right_of_respectsIso _ (S.comparisonIso T X), S.comparison_comparisonIso]

lemma relativeMap_iff (T : MatchingObject y C) (e : x = y) (f : X ⟶ Y) :
    W (S.relativeMap f) ↔ W (T.relativeMap f) := by
  subst y
  rw [← W.cancel_right_of_respectsIso _ (S.relativeMapComparisonIso T f),
      S.relativeMap_relativeMapComparisonIso]

end MatchingObject

namespace SubsetProbe

variable [HasLimitsOfSize.{0, 0} C]
variable {I' : Type} [Finite I']
variable (P : SubsetProbe I J) (Q : SubsetProbe I' J) {s : Set I} {t : Set I'}

variable [HasCofFactorization C]

lemma trivialFib_comparison_iff (X : SplitDiagram J C) (e : P.obj s = Q.obj t) :
    trivialFib C ((P.subsetDiagram X).toMatching s) ↔ trivialFib C
      ((Q.subsetDiagram X).toMatching t) :=
  (P.matchingObject C s).comparison_iff _ (Q.matchingObject C t) e X

lemma trivialFib_relativeMap_iff (f : X ⟶ Y) (e : P.obj s = Q.obj t) :
    trivialFib C (((P.subsetDiagramFunctor C).map f).relMatching s) ↔
      trivialFib C (((Q.subsetDiagramFunctor C).map f).relMatching t) :=
  (P.matchingObject C s).relativeMap_iff _ (Q.matchingObject C t) e f

end SubsetProbe

end

end OAI.CategoryTheory.DG

namespace OAI.CategoryTheory.DG

noncomputable section

open _root_.CategoryTheory Category Limits MonoidalCategory
universe v v' v'' u u' u''

set_option backward.isDefEq.respectTransparency false

attribute [local instance] SubsetDiagram.trivialFib_mul

/-- Root test property. -/
def DetectsTrivialFib (C : Type u) [Category.{v} C]
    [MonoidalCategory C] [SymmetricCategory C]
    [HasLimitsOfSize.{0, 0} C] [HasCofFactorization C] : Prop :=
  ∀ ⦃I : Type⦄ [Finite I] ⦃R S : SubsetDiagram I C⦄ (f : R ⟶ S),
    f.matchingTrivialFib → trivialFib C (f.app Set.univ)

variable {C : Type u} [Category.{v} C]
  [MonoidalCategory C] [SymmetricCategory C]
  [HasLimitsOfSize.{0, 0} C] [HasCofFactorization C] {I : Type} [Finite I]

namespace SubsetDiagram

omit [Finite I] in
theorem trivialFib_relMatching_iff {f g : Arrow (SubsetDiagram I C)} (t : f ⟶ g) (x : Set I)
    (left : ∀ y, y ⊆ x → IsIso (t.left.app y))
    (right : ∀ y, y ⊆ x → IsIso (t.right.app y)) :
    trivialFib C (f.hom.relMatching x) ↔ trivialFib C (g.hom.relMatching x) := by
  have := left x Set.Subset.rfl
  have := gapArrowMap_iso x t
    (t.left.isIso_matching (fun y hy => left y hy.1.1))
    (t.right.isIso_matching (fun y hy => right y hy.1.1))
    (right x Set.Subset.rfl)
  rw [← (trivialFib C).cancel_right_of_respectsIso _ (gapArrowMap x t),
    ← gapArrowMap_w, (trivialFib C).cancel_left_of_respectsIso]

private theorem trivialFib_relMatching_subsetIndex {R S : SubsetDiagram I C} (f : R ⟶ S)
    {J : Type} [Finite J] (P : SubsetProbe J (SubsetIndex I)) (y : Set J) :
    trivialFib C ((((P.subsetDiagramFunctor C).map ((SubsetIndex.fromSubsetDiagramFunctor I C).map
            f))).relMatching y) ↔
    trivialFib C (f.relMatching (P.obj y).val) := by
  let Q : SubsetProbe I (SubsetIndex I) := ⟨𝟭 _, PreservesSlots.id _⟩
  refine (P.trivialFib_relativeMap_iff Q _ (t := (P.obj y).val) rfl).trans ?_
  let E := SubsetIndex.subsetDiagramEquiv I C
  let t : Arrow.mk ((E.inverse ⋙ E.functor).map f) ⟶ Arrow.mk f :=
    Arrow.homMk _ _ (E.counitIso.hom.naturality f).symm
  apply trivialFib_relMatching_iff t

  · intro z _
    exact inferInstanceAs (IsIso ((ev z).map (E.counitIso.hom.app R)))
  · intro z _
    exact inferInstanceAs (IsIso ((ev z).map (E.counitIso.hom.app S)))

end SubsetDiagram

theorem DetectsTrivialFib.app (test : DetectsTrivialFib C) {R S : SubsetDiagram I C}
    (f : R ⟶ S) (x : Set I)
    (h : ∀ y, y ⊆ x → trivialFib C (f.relMatching y)) :
    trivialFib C (f.app x) := by
  let p : SubsetIndex I := ⟨x⟩
  let P := SubsetProbe.canonical p
  have e : (P.obj Set.univ).val = x :=
    congrArg SubsetIndex.val (SubsetProbe.canonical_root p)
  rw [← e]
  apply test ((P.subsetDiagramFunctor C).map ((SubsetIndex.fromSubsetDiagramFunctor I C).map f))
  intro y
  apply (SubsetDiagram.trivialFib_relMatching_subsetIndex f P y).mpr
  apply h
  exact (P.proj (Set.subset_univ y)).sub.trans e.le

namespace SubsetDiagram
variable {R S : SubsetDiagram I C}

omit [HasCofFactorization C] [Finite I] in
theorem Hom.empty_matching_iso (f : R ⟶ S) :
    IsIso (f.matching ∅) :=
  f.isIso_matching (fun _ h => (h.1.2 (Set.empty_subset _)).elim)

omit [HasCofFactorization C] [Finite I] in
theorem Hom.empty_relMatching_iso (f : R ⟶ S) :
    IsIso (f.relMatching ∅) := by
  have : IsIso (f.app ∅) := IsIso.of_isIso_fac_right f.unit
  have := f.empty_matching_iso
  exact IsIso.of_isIso_fac_right (f.relMatching_snd ∅)

omit [HasCofFactorization C] [Finite I] in
private theorem replaceByMatching (x : Set I) (hx : x.Nonempty) :
    ∃ (U : SubsetDiagram I C ⥤ SubsetDiagram I C) (i : 𝟭 _ ⟶ U),
      (∀ R, IsIso ((U.obj R).toMatching x)) ∧
      (∀ R y, y ≠ x → IsIso ((i.app R).app y)) := by
  classical
  let new : LocalReplacement (𝟭 (SubsetDiagram I C)) x := {
    core := matchingFunctor x
    incl := fun R => R.toMatching x
    via := fun _ => 𝟙 _
    fac := fun _ => comp_id _
    incl_natural := fun f => (f.toMatching_naturality x).symm
    via_natural := fun f => (comp_id _).trans (id_comp _).symm
    empty := fun e => (hx.ne_empty e).elim
  }

  let r (y : Set I) : LocalReplacement (𝟭 (SubsetDiagram I C)) y :=
    if h : y = x then h.symm ▸ new else .unchanged _ _
  have rx : r x = new := dite_eq_left rfl
  have low (R : SubsetDiagram I C) (y : Set I) (ne : y ≠ x) :
      IsIso (((replaceIncl r).app R).app y) := by
    change IsIso ((r y).incl R)
    have ry : r y = LocalReplacement.unchanged _ _ := dite_eq_right ne
    rw [ry]
    exact inferInstanceAs (IsIso (𝟙 (R.obj y)))
  refine ⟨replace r, replaceIncl r, ?_, low⟩
  intro R
  have : IsIso (((replaceIncl r).app R).matching x) :=
    Hom.isIso_matching _ (fun y hy => low R y hy.1.ne)
  have : IsIso ((r x).via R) := by
    rw [rx]
    exact inferInstanceAs (IsIso (𝟙 (R.matching x)))
  rw [← replace_toMatching]
  infer_instance

end SubsetDiagram

theorem matchingAcyclicity_iff_detectsTrivialFib : MatchingAcyclicity C ↔ DetectsTrivialFib C := by
  constructor
  · intro h I _ R S f hf
    exact SubsetDiagram.matchingTrivialFib_trivialFib_app hf _
  intro test
  constructor
  intro I _ R S f x h
  rcases Set.eq_empty_or_nonempty x with rfl | hx
  · have := f.empty_matching_iso
    exact (trivialFib C).of_isIso _
  obtain ⟨U, i, tip, low⟩ := SubsetDiagram.replaceByMatching (C := C) x hx
  have := tip R
  have := tip S
  let t : Arrow.mk f ⟶ Arrow.mk (U.map f) :=
    Arrow.homMk (i.app R) (i.app S) (i.naturality f).symm

  have app : trivialFib C ((U.map f).app x) := by
    apply test.app
    intro y hy
    rcases Set.eq_empty_or_nonempty y with rfl | ne
    · have := (U.map f).empty_relMatching_iso
      exact (trivialFib C).of_isIso _
    rcases (show y ≤ x from hy).eq_or_lt with rfl | lt
    · have : IsIso ((U.map f).relMatching y) :=
        IsIso.of_isIso_fac_right ((U.map f).relMatching_fst y)
      exact (trivialFib C).of_isIso _
    exact (SubsetDiagram.trivialFib_relMatching_iff t y
      (fun z hz => low R z (lt_of_le_of_lt hz lt).ne)
      (fun z hz => low S z (lt_of_le_of_lt hz lt).ne)).mp (h y lt ne)
  have im (R : SubsetDiagram I C) : IsIso ((i.app R).matching x) :=
    SubsetDiagram.Hom.isIso_matching _ (fun y hy => low R y hy.1.ne)
  have := im R
  have := im S
  have w : f ≫ i.app S = i.app R ≫ U.map f := i.naturality f
  rw [← (trivialFib C).cancel_right_of_respectsIso _ ((i.app S).matching x),
    ← SubsetDiagram.comp_matching, w, SubsetDiagram.comp_matching, (trivialFib C).cancel_left_of_respectsIso,
    ← (trivialFib C).cancel_left_of_respectsIso ((U.obj R).toMatching x),
    SubsetDiagram.Hom.toMatching_naturality, (trivialFib C).cancel_right_of_respectsIso]
  exact app

/-- Includes trivial fibrations = isomorphisms. -/
theorem matchingAcyclicity_of_isIso
    (h : ∀ ⦃X Y : C⦄ (f : X ⟶ Y), trivialFib C f → IsIso f) :
    MatchingAcyclicity C := by
  rw [matchingAcyclicity_iff_detectsTrivialFib]
  intro I _ R S f hf
  have app (x : Set I) : IsIso (f.app x) := by
    induction x using (wellFounded_lt (α := Set I)).induction with
    | h x ih =>
      have : IsIso (f.matching x) := f.isIso_matching (fun y hy => ih y hy.1)
      have := h _ (hf x)
      rw [← f.relMatching_snd]
      infer_instance
  have := app Set.univ
  exact (trivialFib C).of_isIso _

end

end OAI.CategoryTheory.DG
