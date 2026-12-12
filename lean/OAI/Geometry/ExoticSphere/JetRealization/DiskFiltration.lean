import OAI.CategoryTheory.BigradedDG.SquareZero.WeightComparison
import OAI.CategoryTheory.FilteredDG.FilteredExtension.Factorization
import OAI.CategoryTheory.FilteredDG.TensorComparison
import OAI.Geometry.ExoticSphere.Jet.DiskTransport
import OAI.Geometry.ExoticSphere.Jet.TensorEvaluation
import OAI.Geometry.ExoticSphere.JetRealization.ShortComparison
import OAI.RepresentationTheory.Graded.CofreeForms
import OAI.RepresentationTheory.Graded.FamilyRealization
import OAI.RepresentationTheory.Graded.FilteredAcyclicity
import OAI.RepresentationTheory.Graded.KoszulFunctor
import OAI.RepresentationTheory.Graded.KoszulResolution
import OAI.RepresentationTheory.Graded.MarkedTensor

/-!
Successive truncations form an exhaustive filtration. Comparison maps on the stages assemble into
the jet comparison for the disk diagram.
-/

namespace OAI.Geometry.ExoticSphere

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option genInjectivity false

namespace JetRealization.DiskFiltration
open _root_.CategoryTheory MonoidalCategory OAI.CategoryTheory.DG OAI.Algebra.BigradedComplex
  OAI.CategoryTheory.BigradedDG OAI.RepresentationTheory.Algebraic
open Function (Bijective)

universe v u v' u'
section
variable {J : Type u} [Category.{v} J] [HasProjections J]
variable {x y z : J}

private lemma arity_eq {f : x ⟶ y} (hf : Active f) (i : Inert f) :
    arity x = arity y := by
  rw [← i.ncard_live, active_iff_live.mp hf, Set.ncard_univ]
  rfl

private lemma inert_comp {f : x ⟶ y} {g : y ⟶ z} (i : Inert f) :
    Inert (f ≫ g) ↔ Inert g := by
  constructor
  · intro j t
    obtain ⟨s, hs, u⟩ := j t
    change slotMap (f ≫ g) s = some t at hs
    rw [slotMap_comp] at hs
    cases hw : slotMap f s with
    | none => simp [hw] at hs
    | some a =>
      refine ⟨a, by simpa [hw] using hs, ?_⟩
      intro b (hb : slotMap g b = some t)
      obtain ⟨p, hp⟩ := (i b).exists
      have : p = s := u p (show slotMap _ _ = _ by rw [slotMap_comp, hp]; exact hb)
      exact Option.some.inj (hp.symm.trans (this ▸ hw))
  · intro j t
    obtain ⟨a, ha, u⟩ := j t
    obtain ⟨s, hs, v⟩ := i a
    change slotMap f s = some a at hs
    refine ⟨s, show slotMap _ _ = _ by rw [slotMap_comp, hs]; exact ha, ?_⟩
    intro p (hp : slotMap (f ≫ g) p = some t)
    rw [slotMap_comp] at hp
    cases hw : slotMap f p with
    | none => simp [hw] at hp
    | some b =>
      have : b = a := u b (by simpa [hw] using hp)
      exact v p (this ▸ hw)

variable {C : Type u'} [Category.{v'} C] [MonoidalCategory C] [SymmetricCategory C]
  [Relative C] [RelativeTensor C]

/-- Paths in a Segal model. -/
lemma weakEquivalence_of_inert {X : SplitDiagram J C} (seg : X.Segal)
    (one : ∀ ⦃x y⦄ ⦃f : x ⟶ y⦄ (hf : Active f),
      arity x = 1 → arity y = 1 → Inert f → WeakEq (X.map hf))
    {f : x ⟶ y} (hf : Active f) (i : Inert f) : WeakEq (X.map hf) := by
  induction y using TransportEquivalence.induction generalizing x with
  | blank y h =>
    rw [← (WeakEq.iso (X.unit h).hom).left,
      X.unit_natural hf (arity_eq_zero.mp ((arity_eq hf i).trans (arity_eq_zero.mpr h))) h]
    exact WeakEq.iso _
  | one y h =>
    have e : arity y = 1 := Nat.card_unique
    exact one hf ((arity_eq hf i).trans e) e i
  | @split y a b p q c ha hb =>
    obtain ⟨a', p', l, hp, hl, el⟩ := HasProjections.factor (f ≫ p)
    obtain ⟨b', q', r, hq, hr, er⟩ := HasProjections.factor (f ≫ q)
    have d : Cuts p' q' := by
      refine ⟨hp, hq, ?_⟩
      rw [← hl.live_comp, ← hr.live_comp, el, er]
      ext s
      obtain ⟨t, ht⟩ := hf s
      rw [Set.mem_compl_iff, mem_live_comp ht, mem_live_comp ht, c.compl]
      exact Iff.rfl
    rw [← (seg c).left, X.natural d c hf hl hr el.symm er.symm]
    refine (seg d).comp ((ha hl ?_).tensor (hb hr ?_))
    · rw [← inert_comp (HasProjections.proj_inert hp), el, inert_comp i]
      exact HasProjections.proj_inert c.fst
    · rw [← inert_comp (HasProjections.proj_inert hq), er, inert_comp i]
      exact HasProjections.proj_inert c.snd

lemma depth_marked {K : RepresentationTheory.Graded.ChargedSystem J} (rich : K.Segal)
    (base : ∀ x, Morita.VanishesBelow (K.obj x false) 0)
    {n : ℤ} (low : ∀ x, arity x = 1 → Morita.VanishesBelow (K.obj x true) n)
    (x : J) : Morita.VanishesBelow (K.obj x true) n := by
  induction x using TransportEquivalence.induction with
  | blank x e =>
    intro g l t _
    have := K.split_empty e
    obtain ⟨t, h, rfl⟩ := (K.obj x true).surj t
    obtain rfl : t = 0 := Subsingleton.elim ..
    exact (K.obj x true).cl_zero _
  | one x h =>
    exact low x Nat.card_unique
  | @split x a b _ _ c ha hb =>
    have hl := CategoryTheory.FilteredDG.vanishesBelow_tensor ha (base b)
    have hr := CategoryTheory.FilteredDG.vanishesBelow_tensor (base a) hb
    rw [add_zero] at hl
    rw [zero_add] at hr
    intro g l t ht
    apply (rich.marked c).1
    exact Prod.ext
      ((hl l ((Morita.CohomologyMap.ofMap (K.split c .left)).map_degree ht)).trans
        (map_zero (Morita.CohomologyMap.ofMap (K.split c .left))).symm)
      ((hr l ((Morita.CohomologyMap.ofMap (K.split c .right)).map_degree ht)).trans
        (map_zero (Morita.CohomologyMap.ofMap (K.split c .right))).symm)

end

open OAI.CategoryTheory.GroupoidCoefficients OAI.CategoryTheory.FilteredDG

variable {P N : Type} [Group P] [Group N]
    {S : RepresentationTheory.Graded.DilationGroup P} {R : RepresentationTheory.Graded.DilationGroup
        N}

variable (B : GroupSplitting .lifted S R)

attribute [local instance] DGCat.relativeDK

lemma source_segal : (source B).Segal :=
  Jet.MarkedComparison.filteredDiagram_segal B.reductiveAction _

lemma source_plain : FilteredExtension.FullyFaithfulSplits (source B) :=
  Jet.MarkedComparison.filteredDiagram_strictSplit B.reductiveAction _

lemma slots_bijective_iff {x y : DiskIndex} {f : x ⟶ y} (hf : Active f) :
    Bijective (slots.targetSlot hf) ↔ Inert f := by
  have hw (s : Slot x) : slotMap f s = some (slots.targetSlot hf s) :=
    slots.loc_active hf s
  simp only [Inert, hw, Option.some.injEq]
  constructor
  · intro h t
    obtain ⟨s, rfl⟩ := h.2 t
    exact ⟨s, rfl, fun _ e => h.1 e⟩
  · intro h
    exact ⟨fun _ _ e => (h _).unique e rfl, fun t => (h t).exists⟩

lemma source_inverts_inert {x y : DiskIndex} {f : x ⟶ y} (hf : Active f)
    (i : Inert f) : WeakEq ((source B).map hf) := by
  have : IsIso ((source B).map hf) :=
    slots.exteriorDiagram_map_iso B.reductiveAction _ hf ((slots_bijective_iff hf).2 i) (NowhereZero.none _ f)
  exact WeakEq.iso _

lemma weakEquivalence_of_bijective {Y : SplitDiagram DiskIndex DGCat} (am : InvertsUnary Y)
    {M : FilteredExtension.TruncatedModel DiskIndex} {g : FilteredExtension.WeightZeroIso
        (source B) M}
    (e : FilteredExtension.FirstLayerBounds (emptyLabels B) Y g)
    {x y : DiskIndex} {f : x ⟶ y} (hf : Active f)
    (b : Bijective (slots.targetSlot hf)) : WeakEq (M.map hf) :=
  weakEquivalence_of_inert e.segal
    (fun _ _ _ a x y i => e.preservesUnaryEq a x y (source_inverts_inert B a i) (am a x y))
    hf ((slots_bijective_iff hf).1 b)

open OAI.CategoryTheory.BigradedDG.SquareZero

/-- Short-model input in first-order coordinates. -/
structure FirstOrderLaws (A : SplitDiagram DiskIndex DGCat) (u : FilteredExtension.UnaryPoints A)
    (Z : Extension A) : Prop where
  face_bijective : BijectiveFace Z.toExtensionData
  segal : SegalCondition Z.toExtensionData
  quasiIso_of_bijective {x y : DiskIndex} {f : x ⟶ y} (a : Active f)
      (b : Bijective (slots.targetSlot a)) (w i j) :
    (Z.map w a (i := i) (j := j) rfl rfl).QuasiIso
  marked_bound (x : DiskIndex) (h : arity x = 1) (i j) :
    Morita.VanishesBelow (Z.component true x i j) 2
  vacuum_bound (x : DiskIndex) (h : arity x = 1) :
    Morita.VanishesBelow (Z.component true x (u x h) (u x h)) 3

lemma depth_of_quasiIso {X Y : Cochain} {n} (f : X ⟶ Y) (w : f.QuasiIso)
    (h : Morita.VanishesBelow Y n) :
    Morita.VanishesBelow X n :=
  h.of_inj ((hm_quasiIso f).mp w).1

lemma FirstOrderLaws.of_bijective {A : SplitDiagram DiskIndex DGCat}
    {u : FilteredExtension.UnaryPoints A}
    {Z Z' : Extension A} (h : FirstOrderLaws A u Z')
    (g : Z.Hom Z')
    (bij : ∀ w x i j, Bijective (g.app w x i j)) :
    FirstOrderLaws A u Z := by
  have q w x i j : (g.app w x i j).QuasiIso := RepresentationTheory.Graded.quasi_bij (bij w x i j)
  refine ⟨?_, (g.segalCondition q).mpr h.segal, ?_,
    fun x e i j => depth_of_quasiIso _ (q _ _ _ _) (h.marked_bound x e i j),
    fun x e => depth_of_quasiIso _ (q _ _ _ _) (h.vacuum_bound x e)⟩
  · intro x i j
    rw [← g.augmentation]
    exact (h.face_bijective x i j).comp (bij ..)
  · intro x y f a b w i j
    rw [← quasiIso_comp_right _ (q _ _ _ _), ← g.map, quasiIso_comp_left (q _ _ _ _)]
    exact h.quasiIso_of_bijective a b w i j

lemma firstOrderLaws_of_unary {Y : SplitDiagram DiskIndex DGCat} (am : InvertsUnary Y)
    {M : FilteredExtension.TruncatedModel DiskIndex} {g : FilteredExtension.WeightZeroIso
        (source B) M}
    (e : FilteredExtension.FirstLayerBounds (emptyLabels B) Y g) :
    FirstOrderLaws _ (emptyLabels B) (regularGrade_zero_of_iso g).homogeneousExtension where
  face_bijective := RegularGrade.bijectiveFace _
  segal := RegularGrade.segalCondition _ e.segal
  quasiIso_of_bijective a b w _ _ := (regularGrade_zero_of_iso g).quasiIso w a rfl rfl (weakEquivalence_of_bijective B am e a b)
  marked_bound x h _ _ := e.vanishesBelow x h _ _
  vacuum_bound := e.markedBound

/-- The weight-one conclusion. -/
def AdmitsFirstOrderComparison (Z : Extension (source B)) : Prop :=
  ∃ D : CoefficientModule S, D.NoDiagonalTwoInvariants ∧
    ∀ g : WeightedDiagramData D slots, ∃ h : BaseEquivalence (g.includeBase B),
      Nonempty (FilteredComparison Z (fun n => (h.level n).homogeneousExtension))

lemma AdmitsFirstOrderComparison.of_quasiIso {Z Z' : Extension (source B)}
    (f : Z.Hom Z') (q : ∀ x i j, (f.app true x i j).QuasiIso)
    (h : AdmitsFirstOrderComparison B Z) : AdmitsFirstOrderComparison B Z' := by
  obtain ⟨D, a, b⟩ := h
  refine ⟨D, a, fun g => ?_⟩
  obtain ⟨k, ⟨t⟩⟩ := b g
  exact ⟨k, ⟨{t with
    totalMap := t.totalMap.comp f
    quasiIso := fun x i j => (quasiIso_comp_left (t.quasiIso x i j) _).mpr (q x i j)
  }⟩⟩

def HasFirstOrderComparison : Prop :=
  ∀ Z, FirstOrderLaws _ (emptyLabels B) Z → AdmitsFirstOrderComparison B Z

end JetRealization.DiskFiltration

end

end OAI.Geometry.ExoticSphere

namespace OAI.Geometry.ExoticSphere

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option genInjectivity false

namespace JetRealization.DiskFiltration
open _root_.CategoryTheory OAI.CategoryTheory.DG OAI.Algebra.BigradedComplex
  OAI.RepresentationTheory.Algebraic OAI.CategoryTheory.BigradedDG
open OAI.CategoryTheory.BigradedDG.SquareZero

universe u v

structure ExhaustiveFiltration {A : Cochain} {S W : ℕ → Cochain}
    (up : ∀ n, S n ⟶ S (n+1))
    (send : ∀ n, S n ⟶ A)
    (head : ∀ n, S n ⟶ W n) : Prop where
  compatible (n) : up n ≫ send (n+1) = send n
  injective (n) : Function.Injective (send n)
  exhaustive (y) : ∃ n z, send n z = y
  zero : (head 0).QuasiIso
  successor (n) : Successive (up n) (head (n+1))

def FactorsByQuasiIso {X Y Z : Cochain} (f : X ⟶ Y) (g : X ⟶ Z) : Prop :=
  ∃ q : Y ⟶ Z, q.QuasiIso ∧ g = f ≫ q

variable {J : Type u} [Category.{v} J] [HasProjections J]

private lemma comparison_of_filtration {A : SplitDiagram J DGCat} {U V : Extension A}
    {S T : ℕ → Extension A}
    (up : ∀ n, (S n).Hom (S (n+1))) (send : ∀ n, (S n).Hom U) (door : U.Hom V)
    {W : ∀ _ : ℕ, ∀ x, (A.obj x).Obj → (A.obj x).Obj → Cochain}
    (head : ∀ n x i j, (S n).component true x i j ⟶ W n x i j)
    (hv : ∀ x i j, ExhaustiveFiltration
      (fun n => (up n).app true x i j)
      (fun n => (send n).app true x i j)
      (fun n => head n x i j))
    (quasi : ∀ x i j, (door.app true x i j).QuasiIso)
    (q : ∀ n, ∃ f : (S n).Hom (T n), ∀ x i j, FactorsByQuasiIso (head n x i j) (f.app true x i j)) :
    Nonempty (FilteredComparison V T) := by
  choose f hf using q
  exact ⟨{
    filtration := {
      all := U
      part := S
      up := up
      send := send
      square := fun n x i j => (hv x i j).compatible n
      injective := fun n x i j => (hv x i j).injective n
      exhaustive := fun x i j => (hv x i j).exhaustive
    }
    totalMap := door
    stepMap := f
    quasiIso := quasi
    zero := by
      intro x i j
      obtain ⟨_, h, e⟩ := hf 0 x i j
      rw [e]
      exact (quasiIso_comp_right _ h).mpr (hv x i j).zero
    succ := by
      intro n x i j
      obtain ⟨_, h, e⟩ := hf (n+1) x i j
      rw [e]
      exact ((hv x i j).successor n).post h
  }⟩

open OAI.RepresentationTheory.Graded.ChargeTruncation
variable {G P N : Type} [Group G] [Group P] [Group N]
  {S : RepresentationTheory.Graded.DilationGroup P} {R : RepresentationTheory.Graded.DilationGroup
      N} {O : CoordinateRing G}

section
open OAI.RepresentationTheory.Graded.ConeAcyclicity

private lemma cast_le (n : ℕ) : (n : ℤ) ≤ (Nat.succ n : ℤ) := by omega

private lemma filtration_of_truncation
    {U : Type} [AddCommGroup U] [Module ℂ U] {α : RationalRep S.O U} {C : Complex ℂ U}
    (B : RepresentationTheory.Graded.SemidirectProduct S R O) (X Y :
        RepresentationTheory.Graded.MatrixModule O) (h : S.CompatibleAction C α)
    (a : Subsingleton (RepresentationTheory.Graded.Cohomology
          (B.fullCE (compatibleAction h (-1))))) :
    ExhaustiveFiltration (fun n => shiftGradingCell B X Y h (cast_le n))
      (fun n => sendCell B X Y h n) (fun n => headCell B X Y h n) where
  compatible _ := square ..
  injective _ := injective ..
  exhaustive _ := exhaustive ..
  zero := head_quasi B X Y h (d := -1) (by decide) a
  successor _ := successive B X Y h (by omega)

end

open OAI.RepresentationTheory.Graded.MatrixKernel
variable {L : RepresentationTheory.Graded.SlotSystem J}
  {B : RepresentationTheory.Graded.SemidirectProduct S R O}
  {X Y : RepresentationTheory.Graded.ChargedSystem.Doubled L S.O}
    {K : RepresentationTheory.Graded.KernelSystem (L.exteriorAction B)}
variable (r : RepresentationTheory.Graded.KoszulTransfer L B)
  (v : RepresentationTheory.Graded.KoszulComparison B X K) (h : BoundedSystem S X)
variable (M : RepresentationTheory.Graded.MatrixLabels L O)

private lemma inclusion_apply (w : RepresentationTheory.Graded.KoszulComparison B Y K) (f : X.Hom Y)
    (hs : v.action = w.action)
    (e : ∀ x d u, w.comparisonMap x d (RepresentationTheory.Graded.chainMap (f.app x d) u) =
        v.comparisonMap x d u)
    (x : J) (d : Bool) (i j : M.Label x) :
    ((r.shiftGrading v w f hs e).matrixSystem M).app d x i j =
      RepresentationTheory.Graded.ConeAcyclicity.cellMap (L.split2 B x) (M.matrixModule i).toCol
        (M.matrixModule j).toRow
        (v.compatibleAction x d) (w.compatibleAction x d) (f.equi x d)
          (RepresentationTheory.Graded.chainCompatible_map (f.app x d)) := by
  exact CochainMap.eq_of_apply_eq fun t =>
    Subtype.ext ((r.shiftGrading v w f hs e).matrixSystem_app (d := d) (x := x) (i := i) (j := j) M t)

/-- Cap of doubled kernel, with its Koszul test. -/
abbrev truncatedResolution (n : ℕ) :=
  v.pre (inclusion h n) (boundedSystem_truncateChart h n).compatibleAction

/-- Matrix model of U(X). -/
abbrev fullDiagram :=
  (r.kernelSystem v).matrixSystem M

abbrev stage (n : ℕ) :=
  (r.kernelSystem (truncatedResolution v h n)).matrixSystem M

private abbrev nextStage (n : ℕ) :
    (stage r v h M n).Hom (stage r v h M (n+1)) :=
  (r.shiftGrading (truncatedResolution v h n) (truncatedResolution v h (n+1))
      (shiftGrading h (cast_le n)) rfl
    (fun _ d _ => by cases d <;> rfl)).matrixSystem M

private abbrev stageInclusion (n : ℕ) :
    (stage r v h M n).Hom (fullDiagram r v M) :=
  (r.shiftGrading (truncatedResolution v h n) v (inclusion h n) rfl (fun _ _ _ => rfl)).matrixSystem
    M

/-- U head cell. -/
abbrev gradedPiece (n : ℕ) (x : J) (i j : M.Label x) :=
  RepresentationTheory.Graded.ConeAcyclicity.cell (L.split2 B x) (M.matrixModule i).toCol
    (M.matrixModule j).toRow
    (cohomologyLayerCompatibleAction (v.compatibleAction x true) n)

abbrev gradedProjection (n : ℕ) (x : J) (i j : M.Label x) :
    (stage r v h M n).component true x i j ⟶ gradedPiece v M n x i j :=
  RepresentationTheory.Graded.ConeAcyclicity.headCell (L.split2 B x) (M.matrixModule i).toCol
    (M.matrixModule j).toRow
    (v.compatibleAction x true) n

private lemma acyclic (p : v.CofreeComparison)
    (x : J) (d : Morita.VanishesBelow (K.obj x true) 2) {n} (hn : n < (2 : ℤ)) :
    Subsingleton (RepresentationTheory.Graded.Cohomology ((L.split2 B x).fullCE
          (compatibleAction (v.compatibleAction x true) n))) :=
  RepresentationTheory.Graded.DgAction.CofreeComparison.acyclic_bare (T := L.split2 B x)
    (h := v.compatibleAction x true) (p x true) d hn

private lemma transport_filtration {A : Cochain} {S W : ℕ → Cochain}
    {u u' : ∀ n, S n ⟶ S (n+1)}
    {s s' : ∀ n, S n ⟶ A} {q : ∀ n, S n ⟶ W n}
    (eu : ∀ n, u n = u' n) (es : ∀ n, s n = s' n)
    (g : ExhaustiveFiltration u' s' q) :
    ExhaustiveFiltration u s q :=
  (funext eu).symm ▸ (funext es).symm ▸ g

private lemma filtration (p : v.CofreeComparison)
    (x : J) (d : Morita.VanishesBelow (K.obj x true) 2)
    (i j : M.Label x) :
    ExhaustiveFiltration (fun n => (nextStage r v h M n).app true x i j)
      (fun n => (stageInclusion r v h M n).app true x i j)
      (fun n => DiskFiltration.gradedProjection r v h M n x i j) :=
  transport_filtration
    (fun n => inclusion_apply r (truncatedResolution v h n) M (truncatedResolution v h (n+1))
        (shiftGrading h (cast_le n)) _ _ x true i j)
    (fun n => inclusion_apply r (truncatedResolution v h n) M v (inclusion h n) _ _ x true i j)
    (filtration_of_truncation (L.split2 B x) (M.matrixModule i).toCol (M.matrixModule j).toRow
      (v.compatibleAction x true) (acyclic v p x d (by decide)))

lemma counit_quasiIso (ds : CompleteLabels M) (p : v.CofreeComparison)
    (x : J) (d : Bool) (i j : M.Label x) :
    (((r.counit v).matrixSystem M).app d x i j).QuasiIso :=
  ((r.counit v).quasi_iff ds x d).mp
    (((p x d).extend_quasiIso (L.split2 B x).positive
      (RepresentationTheory.Graded.chainCompatible_map ((r.counit v).app x d))).quasi) i j

/-- Can factor module maps cellwise via heads and then a quasi-iso. -/
def HasStageFactorizations (T : ℕ → Extension ((L.exteriorAction B).matrixDiagram M)) : Prop :=
  ∀ n, ∃ f : (stage r v h M n).Hom (T n),
    ∀ x i j, FactorsByQuasiIso (DiskFiltration.gradedProjection r v h M n x i j) (f.app true x i j)

lemma comparison_of_factorizations {T} (ds : CompleteLabels M) (p : v.CofreeComparison)
    (d : ∀ x, Morita.VanishesBelow (K.obj x true) 2)
    (s : HasStageFactorizations r v h M T) :
    Nonempty (FilteredComparison (K.matrixSystem M) T) :=
  comparison_of_filtration (nextStage r v h M) (stageInclusion r v h M)
    ((r.counit v).matrixSystem M)
    (DiskFiltration.gradedProjection r v h M) (fun x => filtration r v h M p x (d x))
    (fun x => counit_quasiIso r v M ds p x true) s

include r in
lemma gradedPiece_bound (ds : CompleteLabels M) (p : v.CofreeComparison)
    (x : J) (d : Morita.VanishesBelow (K.obj x true) 2) (i j : M.Label x)
    (vac : Morita.VanishesBelow ((K.matrixSystem M).component true x i j) 3) :
    Morita.VanishesBelow (gradedPiece v M 2 x i j) 3 :=
  RepresentationTheory.Graded.ConeAcyclicity.leading (L.split2 B x) (M.matrixModule i).toCol
    (M.matrixModule j).toRow
    (v.compatibleAction x true) (acyclic v p x d (by decide))
    (vac.of_inj ((hm_quasiIso _).mp (counit_quasiIso r v M ds p x true i j)).1)

end JetRealization.DiskFiltration
end

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option genInjectivity false

namespace JetRealization.DiskFiltration
open _root_.CategoryTheory OAI.CategoryTheory.DG OAI.Algebra.BigradedComplex
  OAI.RepresentationTheory.Algebraic OAI.CategoryTheory.BigradedDG
open OAI.CategoryTheory.BigradedDG.SquareZero OAI.CategoryTheory.GroupoidCoefficients
  OAI.RepresentationTheory.Graded.ChargeTruncation OAI.RepresentationTheory.Graded.MatrixKernel

attribute [local instance] finite_slots

abbrev diskLabels := LabelledWord.wordRepresentations .lifted slots

variable {P N : Type} [Group P] [Group N]
  {S : RepresentationTheory.Graded.DilationGroup P} {R : RepresentationTheory.Graded.DilationGroup
      N}
  (B : GroupSplitting .lifted S R)

/-- The start condition and center. -/
structure CenteredResolution {X : RepresentationTheory.Graded.ChargedSystem.Doubled slots S.O}
    {K : RepresentationTheory.Graded.KernelSystem (slots.exteriorAction B)}
    (v : RepresentationTheory.Graded.KoszulComparison B X K) where
  unmarked_bound (x : DiskIndex) : Morita.VanishesBelow (K.obj x false) 0
  generators : UnmarkedCoordinates S X
  augmentation (x f) :
    RepresentationTheory.Graded.chainMap (K.eval x) (v.comparisonMap x false (generators.coordinateMap x f)) = ev 1 f • (1 : (slots.dilationGroup R x).Form True)

def HasCenteredResolution : Prop :=
  ∀ {K : RepresentationTheory.Graded.KernelSystem (slots.exteriorAction B)}, K.Regular →
    ∀ {X : RepresentationTheory.Graded.ChargedSystem.Doubled slots S.O}
      (v : RepresentationTheory.Graded.KoszulComparison B X K), v.CofreeComparison →
      Nonempty (CenteredResolution B v)

variable (r : RepresentationTheory.Graded.KoszulTransfer slots B)

/-- The cap-stage map and its factorization exist, given chart and center. Tube operations still
attached (in `Extension`). -/
def HasStageMaps : Prop :=
  ∀ {K : RepresentationTheory.Graded.KernelSystem (slots.exteriorAction B)}
    {X : RepresentationTheory.Graded.ChargedSystem.Doubled slots S.O}
      (v : RepresentationTheory.Graded.KoszulComparison B X K)
    (a : CenteredResolution B v) (d : MarkedChart a.generators)
      (g : WeightedDiagramData d.markedRep slots),
    ∃ h : BaseEquivalence (g.includeBase B),
      HasStageFactorizations r v a.generators.boundedSystem diskLabels
        (fun n => (h.level n).homogeneousExtension)

private def diskLabels_complete : CompleteLabels diskLabels where
  reductive _ := LabelledWord.reductive .lifted _
  spansCoordinates x := LabelledWord.wordRepresentations_spans .lifted slots x

abbrev SatisfiesDiskBounds (K : RepresentationTheory.Graded.KernelSystem
      (slots.exteriorAction B)) :=
  FirstOrderLaws _ (emptyLabels B) (K.matrixSystem diskLabels)

private lemma firstOrder_of_diskBounds
    (k : ∀ K, SatisfiesDiskBounds B K → AdmitsFirstOrderComparison B (K.matrixSystem diskLabels)) :
    HasFirstOrderComparison B := by
  intro Z h
  obtain ⟨K, f, q⟩ := exists_kernelSystem (α := slots.exteriorAction B) diskLabels_complete Z
  exact AdmitsFirstOrderComparison.of_quasiIso _ f
    (fun _ _ _ => RepresentationTheory.Graded.quasi_bij (q ..)) (k K (h.of_bijective f q))

section
variable {B} {K : RepresentationTheory.Graded.KernelSystem (slots.exteriorAction B)}
  {X : RepresentationTheory.Graded.ChargedSystem.Doubled slots S.O}
  {v : RepresentationTheory.Graded.KoszulComparison B X K} (p : v.PreservesEquivalences)
    (h : SatisfiesDiskBounds B K) (a : CenteredResolution B v)

include h a in
/-- Marked part has depth two at every slot. -/
private lemma marked_bound (x : DiskIndex) : Morita.VanishesBelow (K.obj x true) 2 :=
  depth_marked ((K.segal_iff diskLabels_complete).mpr h.segal) a.unmarked_bound
    (fun _ m => (K.depth_iff diskLabels_complete _ _ _).mpr (h.marked_bound _ m)) x

open Holonomy

include p h
private lemma exists_chart :
    Nonempty (MarkedChart a.generators) := by
  refine markedChart _ (p.segal ((K.segal_iff diskLabels_complete).mpr h.segal)) ?_ ?_

  · exact fun x => (p.cofreeComparison x true).depth (slots.split2 B x).positive
      (marked_bound h a x)
  intro x u f
  have b : Function.Bijective (slots.targetSlot (AtlasContexts.reparametrize x f).active) := by
    rw [slots, reparam_sourceSlot]
    exact Function.bijective_id
  exact p.preserves_quasiIso _ b _
    ((K.quasiIso_iff_entries diskLabels_complete _ b true).mpr (fun i j => h.quasiIso_of_bijective _ b true i j))

include r

private lemma no_degreeTwo_invariants_of_singleton (d : MarkedChart a.generators)
    (x : DiskIndex) (hx : Unique (Slot x)) :
    d.markedRep.NoDiagonalTwoInvariants := by
  let y : diskLabels.Label x := LabelledWord.empty
  let j : (diskLabels.matrixModule y).indices := (LabelledWord.empty_cols_unique).default
  have vac := gradedPiece_bound r v diskLabels diskLabels_complete p.cofreeComparison
    x (marked_bound h a x) y y (h.vacuum_bound x Nat.card_unique)
  exact RepresentationTheory.Graded.ConeAcyclicity.clear (slots.slotsAt x) d.markedRep
    (slots.split B x) (diskLabels.matrixModule y)
    hx.default j (cohomologyLayerCompatibleAction (v.compatibleAction x true) 2)
    (d.readLayer_chainCompatible x 2) (d.readLayer_inducedAction x 2) vac

private lemma no_degreeTwo_invariants (d : MarkedChart a.generators) :
    d.markedRep.NoDiagonalTwoInvariants :=
  no_degreeTwo_invariants_of_singleton r p h a d (AtlasContexts.one Topology.Prism.unit ())
    (inferInstanceAs (Unique (Fin 1)))

end

theorem comparison_of_centeredResolution (can : RepresentationTheory.Graded.HasKoszulResolution
      slots B) (w : HasCenteredResolution B) (s : HasStageMaps B r) :
    HasFirstOrderComparison B := by
  apply firstOrder_of_diskBounds
  intro K h
  obtain ⟨X, v, p⟩ := can K
  obtain ⟨a⟩ := w ((K.regular_iff diskLabels_complete).mpr h.face_bijective) v p.cofreeComparison
  obtain ⟨d⟩ := exists_chart p h a
  refine ⟨d.markedRep, no_degreeTwo_invariants r p h a d, fun g => ?_⟩
  obtain ⟨k, l⟩ := s v a d g
  exact ⟨k, comparison_of_factorizations r v a.generators.boundedSystem diskLabels
      diskLabels_complete p.cofreeComparison (marked_bound h a) l⟩

end JetRealization.DiskFiltration

end

end OAI.Geometry.ExoticSphere

namespace OAI.Geometry.ExoticSphere

set_option backward.isDefEq.respectTransparency false
set_option genInjectivity false

namespace JetRealization.DiskFiltration
open _root_.CategoryTheory OAI.CategoryTheory.DG OAI.Algebra.BigradedComplex
  OAI.RepresentationTheory.Algebraic
open OAI.CategoryTheory.FilteredDG OAI.CategoryTheory.BigradedDG.SquareZero
  OAI.CategoryTheory.GroupoidCoefficients

variable {P N : Type} [Group P] [Group N]
  {S : RepresentationTheory.Graded.DilationGroup P} {R : RepresentationTheory.Graded.DilationGroup
      N} (B : GroupSplitting .lifted S R)

attribute [local instance] RepresentationTheory.Graded.ChargeTruncation.finite_slots
  DGCat.relativeDK

theorem hasCenteredResolution : HasCenteredResolution B := by
  intro K reg X v p
  obtain ⟨s, hs⟩ := v.begins p reg
  exact ⟨⟨fun x => RepresentationTheory.Graded.ConeAcyclicity.depth_boundedBelow
        (reg.boundedBelow x), s, hs⟩⟩

theorem hasStageMaps (r : RepresentationTheory.Graded.KoszulTransfer slots B) : HasStageMaps B r :=
  fun v a d g => ⟨Jet.TransverseComparison.baseEquivalence g B diskLabels,
    Jet.TransverseComparison.LeadingTerms.axis r a.generators d v g diskLabels a.augmentation⟩

theorem shortComparison_of_firstOrder (c : HasFirstOrderComparison B) : HasShortComparison B := by
  intro Y am M f e
  obtain ⟨D, t, h⟩ := c _ (firstOrderLaws_of_unary B am e)
  refine ⟨D, t, fun g s t => ?_⟩
  obtain ⟨k, ⟨p⟩⟩ := h g
  exact ⟨GradedComparisonLift.passage (g := f) (h := k) p s t⟩

theorem firstOrderComparison : HasFirstOrderComparison B :=
  comparison_of_centeredResolution B (RepresentationTheory.Graded.koszulFunctor slots B)
    (RepresentationTheory.Graded.KoszulResolution.cofreeComplexKoszulComparison slots B)
    (hasCenteredResolution B) (hasStageMaps B _)

theorem shortComparison : HasShortComparison B :=
  shortComparison_of_firstOrder B (firstOrderComparison B)

theorem jetComparison : HasJetComparison B :=
  comparison_of_shortComparison B (source_plain B) (source_segal B) (shortComparison B)
    FilteredExtension.exists_comparisonFactorization

end JetRealization.DiskFiltration

end OAI.Geometry.ExoticSphere
