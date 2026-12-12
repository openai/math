import OAI.Geometry.ExoticSphere.Jet.ScalarComparison
import OAI.Geometry.ExoticSphere.JetRealization.MultiplicativeComparison
import OAI.Geometry.ExoticSphere.JetRealization.WeightInduction
import OAI.RepresentationTheory.Graded.LowDegreeCobar

/-!
The obstruction test selects a maximal coordinate resolution. Its evaluation gap controls the
comparison in low degrees.
-/

/-! The generation criterion. -/

namespace OAI.Geometry.ExoticSphere

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 1600

namespace JetRealization.Resolution
open OAI.Algebra.BigradedComplex OAI.RepresentationTheory.Algebraic
  OAI.RepresentationTheory.CurrentAlgebra
open _root_.CategoryTheory OAI.CategoryTheory.DG OAI.CategoryTheory.BigradedDG Holonomy

attribute [local instance] DGCat.relativeDK

local notation "J" => ReflectionContexts diskReflections
variable {P : DiskOperations (J)} {p : PositiveModel P}
  {O : CoordinateRing FreeGroupOnNonzeroMatrices}

section
variable {g : EquivariantCoordinates O} {T : RepresentationTheory.Graded.DilationCharacter (J)}
  {F : ComparisonFamily p g} {n : ℕ}

namespace InductionStep

private abbrev coefficientSpaces (F : ComparisonFamily p g) (n : ℕ) :
    P.cellNet ((slotAction g P.one).forms False) :=
  compatibleLetters F n

variable (h : InductionStep T F n) (ht : T.val P.m = 1)
include h ht

private theorem stable_coefficients : DiskOperations.ScalarStable (coefficientSpaces F n) where
  left {r s t} u v w hu e := by
    have e' : w = ((matrixCategory g P.one).compPair r s t).e (scalarMatrix g s t v) u :=
      Subtype.ext (e.trans (RepresentationTheory.Graded.Entry.left_matrix v.val u.val))
    rw [e']
    exact h.compatibleLetters_left hu v
  right {r s t} u v w hu e := by
    have e' : w = ((matrixCategory g P.one).compPair r s t).e u (scalarMatrix g r s v) :=
      Subtype.ext (e.trans (RepresentationTheory.Graded.Entry.right_matrix v.val u.val))
    rw [e']
    exact h.compatibleLetters_right hu v
  stack s t _ v w hu hw := h.compatibleLetters_stack ht s t hu v w hw

lemma compatibleOnLetters_singleton (source : SpannedByCompatibleEntries F) :
    CompatibleOnLetters F n P.one := by
  have span := h.compatibleLetters_span ht source (disk_spans P.two)
    (DiskOperations.entrySpan (coefficientSpaces F n)) (fun _ _ _ hz => DiskOperations.enters_entrySpan (coefficientSpaces F n) hz)
  intro s t z hz
  exact (P.rigid (coefficientSpaces F n) (h.stable_coefficients ht) z
    (fun i j => span (matrixComplex_homogeneous_iff.mp hz i j))).2

lemma compatibleOnLetters (source : SpannedByCompatibleEntries F) (x : J) :
    CompatibleOnLetters F n x := by
  induction x using TransportEquivalence.induction with
  | blank _ hx => exact h.compatibleOnLetters_empty hx
  | one x hx =>
    obtain ⟨f, -⟩ := ReflectionContexts.routes_exist (x := ⟨x⟩) (y := ⟨P.one⟩) false
      (fun _ => P.slot.default)
    exact h.compatibleOnLetters_of_active f.active (p.invertsReparametrizations.singleton hx P.slot f.active).1
      (h.compatibleOnLetters_singleton ht source)
  | split c ha hb => exact h.compatibleOnLetters_of_cuts c ha hb

end InductionStep

/-! ## Weight induction -/

namespace ExtensionLaws

private def CompatibleInBidegree (T : RepresentationTheory.Graded.DilationCharacter (J))
    (F : ComparisonFamily p g) (n d : ℕ) :
    Prop :=
  ∀ ⦃x : J⦄ ⦃s t : Label x⦄ ⦃z⦄, z ∈ (matrixComplex g x s t).G (bidegree d n) → CompatibleAt T F z

private lemma weight_bound {x : J} {s t : Label x} {d : ℕ} {z}
    (hz : z ∈ (matrixComplex g x s t).G (bidegree d n)) (nz : z ≠ 0) :
    d ≤ n ∧ (d = 0 → n = 0) := by
  obtain ⟨a, b, e, h⟩ := matrixComplex_support g s t hz nz
  obtain ⟨rfl, rfl⟩ := bidegree_inj.mp e
  exact h

private lemma compatible_products (ih : ∀ m, m < n → ∀ d, CompatibleInBidegree T F m d)
    (d : ℕ) :
    CompatibleInBidegree T F n (d+2) := by
  intro x s t z hz
  refine (slotAction g x).mat_peel (d := d+1) (disk_spans x) hz
    (P := fun z : matrixComplex g x s t => CompatibleAt T F z) CompatibleAt.zero (fun _ _ => CompatibleAt.add) ?_
  intro a b hb e j y hy ny u hu _
  have ha := (weight_bound (x := x) (s := j) (t := t) (g := g) hy ny).1
  exact (ih a (by omega) (d+1) hy).mul (ih b (by omega) 1 hu)

variable (h : ExtensionLaws T F) (ht : T.val P.m = 1) (source : SpannedByCompatibleEntries F)
include h ht source

private lemma compatible_all_degrees (n : ℕ) : ∀ d, CompatibleInBidegree T F n d := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro d x s t z hz
    by_cases nz : z = 0
    · rw [nz]; exact CompatibleAt.zero
    have b := weight_bound hz nz
    match d with
    | 0 =>
      have : n = 0 := b.2 rfl
      subst n
      exact h.base hz (.inl rfl)
    | 1 =>
      rcases eq_or_lt_of_le b.1 with e | e
      · subst n
        exact h.base hz (.inr rfl)
      have step : InductionStep T F n :=
        ⟨h, e, fun hz => compatible_products ih 0 hz⟩
      exact step.compatibleAt_of_letters (step.compatibleOnLetters ht source) hz
    | d+2 => exact compatible_products ih d hz

theorem compatibleEverywhere : CompatibleEverywhere T F := by
  intro x s t z
  induction z using (matrixComplex g x s t).cx.toGrading.induction with
  | A _ _ a b => exact a.add b
  | H i z hz =>
    by_cases nz : z = 0
    · rw [nz]; exact CompatibleAt.zero
    obtain ⟨d, n, rfl, -⟩ := matrixComplex_support g s t hz nz
    exact h.compatible_all_degrees ht source n d hz

end ExtensionLaws
end

section
variable (F : PositiveModel.MultiplicativeComparison p)

private abbrev dilationCharacter := reflectionTwist diskReflections F.key

private def freeComparison : ComparisonFamily p equivariantCoordinates_free := fun x => {
  app := fun s t => {
    map := F.map (x := x) (s := s) (t := t)
    graded := by intro _ _ hv; exact F.graded hv }
  mul := fun _ _ _ => F.mul
  one := fun s =>
    (congrArg F.map (((PositiveModel.firstScalarInclusion F.key).app x).map_unit s).symm).trans
      ((F.includeScalars _).trans ((p.scalarInclusion.app x).map_unit s))
}

private lemma extensionLaws :
    ExtensionLaws (dilationCharacter F) (Resolution.freeComparison F) where
  scalar _ _ _ := F.includeScalars
  base {x s t i z} hz hi := by
    have hd : i.2 ≤ 2 := by rcases hi with rfl | rfl <;> decide
    exact ⟨(F.low hd hz).symm, fun hf => (F.push hf hd hz).symm,
      fun c => (F.split c hd hz).symm⟩
  chain_of_exactImage _ hz r := (F.resolves hz r).symm

/-- A resolving matrix for F. -/
def Resolves : EntryTest P :=
  fun s t z =>
    ((p.relabeled.obj P.one).homComplex s t).d (F.map z) =
      F.map ((matrixComplex equivariantCoordinates_free P.one s t).d z)

private lemma obstructionTest_eq :
    obstructionTest (Resolution.freeComparison F) = Resolution.Resolves F :=
  funext fun _ => funext fun _ => funext fun _ => propext eq_comm

abbrev ClosedUnderResolution (O : CoordinateRing FreeGroupOnNonzeroMatrices) :=
  ClosedUnderTest (Resolution.Resolves F) O

variable (g : EquivariantCoordinates O)

def restrictedMap (x : J) (s t : Label x) :
    matrixComplex g x s t →ₗ[ℂ] (p.relabeled.obj x).homComplex s t :=
  F.map.comp (embed g x s t).map

def CommutesWithDiff : Prop :=
  ∀ x (s t : Label x) (z : matrixComplex g x s t),
    ((p.relabeled.obj x).homComplex s t).d (restrictedMap F g x s t z) =
      restrictedMap F g x s t ((matrixComplex g x s t).d z)

def evaluate (h : CommutesWithDiff F g) (x : J) (s t : Label x) :
    Hom (matrixComplex g x s t) ((p.relabeled.obj x).homComplex s t) where
  map := restrictedMap F g x s t
  preservesDegree _ _ hz := F.graded ((embed g x s t).preservesDegree hz)
  comm z := (h x s t z).symm

lemma evaluate_def (h : CommutesWithDiff F g) (x : J) (s t : Label x)
    (z : matrixComplex g x s t) :
    evaluate F g h x s t z = F.map (embed g x s t z) := rfl

private lemma commutesWithDiff (w : CompatibleEverywhere (dilationCharacter F)
      (descend g (Resolution.freeComparison F))) :
    CommutesWithDiff F g :=
  fun _ _ _ z => Eq.symm (w _ _ _ z).mem_chainLocus

private lemma exists_maximal_resolution (ht : (dilationCharacter F).val P.m = 1) :
    ∃ (O : CoordinateRing FreeGroupOnNonzeroMatrices) (g : EquivariantCoordinates O),
      ClosedUnderResolution F O ∧ CompatibleEverywhere (dilationCharacter F)
      (descend g (Resolution.freeComparison F)) := by
  obtain ⟨O, g, j, m⟩ := exists_maximal (obstructionTest (Resolution.freeComparison F))
  rw [obstructionTest_eq] at m
  exact ⟨O, g, m, (descend_extensionLaws g _ _ (extensionLaws F)).compatibleEverywhere ht
      (spannedByCompatibleEntries g _ j)⟩

end

def HasEvaluationGap : Prop :=
  ∀ {P : DiskOperations (J)} {p : PositiveModel P} (F : PositiveModel.MultiplicativeComparison p)
    {O : CoordinateRing FreeGroupOnNonzeroMatrices} (g : EquivariantCoordinates O),
      ClosedUnderResolution F O →
    ∀ (h : CommutesWithDiff F g) (s t : Label P.one),
      Morita.ConeBound 2 (Morita.CohomologyMap.ofMap (evaluate F g h P.one s t))

/-- `PositiveModel` realization on the disk `ReflectionContexts`. -/
theorem disk_realization (c : HasEvaluationGap)
    (h : ∀ p : PositiveModel reflectedDisk, Nonempty (PositiveModel.LinearComparison p)) :
    Jet.MarkedComparison.ScalarModel.AdmitsScalarComparison := by
  intro p
  obtain ⟨s⟩ := h p
  obtain ⟨F⟩ := s.multiplicativeComparison
  obtain ⟨O, g, m, w⟩ := exists_maximal_resolution F rfl
  have t := descend_extensionLaws g _ _ (extensionLaws F)
  exact ⟨O, g, F.key, w.realize t, w.realize_scalarMap t, c F g m (commutesWithDiff F g w)⟩

end JetRealization.Resolution

end

end OAI.Geometry.ExoticSphere

namespace OAI.Geometry.ExoticSphere

noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace JetRealization.Resolution
open OAI.RepresentationTheory.CurrentAlgebra OAI.RepresentationTheory.Graded.CobarComparison
open OAI.RepresentationTheory.Algebraic OAI.Algebra.BigradedComplex OAI.CategoryTheory.BigradedDG
open OAI.CategoryTheory.DG _root_.CategoryTheory Holonomy OAI.CategoryTheory.GroupoidCoefficients
  Skein.EnhancedSewing AnnularWords

local notation "Dsk" => ReflectionContexts diskReflections
local notation "Pal" => diskMatrixLabels Dsk

variable {P : DiskOperations Dsk} {p : PositiveModel P}
variable {O : CoordinateRing FreeGroupOnNonzeroMatrices} (g : EquivariantCoordinates O)

private def singletonComparison (P : DiskOperations Dsk) :
    CobarMap ((slotDilation equivariantCoordinates_free P.one).form False).toComplex
      ((slotAction equivariantCoordinates_free P.one).forms False) where
  identify := ((evalSlot P equivariantCoordinates_free).forms False).toLinearMap
  chainCompatible := ((evalSlot P equivariantCoordinates_free).dforms False).chainCompatible
  bij :=
    ⟨Function.LeftInverse.injective (constant_eval_forms P equivariantCoordinates_free),
      fun a => ⟨_, eval_constant_forms P equivariantCoordinates_free a⟩⟩
  frame a := by
    refine ⟨fun _ => a⁻¹, fun f => ?_⟩
    let B := fun _ : Slot P.one => a⁻¹
    let R := (slotAction equivariantCoordinates_free P.one)
    let s := evalSlot P equivariantCoordinates_free
    refine (congrArg (R.forms False B) (s.tau False f)).trans ?_
    refine (R.forms_tau False B _).trans ?_
    refine Eq.trans ?_ (s.tau False ((free_conjugation a).pull f)).symm
    refine congrArg ((slotDilation equivariantCoordinates_free P.one).tau False) ?_
    exact ev_ext fun n => by
      change ev (conjugation a⁻¹⁻¹ (n P.slot.default)) f = _
      rw [inv_inv]
      rfl

private abbrev freeAction (P : DiskOperations Dsk) :=
  ((slotAction equivariantCoordinates_free P.one).equivariantDGA False).equivariantComplex

variable (P)

private lemma entrywise_range (s t : Label P.one) :
    IdentifiesImage (X := (Pal).matrixModule s) (Y := (Pal).matrixModule t) (h := freeAction P)
      (singletonComparison P) g (embed g P.one s t) where
  inj := embed_inj ..
  in_range w i j := by
    refine ⟨(constantSlot P g).forms False (entry w i j), ?_⟩
    exact (slotInclusion_evalSlot P g _).symm.trans
      (congrArg ((slotInclusion g P.one).forms False) (eval_constant_forms ..))
  surj {_ _} _ hu := embed_lift g fun i j => by
    obtain ⟨a, h⟩ := hu i j
    exact ⟨_, (slotInclusion_evalSlot P g a).trans h⟩

variable {P}

private lemma positive_target (p : PositiveModel P) (x : Dsk) (s t : Label x) :
    ShiftGrading ((p.relabeled.obj x).homComplex s t) where
  low_degree_support {i z} hz ne lt := by
    have one := p.one x s t _ _ hz
    have pos := (p.supported x).cohomologicallySupported s t hz ne
    obtain ⟨-, -, nng, zero⟩ := pos
    rcases show totalDegree i = 0 ∨ totalDegree i = 1 by omega with e | e
    · exact .inl (Prod.ext (by change i.1 = 0; specialize zero e; unfold totalDegree at e; omega)
        (zero e))
    · have h := one e ne
      exact .inr (Prod.ext (by change i.1 = -1; unfold totalDegree at e; omega) h)
  prior {i} hi {w} hw := by
    by_contra ne
    have pos := p.supported x s t hw ne
    rcases hi with rfl|rfl <;> revert pos <;>
      simp only [Truncation.SupportCone.evenDiagonalCone] <;> decide

private lemma degreeZero_comparison {A B : DGCat} (f : A ⟶ B)
    (h : Truncation.SupportCone.zeroCone.Supported A) (hf : Truncation.FullyFaithfulAtZero f)
    (a b : A.Obj) (r : ShiftGrading (B.homComplex (f.obj a) (f.obj b))) :
    BijectiveAt (A.homComplex a b) (B.homComplex (f.obj a) (f.obj b))
      (RepresentationTheory.Graded.chainMap (f.map a b)) 0 := by
  constructor
  · intro u hu e
    have d := h.differential_eq_zero u
    have :
        Truncation.gradedCohomologyMap f a b 0 ⟨_, Cochain.cl_G _ d hu⟩ =
          Truncation.gradedCohomologyMap f a b 0 0 := by
      apply Subtype.ext
      change mapH (f.map a b) _ = mapH (f.map a b) 0
      rw [mapH_cl, (mapH (f.map a b)).map_zero, Cochain.cl_eq0]
      change RepresentationTheory.Graded.chainMap (f.map a b) u ∈ _
      rw [e]
      exact Submodule.zero_mem _
    have z : Cochain.cl _ u d = 0 :=
      congrArg Subtype.val ((hf a b).1 this)
    obtain ⟨v, rfl⟩ := (Cochain.cl_eq0 ..).mp z
    exact h.differential_eq_zero v
  · intro z hz dz
    obtain ⟨⟨w, hw⟩, e⟩ := (hf a b).2 ⟨_, Cochain.cl_G _ dz hz⟩
    obtain ⟨u, hu, du, rfl⟩ := Cochain.surj_G _ hw
    have t : mapH (f.map a b) (Cochain.cl _ u du) = Cochain.cl _ z dz :=
      congrArg Subtype.val e
    rw [mapH_cl] at t
    exact ⟨u, hu, r.injective (.inl rfl) ((f.map a b).preservesDegree hu) hz t⟩

private lemma degreeZero_of_gap {A B C : Cochain} (a : Hom A B) (K : A → C) (F : B → C)
    (hA : ∀ x, x ∈ A.G 0) (t : BijectiveAt A C K 0)
    (cover : ∀ y ∈ B.G 0, ∃ x, a x = y)
    (sq : ∀ x, F (a x) = K x) :
    BijectiveAt B C F 0 where
  inj {y} hy e := by
    obtain ⟨x, rfl⟩ := cover _ hy
    rw [t.inj (hA x) ((sq x).symm.trans e), a.map_zero]
  surj {_} hy dy := by
    obtain ⟨x, hx, rfl⟩ := t.surj hy dy
    exact ⟨a x, a.preservesDegree hx, sq x⟩

variable (F : PositiveModel.MultiplicativeComparison p)

set_option maxRecDepth 2048 in
private lemma lowDegree_comparison (x : Dsk) (s t : Label x) (i : Degree) (hi : LowDegree i) :
    BijectiveAt (PositiveModel.firstCell F.key x s t) ((p.relabeled.obj x).homComplex s t)
      (F.map (x := x) (s := s) (t := t)) i := by
  rcases hi with rfl|rfl
  · have Z := degreeZero_comparison (p.scalarInclusion.app x) ((Pal).concentrated _) (p.zero x)
      s t (positive_target p _ _ _)
    exact degreeZero_of_gap
      (B := PositiveModel.firstCell F.key x s t)
      (((PositiveModel.firstScalarInclusion F.key).app x).map s t)
      _ _
      (fun _ => ((Pal).concentrated x).zeroCone _)
      Z
      (fun _ hy => (slotAction equivariantCoordinates_free x).mat_zero
        (X := (Pal).matrixModules x) (i := s) (j := t) hy)
      (fun a => F.includeScalars (x := x) (s := s) (t := t) a)
  · exact ⟨fun {u} => F.injective (x := x) (s := s) (t := t) u,
      fun {u} => F.cycleQuotient (x := x) (s := s) (t := t) u⟩

set_option maxRecDepth 2048 in
private lemma obstruction_bound (s t : Label P.one) (full : ClosedUnderResolution F O) :
    ExactnessCriterion (X := (Pal).matrixModule s) (Y := (Pal).matrixModule t) (h := freeAction P)
      (Z := (p.relabeled.obj P.one).homComplex s t)
      (singletonComparison P) O (F.map (x := P.one) (s := s) (t := t)) := by
  intro n hn u hu eu f hf e g'
  have bu : Resolution.Resolves F s t u :=
    F.resolves (x := P.one) (s := s) (t := t) (m := n) (v := u) hu eu
  refine full s t n u (Matrix.of f) hn bu hf (fun i j => (e i j).symm) ?_
  convert g' using 3
  ext v
  change (∃ i j, (f i j).val = v) ↔ ∃ p : (Pal).idx t × (Pal).idx s, (f p.1 p.2).val = v
  exact ⟨fun ⟨i, j, h⟩ => ⟨(i, j), h⟩,
    fun ⟨⟨i, j⟩, h⟩ => ⟨i, j, h⟩⟩

set_option maxRecDepth 2048 in
theorem evaluation_gap : HasEvaluationGap := by
  intro P p F O g full h s t
  exact IdentifiesImage.gap _ _ (entrywise_range P g s t) (positive_target p _ _ _)
    (F.map (x := P.one) (s := s) (t := t)) (evaluate F g h P.one s t)
    (obstruction_bound F s t full) (lowDegree_comparison F P.one s t)
    (fun w => (evaluate_def F g h P.one s t w).symm)

end JetRealization.Resolution

end

end OAI.Geometry.ExoticSphere
