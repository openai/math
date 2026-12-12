import OAI.CategoryTheory.GroupoidCoefficients.EdgeGenerators

/-!
Elementary vertex and edge letters generate labelled words. Homogeneous induction reduces identities
on words to identities on these letters.
-/

namespace OAI.CategoryTheory.GroupoidCoefficients

noncomputable section

set_option genInjectivity false

open scoped Classical
open Function

open OAI.Algebra.BigradedComplex OAI.RepresentationTheory.Graded OAI.RepresentationTheory.Algebraic
  BigradedDG _root_.CategoryTheory
open SuperAlgebra Shuffle

set_option backward.isDefEq.respectTransparency false

variable {P : Type} [Group P] {S : DilationGroup P}

namespace CoefficientModule

variable (D : CoefficientModule S)

open FilteredDG (Weight eigenvalue)
variable (X : PresentedGroupoid)

/-- Single-edge letter. -/
def edgeLetter (e : X.E) : D.V →ₗ[ℂ] D.graphAlgebra X :=
  (D.edgeMap X e).lin ∘ₗ Shuffle.letter D.desuspend

lemma low_edgeLetter (e : X.E) :
    Shift D.L (D.graphAlgebra X).L (-step) (D.edgeLetter X e) :=
  shift_shiftGrading.mpr (((D.tensorFactors X).regular_edgeInclusion e).graded.comp
      (degree_letter D.desuspend))

lemma changeBasis_edgeMap (u : X.V → D.EvenEnd) (c : ℂ) (e : X.E) (h) :
    D.changeBasis X u c (D.edgeMap X e h) =
      D.edgeMap X e (((u (X.src e)).weightOperator c).mapEdge h) :=
  DFunLike.congr_fun (congrArg Point.hom (D.changeBasis_edgeValue X u c e)) h

lemma changeBasis_edgeLetter (u : X.V → D.EvenEnd) (c : ℂ) (e : X.E) (v) :
    D.changeBasis X u c (D.edgeLetter X e v) =
      D.edgeLetter X e (((u (X.src e)).weightOperator c).m v) := by
  rw [edgeLetter, LinearMap.comp_apply, SuperAlgebra.Hom.lin_apply, changeBasis_edgeMap,
      EvenEnd.mapEdge, map_letter]
  rfl

private def vertexAug : D.vertexAlgebra ⟶ base :=
  ofMaps GroupoidCoefficients.SquareZero.aug ((SquareZero.maps D.L base.gra _).mpr (by
    intro i v h
    exact show (0 : ℂ) ∈ base.L.component i from Submodule.zero_mem _))

private def augmentation : D.graphAlgebra X ⟶ base :=
  D.lift X (fun _ => D.vertexAug) (fun _ => point (aug D.desuspend))

lemma graphAlgebra_injective :
    Injective (algebraMap ℂ (D.graphAlgebra X)) := by
  intro c d eq
  have h := congrArg (D.augmentation X) eq
  rw [AlgHomClass.commutes, AlgHomClass.commutes] at h
  exact h

def letters : X.V ⊕ X.E → D.V →ₗ[ℂ] D.graphAlgebra X :=
  Sum.elim (D.vertexLetter X) (D.edgeLetter X)

private lemma letters_vertexInclusion (i : X.V) :
    ∃ f : D.graphAlgebra X →ₗ[ℂ] D.V, ∀ t v,
      f (D.letters X t v) = if t = Sum.inl i then v else 0 := by
  let a (j : X.V) : D.vertexAlgebra ⟶ D.vertexAlgebra :=
    if j = i then 𝟙 _ else D.vertexAug ≫ D.vertexAlgebra.scalar
  let b (_ : X.E) : D.edgeAlgebra ⟶ D.vertexAlgebra :=
    aug D.desuspend ≫ D.vertexAlgebra.scalar
  let l := (D.tensorFactors X).lift a b
  refine ⟨SquareZero.snd ∘ₗ l.lin, ?_⟩
  rintro (j|e) v

  · change SquareZero.snd ((D.tensorFactors X).lift a b
      ((D.tensorFactors X).vertexInclusion j (D.vertexGenerator v))) = _
    rw [VertexEdgeFactors.lift_vertexInclusion]
    by_cases h : j = i
    · rw [ite_eq_left (congrArg _ h)]
      simp only [a, ite_eq_left h]
      rfl
    · rw [ite_eq_right (fun e => h (Sum.inl.inj e))]
      simp only [a, ite_eq_right h]
      change SquareZero.snd (D.vertexAlgebra.scalar 0) = _
      rw [map_zero, map_zero]
  · change SquareZero.snd ((D.tensorFactors X).lift a b
      ((D.tensorFactors X).edgeInclusion e (Shuffle.letter D.desuspend v))) = _
    rw [VertexEdgeFactors.lift_edgeInclusion, ite_eq_right (by simp)]
    change SquareZero.snd (D.vertexAlgebra.scalar (aug D.desuspend
          (Shuffle.letter D.desuspend v))) = _
    rw [aug_letter, map_zero, map_zero]

private lemma letters_edgeInclusion (d : X.E) :
    ∃ f : D.graphAlgebra X →ₗ[ℂ] D.V, ∀ t v,
      f (D.letters X t v) = if t = Sum.inr d then v else 0 := by
  let a (_ : X.V) : D.vertexAlgebra ⟶ D.edgeAlgebra :=
    D.vertexAug ≫ D.edgeAlgebra.scalar
  let b (e : X.E) : D.edgeAlgebra ⟶ D.edgeAlgebra :=
    if e = d then 𝟙 _ else aug D.desuspend ≫ D.edgeAlgebra.scalar
  let l := (D.tensorFactors X).lift a b
  refine ⟨coeff D.desuspend ∘ₗ l.lin, ?_⟩
  rintro (j|e) v
  · change coeff D.desuspend ((D.tensorFactors X).lift a b
      ((D.tensorFactors X).vertexInclusion j (D.vertexGenerator v))) = _
    rw [VertexEdgeFactors.lift_vertexInclusion, ite_eq_right (by simp)]
    change coeff D.desuspend (D.edgeAlgebra.scalar 0) = _
    rw [map_zero, map_zero]
  · change coeff D.desuspend ((D.tensorFactors X).lift a b
      ((D.tensorFactors X).edgeInclusion e (Shuffle.letter D.desuspend v))) = _
    rw [VertexEdgeFactors.lift_edgeInclusion]
    by_cases h : e = d
    · rw [ite_eq_left (congrArg _ h)]
      simp only [b, ite_eq_left h]
      exact coeff_letter ..
    · rw [ite_eq_right (fun t => h (Sum.inr.inj t))]
      simp only [b, ite_eq_right h, SuperAlgebra.comp_apply]
      rw [aug_letter, map_zero, map_zero]

lemma letters_proj (t) :
    ∃ f : D.graphAlgebra X →ₗ[ℂ] D.V, ∀ s v,
      f (D.letters X s v) = if s = t then v else 0 :=
  match t with
  | .inl _ => D.letters_vertexInclusion ..
  | .inr _ => D.letters_edgeInclusion ..

lemma weightAction_letters (s v) :
    D.weightAction X (D.letters X s v) = D.letters X s (D.operator v) := by
  cases s with
  | inl i => exact D.changeBasis_vertexLetter X (fun _ => D.weightEnd) 1 i v
  | inr e =>
    have h := D.changeBasis_edgeLetter X (fun _ => D.weightEnd) 1 e v
    rw [EvenEnd.rate_one] at h
    exact h

lemma letters_mem (n : ℕ) (s v) (hv : v ∈ diagonal D.L n) :
    D.letters X s v ∈ GroupoidCoefficients.eigenspace (D.weightAction X).lin (1, n) := by
  rw [GroupoidCoefficients.mem_eigenspace, SuperAlgebra.Hom.lin_apply, weightAction_letters,
      D.operator_diagonal hv, map_smul]

def weightedAlgebra : WeightedAlgebra (D.graphAlgebra X) where
  gra := (D.graphAlgebra X).gra
  weightOperator := (D.weightAction X).alg
  extremal := IsEmpty X.E
  diagonalLayer n := ⨆ s, (diagonal D.L n).map (D.letters X s)

lemma letters_slot (n : ℕ) (s v) (hv : v ∈ diagonal D.L n) :
    D.letters X s v ∈ (D.weightedAlgebra X).diagonalLayer n :=
  (le_iSup (fun t => (diagonal D.L n).map (D.letters X t)) s)
    (Submodule.mem_map.mpr ⟨v, hv, rfl⟩)

private structure HomogeneousLetter (i : Degree) (n : ℕ) (v : D.V) : Prop where
  high : 2 ≤ n
  eq : totalDegree i = n
  gr : v ∈ D.L.component i

variable {D}

private lemma HomogeneousLetter.slot {i n} {v : D.V} (h : D.HomogeneousLetter i n v) :
    v ∈ diagonal D.L n :=
  region_on h.gr h.eq

variable (D)

private lemma homogeneousLetter_induction (v : D.V) {P : D.V → Prop}
    (zero : P 0)
    (add : ∀ v w, P v → P w → P (v+w))
    (term : ∀ i n v, D.HomogeneousLetter i n v → P v) : P v :=
  D.high.induction v zero add fun i hi v hv =>
    term i (totalDegree i).toNat v ⟨by omega, by omega, hv⟩

private structure HomogeneousWord (w : Weight) (j : Degree) (b : D.edgeAlgebra) : Prop where
  gr : b ∈ D.edgeAlgebra.L.component j
  weight : D.weightEnd.mapEdge b = eigenvalue w • b
  bound : WeightBounds w (totalDegree j)
  eq_one_of_weight_zero : w.1 = 0 → b = 1
  first : w.1 = 1 → ∃ v ∈ diagonal D.L w.2, b = Shuffle.letter D.desuspend v

private lemma homogeneousWord_one : D.HomogeneousWord 0 0 1 :=
  ⟨D.edgeAlgebra.gra.unit,by rw [map_one,FilteredDG.eigenvalue_zero,one_smul],
    WeightBounds.zero,fun _ => rfl,fun h => by simp at h⟩

private lemma HomogeneousWord.append {D : CoefficientModule S}
    {i n} {v : D.V} (h : D.HomogeneousLetter i n v)
    {j w} {b : D.edgeAlgebra} (k : D.HomogeneousWord w j b) :
    D.HomogeneousWord ((1, n) + w) (i + -step + j) (cons D.desuspend v b) where
  gr := by
    have shift : Shift D.L D.desuspend (-step) LinearMap.id :=
      shift_shiftGrading.mpr (fun _ _ => id)
    exact degree_cons D.desuspend (shift h.gr) k.gr
  weight := by
    rw [FilteredDG.eigenvalue_add, EvenEnd.mapEdge, map_cons]
    change cons D.desuspend (D.operator v) (D.weightEnd.mapEdge b) = _
    rw [D.operator_diagonal h.slot, k.weight, map_smul (cons D.desuspend), LinearMap.smul_apply,
        map_smul, smul_smul]
  bound := by
    rw [WeightedAlgebra.add_delta, WeightedAlgebra.add_delta, h.eq,
      show totalDegree (-step) = -1 from rfl]
    refine WeightBounds.add ?_ k.bound
    have := h.high
    constructor <;> simp; omega
  eq_one_of_weight_zero h := by simp at h
  first hw := by
    have z : w.1 = 0 := by simpa using hw
    rw [k.eq_one_of_weight_zero z]
    change ∃ v' ∈ diagonal D.L ((n + w.2 : ℕ) : ℤ), _ = _
    rw [k.bound.snd_eq_zero z, Nat.add_zero]
    exact ⟨v, h.slot, rfl⟩

private lemma homogeneousWord_induction (b : D.edgeAlgebra)
    {P : D.edgeAlgebra → Prop}
    (smul : ∀ (c : ℂ) b, P b → P (c • b))
    (add : ∀ b b', P b → P b' → P (b+b'))
    (term : ∀ w j b, D.HomogeneousWord w j b → P b) :
    P b := by
  induction b using Shuffle.induction generalizing P with
  | one => exact term _ _ _ (D.homogeneousWord_one)
  | cons v b ih =>
    induction v using D.homogeneousLetter_induction with
    | zero =>
      rw [map_zero, LinearMap.zero_apply]
      simpa using smul 0 1 (term _ _ _ (D.homogeneousWord_one))
    | add _ _ iv jv =>
      rw [map_add, LinearMap.add_apply]
      exact add _ _ iv jv
    | term i n v h =>
      refine ih (P := fun b => P (cons D.desuspend v b)) ?_ ?_ ?_
      · intro c b hb
        rw [map_smul]; exact smul _ _ hb
      · intro b b' hb hb'
        rw [map_add]; exact add _ _ hb hb'
      · exact fun _ _ _ k => term _ _ _ (k.append h)
  | smul _ _ ih => exact smul _ _ (ih smul add term)
  | add _ _ ib ib' => exact add _ _ (ib smul add term) (ib' smul add term)

private lemma vertexLetter_piece (i : X.V) {j n v} (h : D.HomogeneousLetter j n v) :
    (D.weightedAlgebra X).WeightComponent (1, n) j (D.vertexLetter X i v) where
  gr := D.grade_vertexLetter X i h.gr
  weight := D.letters_mem X n (.inl i) v h.slot
  bound := by
    rw [h.eq]
    have := h.high
    constructor <;> simp; omega
  extremal _ := h.eq
  ground h := by simp at h
  low _ := D.letters_slot X n (.inl i) v h.slot

private lemma edgeMap_piece (e : X.E) {w j b} (h : D.HomogeneousWord w j b) :
    (D.weightedAlgebra X).WeightComponent w j (D.edgeMap X e b) where
  gr := ((D.tensorFactors X).regular_edgeInclusion e).mem h.gr
  weight := GroupoidCoefficients.mem_eigenspace.mpr (by
    change D.weightAction X (D.edgeMap X e b) = _
    rw [weightAction, changeBasis_edgeMap, EvenEnd.rate_one, h.weight, map_smul])
  bound := h.bound
  extremal h := ((show IsEmpty X.E from h).false e).elim
  ground z := by
    rw [h.eq_one_of_weight_zero z, map_one]
    exact ⟨1, map_one (algebraMap ℂ (D.graphAlgebra X))⟩
  low k := by
    obtain ⟨v,hv,rfl⟩ := h.first k
    exact D.letters_slot X w.2 (.inr e) v hv

lemma weightedAlgebra_full : (D.weightedAlgebra X).Spans := by
  intro a
  induction a using D.graphAlgebra_induction X with
  | dock i v =>
    induction v using D.homogeneousLetter_induction with
    | zero =>
      rw [map_zero, ← map_zero (algebraMap ℂ (D.graphAlgebra X))]
      exact .piece ((D.weightedAlgebra X).scalar _)
    | add => rw [map_add]; exact .add ‹_› ‹_›
    | term j n v h => exact .piece (D.vertexLetter_piece X i h)
  | yarn e b =>
    induction b using D.homogeneousWord_induction with
    | smul => rw [map_smul]; exact .smul ‹_› _
    | add => rw [map_add]; exact .add ‹_› ‹_›
    | term w j b h => exact .piece (D.edgeMap_piece X e h)
  | scalar => exact .piece ((D.weightedAlgebra X).scalar _)
  | add => exact .add ‹_› ‹_›
  | mul => exact .mul ‹_› ‹_›

lemma graphAlgebra_weighted : Weighted (D.graphAlgebra X).L (D.weightAction X).alg :=
  (D.weightedAlgebra_full X).weighted (D.weightAction_grade X).graded (D.graphAlgebra_injective X)

lemma letters_capture (n : ℕ) {I : Type}
    (t : I → X.V ⊕ X.E) (ht : Bijective t)
    (f : (I →₀ (D.diagonalPart n).V) →ₗ[ℂ] D.graphAlgebra X)
    (hf : ∀ i v, f (.single i v) = D.letters X (t i) (D.includePart n v)) :
    IdentifiesEigenspace (D.weightAction X).lin (1, n) f where

  inj := by
    intro x y h
    refine Finsupp.ext (fun i => Subtype.ext ?_)
    obtain ⟨p, hp⟩ := D.letters_proj X (t i)
    have q (z) : p (f z) = D.includePart n (z i) := by
      induction z using Finsupp.induction_linear with
      | zero => simp
      | add => simp [*]
      | single j v =>
        rw [hf, hp, Finsupp.single_apply]
        by_cases e : j = i
        · subst j; simp
        · rw [ite_eq_right (ht.injective.ne e), ite_eq_right e, map_zero]
    change D.includePart n (x i) = D.includePart n (y i)
    rw [← q, ← q, h]
  range := by
    refine le_antisymm ?_ ((D.weightedAlgebra_full X).low n |>.trans ?_)
    · rintro _ ⟨z, rfl⟩
      induction z using Finsupp.induction_linear with
      | zero => rw [map_zero]; exact Submodule.zero_mem _
      | add => rw [map_add]; exact Submodule.add_mem _ ‹_› ‹_›
      | single i v => rw [hf]; exact D.letters_mem X n _ _ v.property
    · refine iSup_le (fun s => ?_)
      obtain ⟨i, rfl⟩ := ht.surjective s
      rintro _ ⟨v, hv, rfl⟩
      exact ⟨_, hf i ⟨v, hv⟩⟩

end CoefficientModule

end

end OAI.CategoryTheory.GroupoidCoefficients
