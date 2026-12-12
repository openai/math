import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import OAI.Geometry.Skein.Lee.AssociatedGraded

/-!
Pairs of homogeneous classes span the homology of a tensor product. The exchange map acts on these
representatives with the Koszul sign.
-/

/-! Elements of a tensor product. -/

namespace OAI.Geometry.Skein.Lee.Khovanov.FilteredComplex

noncomputable section
open Function Finset
open scoped BigOperators Matrix

open Complexes GradedBasis
variable (X Y X' Y' : FilteredComplex)

def pair (x : X.Chains) (y : Y.Chains) : (FilteredComplex.tensor X Y).Chains :=
  fun i => x i.1 * y i.2

theorem pair_addL (x u y) :
    FilteredComplex.pair X Y (x+u) y = FilteredComplex.pair X Y x y +
      FilteredComplex.pair X Y u y := by
  ext; simp [FilteredComplex.pair, add_mul]

theorem pair_addR (x y v) :
    FilteredComplex.pair X Y x (y+v) = FilteredComplex.pair X Y x y +
      FilteredComplex.pair X Y x v := by
  ext; simp [FilteredComplex.pair, mul_add]

theorem pair_smulL (c : ℂ) (x y) :
    FilteredComplex.pair X Y (c • x) y = c • FilteredComplex.pair X Y x y := by
  ext; simp [FilteredComplex.pair, mul_assoc]

theorem pair_smulR (c : ℂ) (x y) :
    FilteredComplex.pair X Y x (c • y) = c • FilteredComplex.pair X Y x y := by
  ext; simp [FilteredComplex.pair, mul_left_comm]

@[simp] theorem pair_zeroL (y) : FilteredComplex.pair X Y 0 y = 0 := by
  ext; simp [FilteredComplex.pair]

@[simp] theorem pair_zeroR (x) : FilteredComplex.pair X Y x 0 = 0 := by
  ext; simp [FilteredComplex.pair]

variable {X Y X' Y'} {p q : Bidegree} {x : X.Chains} {y : Y.Chains}

lemma Homogeneous.pair (u : X.Homogeneous p x) (v : Y.Homogeneous q y) :
    (X.tensor Y).Homogeneous (p+q) (FilteredComplex.pair X Y x y) := by
  intro i h
  by_cases z : X.degree i.1 = p
  · simp only [FilteredComplex.pair, v i.2 (fun t => h (congrArg₂ (·+·) z t)), mul_zero]
  simp [FilteredComplex.pair, u _ z]

lemma Homogeneous.act (u : X.Homogeneous p x) (k : ℤ) (a : X.Matrices X') (b : Y.Matrices Y')
    (y : Y.Chains) :
    gradedTensor k a b *ᵥ FilteredComplex.pair X Y x y =
      χ (k*p.1) • FilteredComplex.pair X' Y' (a *ᵥ x) (b *ᵥ y) := by
  ext j
  simp only [FilteredComplex.pair, Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct,
    Fintype.sum_prod_type, Finset.mul_sum, gradedTensor, Matrix.of_apply]
  rw [Finset.sum_comm]
  simp only [Finset.sum_mul, Finset.mul_sum]
  refine sum_congr rfl fun i _ => sum_congr rfl fun t _ => ?_
  by_cases e : X.degree t = p
  · rw [show X.toGradedBasis.h t = p.1 from congrArg Prod.fst e]
    ring
  simp [u t e]

lemma Homogeneous.dpair (u : X.Homogeneous p x) (y : Y.Chains) :
    (X.tensor Y).differential (FilteredComplex.pair X Y x y) =
    FilteredComplex.pair X Y (X.differential x) y + χ p.1 • FilteredComplex.pair X Y x
      (Y.differential y) := by
  simp [differential, tensor_d, u.act]

lemma Cycle.pair (u : X.Cycle p x) (v : Y.Cycle q y) :
    (X.tensor Y).Cycle (p+q) (FilteredComplex.pair X Y x y) :=
  ⟨u.1.pair v.1, by rw [u.1.dpair, u.2, v.2]; simp⟩

lemma stack_act (a : X.Matrices X') (b : Y.Matrices Y') (x : X.Chains) (y : Y.Chains) :
    gradedTensor 0 a b *ᵥ FilteredComplex.pair X Y x y = FilteredComplex.pair X' Y' (a *ᵥ x)
      (b *ᵥ y) := by
  ext j
  simp only [FilteredComplex.pair, Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Finset.mul_sum,
    gradedTensor, Matrix.of_apply, zero_mul, χ_zero]
  rw [Finset.sum_comm]
  simp only [Finset.sum_mul]
  refine sum_congr rfl fun i _ => sum_congr rfl fun t _ => ?_
  ring

lemma IsChainMap.pair {m n : ℤ} {a : X.Matrices X'} {b : Y.Matrices Y'}
    (u : X.IsChainMap X' m a) (v : Y.IsChainMap Y' n b) (x y) :
    (X.tensor Y).gradedMap (X'.tensor Y') (m+n) (gradedTensor 0 a b)
      (FilteredComplex.pair X Y x y) =
      FilteredComplex.pair X' Y' (X.gradedMap X' m a x) (Y.gradedMap Y' n b y) := by
  unfold gradedMap; rw [u.tensor_top v]; exact stack_act ..

-- Both descent directions (only on vectors of same grade).
lemma pair_cls_zeroL (x0 : X.Homogeneous p x) (zx : X.cls x = 0) (v : Y.Cycle q y) :
    (FilteredComplex.tensor X Y).cls (FilteredComplex.pair X Y x y) = 0 := by
  obtain ⟨a, i, rfl⟩ := X.bound x0 zx
  have w := i.dpair y
  rw [v.2] at w
  simp only [pair_zeroR, smul_zero, add_zero] at w
  rw [← w, cls_D]

lemma pair_cls_zeroR (u : X.Cycle p x) (zy : Y.cls y = 0) :
    (FilteredComplex.tensor X Y).cls (FilteredComplex.pair X Y x y) = 0 := by
  obtain ⟨a, rfl⟩ := (Submodule.Quotient.mk_eq_zero _).mp zy
  have w := congrArg (fun y => χ p.1 • y) (u.1.dpair a)
  simp only [u.2, pair_zeroL, zero_add, smul_smul, χ_flat, one_smul] at w
  rw [← w, map_smul, cls_D, smul_zero]

lemma pair_cls_homotopicL {x'} (u : X.Cycle p x) (z : X.Cycle p x') (zx : X.cls x = X.cls x')
    (v : Y.Cycle q y) :
    (FilteredComplex.tensor X Y).cls (FilteredComplex.pair X Y x y) =
      (FilteredComplex.tensor X Y).cls (FilteredComplex.pair X Y x' y) := by
  rw [← sub_eq_zero, ← map_sub, show FilteredComplex.pair X Y x y - FilteredComplex.pair X Y x' y =
      FilteredComplex.pair X Y (x-x') y from Eq.symm
    (by ext; simp [FilteredComplex.pair, sub_mul])]
  exact pair_cls_zeroL ((X.cycle_iff.mp ((X.cycles p).sub_mem u z)).1)
    (by rw [map_sub, zx, sub_self]) v

lemma pair_cls_homotopicR {y'} (u : X.Cycle p x) (zy : Y.cls y = Y.cls y') :
    (FilteredComplex.tensor X Y).cls (FilteredComplex.pair X Y x y) =
      (FilteredComplex.tensor X Y).cls (FilteredComplex.pair X Y x y') := by
  rw [← sub_eq_zero, ← map_sub, show FilteredComplex.pair X Y x y - FilteredComplex.pair X Y x y' =
      FilteredComplex.pair X Y x (y-y') from Eq.symm
    (by ext; simp [FilteredComplex.pair, mul_sub])]
  exact pair_cls_zeroR u (by rw [map_sub, zy, sub_self])

end

end OAI.Geometry.Skein.Lee.Khovanov.FilteredComplex

namespace OAI.Geometry.Skein.Lee.Khovanov.FilteredComplex

noncomputable section
open Function Finset
open scoped BigOperators Matrix

open GradedBasis

variable (X Y : FilteredComplex)

abbrev associatedGraded : FilteredComplex where
  __ := X.toGradedBasis
  d := X.gradedDifferential
  weighted := X.homogeneous_gradedDifferential.weighted
  d_sq_zero := X.gradedDifferential_sq_zero

private lemma pseudoinverse :
    ∃ k : X.Matrices X, X.gradedDifferential * k * X.gradedDifferential = X.gradedDifferential := by
  obtain ⟨g, v⟩ := Module.projective_lifting_property
    (X.differential.rangeRestrict) (LinearMap.id) (LinearMap.range_eq_top.mp (LinearMap.range_rangeRestrict _))
  obtain ⟨j, m⟩ := LinearMap.exists_leftInverse_of_injective _
    (LinearMap.ker_eq_bot.mpr (LinearMap.range X.differential).injective_subtype)
  obtain ⟨k, r⟩ := Matrix.toLin'.surjective (g.comp j)
  refine ⟨k, Matrix.toLin'.injective ?_⟩
  simp only [Matrix.toLin'_mul, r]
  apply LinearMap.ext; intro x
  change X.differential (g (j (X.differential x))) = X.differential x
  have a : j (X.differential x) = X.differential.rangeRestrict x :=
    LinearMap.congr_fun m (X.differential.rangeRestrict x)
  rw [a]
  exact congrArg Subtype.val (LinearMap.congr_fun v (X.differential.rangeRestrict x))

private lemma grInv :
    ∃ k : X.Matrices X,
      X.toGradedBasis.Homogeneous _ (-δ) k ∧ X.gradedDifferential * k * X.gradedDifferential =
        X.gradedDifferential := by
  obtain ⟨k, e⟩ := pseudoinverse X
  let h : X.Matrices X :=
    Matrix.of fun i j => if X.degree i = X.degree j - δ then k i j else 0
  have hk {i j} (z : h i j ≠ 0) : X.degree i = X.degree j-δ := by
    by_contra q; exact z (by simp [h, q])
  refine ⟨h, fun _ _ z => (hk z).trans (by abel), ?_⟩
  ext i j
  rw [Matrix.mul_apply]
  simp only [Matrix.mul_apply, sum_mul]
  by_cases a : X.degree i = X.degree j+δ; swap
  · have b : X.gradedDifferential i j = 0 :=
      of_not_not (fun s => a (X.homogeneous_gradedDifferential _ _ s))
    refine Eq.trans (sum_eq_zero (fun u _ => sum_eq_zero (fun v _ => ?_))) b.symm
    by_contra z
    have t := hk (right_ne_zero_of_mul (left_ne_zero_of_mul z))
    exact a ((X.homogeneous_gradedDifferential _ _ (left_ne_zero_of_mul
            (left_ne_zero_of_mul z))).trans
      (by rw [t, sub_add_cancel]; exact X.homogeneous_gradedDifferential _ _ (right_ne_zero_of_mul z)))
  refine Eq.trans ?_ (congrFun (congrFun e i) j) -- Matrix is function.
  simp only [Matrix.mul_apply, sum_mul]
  refine sum_congr rfl <| fun u _=> sum_congr rfl fun v _=> ?_
  by_cases t : X.gradedDifferential i v = 0
  · simp [t]
  by_cases w : X.gradedDifferential u j = 0
  · simp [w]
  have g : X.degree v = X.degree u-δ :=
    eq_sub_iff_add_eq.mpr <| (X.homogeneous_gradedDifferential _ _ t).symm.trans
      (a.trans (X.homogeneous_gradedDifferential _ _ w).symm)
  simp [h, g]

private lemma cycleProjection :
    ∃ k : X.Matrices X, X.associatedGraded.Homotopic X.associatedGraded 0 1 k ∧
    X.toGradedBasis.Homogeneous _ 0 k ∧ X.gradedDifferential*k = 0 ∧
      X.associatedGraded.IsChainMap X.associatedGraded 0 k := by
  obtain ⟨f, u, e⟩ := grInv X
  let k : X.Matrices X := 1 - X.gradedDifferential*f - f*X.gradedDifferential
  have r : X.gradedDifferential * k = 0 := by
    simp only [k, Matrix.mul_sub, Matrix.mul_one, ← Matrix.mul_assoc, e,
        X.gradedDifferential_sq_zero]
    simp
  have t : k * X.gradedDifferential = 0 := by
    simp only [k, Matrix.sub_mul, e, Matrix.one_mul, sub_self, Matrix.mul_assoc,
        X.gradedDifferential_sq_zero]
    simp
  have v : X.toGradedBasis.Homogeneous _ 0 k := by
    have g {a b : X.Matrices X} {p q}
        (v : X.toGradedBasis.Homogeneous _ p a) (w : X.toGradedBasis.Homogeneous _ q b) :
        X.toGradedBasis.Homogeneous _ (q+p) (a*b) := by
      have e := (v.weighted.mul w.weighted).exactly
      rwa [v.weighted.slice w.weighted, v.gradedPart, w.gradedPart] at e
    have a := g u X.homogeneous_gradedDifferential
    have b := g X.homogeneous_gradedDifferential u
    intro j i h
    unfold k at h; simp only [Matrix.sub_apply] at h
    by_cases p : (f*X.gradedDifferential) j i = 0; swap
    · simpa only [add_neg_cancel, neg_add_cancel] using a _ _ p
    by_cases q : (X.gradedDifferential*f) j i = 0; swap
    · simpa only [add_neg_cancel, neg_add_cancel] using b _ _ q
    rw [p, q, sub_zero, sub_zero] at h; exact (homogeneous_one _ _ _ h)
  refine ⟨k, ⟨f, (show -δ = quantumShift 0-δ by simp) ▸ u.weighted, ?_⟩, v, r,
      ⟨v.weighted, r.trans t.symm⟩⟩
  change (1 : X.Matrices X) - k = X.gradedDifferential * f + f * X.gradedDifferential
  unfold k
  abel

private lemma expand (f : X.Matrices X) (g : Y.Matrices Y)
    (x : (FilteredComplex.tensor X Y).Chains) :
    gradedTensor 0 f g *ᵥ x =
      ∑ i : X.Index×Y.Index, x i • FilteredComplex.pair X Y (fun j => f j i.1)
        (fun j => g j i.2) := by
  ext j
  simp only [Matrix.mulVec, dotProduct, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
      FilteredComplex.pair, gradedTensor,
    Matrix.of_apply, zero_mul, Complexes.χ_zero]
  exact sum_congr rfl fun i _=> by ring

/-- Künneth surjectivity (strong spanning test on cycle classes). -/
theorem span_pairs (S : Submodule ℂ (FilteredComplex.tensor X Y).ChainsModBoundaries) (t : Bidegree)
    (e : ∀ p q x y, X.Cycle p x → Y.Cycle q y → p+q = t →
        (FilteredComplex.tensor X Y).cls (FilteredComplex.pair X Y x y) ∈ S) :
    (FilteredComplex.tensor X Y).homology t ≤ S := by
  obtain ⟨f, u, a, c, F⟩ := cycleProjection X
  obtain ⟨g, v, b, d, G⟩ := cycleProjection Y
  have s := (Homotopic.tensorL u (Y.associatedGraded.one)).trans (Homotopic.tensorR F v)
  rw [one_gradedTensor] at s
  obtain ⟨k, -, j⟩ := s
  have br :
      tensorDifferential (associatedGraded X) (associatedGraded Y) =
        (FilteredComplex.tensor X Y).gradedDifferential :=
    (tensor_d X Y).symm
  change (1 : FilteredComplex.Matrices (FilteredComplex.tensor X Y) (FilteredComplex.tensor X Y)) -
    _ =
      tensorDifferential X.associatedGraded Y.associatedGraded * k + k * tensorDifferential X.associatedGraded Y.associatedGraded at j
  rw [br] at j
  intro z hz; obtain ⟨x, hx, rfl⟩ := ((FilteredComplex.tensor X Y).mem_homology_iff).mp hz
  have l :
      (FilteredComplex.tensor X Y).cls x = (FilteredComplex.tensor X Y).cls
        (gradedTensor 0 f g *ᵥ x) := by
    apply sub_eq_zero.mp; rw [← map_sub]
    have r := congrArg (· *ᵥ x) j
    simp only [Matrix.sub_mulVec, Matrix.add_mulVec, Matrix.one_mulVec,
      ← Matrix.mulVec_mulVec, show (FilteredComplex.tensor X Y).gradedDifferential *ᵥ x = 0 from hx.2, Matrix.mulVec_zero, add_zero] at r
    rw [r]; exact cls_D ..
  rw [l, expand, map_sum]
  refine Submodule.sum_mem _ <| fun i _=> ?_
  rw [map_smul]; by_cases h : X.degree i.1 + Y.degree i.2 = t
  · refine Submodule.smul_mem _ _ (e _ _ _ _ ?_ ?_ h)
    · exact ⟨fun j l => of_not_not (fun k => l ((a _ _ k).trans (add_zero _))),
        funext fun j => congrFun (congrFun c j) i.1⟩
    · exact ⟨fun j l => of_not_not (fun k => l ((b _ _ k).trans (add_zero _))),
        funext fun j => congrFun (congrFun d j) i.2⟩
  rw [hx.1 i h, zero_smul]
  exact S.zero_mem

end

end OAI.Geometry.Skein.Lee.Khovanov.FilteredComplex

/-! Basic monomial forms. -/

namespace OAI.Geometry.Skein.Lee.Khovanov

noncomputable section
open Function Finset
open scoped BigOperators Matrix

open Complexes
namespace FilteredComplex
open GradedBasis

/-- Structure moves at the closed tensor level (no tangle placements). No degree shifts needed. -/
structure BasisIso (X Y : FilteredComplex) where
  equiv : X.Index ≃ Y.Index
  scalar : X.Index → ℂ
  scalar_sq_one : ∀ i, scalar i * scalar i = 1
  grade : ∀ i, Y.degree (equiv i) = X.degree i
  sign : ∀ i j, Y.d (equiv i) (equiv j) * scalar j = scalar i * X.d i j

namespace BasisIso
variable {X Y Z : FilteredComplex} (t : BasisIso X Y)

def symm : BasisIso Y X where
  equiv := t.equiv.symm
  scalar i := t.scalar (t.equiv.symm i)
  scalar_sq_one i := t.scalar_sq_one _
  grade i := by simpa using (t.grade (t.equiv.symm i)).symm
  sign := by
    rintro i j
    have g :=
      congrArg (fun z => z * (t.scalar (t.equiv.symm i) * t.scalar (t.equiv.symm j)))
        (t.sign (t.equiv.symm i) (t.equiv.symm j))
    simp only [Equiv.apply_symm_apply] at g
    rw [show ∀ a b c : ℂ, a*b*(c*b)=c*a*(b*b) from fun a b c=> by ring,
        show ∀ a b c : ℂ, c*a*(c*b)=a*b*(c*c) from fun a b c=> by ring,
        t.scalar_sq_one, t.scalar_sq_one, mul_one, mul_one] at g
    exact g.symm

def matrix : FilteredComplex.Matrices X Y :=
  Matrix.of fun j i => if j = t.equiv i then t.scalar i else 0

lemma coeff' (i j) : t.matrix j i = if j = t.equiv i then t.scalar i else 0 := rfl

lemma exact_ : X.toGradedBasis.Homogeneous _ 0 t.matrix := by
  intro j i h
  by_cases k : j = t.equiv i; rw [k, t.grade, add_zero]
  exact (h (ite_eq_right k)).elim

lemma row {A : Type} (M : Matrix X.Index A ℂ) (i j) :
    (t.matrix * M) (t.equiv i) j = t.scalar i * M i j := by
  rw [Matrix.mul_apply]
  simp [coeff']

lemma col {A : Type} (M : Matrix A Y.Index ℂ) (j i) :
    (M*t.matrix) j i = M j (t.equiv i)*t.scalar i := by
  rw [Matrix.mul_apply]
  simp [coeff']

lemma isMap : X.IsChainMap Y 0 t.matrix := by
  refine ⟨t.exact_.weighted, Matrix.ext fun i j => ?_⟩
  obtain ⟨i, rfl⟩ := t.equiv.surjective i
  rw [row, col]; exact t.sign _ _

lemma round : t.symm.matrix * t.matrix = 1 := by
  ext i j
  rw [t.col, Matrix.one_apply, symm, coeff']
  simp [t.scalar_sq_one]

lemma inverse_mul : t.matrix * t.symm.matrix = 1 :=
  (show t.symm.symm.matrix = t.matrix by ext i j; simp [symm, matrix]) ▸ t.symm.round

lemma action (x : X.Chains) (i : X.Index) :
    X.gradedMap Y 0 t.matrix x (t.equiv i) = t.scalar i * x i := by
  simp [gradedMap, gradedMatrix, t.exact_.gradedPart, Matrix.mulVec, dotProduct, coeff']

lemma mul_inverse (x) :
    Y.gradedMap X 0 t.symm.matrix (X.gradedMap Y 0 t.matrix x) = x := by
  unfold gradedMap gradedMatrix
  simp [exact_ _ |>.gradedPart, Matrix.mulVec_mulVec, t.round]

end BasisIso

abbrev unitComplex : FilteredComplex where
  Index := Unit
  finiteIndex := inferInstance
  decEqIndex := inferInstance
  degree _ := 0
  d := 0
  weighted := fun _ _ g => (g rfl).elim
  d_sq_zero := Matrix.zero_mul _

def vacuum : unitComplex.Chains := fun _ => 1

lemma vacuum_isCycle : unitComplex.Cycle 0 vacuum :=
  ⟨fun i h => (h rfl).elim, by
    have w : unitComplex.gradedDifferential = 0 := unitComplex.toGradedBasis.gradedPart_zero _ δ
    simp [differential, w]⟩

namespace BasisIso
variable (X Y Z : FilteredComplex)

lemma entry (j i) : (X.tensor Y).d j i =
    X.d j.1 i.1 * (if j.2 = i.2 then 1 else 0) +
      χ (X.h i.1) * (if j.1 = i.1 then 1 else 0) * Y.d j.2 i.2 := by
  change tensorDifferential _ _ _ _ = _
  simp [tensorDifferential, gradedTensor, Matrix.one_apply]

def assoc : BasisIso ((X.tensor Y).tensor Z) (X.tensor (Y.tensor Z)) where
  equiv := Equiv.prodAssoc _ _ _
  scalar _ := 1
  scalar_sq_one _ := one_mul _
  grade i := (add_assoc ..).symm
  sign := by
    rintro ⟨⟨i, j⟩, k⟩ ⟨⟨a, b⟩, c⟩
    rw [entry, entry Y Z, entry (X.tensor Y) Z, entry X Y]
    simp only [Equiv.prodAssoc_apply, one_mul, mul_one]
    rw [show (X.tensor Y).toGradedBasis.h (a, b) = X.toGradedBasis.h a +
        Y.toGradedBasis.h b by rfl, χ_add]
    simp only [Prod.mk.injEq]
    by_cases u : i = a <;> by_cases v : j = b <;> by_cases w : k = c <;> simp [u, v, w] <;> ring

def left : BasisIso (unitComplex.tensor X) X where
  equiv := Equiv.uniqueProd _ _
  scalar _ := 1
  scalar_sq_one _ := one_mul _
  grade i := (zero_add _).symm
  sign := by
    rintro ⟨⟨⟩, i⟩ ⟨⟨⟩, j⟩
    rw [entry]
    simp [GradedBasis.h, Equiv.uniqueProd]

def right : BasisIso (X.tensor unitComplex) X where
  equiv := Equiv.prodUnique _ _
  scalar _ := 1
  scalar_sq_one _ := one_mul _
  grade i := (add_zero _).symm
  sign := by
    rintro ⟨i, ⟨⟩⟩ ⟨j, ⟨⟩⟩
    rw [entry]
    simp [Equiv.prodUnique]

def exchange : BasisIso (X.tensor Y) (Y.tensor X) where
  equiv := Equiv.prodComm _ _
  scalar i := χ (X.h i.1 * Y.h i.2)
  scalar_sq_one _ := χ_flat _
  grade i := add_comm ..
  sign := by
    rintro ⟨i, j⟩ ⟨a, b⟩
    rw [entry, entry X Y]
    change (Y.d j b * (if i = a then 1 else 0)
      + χ (Y.h b) * (if j = b then 1 else 0) * X.d i a) * χ (X.h a * Y.h b) =
      χ (X.h i * Y.h j) * (X.d i a * (if j = b then 1 else 0) +
        χ (X.h a) * (if i = a then 1 else 0) * Y.d j b)
    have p : χ (Y.h b) * (if j = b then 1 else 0) * X.d i a * χ (X.h a * Y.h b) =
        χ (X.h i * Y.h j) * (X.d i a * (if j = b then 1 else 0)) := by
      split
      · subst j; by_cases k : X.d i a = 0
        · simp [k]
        rw [(X.weighted _ _ k).1, add_mul, χ_add]
        change _ = (χ _ * χ (1 * Y.h b)) * _
        rw [one_mul]; ring
      simp
    rw [add_mul, mul_add, p, add_comm, add_right_inj]
    split
    · subst i; by_cases k : Y.d j b = 0
      · simp [k]
      rw [(Y.weighted _ _ k).1, mul_add, χ_add]
      simp
      rw [mul_assoc, ← mul_assoc (χ (X.h a)), χ_flat, one_mul]
      ring
    simp

lemma assoc_pair (x : X.Chains) (y : Y.Chains) (z : Z.Chains) :
    gradedMap _ _ 0 (assoc X Y Z).matrix (FilteredComplex.pair _ _ (FilteredComplex.pair X Y x y)
        z) =
    FilteredComplex.pair _ _ x (FilteredComplex.pair Y Z y z) := by
  ext i
  obtain ⟨⟨⟨i, j⟩, k⟩, rfl⟩ := (assoc X Y Z).equiv.surjective i
  rw [action]; change 1 * (_ * _ * _) = _
  rw [one_mul, mul_assoc]; rfl

lemma assoc_rev (x : X.Chains) (y : Y.Chains) (z : Z.Chains) :
    gradedMap _ _ 0 (assoc X Y Z).symm.matrix (FilteredComplex.pair _ _ x
        (FilteredComplex.pair Y Z y z)) =
    FilteredComplex.pair _ _ (FilteredComplex.pair X Y x y) z := by
  rw [← assoc_pair, mul_inverse]

lemma left_pair (x : X.Chains) :
    gradedMap _ _ 0 (left X).matrix (FilteredComplex.pair _ _ vacuum x) = x := by
  ext i; exact ((left X).action _ ((), i)).trans (by change 1*(1*x i) = x i;ring)

lemma right_pair (x : X.Chains) :
    gradedMap _ _ 0 (right X).matrix (FilteredComplex.pair _ _ x vacuum) = x := by
  ext i; exact ((right X).action _ (i, ())).trans (by change 1*(x i*1) = x i;ring)

lemma left_rev (x : X.Chains) :
    gradedMap _ _ 0 (left X).symm.matrix x = FilteredComplex.pair _ _ vacuum x :=
  (congrArg (fun x => gradedMap _ _ 0 (left X).symm.matrix x) (left_pair X x).symm).trans
    ((left X).mul_inverse _)

lemma exchange_pair {p q} {x : X.Chains} {y : Y.Chains}
    (u : X.Homogeneous p x) (v : Y.Homogeneous q y) :
    gradedMap _ _ 0 (exchange X Y).matrix (FilteredComplex.pair _ _ x y) =
      χ (p.1*q.1) • FilteredComplex.pair _ _ y x := by
  ext i
  obtain ⟨⟨i, j⟩, rfl⟩ := (exchange X Y).equiv.surjective i
  rw [action]
  change χ (X.h i * Y.h j) * (x i*y j) = χ (p.1*q.1) * (y j*x i)
  by_cases e : X.degree i = p; swap
  · rw [u i e]; ring
  by_cases f : Y.degree j = q; swap
  · rw [v j f]; ring
  rw [show X.h i = p.1 from congrArg Prod.fst e, show Y.h j = q.1 from congrArg Prod.fst f]
  ring

end BasisIso
end FilteredComplex

end

end OAI.Geometry.Skein.Lee.Khovanov
