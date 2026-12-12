import OAI.Geometry.Skein.Lee.SimpleMaps

/-!
Slicing a filtered matrix at a specified degree gives the associated graded map. Based complexes
admit homogeneous homology classes and signed tensor products.
-/

/-! Slice a filtered complex and its maps at the indicated quantum degree shifts. -/

namespace OAI.Geometry.Skein.Lee.Khovanov

noncomputable section
open Function Finset
open scoped BigOperators Matrix

abbrev Bidegree := ℤ × ℤ

abbrev δ : Bidegree := (1, 0)

def quantumShift (q : ℤ) : Bidegree := (0, q)

@[simp] lemma quantumShift_fst (q : ℤ) : (quantumShift q).1 = 0 := rfl

@[simp] lemma quantumShift_zero : quantumShift 0 = 0 := rfl

lemma quantumShift_add (a b : ℤ) : quantumShift (a + b) = quantumShift a + quantumShift b := by
  simp [quantumShift]

@[simp] lemma quantumShift_neg (a : ℤ) : quantumShift (-a) = -quantumShift a := by
  simp [quantumShift]

structure GradedBasis where
  Index : Type
  [finiteIndex : Fintype Index]
  [decEqIndex : DecidableEq Index]
  degree : Index → Bidegree

attribute [instance] GradedBasis.finiteIndex GradedBasis.decEqIndex

namespace GradedBasis

abbrev h (X : GradedBasis) (i : X.Index) := (X.degree i).1

abbrev q (X : GradedBasis) (i : X.Index) := (X.degree i).2

variable (X Y : GradedBasis)

abbrev Matrices := Matrix Y.Index X.Index ℂ

def Filtered (p : Bidegree) (f : X.Matrices Y) :=
  ∀ j i, f j i ≠ 0 → Y.h j = X.h i + p.1 ∧ Y.q j ≤ X.q i + p.2

def Homogeneous (p : Bidegree) (f : X.Matrices Y) :=
  ∀ j i, f j i ≠ 0 → Y.degree j = X.degree i + p

/-- Associated graded part (no quantum drop). -/
def gradedPart (p : Bidegree) (f : X.Matrices Y) : X.Matrices Y :=
  Matrix.of fun j i => if Y.q j = X.q i + p.2 then f j i else 0

lemma coeff (p) (f : X.Matrices Y) (j i) : X.gradedPart Y p f j i =
    if Y.q j = X.q i + p.2 then f j i else 0 := rfl

@[simp] lemma gradedPart_zero (p) : X.gradedPart Y p 0 = 0 := by ext; simp [GradedBasis.coeff]

@[simp] lemma gradedPart_add (p) (f g) :
    X.gradedPart Y p (f+g) = X.gradedPart Y p f + X.gradedPart Y p g := by
  ext; simp [GradedBasis.coeff]; split <;> simp

@[simp] lemma gradedPart_sub (p) (f g) :
    X.gradedPart Y p (f-g) = X.gradedPart Y p f - X.gradedPart Y p g := by
  ext; simp [GradedBasis.coeff]; split <;> simp

@[simp] lemma gradedPart_smul (p) (c : ℂ) (f : X.Matrices Y) :
    X.gradedPart Y p (c • f) = c • X.gradedPart Y p f := by
  ext; simp [GradedBasis.coeff]

lemma homogeneous_one : Homogeneous X X 0 1 := by
  intro j i hij; by_cases e : j = i
  · subst j; exact (add_zero _).symm
  exact (hij (Matrix.one_apply_ne e)).elim

variable {X Y Z : GradedBasis} {p r : Bidegree} {f : X.Matrices Y}

lemma Homogeneous.weighted (w : X.Homogeneous Y p f) : X.Filtered Y p f := by
  intro j i h; specialize w j i h
  exact ⟨congrArg Prod.fst w, le_of_eq (congrArg Prod.snd w)⟩

lemma Homogeneous.gradedPart (w : X.Homogeneous Y p f) : X.gradedPart Y p f = f := by
  ext j i
  by_cases e : f j i = 0
  · simp [GradedBasis.coeff, e]
  exact ite_eq_left (congrArg Prod.snd (w j i e))

lemma filtered_one (X : GradedBasis) : X.Filtered X 0 1 := (homogeneous_one X).weighted

@[simp] lemma one_gradedPart (X : GradedBasis) : X.gradedPart X 0 1 = 1 :=
  (homogeneous_one X).gradedPart

namespace Filtered

lemma add {g : X.Matrices Y} (v : X.Filtered Y p f) (w : X.Filtered Y p g) :
    X.Filtered Y p (f+g) := by
  intro j i h; by_cases e : f j i = 0
  · exact w j i (by simpa [e] using h)
  exact v j i e

lemma mul {g : Y.Matrices Z} (v : Y.Filtered Z r g)
    (w : X.Filtered Y p f) : X.Filtered Z (p+r) (g*f) := by
  intro j i h
  obtain ⟨k, -, a⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  have b := v j k (left_ne_zero_of_mul a)
  have c := w k i (right_ne_zero_of_mul a)
  refine ⟨?_, ?_⟩
  · rw [b.1, c.1, add_assoc]; rfl
  refine le_trans (le_trans b.2 (add_le_add_left c.2 _)) ?_
  rw [add_assoc]; exact le_rfl

lemma exactly (w : X.Filtered Y p f) : X.Homogeneous Y p (X.gradedPart Y p f) := by
  intro j i h; rw [GradedBasis.coeff] at h
  split at h
  · exact Prod.ext (w _ _ h).1 (by assumption)
  exact (h rfl).elim

lemma slice {g : Y.Matrices Z} (v : Y.Filtered Z r g)
    (w : X.Filtered Y p f) :
    X.gradedPart Z (p+r) (g*f) = Y.gradedPart Z r g * X.gradedPart Y p f := by
  ext j i; rw [GradedBasis.coeff, Matrix.mul_apply, Matrix.mul_apply]
  by_cases e : Z.q j = X.q i + (p+r).2
  · rw [ite_eq_left e]
    refine sum_congr rfl fun k _ => ?_
    rw [GradedBasis.coeff, GradedBasis.coeff]; by_cases a : g j k = 0
    · simp [a]
    by_cases b : f k i = 0
    · simp [b]
    have h := (v j k a).2
    have l := (w k i b).2
    simp only [Prod.snd_add] at e
    rw [ite_eq_left (by omega), ite_eq_left (by omega)]
  rw [ite_eq_right e]; refine Eq.symm <| sum_eq_zero fun k _=> ?_
  rw [GradedBasis.coeff, GradedBasis.coeff]; split_ifs with m n
  · exact (e (m.trans (by rw [n, add_assoc]; rfl))).elim
  all_goals simp

end Filtered
end GradedBasis

end

end OAI.Geometry.Skein.Lee.Khovanov

/-! Based closed complexes in the shifted filtration model, degree h=0 maps. -/

namespace OAI.Geometry.Skein.Lee.Khovanov

noncomputable section
open Function
open scoped BigOperators Matrix

structure FilteredComplex extends GradedBasis where
  d : toGradedBasis.Matrices toGradedBasis
  weighted : toGradedBasis.Filtered toGradedBasis δ d
  d_sq_zero : d*d = 0

namespace FilteredComplex
variable (X Y Z : FilteredComplex)

abbrev Matrices := X.toGradedBasis.Matrices Y.toGradedBasis

abbrev Filtered := X.toGradedBasis.Filtered Y.toGradedBasis

/-- Cochain maps of degree (0,q). -/
def IsChainMap (q : ℤ) (f : X.Matrices Y) :=
  X.Filtered Y (quantumShift q) f ∧ Y.d * f = f * X.d

def Homotopic (q : ℤ) (f g : X.Matrices Y) :=
  ∃ k : X.Matrices Y, X.Filtered Y (quantumShift q - δ) k ∧ f-g = Y.d*k + k*X.d

lemma one : X.IsChainMap X 0 1 := ⟨X.toGradedBasis.filtered_one, by simp⟩

variable {X Y Z} {p q : ℤ} {f g : X.Matrices Y} {a b : Y.Matrices Z}

lemma IsChainMap.mul (u : Y.IsChainMap Z q a) (v : X.IsChainMap Y p f) :
    X.IsChainMap Z (p+q) (a*f) :=
  ⟨(quantumShift_add _ _).symm ▸ u.1.mul v.1,
    by rw [← Matrix.mul_assoc, u.2, Matrix.mul_assoc, v.2, Matrix.mul_assoc]⟩

namespace Homotopic

lemma refl (f : X.Matrices Y) : X.Homotopic Y q f f :=
  ⟨0, fun _ _ s => (s rfl).elim, by simp⟩

lemma symm (v : X.Homotopic Y q f g) : X.Homotopic Y q g f := by
  obtain ⟨k, u, e⟩ := v
  exact ⟨-k, fun i j s => u i j (by simpa using s), by simp [← neg_add, ←e]⟩

lemma trans {w} (v : X.Homotopic Y q f g) (u : X.Homotopic Y q g w) :
    X.Homotopic Y q f w := by
  obtain ⟨k, v, c⟩ := v; obtain ⟨l, u, d⟩ := u
  refine ⟨k+l, v.add u, ?_⟩
  rw [Matrix.mul_add, Matrix.add_mul, show f - w = f - g + (g - w) from by abel, c, d]; abel

end Homotopic

variable (X)

/-- Special fiber differential. -/
def gradedDifferential := X.toGradedBasis.gradedPart _ δ X.d

def gradedMatrix (Y : FilteredComplex) (q : ℤ) (f : X.Matrices Y) :=
  X.toGradedBasis.gradedPart _ (quantumShift q) f

@[simp] lemma id : X.gradedMatrix X 0 1 = 1 := X.toGradedBasis.one_gradedPart

lemma homogeneous_gradedDifferential :
    X.toGradedBasis.Homogeneous _ δ X.gradedDifferential := X.weighted.exactly

lemma gradedDifferential_sq_zero : X.gradedDifferential * X.gradedDifferential = 0 :=
  (X.weighted.slice X.weighted).symm.trans (by rw [X.d_sq_zero]; simp)

variable {X}

lemma IsChainMap.exactArrow (v : X.IsChainMap Y p f) :
    X.toGradedBasis.Homogeneous _ (quantumShift p) (X.gradedMatrix Y p f) := v.1.exactly

lemma IsChainMap.slice (u : Y.IsChainMap Z q a) (v : X.IsChainMap Y p f) :
    X.gradedMatrix Z (p+q) (a*f) = Y.gradedMatrix Z q a * X.gradedMatrix Y p f := by
  simp only [gradedMatrix, quantumShift_add, u.1.slice v.1]

lemma IsChainMap.comm (v : X.IsChainMap Y p f) :
    Y.gradedDifferential * X.gradedMatrix Y p f = X.gradedMatrix Y p f * X.gradedDifferential := by
  rw [gradedDifferential, gradedDifferential, gradedMatrix, ← Y.weighted.slice v.1,
      ← v.1.slice X.weighted,
    v.2, add_comm δ]

lemma Homotopic.htpy (v : X.Homotopic Y p f g) :
    ∃ k : X.Matrices Y, X.toGradedBasis.Homogeneous _ (quantumShift p-δ) k ∧
    X.gradedMatrix Y p f - X.gradedMatrix Y p g =
      Y.gradedDifferential*k+k*X.gradedDifferential := by
  obtain ⟨k, u, e⟩ := v
  refine ⟨_, u.exactly, ?_⟩
  rw [gradedDifferential, gradedDifferential, gradedMatrix, gradedMatrix, ← Y.weighted.slice u,
      ← u.slice X.weighted,
    ← GradedBasis.gradedPart_sub, e]
  simp [show δ+(quantumShift p-δ) = quantumShift p by abel]

end FilteredComplex

end

end OAI.Geometry.Skein.Lee.Khovanov

/-! Homogeneous homology, for convenience as subspaces of the total quotient by all boundaries. -/

namespace OAI.Geometry.Skein.Lee.Khovanov.FilteredComplex

noncomputable section
open Function
open scoped BigOperators Matrix

variable (X Y Z : FilteredComplex)

abbrev Chains := X.Index → ℂ

def differential : X.Chains →ₗ[ℂ] X.Chains := Matrix.mulVecLin X.gradedDifferential

def Homogeneous (t : Bidegree) (x : X.Chains) := ∀ i, X.degree i ≠ t → x i = 0

lemma Homogeneous.follows {p : Bidegree} {a : X.Matrices Y}
    (f : X.toGradedBasis.Homogeneous _ p a)
    {x t} (v : X.Homogeneous t x) :
    Y.Homogeneous (t+p) (a *ᵥ x) := by
  intro j k
  refine Finset.sum_eq_zero fun i _ => ?_
  by_cases m : a j i = 0
  · exact mul_eq_zero.mpr (.inl m)
  by_cases l : X.degree i = t
  · exact (k (l ▸ f j i m)).elim
  rw [v i l, mul_zero]

def Cycle (t : Bidegree) (x : X.Chains) := X.Homogeneous t x ∧ X.differential x = 0

def cycles (t : Bidegree) : Submodule ℂ X.Chains where
  carrier := Set.ofPred (X.Cycle t)
  zero_mem' := ⟨fun _ _ => rfl, map_zero _⟩
  add_mem' hx hy := ⟨fun i u => by erw [Pi.add_apply, hx.1 i u, hy.1 i u];simp, by rw [map_add, hx.2, hy.2, zero_add]⟩
  smul_mem' c _ hx := ⟨fun i u => by rw [Pi.smul_apply, hx.1 i u, smul_zero], by rw [map_smul, hx.2, smul_zero]⟩

lemma cycle_iff {t x} : x ∈ X.cycles t ↔ X.Cycle t x := Iff.rfl

abbrev ChainsModBoundaries := X.Chains ⧸ LinearMap.range X.differential

def cls : X.Chains →ₗ[ℂ] X.ChainsModBoundaries := (LinearMap.range X.differential).mkQ

@[simp] lemma cls_D (x) : X.cls (X.differential x) = 0 :=
  Submodule.Quotient.mk_eq_zero _|>.mpr ⟨x, rfl⟩

def homology (t : Bidegree) : Submodule ℂ X.ChainsModBoundaries := (X.cycles t).map X.cls

lemma mem_homology_iff {t b} : b ∈ X.homology t ↔ ∃ x, X.Cycle t x ∧ X.cls x = b := Iff.rfl

/-- Canonical projection to grade t. -/
def component (t : Bidegree) (x : X.Chains) : X.Chains := fun i => if X.degree i = t then x i else 0

lemma component_homogeneous (t x) : X.Homogeneous t (X.component t x) :=
  fun _ _ => by simp [component, *]

lemma component_get {x t} (p : X.Homogeneous t x) : X.component t x = x := by
  ext i; by_cases h : X.degree i = t
  · simp [component, h]
  simp [component, h, p i h]

lemma component_D (t x) :
    X.component t (X.differential x) = X.differential (X.component (t-δ) x) := by
  ext j; simp only [component, differential, Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct]
  by_cases e : X.degree j = t
  · rw [ite_eq_left e]
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases k : X.gradedDifferential j i = 0
    · simp [k]
    rw [ite_eq_left (eq_sub_iff_add_eq.mpr ((X.homogeneous_gradedDifferential _ _ k).symm.trans e))]
  rw [ite_eq_right e]; refine Eq.symm (Finset.sum_eq_zero fun i _ => ?_); split
  · by_cases k : X.gradedDifferential j i = 0
    · simp [k]
    exact (e ((X.homogeneous_gradedDifferential _ _ k).trans (eq_sub_iff_add_eq.mp
            (by assumption)))).elim
  rw [mul_zero]

lemma bound {x t} (p : X.Homogeneous t x) (z : X.cls x = 0) :
    ∃ y, X.Homogeneous (t-δ) y ∧ X.differential y = x := by
  obtain ⟨y, rfl⟩ := (Submodule.Quotient.mk_eq_zero _).mp z
  exact ⟨_, component_homogeneous X _ _, (component_D _ t _).symm.trans (component_get _ p)⟩

def gradedMap (q : ℤ) (f : X.Matrices Y) : X.Chains →ₗ[ℂ] Y.Chains :=
  Matrix.mulVecLin (X.gradedMatrix Y q f)

@[simp] lemma gradedMap_one (x : X.Chains) : X.gradedMap X 0 1 x = x := by simp [gradedMap]

variable {X Y Z} {p q : ℤ} {f g : X.Matrices Y} {a : Y.Matrices Z}

lemma IsChainMap.follows (v : X.IsChainMap Y p f) (x) :
    Y.differential (X.gradedMap Y p f x) = X.gradedMap Y p f (X.differential x) := by
  simp [differential, gradedMap, Matrix.mulVec_mulVec, v.comm]

lemma IsChainMap.compose (u : Y.IsChainMap Z q a) (v : X.IsChainMap Y p f) (x) :
    X.gradedMap Z (p+q) (a*f) x = Y.gradedMap Z q a (X.gradedMap Y p f x) := by
  simp [gradedMap, u.slice v, Matrix.mulVec_mulVec]

lemma IsChainMap.cycle (v : X.IsChainMap Y p f) {t x} (i : X.Cycle t x) :
    Y.Cycle (t+quantumShift p) (X.gradedMap Y p f x) :=
  ⟨Homogeneous.follows X Y v.exactArrow i.1, by rw [v.follows, i.2, map_zero]⟩

def IsChainMap.map (v : X.IsChainMap Y p f) : X.ChainsModBoundaries →ₗ[ℂ] Y.ChainsModBoundaries :=
  Submodule.liftQ _ (Y.cls.comp (X.gradedMap Y p f)) (by
    rintro x ⟨y, rfl⟩; show Y.cls (X.gradedMap Y p f _) = 0
    rw [← v.follows, cls_D])

@[simp] lemma IsChainMap.map_cls (v : X.IsChainMap Y p f) (x) :
    v.map (X.cls x) = Y.cls (X.gradedMap Y p f x) := rfl

lemma Homotopic.cls (w : X.Homotopic Y p f g) {x : X.Chains} (v : X.differential x = 0) :
    Y.cls (X.gradedMap Y p f x) = Y.cls (X.gradedMap Y p g x) := by
  obtain ⟨k, -, e⟩ := w.htpy
  apply sub_eq_zero.mp
  rw [←map_sub]; unfold gradedMap
  simp only [Matrix.mulVecLin_apply, ← Matrix.sub_mulVec, e, Matrix.add_mulVec,
      ← Matrix.mulVec_mulVec, show X.gradedDifferential *ᵥ x = 0 from v,
    Matrix.mulVec_zero, add_zero]
  exact Y.cls_D _

end

end OAI.Geometry.Skein.Lee.Khovanov.FilteredComplex

/-! Signed tensor product. Right entries (degree h) past left source. Construct on frames, then
records, respecting chain maps and homotopies. -/

namespace OAI.Geometry.Skein.Lee.Khovanov

noncomputable section
open Function Finset
open scoped BigOperators Matrix

open Complexes

namespace GradedBasis

abbrev tensor (X Y : GradedBasis) : GradedBasis where
  Index := X.Index×Y.Index
  finiteIndex := inferInstance
  decEqIndex := inferInstance
  degree i := X.degree i.1 + Y.degree i.2

variable {X X' X'' Y Y' Y'' : GradedBasis}

/-- Right entry of h-degree k. -/
def gradedTensor (k : ℤ) (a : X.Matrices X') (b : Y.Matrices Y') :
    (X.tensor Y).Matrices (X'.tensor Y') :=
  Matrix.of fun j i => χ (k*X.h i.1)*a j.1 i.1*b j.2 i.2

variable (k : ℤ) (a a' : X.Matrices X') (b b' : Y.Matrices Y')

@[simp] lemma gradedTensor_zeroL : gradedTensor k (0 : X.Matrices X') b = 0 := by
  ext; simp [gradedTensor]

@[simp] lemma gradedTensor_zeroR : gradedTensor k a (0 : Y.Matrices Y') = 0 := by
  ext; simp [gradedTensor]

lemma gradedTensor_addL : gradedTensor k (a+a') b = gradedTensor k a b + gradedTensor k a' b := by
  ext; simp [gradedTensor]; ring

lemma gradedTensor_addR : gradedTensor k a (b+b') = gradedTensor k a b + gradedTensor k a b' := by
  ext; simp [gradedTensor, mul_add]

lemma gradedTensor_subL : gradedTensor k (a-a') b = gradedTensor k a b - gradedTensor k a' b := by
  ext; simp [gradedTensor]; ring

lemma gradedTensor_subR : gradedTensor k a (b-b') = gradedTensor k a b - gradedTensor k a b' := by
  ext; simp [gradedTensor, mul_sub]

@[simp] lemma one_gradedTensor : gradedTensor 0 (X := X) (Y := Y) (X' := X) (Y' := Y) 1 1 = 1 := by
  ext ⟨i, j⟩ ⟨u, v⟩
  simp only [gradedTensor, Matrix.of_apply, Matrix.one_apply, Prod.mk.injEq, zero_mul, χ_zero]
  split_ifs <;> simp_all

variable {a b} {p q : Bidegree}
namespace Filtered

lemma stacked (v : X.Filtered X' p a) (w : Y.Filtered Y' q b) :
    Filtered _ _ (p+q) (gradedTensor k a b) := by
  intro j i h
  have f := v _ _ (right_ne_zero_of_mul (left_ne_zero_of_mul h))
  have g := w _ _ (right_ne_zero_of_mul h)
  simp only [GradedBasis.h, GradedBasis.q, Prod.fst_add, Prod.snd_add] at ⊢
  dsimp [GradedBasis.h, GradedBasis.q] at f g
  constructor
  · rw [f.1, g.1]; abel
  exact le_trans (add_le_add f.2 g.2) (le_of_eq (by abel))

lemma gradedTensor_gradedPart (v : X.Filtered X' p a) (w : Y.Filtered Y' q b) :
    GradedBasis.gradedPart _ _ (p+q) (gradedTensor k a b) =
      gradedTensor k (GradedBasis.gradedPart _ _ p a) (GradedBasis.gradedPart _ _ q b) := by
  ext j i
  simp only [gradedTensor, GradedBasis.coeff, Matrix.of_apply, tensor, GradedBasis.q, Prod.snd_add]
  by_cases e : a j.1 i.1 = 0
  · simp [e]
  by_cases t : b j.2 i.2 = 0
  · simp [t]
  have d := (v _ _ e).2; have f := (w _ _ t).2; unfold GradedBasis.q at d f
  split
  · rw [ite_eq_left (by omega), ite_eq_left (by omega)]
  split
  · rw [ite_eq_right (by omega), mul_zero]
  simp

lemma interchange (n : ℤ) (v : X.Filtered X' p a)
    (f : X'.Matrices X'') (g : Y'.Matrices Y'') (b : Y.Matrices Y') :
    gradedTensor n f g * gradedTensor k a b =
      χ (n*p.1) • gradedTensor (n+k) (f*a) (g*b) := by
  ext j i
  rw [Matrix.mul_apply, Fintype.sum_prod_type]
  simp only [Matrix.smul_apply, smul_eq_mul, gradedTensor, Matrix.of_apply, Matrix.mul_apply,
    Finset.mul_sum]
  rw [Finset.sum_comm]
  simp only [Finset.sum_mul, Finset.mul_sum]
  refine sum_congr rfl <| fun u _ => sum_congr rfl fun t _ => ?_
  by_cases z : a t i.1 = 0
  · simp [z]
  rw [(v _ _ z).1, add_mul, mul_add, χ_add, χ_add]
  ring

end Filtered

end GradedBasis

namespace FilteredComplex
open GradedBasis
variable (X Y : FilteredComplex)

abbrev tensorBasis := X.toGradedBasis.tensor Y.toGradedBasis

abbrev tensorDifferential :=
  gradedTensor 0 X.d (1 : Y.Matrices Y) + gradedTensor 1 (1 : X.Matrices X) Y.d

lemma filtered_tensorDifferential :
    GradedBasis.Filtered (tensorBasis X Y) _ δ (tensorDifferential X Y) :=
  GradedBasis.Filtered.add (p := δ) (add_zero δ ▸ X.weighted.stacked 0 (GradedBasis.filtered_one _))
    (zero_add δ ▸ (GradedBasis.filtered_one _).stacked 1 Y.weighted)

lemma tensorDifferential_sq_zero : tensorDifferential X Y * tensorDifferential X Y = 0 := by
  simp only [tensorDifferential, Matrix.add_mul, Matrix.mul_add,
    X.weighted.interchange, (GradedBasis.filtered_one X.toGradedBasis).interchange]
  simp [X.d_sq_zero, Y.d_sq_zero]

abbrev tensor : FilteredComplex where
  __ := tensorBasis X Y
  d := tensorDifferential X Y
  weighted := filtered_tensorDifferential X Y
  d_sq_zero := tensorDifferential_sq_zero X Y

lemma tensor_d :
    (FilteredComplex.tensor X Y).gradedDifferential =
      gradedTensor 0 X.gradedDifferential (1 : Y.Matrices Y) + gradedTensor 1
        (1 : X.Matrices X) Y.gradedDifferential := by
  have a := X.weighted.gradedTensor_gradedPart 0 (GradedBasis.filtered_one Y.toGradedBasis)
  have b := (GradedBasis.filtered_one X.toGradedBasis).gradedTensor_gradedPart 1 Y.weighted
  change gradedPart _ _ δ (_+_) = _
  simp only [add_zero, zero_add, one_gradedPart] at a b
  rw [GradedBasis.gradedPart_add]
  exact congrArg₂ (·+·) a b

variable {X Y} {X' Y' : FilteredComplex} {a a' : X.Matrices X'} {b b' : Y.Matrices Y'} {p q : ℤ}

lemma IsChainMap.tensor (v : X.IsChainMap X' p a) (w : Y.IsChainMap Y' q b) :
    (X.tensor Y).IsChainMap (X'.tensor Y') (p+q) (gradedTensor 0 a b) := by
  refine ⟨(quantumShift_add _ _).symm ▸ v.1.stacked 0 w.1, ?_⟩
  change tensorDifferential _ _ * _ = _ * tensorDifferential _ _
  simp only [tensorDifferential, Matrix.mul_add, Matrix.add_mul, X.weighted.interchange,
    (GradedBasis.filtered_one X.toGradedBasis).interchange, v.1.interchange]
  simp [v.2, w.2]

lemma IsChainMap.tensor_top (v : X.IsChainMap X' p a) (w : Y.IsChainMap Y' q b) :
    (X.tensor Y).gradedMatrix (X'.tensor Y') (p+q) (gradedTensor 0 a b) =
      gradedTensor 0 (X.gradedMatrix X' p a) (Y.gradedMatrix Y' q b) := by
  unfold gradedMatrix; rw [quantumShift_add]; exact v.1.gradedTensor_gradedPart 0 w.1

lemma Homotopic.tensorL (v : X.Homotopic X' p a a') (w : Y.IsChainMap Y' q b) :
    (FilteredComplex.tensor X Y).Homotopic (X'.tensor Y') (p+q) (gradedTensor 0 a b)
      (gradedTensor 0 a' b) := by
  obtain ⟨k, u, e⟩ := v
  refine ⟨_, (show quantumShift p - δ + quantumShift q = quantumShift (p+q)-δ by rw [quantumShift_add]; abel) ▸
    u.stacked 0 w.1, ?_⟩
  rw [← gradedTensor_subL, e, gradedTensor_addL]
  change _ = tensorDifferential _ _ * _ + _ * tensorDifferential _ _
  simp only [tensorDifferential, Matrix.mul_add, Matrix.add_mul, X.weighted.interchange,
    (GradedBasis.filtered_one X.toGradedBasis).interchange, u.interchange]
  simp [w.2]; abel

lemma Homotopic.tensorR (v : X.IsChainMap X' p a) (w : Y.Homotopic Y' q b b') :
    (FilteredComplex.tensor X Y).Homotopic (X'.tensor Y') (p+q) (gradedTensor 0 a b)
      (gradedTensor 0 a b') := by
  obtain ⟨k, u, e⟩ := w
  refine ⟨_, (show quantumShift p + (quantumShift q - δ) = quantumShift (p+q)-δ by rw [quantumShift_add]; abel) ▸
    v.1.stacked (-1) u, ?_⟩
  rw [← gradedTensor_subR, e, gradedTensor_addR]
  change _ = tensorDifferential _ _ * _ + _ * tensorDifferential _ _
  simp only [tensorDifferential, Matrix.mul_add, Matrix.add_mul, X.weighted.interchange,
    (GradedBasis.filtered_one X.toGradedBasis).interchange, v.1.interchange]
  simp [v.2]; abel

end FilteredComplex

end

end OAI.Geometry.Skein.Lee.Khovanov

namespace OAI.Geometry.Skein.Lee.Khovanov

noncomputable section
open Function
open scoped BigOperators Matrix

open Complexes Classical

abbrev ClosedComplex := ChainComplex Empty Empty

structure ReferenceComplex where
  complex : ClosedComplex
  state : complex.States
  degree_bound : ∀ h q (f : complex.Matrices complex), f ∈ complex.filteredMaps complex h q → f state state ≠ 0 → h = 0 ∧ 0 ≤ q

/-- Homogeneous basis, witnesses from/to the empty shape. Also gives an invertible change of
coordinates in the raw coloring spaces. Constant quantum shifts allowed. -/
structure BasisMaps (U : ReferenceComplex) (P : ClosedComplex) (X : GradedBasis) where
  shift : ℤ
  col : X.Index → U.complex.Matrices P
  row : X.Index → P.Matrices U.complex
  col_filtered : ∀ i, col i ∈ U.complex.filteredMaps P (X.h i) (X.q i+shift)
  row_filtered : ∀ i, row i ∈ P.filteredMaps U.complex (-X.h i) (-(X.q i+shift))

namespace BasisMaps
variable {U : ReferenceComplex} {P P' P'' : ClosedComplex} {X Y Z : GradedBasis}
variable (M : BasisMaps U P X) (N : BasisMaps U P' Y)

def matrix : Matrix P.States X.Index ℂ := Matrix.of fun j i => M.col i j U.state

def inverseMatrix : Matrix X.Index P.States ℂ := Matrix.of fun j i => M.row j U.state i

def AreInverses := M.matrix * M.inverseMatrix = 1 ∧ M.inverseMatrix * M.matrix = 1

def inBasis (k : P.Matrices P') : X.Matrices Y := N.inverseMatrix * k * M.matrix

theorem weighted {p q : ℤ} {x : P.Matrices P'} (v : x ∈ P.filteredMaps P' p q) :
    X.Filtered Y (p, M.shift+q-N.shift) (M.inBasis N x) := by
  intro j i h
  have k := U.degree_bound _ _ _
    (GradedSum.mul_filtered (GradedSum.mul_filtered (N.row_filtered j) v) (M.col_filtered i)) (by
      simpa only [inBasis, Matrix.mul_apply, matrix, inverseMatrix, Matrix.of_apply] using h)
  dsimp only
  constructor <;> omega

variable {M N}

lemma mul (v : N.AreInverses) (L : BasisMaps U P'' Z) (x : P'.Matrices P'') (y : P.Matrices P') :
    M.inBasis L (x*y) = N.inBasis L x * M.inBasis N y := by
  unfold inBasis
  simp only [Matrix.mul_assoc, ← Matrix.mul_assoc N.matrix N.inverseMatrix _, v.1, Matrix.one_mul]

end BasisMaps

structure Realization (U : ReferenceComplex) (P : ClosedComplex) (X : FilteredComplex)
    extends BasisMaps U P X.toGradedBasis where
  basisMaps_inverse : toBasisMaps.AreInverses
  differential_eq : toBasisMaps.inBasis toBasisMaps P.d = X.d

namespace Realization
variable {U : ReferenceComplex} {P P' : ClosedComplex} {X Y : FilteredComplex}
variable (M : Realization U P X) (N : Realization U P' Y)

lemma isChainMap_inBasis {p : ℤ} {x : P.Matrices P'} (v : x ∈ P.Hom P' 0 p) :
    X.IsChainMap Y (M.shift+p-N.shift) (M.inBasis N.toBasisMaps x) := by
  refine ⟨M.weighted N.toBasisMaps v.1, ?_⟩
  rw [←N.differential_eq, ←M.differential_eq, ← BasisMaps.mul N.basisMaps_inverse, ← BasisMaps.mul M.basisMaps_inverse,
    ChainComplex.hom0_comm v]

end Realization

end

end OAI.Geometry.Skein.Lee.Khovanov

namespace OAI.Geometry.Skein.Lee.Khovanov.Filtration

noncomputable section
open Function Fintype Matrix Finset
open scoped BigOperators Matrix

open Complexes Complexes.Matching Complexes.GradedSum ColoringSystem Complexes.ChainComplex
open Classical

abbrev emptyPerm := Equiv.refl Empty

abbrev emptyDiagram : Matching Empty Empty := Matching.through emptyPerm

abbrev emptyParametrization : ThroughMatching emptyDiagram emptyPerm :=
  Components.throughComponents ..

abbrev emptyComplex : ClosedComplex := ChainComplex.shifted emptyDiagram 0 0

abbrev emptyState : emptyComplex.gradedSum.State := ⟨(), emptyParametrization.extend Empty.elim⟩

instance : Unique emptyComplex.gradedSum.Vertex := inferInstanceAs (Unique Unit)

instance : Unique emptyComplex.gradedSum.State where
 default := emptyState
 uniq s := by
   rcases s with ⟨⟨⟩, i⟩
   exact Sigma.ext rfl (heq_of_eq (emptyParametrization.unique (funext (fun i => nomatch i))))

lemma slot_lo {A B : Type} [Fintype A] [Finite B] {M N : GradedSum A B}
    {h p q : ℤ} (hp : p ≤ q) : M.filteredMaps N h p ≤ M.filteredMaps N h q := by
  intro f x
  have u := GradedSum.mem_filteredMaps_iff.mp x
  refine GradedSum.mem_filteredMaps_iff.mpr ⟨u.homological, ?_⟩
  intro j i
  obtain ⟨a, b⟩ := Matching.mem_filteredMaps_iff.mp (u.filtered j i)
  refine Matching.mem_filteredMaps_iff.mpr ⟨a, ?_⟩
  let k := Matching.orbitCoordinates (M.resolution i) (N.resolution j)
  rw [knownFiltration k] at b ⊢
  exact (Coordinates.filtration_eq_pullback (A := OrbitColoring.Orbits
        ((M.resolution i).closurePermutation (N.resolution j))) k).mpr
    (filtration_mono _ (by omega) ((Coordinates.filtration_eq_pullback
          (A := OrbitColoring.Orbits ((M.resolution i).closurePermutation (N.resolution j))) k).mp
        b))

structure LoopBasis (D : GradedSum Empty Empty) where
  loops : D.Vertex → Type
  [finiteLoops : ∀ i, Fintype (loops i)]
  parametrization (i) : Components (D.resolution i) emptyPerm (loops i)
attribute [instance] LoopBasis.finiteLoops
namespace LoopBasis

variable {P : ClosedComplex} {X : GradedBasis} (S : LoopBasis P.gradedSum)

abbrev Index := (i : P.gradedSum.Vertex) × Colors (S.loops i)

instance {P : ClosedComplex} (S : LoopBasis P.gradedSum) : Fintype (Index S) :=
  inferInstanceAs (Fintype ((i : P.gradedSum.Vertex) × Colors (S.loops i)))

end LoopBasis

end

end OAI.Geometry.Skein.Lee.Khovanov.Filtration
