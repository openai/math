module

public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.Algebra.BigOperators.Fin

/-!
# Unitriangular matrices

An upper unitriangular matrix is determined by its entries strictly above the diagonal.
We construct the group law by decomposing a matrix into a leading principal block and
the last column. We also describe change of scalars, dilation and block sums.
-/

@[expose] public section

noncomputable section

namespace OAI.LinearAlgebra

/-- Upper unitriangular matrices. -/
structure Unitriangular (n : ℕ) (R : Type*) [CommRing R] where
  toMatrix : Matrix (Fin n) (Fin n) R
  diag_one : ∀ i, toMatrix i i = 1
  below_diag_zero : ∀ {i j}, j < i → toMatrix i j = 0

namespace Unitriangular

variable {R S T : Type*} [CommRing R] [CommRing S] [CommRing T] {m n k : ℕ}

instance : CoeFun (Unitriangular n R) (fun _ => Fin n → Fin n → R) := ⟨toMatrix⟩

attribute [simp] diag_one

theorem toMatrix_injective : Function.Injective (toMatrix : Unitriangular n R → _) := by
  rintro ⟨_, _, _⟩ ⟨_, _, _⟩ rfl
  rfl

@[ext] theorem ext {x y : Unitriangular n R} (h : ∀ i j, x i j = y i j) : x = y :=
  toMatrix_injective (Matrix.ext h)

theorem ext_lt {x y : Unitriangular n R} (h : ∀ i j, i < j → x i j = y i j) : x = y := by
  ext i j
  rcases lt_trichotomy i j with h' | h' | h'
  · exact h i j h'
  · rw [h', diag_one, diag_one]
  · rw [x.below_diag_zero h', y.below_diag_zero h']

/-- Strictly upper triangular indices. -/
abbrev UpperIndex (n : ℕ) := {ij : Fin n × Fin n // ij.1 < ij.2}

/-- Build from upper entries. -/
def ofUpper (f : UpperIndex n → R) : Unitriangular n R where
  toMatrix := Matrix.of fun i j => if h : i < j then f ⟨(i, j), h⟩ else if i = j then 1 else 0
  diag_one i := by simp
  below_diag_zero h := by simp [h.not_gt, h.ne']

theorem ofUpper_apply (f : UpperIndex n → R) {i j} (h : i < j) : ofUpper f i j = f ⟨(i, j), h⟩ :=
  dite_eq_left h

/-- Identify by upper entries. -/
def upperEquiv : Unitriangular n R ≃ (UpperIndex n → R) where
  toFun x ij := x ij.val.1 ij.val.2
  invFun := ofUpper
  left_inv _ := ext_lt (fun _ _ h => ofUpper_apply _ h)
  right_inv _ := funext (fun ij => ofUpper_apply _ ij.property)

@[simp] theorem upperEquiv_apply (x : Unitriangular n R) (ij) :
    upperEquiv x ij = x ij.val.1 ij.val.2 := rfl

instance : One (Unitriangular n R) where
  one := ⟨1, fun _ => Matrix.one_apply_eq _, fun h => Matrix.one_apply_ne h.ne'⟩

theorem one_apply (i j) : (1 : Unitriangular n R) i j = if i = j then 1 else 0 :=
  Matrix.one_apply

theorem one_apply_ne {i j} (h : i ≠ j) : (1 : Unitriangular n R) i j = 0 :=
  Matrix.one_apply_ne h

theorem toMatrix_one : (1 : Unitriangular n R).toMatrix = 1 := rfl

instance : Mul (Unitriangular n R) where
  mul x y := {
    toMatrix := x.toMatrix * y.toMatrix
    diag_one i := by
      rw [Matrix.mul_apply, Finset.sum_eq_single_of_mem i (Finset.mem_univ _)]
      · rw [diag_one, diag_one, one_mul]
      · intro j _ h
        rcases h.lt_or_gt with h|h
        · rw [x.below_diag_zero h, zero_mul]
        · rw [y.below_diag_zero h, mul_zero]
    below_diag_zero {i j} h := by
      rw [Matrix.mul_apply]
      apply Finset.sum_eq_zero
      intro k _
      rcases lt_or_ge k i with h'|h'
      · rw [x.below_diag_zero h', zero_mul]
      · rw [y.below_diag_zero (h.trans_le h'), mul_zero] }

theorem toMatrix_mul (x y : Unitriangular n R) : (x * y).toMatrix = x.toMatrix * y.toMatrix := rfl

theorem mul_apply (x y : Unitriangular n R) (i j) :
    (x * y) i j = ∑ k, x i k * y k j := rfl

instance : Monoid (Unitriangular n R) where
  mul_assoc x y z := toMatrix_injective (mul_assoc x.toMatrix y.toMatrix z.toMatrix)
  one_mul x := toMatrix_injective (one_mul x.toMatrix)
  mul_one x := toMatrix_injective (mul_one x.toMatrix)

instance : Subsingleton (Unitriangular 0 R) :=
  ⟨fun _ _ => ext fun i => i.elim0⟩

instance : Subsingleton (Unitriangular 1 R) :=
  ⟨fun _ _ => ext_lt fun _ _ h => (h.ne (Subsingleton.elim ..)).elim⟩

/-- Action on column vectors. -/
def actVec (x : Unitriangular n R) := x.toMatrix.mulVecLin

theorem actVec_apply (x : Unitriangular n R) (v) (i) :
    x.actVec v i = ∑ j, x i j * v j := rfl

@[simp] theorem actVec_one (v) : (1 : Unitriangular n R).actVec v = v := by
  simp [actVec, toMatrix_one]

@[simp] theorem actVec_mul (x y : Unitriangular n R) (v) :
    (x * y).actVec v = x.actVec (y.actVec v) := by
  simp only [actVec, toMatrix_mul, Matrix.mulVecLin_mul, LinearMap.comp_apply]

/-- Restrict to a leading principal submatrix. -/
def leadingBlock (h : m ≤ n) : Unitriangular n R →* Unitriangular m R where
  toFun x := {
    toMatrix := x.toMatrix.submatrix (Fin.castLE h) (Fin.castLE h)
    diag_one _ := x.diag_one _
    below_diag_zero h := x.below_diag_zero h }
  map_one' := ext_lt fun i j hij => by
    change (1 : Unitriangular n R) (i.castLE h) (j.castLE h) = _
    rw [one_apply_ne hij.ne, one_apply_ne ((Fin.castLE_injective h).ne hij.ne)]
  map_mul' x y := ext fun i j => by
    rw [mul_apply]
    change (x * y) (i.castLE h) (j.castLE h) = _
    rw [mul_apply]
    refine (Fintype.sum_of_injective _ (Fin.castLE_injective h) _ _ ?_ (fun _ => rfl)).symm
    intro k hk
    rw [Fin.range_castLE] at hk
    have : j.castLE h < k := show j.val < k.val from j.isLt.trans_le (le_of_not_gt hk)
    rw [y.below_diag_zero this, mul_zero]

theorem leadingBlock_apply (h : m ≤ n) (x : Unitriangular n R) (i j) :
    leadingBlock h x i j = x (i.castLE h) (j.castLE h) := rfl

@[simp] theorem leadingBlock_self (x : Unitriangular n R) : leadingBlock (Nat.le_refl n) x = x := rfl

@[simp] theorem leadingBlock_leadingBlock (h : k ≤ m) (h' : m ≤ n) (x : Unitriangular n R) :
    leadingBlock h (leadingBlock h' x) = leadingBlock (h.trans h') x := rfl

theorem leadingBlock_succ_apply (x : Unitriangular (n + 1) R) (i j) :
    leadingBlock (Nat.le_succ n) x i j = x i.castSucc j.castSucc := rfl

section Column

/-- Last column, without its final 1. -/
def lastCol (x : Unitriangular (n + 1) R) : Fin n → R :=
  fun i => x i.castSucc (Fin.last n)

theorem lastCol_apply (x : Unitriangular (n + 1) R) (i) :
    x.lastCol i = x i.castSucc (Fin.last n) := rfl

@[simp] theorem lastCol_one : (1 : Unitriangular (n + 1) R).lastCol = 0 :=
  funext fun _ => one_apply_ne (Fin.castSucc_lt_last _).ne

theorem lastCol_mul (x y : Unitriangular (n + 1) R) :
    (x * y).lastCol = (leadingBlock (Nat.le_succ n) x).actVec y.lastCol + x.lastCol := by
  funext i
  rw [lastCol_apply, mul_apply, Fin.sum_univ_castSucc, diag_one, mul_one]
  rfl

theorem ext_lastCol {x y : Unitriangular (n + 1) R}
    (h : leadingBlock (Nat.le_succ n) x = leadingBlock (Nat.le_succ n) y) (hc : x.lastCol = y.lastCol) :
    x = y := by
  apply ext_lt
  intro i j hij
  induction i using Fin.lastCases with
  | last => exact ((Fin.le_last _).not_gt hij).elim
  | cast i =>
    induction j using Fin.lastCases with
    | last => exact congrFun hc i
    | cast j => exact congrArg (fun z : Unitriangular n R => z i j) h

/-- Append the given last column. -/
def snoc (x : Unitriangular n R) (v : Fin n → R) : Unitriangular (n + 1) R where
  toMatrix := Matrix.of fun i j =>
    Fin.lastCases (Fin.lastCases 1 (fun _ => 0) j) (fun i =>
      Fin.lastCases (v i) (x i) j) i
  diag_one i := by induction i using Fin.lastCases <;> simp
  below_diag_zero {i j} hij := by
    induction j using Fin.lastCases with
    | last => exact ((Fin.le_last _).not_gt hij).elim
    | cast j =>
      induction i using Fin.lastCases with
      | last => simp
      | cast i => simp [x.below_diag_zero (show j < i from hij)]

@[simp] theorem snoc_cast (x : Unitriangular n R) (v) (i j : Fin n) :
    x.snoc v i.castSucc j.castSucc = x i j := by simp [snoc]

@[simp] theorem snoc_last (x : Unitriangular n R) (v) (i : Fin n) :
    x.snoc v i.castSucc (Fin.last n) = v i := by simp [snoc]

@[simp] theorem leadingBlock_snoc (x : Unitriangular n R) (v) :
    leadingBlock (Nat.le_succ n) (x.snoc v) = x :=
  ext fun _ _ => snoc_cast ..

@[simp] theorem lastCol_snoc (x : Unitriangular n R) (v) : (x.snoc v).lastCol = v :=
  funext fun _ => snoc_last ..

@[simp] theorem snoc_lastCol (x : Unitriangular (n + 1) R) :
    (leadingBlock (Nat.le_succ n) x).snoc x.lastCol = x :=
  ext_lastCol (leadingBlock_snoc ..) (lastCol_snoc ..)

theorem snoc_mul_snoc (x y : Unitriangular n R) (v w) :
    x.snoc v * y.snoc w = (x * y).snoc (x.actVec w + v) := by
  apply ext_lastCol <;> simp [lastCol_mul]

@[simp] theorem snoc_zero : (1 : Unitriangular n R).snoc 0 = 1 := by
  apply ext_lastCol <;> simp

theorem leadingBlock_surjective (h : m ≤ n) :
    Function.Surjective (leadingBlock h : Unitriangular n R → Unitriangular m R) := by
  induction n, h using Nat.le_induction with
  | base => exact fun x => ⟨x, rfl⟩
  | succ n h ih =>
    intro x
    obtain ⟨x, rfl⟩ := ih x
    exact ⟨x.snoc 0, by rw [← leadingBlock_leadingBlock h (Nat.le_succ n), leadingBlock_snoc]⟩

end Column

theorem exists_inv (x : Unitriangular n R) : ∃ y, y * x = 1 := by
  induction n with
  | zero => exact ⟨1, Subsingleton.elim ..⟩
  | succ n ih =>
    obtain ⟨y, hy⟩ := ih (leadingBlock (Nat.le_succ n) x)
    exact ⟨y.snoc (-y.actVec x.lastCol), by apply ext_lastCol <;> simp [lastCol_mul, hy]⟩

instance : Group (Unitriangular n R) where
  inv x := (exists_inv x).choose
  inv_mul_cancel x := (exists_inv x).choose_spec

theorem lastCol_inv (x : Unitriangular (n + 1) R) :
    x⁻¹.lastCol = -(leadingBlock (Nat.le_succ n) x)⁻¹.actVec x.lastCol := by
  rw [eq_neg_iff_add_eq_zero, add_comm, ← map_inv, ← lastCol_mul, inv_mul_cancel, lastCol_one]

theorem snoc_inv (x : Unitriangular n R) (v) :
    (x.snoc v)⁻¹ = x⁻¹.snoc (-x⁻¹.actVec v) := by
  apply ext_lastCol <;> simp [lastCol_inv]

/-- The kernel of restriction to the leading principal block as a copy of the additive column group. -/
def lastColumnHom : Multiplicative (Fin n → R) →* Unitriangular (n + 1) R where
  toFun v := (1 : Unitriangular n R).snoc v.toAdd
  map_one' := snoc_zero
  map_mul' v w := by rw [snoc_mul_snoc, one_mul, actVec_one, add_comm w.toAdd]; rfl

theorem lastColumnHom_apply (v : Multiplicative (Fin n → R)) :
    lastColumnHom v = (1 : Unitriangular n R).snoc v.toAdd := rfl

theorem lastColumnHom_mul (v) (x : Unitriangular (n + 1) R) :
    lastColumnHom v * x = (leadingBlock (Nat.le_succ n) x).snoc (x.lastCol + v.toAdd) := by
  apply ext_lastCol <;> simp [lastColumnHom_apply, lastCol_mul]

theorem lastColumnHom_injective : Function.Injective (lastColumnHom (n := n) (R := R)) := by
  intro v w e
  have := congrArg lastCol e
  rw [lastColumnHom_apply, lastColumnHom_apply, lastCol_snoc, lastCol_snoc] at this
  exact Multiplicative.toAdd.injective this

theorem lastColumnHom_range (x : Unitriangular (n + 1) R) :
    (∃ v, lastColumnHom v = x) ↔ leadingBlock (Nat.le_succ n) x = 1 := by
  constructor
  · rintro ⟨v, rfl⟩
    exact leadingBlock_snoc ..
  · intro h
    exact ⟨Multiplicative.ofAdd x.lastCol,
      (show (1 : Unitriangular n R).snoc x.lastCol = x by rw [← h, snoc_lastCol])⟩

theorem mul_lastColumnHom (x : Unitriangular (n + 1) R) (v) :
    x * lastColumnHom v = lastColumnHom
      (Multiplicative.ofAdd ((leadingBlock (Nat.le_succ n) x).actVec v.toAdd)) * x := by
  rw [lastColumnHom_mul]
  apply ext_lastCol
  · simp [lastColumnHom_apply]
  · rw [lastCol_mul, lastColumnHom_apply, lastCol_snoc, lastCol_snoc]
    exact add_comm _ _

section Map

/-- Entrywise application of a ring map. -/
def map (f : R →+* S) : Unitriangular n R →* Unitriangular n S where
  toFun x := {
    toMatrix := x.toMatrix.map f
    diag_one i := by rw [Matrix.map_apply, diag_one, map_one]
    below_diag_zero h := by rw [Matrix.map_apply, x.below_diag_zero h, map_zero] }
  map_one' := ext_lt fun _ _ hij => by
    dsimp only
    rw [Matrix.map_apply, one_apply_ne hij.ne, one_apply_ne hij.ne, map_zero]
  map_mul' x y := ext fun i j => by
    rw [mul_apply]
    simp only [Matrix.map_apply, mul_apply, map_sum, map_mul]

@[simp] theorem map_apply (f : R →+* S) (x : Unitriangular n R) (i j) :
    map f x i j = f (x i j) := rfl

@[simp] theorem map_id (x : Unitriangular n R) : map (RingHom.id R) x = x := rfl

theorem map_comp (g : S →+* T) (f : R →+* S) (x : Unitriangular n R) :
    map (g.comp f) x = map g (map f x) := rfl

theorem map_injective {f : R →+* S} (hf : Function.Injective f) :
    Function.Injective (map (n := n) f) :=
  fun _ _ e => ext fun i j => hf (congrArg (fun z : Unitriangular n S => z i j) e)

theorem map_surjective {f : R →+* S} (hf : Function.Surjective f) :
    Function.Surjective (map (n := n) f) := by
  intro y
  choose u hu using fun ij => hf (upperEquiv y ij)
  refine ⟨ofUpper u, ext_lt fun i j h => ?_⟩
  rw [map_apply, ofUpper_apply u h, hu, upperEquiv_apply]

@[simp] theorem leadingBlock_map (f : R →+* S) (h : m ≤ n) (x : Unitriangular n R) :
    leadingBlock h (map f x) = map f (leadingBlock h x) := rfl

@[simp] theorem lastCol_map (f : R →+* S) (x : Unitriangular (n + 1) R) :
    (map f x).lastCol = f ∘ x.lastCol := rfl

@[simp] theorem map_snoc (f : R →+* S) (x : Unitriangular n R) (v) :
    map f (x.snoc v) = (map f x).snoc (f ∘ v) := by
  apply ext_lastCol <;> simp

theorem actVec_map (f : R →+* S) (x : Unitriangular n R) (v) :
    (map f x).actVec (f ∘ v) = f ∘ x.actVec v := by
  funext i
  simp [actVec_apply]

theorem upperEquiv_one : upperEquiv (1 : Unitriangular n R) = 0 :=
  _root_.funext fun i => one_apply_ne i.property.ne

theorem ofUpper_upperEquiv (g : Unitriangular n R) : ofUpper (upperEquiv g) = g :=
  upperEquiv.symm_apply_apply g

theorem ofUpper_zero : ofUpper (0 : UpperIndex n → R) = 1 := by
  rw [← upperEquiv_one, ofUpper_upperEquiv]

theorem map_ofUpper (φ : R →+* S) (x : UpperIndex n → R) :
    map φ (ofUpper x) = ofUpper (φ ∘ x) :=
  ext_lt fun _ _ hij => by simp [ofUpper_apply _ hij]

theorem upperEquiv_map (φ : R →+* S) (g : Unitriangular n R) :
    upperEquiv (map φ g) = φ ∘ upperEquiv g := rfl

theorem exists_map (f : R →+* S) {g : Unitriangular n S} (hg : ∀ i j, g i j ∈ Set.range f) :
    ∃ g₀ : Unitriangular n R, map f g₀ = g := by
  choose a ha using hg
  refine ⟨ofUpper (fun i => a i.val.1 i.val.2), ext_lt fun i j h => ?_⟩
  rw [map_apply, ofUpper_apply _ h]
  exact ha i j

variable {σ : Type*} [SetLike σ R] [SubringClass σ R]

theorem exists_subtype (s : σ) {g : Unitriangular n R} (hg : ∀ i j, g i j ∈ s) :
    ∃ g₀ : Unitriangular n s, map (SubringClass.subtype s) g₀ = g :=
  exists_map _ fun i j => ⟨⟨_, hg i j⟩, rfl⟩

end Map

section Scale

/-- Positive-weight dilation. No assumption that the parameter is a unit. -/
def scale (a : R) : Unitriangular n R →* Unitriangular n R where
  toFun x := {
    toMatrix := Matrix.of fun i j => a ^ (j.val - i.val) * x i j
    diag_one i := by simp
    below_diag_zero h := by rw [Matrix.of_apply, x.below_diag_zero h, mul_zero] }
  map_one' := ext_lt fun i j h => by
    change _ * (1 : Unitriangular n R) i j = _
    rw [one_apply_ne h.ne, mul_zero]
  map_mul' x y := ext_lt fun i j hij => by
    rw [mul_apply]
    simp only [Matrix.of_apply, mul_apply, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro k _
    rcases lt_or_ge k i with h|h
    · simp only [x.below_diag_zero h, zero_mul, mul_zero]
    rcases lt_or_ge j k with h'|h'
    · simp only [y.below_diag_zero h', mul_zero]
    rw [show j.val - i.val = (k.val - i.val) + (j.val - k.val) by omega, pow_add,
      mul_mul_mul_comm]

theorem scale_apply (a : R) (x : Unitriangular n R) (i j) :
    scale a x i j = a ^ (j.val - i.val) * x i j := rfl

theorem scale_mul (a b : R) (x : Unitriangular n R) : scale (a * b) x = scale a (scale b x) :=
  ext fun i j => by rw [scale_apply, scale_apply, scale_apply, mul_pow, mul_assoc]

@[simp] theorem scale_one (x : Unitriangular n R) : scale 1 x = x :=
  ext fun i j => by rw [scale_apply, one_pow, one_mul]

@[simp] theorem scale_zero (x : Unitriangular n R) : scale 0 x = 1 :=
  ext_lt fun i j h => by
    rw [scale_apply, zero_pow (by omega : j.val - i.val ≠ 0), zero_mul, one_apply_ne h.ne]

theorem leadingBlock_scale (h : m ≤ n) (a : R) (x : Unitriangular n R) :
    leadingBlock h (scale a x) = scale a (leadingBlock h x) := rfl

theorem map_scale (f : R →+* S) (a : R) (x : Unitriangular n R) :
    map f (scale a x) = scale (f a) (map f x) :=
  ext fun i j => by simp only [map_apply, scale_apply, map_mul, map_pow]

end Scale

section Block

/-- Diagonal blocks. -/
def blockDiagonal (x : Unitriangular m R) (y : Unitriangular n R) : Unitriangular (m + n) R where
  toMatrix := Matrix.of fun i j =>
    Fin.addCases
      (fun i => Fin.addCases (x i) (fun _ => 0) j)
      (fun i => Fin.addCases (fun _ => 0) (y i) j) i
  diag_one i := by induction i using Fin.addCases <;> simp
  below_diag_zero {i j} hij := by
    induction i using Fin.addCases <;> induction j using Fin.addCases <;>
      simp only [Matrix.of_apply, Fin.addCases_left, Fin.addCases_right]
    · exact x.below_diag_zero hij
    · exact y.below_diag_zero (by simpa using hij)

variable (x : Unitriangular m R) (y : Unitriangular n R)

@[simp] theorem blockDiagonal_left_left (i j : Fin m) :
    blockDiagonal x y (i.castAdd n) (j.castAdd n) = x i j := by simp [blockDiagonal]

@[simp] theorem blockDiagonal_left_right (i : Fin m) (j : Fin n) :
    blockDiagonal x y (i.castAdd n) (j.natAdd m) = 0 := by simp [blockDiagonal]

@[simp] theorem blockDiagonal_right_left (i : Fin n) (j : Fin m) :
    blockDiagonal x y (i.natAdd m) (j.castAdd n) = 0 := by simp [blockDiagonal]

@[simp] theorem blockDiagonal_right_right (i j : Fin n) :
    blockDiagonal x y (i.natAdd m) (j.natAdd m) = y i j := by simp [blockDiagonal]

theorem blockDiagonal_mul (x' : Unitriangular m R) (y' : Unitriangular n R) :
    blockDiagonal (x * x') (y * y') = blockDiagonal x y * blockDiagonal x' y' := by
  ext i j
  rw [mul_apply, Fin.sum_univ_add]
  induction i using Fin.addCases <;> induction j using Fin.addCases <;> simp [mul_apply]

@[simp] theorem blockDiagonal_one : blockDiagonal (1 : Unitriangular m R) (1 : Unitriangular n R) = 1 := by
  apply mul_left_cancel (a := blockDiagonal (1 : Unitriangular m R) (1 : Unitriangular n R))
  rw [← blockDiagonal_mul, mul_one, mul_one, mul_one]

theorem map_blockDiagonal (f : R →+* S) : map f (blockDiagonal x y) = blockDiagonal (map f x) (map f y) := by
  ext i j
  induction i using Fin.addCases <;> induction j using Fin.addCases <;> simp

theorem blockDiagonal_inj {x x' : Unitriangular m R} {y y' : Unitriangular n R} :
    blockDiagonal x y = blockDiagonal x' y' ↔ x = x' ∧ y = y' := by
  refine ⟨fun h => ⟨ext fun i j => ?_, ext fun i j => ?_⟩, by rintro ⟨rfl, rfl⟩; rfl⟩
  · rw [← blockDiagonal_left_left x y i j, h, blockDiagonal_left_left]
  · rw [← blockDiagonal_right_right x y i j, h, blockDiagonal_right_right]

theorem leadingBlock_blockDiagonal : leadingBlock (Nat.le_add_right m n) (blockDiagonal x y) = x :=
  ext fun i j => blockDiagonal_left_left x y i j

theorem leadingBlock_blockDiagonal_add (h : k ≤ n) :
    leadingBlock (Nat.add_le_add_left h m) (blockDiagonal x y) = blockDiagonal x (leadingBlock h y) := by
  have hl (i : Fin m) :
      (i.castAdd k).castLE (Nat.add_le_add_left h m) = i.castAdd n := rfl
  have hr (i : Fin k) :
      (i.natAdd m).castLE (Nat.add_le_add_left h m) = (i.castLE h).natAdd m := rfl
  ext i j
  induction i using Fin.addCases <;> induction j using Fin.addCases <;>
    simp only [leadingBlock_apply, hl, hr, blockDiagonal_left_left, blockDiagonal_left_right,
      blockDiagonal_right_left, blockDiagonal_right_right]

end Block

end Unitriangular

end OAI.LinearAlgebra
