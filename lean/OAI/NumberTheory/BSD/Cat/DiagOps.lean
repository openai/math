module

public import OAI.NumberTheory.BSD.Cat.Diag
public import Mathlib.Data.Int.Order.Units

/-!
# Operations on diagonal decompositions

Given a finite orthogonal complete system of idempotents (`OAI.NumberTheory.BSD.Diag`),
integer assignments build diagonal elements (`int`). Specializations:
`mask` (0/1, idempotent), `sign` (±1, involution). One can also coarsen the
decomposition, with blocks the masks associated to fibers of a map.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.Diag

variable {R S : Type*} [Ring R] [Ring S] {ι : Type*} [Finite ι]
  {p : ι → R} (hp : Diag p)

/-- Integer scalar action in blocks. -/
def int : (ι → ℤ) →+* R :=
  hp.scale (Int.castRingHom R) (fun _ _ => Int.cast_commute ..)

lemma int_mul (w : ι → ℤ) (i : ι) :
    hp.int w * p i = w i • p i := by
  rw [int, hp.scale_mul, zsmul_eq_mul]
  rfl

lemma int_eq (w : ι → ℤ) :
    hp.int w = ∑ᶠ i, (w i • p i) := by
  simp_rw [zsmul_eq_mul]
  rfl

lemma commute_int (w : ι → ℤ) {b : R} (h : ∀ i, Commute b (p i)) :
    Commute b (hp.int w) := by
  let := Fintype.ofFinite ι
  rw [int_eq, finsum_eq_sum_of_fintype]
  apply Commute.sum_right
  intro i _
  rw [zsmul_eq_mul]
  exact (Int.cast_commute ..).symm.mul_right (h i)

lemma mul_int (w : ι → ℤ) (i : ι) :
    p i * hp.int w = w i • p i := by
  rw [(hp.commute_int _ (hp.commute i)).eq, int_mul]


lemma map_int (f : R →+* S) (w : ι → ℤ) :
    f (hp.int w) = (hp.map f).int w := by
  let := Fintype.ofFinite ι
  simp_rw [int_eq, finsum_eq_sum_of_fintype, map_sum, map_zsmul]

/-! ## Masks -/

/-- Indicator of a set of blocks. -/
def mask (s : Set ι) : R :=
  hp.int (s.indicator 1)

lemma mask_mul (s : Set ι) (i : ι) [Decidable (i ∈ s)] :
    hp.mask s * p i = if i ∈ s then p i else 0 := by
  rw [mask, int_mul, Set.indicator_apply]
  split <;> simp

lemma mul_mask (s : Set ι) (i : ι) [Decidable (i ∈ s)] :
    p i * hp.mask s = if i ∈ s then p i else 0 := by
  rw [mask, mul_int, Set.indicator_apply]
  split <;> simp

lemma mask_empty : hp.mask ∅ = 0 := by
  simp [mask]
  exact map_zero hp.int

lemma mask_univ : hp.mask Set.univ = 1 := by
  simp [mask]

lemma mask_singleton (i : ι) : hp.mask {i} = p i := by
  classical
  apply hp.ext_right
  intro j
  by_cases h : j = i
  · subst j
    simp [mask_mul, hp.idem]
  · simp [mask_mul, h, hp.orth (Ne.symm h)]

lemma mask_inter (s t : Set ι) :
    hp.mask (s ∩ t) = hp.mask s * hp.mask t := by
  classical
  apply hp.ext_right
  intro i
  rw [mask_mul, mul_assoc, mask_mul]
  by_cases h : i ∈ t <;> simp [h, mask_mul]

lemma mask_idem (s : Set ι) : hp.mask s * hp.mask s = hp.mask s := by
  rw [← mask_inter, Set.inter_self]


lemma mask_compl (s : Set ι) : hp.mask sᶜ = 1 - hp.mask s := by
  classical
  apply hp.ext_right
  intro i
  rw [sub_mul, mask_mul, mask_mul]
  by_cases h : i ∈ s <;> simp [h]

lemma map_mask (f : R →+* S) (s : Set ι) :
    f (hp.mask s) = (hp.map f).mask s :=
  hp.map_int f _

lemma mask_eq (s : Set ι) : hp.mask s = ∑ᶠ i, s.indicator p i := by
  classical
  rw [mask, int_eq]
  congr 1
  funext i
  rw [Set.indicator_apply, Set.indicator_apply]
  split <;> simp

lemma mask_coe (s : Finset ι) : hp.mask s = ∑ i ∈ s, p i := by
  classical
  let := Fintype.ofFinite ι
  rw [mask_eq, finsum_eq_sum_of_fintype]
  simp [Set.indicator_apply]

/-! ## Signs -/

/-- Sign in each block. -/
def sign (w : ι → ℤˣ) : R :=
  hp.int fun i => (w i : ℤ)

lemma sign_mul (w : ι → ℤˣ) (i : ι) :
    hp.sign w * p i = (w i : ℤ) • p i :=
  hp.int_mul _ _

lemma mul_sign (w : ι → ℤˣ) (i : ι) :
    p i * hp.sign w = (w i : ℤ) • p i :=
  hp.mul_int _ _

lemma map_sign (f : R →+* S) (w : ι → ℤˣ) :
    f (hp.sign w) = (hp.map f).sign w :=
  hp.map_int f _


lemma sign_eq (w : ι → ℤˣ) :
    hp.sign w = ∑ᶠ i, ((w i : ℤ) • p i) :=
  hp.int_eq _

lemma sign_mul_sign (w z : ι → ℤˣ) :
    hp.sign w * hp.sign z = hp.sign (w * z) :=
  (map_mul hp.int (fun i => (w i : ℤ)) (fun i => (z i : ℤ))).symm

lemma sign_one : hp.sign 1 = 1 :=
  map_one hp.int

lemma sign_invol (w : ι → ℤˣ) :
    hp.sign w * hp.sign w = 1 := by
  have hw : w * w = 1 := funext fun i => Int.units_mul_self _
  rw [sign_mul_sign, hw, sign_one]

/-! ## Coarsening -/

variable {κ : Type*}

def cluster (f : ι → κ) (j : κ) : R :=
  hp.mask {i | f i = j}

lemma cluster_mul (f : ι → κ) (j : κ) (i : ι) [Decidable (f i = j)] :
    hp.cluster f j * p i = if f i = j then p i else 0 := by
  let : Decidable (i ∈ {i | f i = j}) := inferInstanceAs (Decidable (f i = j))
  exact hp.mask_mul {i | f i = j} i

variable [Finite κ]

lemma coarsen (f : ι → κ) :
    Diag (hp.cluster f) := by
  classical
  refine hp.of_refinement f (fun i => ?_) (fun i j h => ?_)
  · rw [cluster_mul, ite_eq_left rfl]
  · rw [cluster_mul, ite_eq_right (Ne.symm h)]


lemma coarsen_int (f : ι → κ) (w : κ → ℤ) :
    (hp.coarsen f).int w = hp.int (w ∘ f) := by
  classical
  apply hp.ext_right
  intro i
  have h : hp.cluster f (f i) * p i = p i := by rw [cluster_mul, ite_eq_left rfl]
  rw [int_mul]
  conv_lhs => rhs; rw [← h]
  rw [← mul_assoc, int_mul, zsmul_eq_mul, mul_assoc, h, zsmul_eq_mul]
  rfl

lemma coarsen_mask (f : ι → κ) (s : Set κ) :
    (hp.coarsen f).mask s = hp.mask (f ⁻¹' s) :=
  hp.coarsen_int f _

lemma coarsen_sign (f : ι → κ) (w : κ → ℤˣ) :
    (hp.coarsen f).sign w = hp.sign (w ∘ f) :=
  hp.coarsen_int f _

end OAI.NumberTheory.BSD.Diag
