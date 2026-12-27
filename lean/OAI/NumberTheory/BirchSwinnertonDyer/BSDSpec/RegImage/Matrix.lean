module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.RegImage.Operations
public import Mathlib.Data.Matrix.Block

/-!
# Block sum and padding

Some matrix helpers over a commutative ring.
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.RegImage

abbrev Mat (R : Type) (n : ℕ) := Matrix (Fin n) (Fin n) R

namespace Mat

open Matrix

variable {R S : Type} [CommRing R] [CommRing S] {n m k : ℕ}

def block (R : Type) [CommRing R] (n m : ℕ) :
    Mat R n × Mat R m →* Mat R (n + m) where
  toFun p := (fromBlocks p.1 0 0 p.2).submatrix finSumFinEquiv.symm finSumFinEquiv.symm
  map_one' := by
    simp [fromBlocks_one, submatrix_one_equiv]
  map_mul' := by
    intro a b
    simp [submatrix_mul_equiv, fromBlocks_multiply]

theorem block_LL (p : Mat R n × Mat R m) (i j : Fin n) :
    block R n m p (i.castAdd m) (j.castAdd m) = p.1 i j := by
  simp [block]

theorem block_LR (p : Mat R n × Mat R m) (i : Fin n) (j : Fin m) :
    block R n m p (i.castAdd m) (j.natAdd n) = 0 := by
  simp [block]

theorem block_RL (p : Mat R n × Mat R m) (i : Fin m) (j : Fin n) :
    block R n m p (i.natAdd n) (j.castAdd m) = 0 := by
  simp [block]

theorem block_RR (p : Mat R n × Mat R m) (i j : Fin m) :
    block R n m p (i.natAdd n) (j.natAdd n) = p.2 i j := by
  simp [block]

theorem block_transpose (a : Mat R n) (b : Mat R m) :
    block R n m (aᵀ, bᵀ) = (block R n m (a, b))ᵀ := by
  ext i j
  simp only [transpose_apply]
  cases i using Fin.addCases <;> cases j using Fin.addCases <;>
    simp [block_LL, block_LR, block_RL, block_RR]

theorem block_map (a : Mat R n) (b : Mat R m) (f : R →+* S) :
    block S n m (a.map f, b.map f) = (block R n m (a, b)).map f := by
  ext i j
  cases i using Fin.addCases <;> cases j using Fin.addCases <;>
    simp [block_LL, block_LR, block_RL, block_RR]

def padFun (m : ℕ) (g : Mat R n) : Mat R m :=
  Matrix.of fun i j =>
    if h : i.val < n ∧ j.val < n then g ⟨_, h.1⟩ ⟨_, h.2⟩
    else if i = j then 1 else 0

theorem padFun_add (g : Mat R n) (m : ℕ) :
    padFun (n + m) g = block R n m (g, 1) := by
  ext i j
  cases i using Fin.addCases <;> cases j using Fin.addCases <;>
    simp [padFun, block_LL, block_LR, block_RL, block_RR, one_apply, Fin.ext_iff]
  all_goals omega

def pad (R : Type) [CommRing R] {n m : ℕ} (h : n ≤ m) :
    Mat R n →* Mat R m where
  toFun := padFun m
  map_one' := by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le h
    rw [padFun_add, Prod.mk_one_one, map_one]
  map_mul' := by
    intro a b
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le h
    simp only [padFun_add, ← map_mul, Prod.mk_mul_mk, one_mul]

theorem pad_add (g : Mat R n) (m : ℕ) :
    pad R (Nat.le_add_right n m) g = block R n m (g, 1) :=
  padFun_add g m

theorem pad_entry (h : n ≤ m) (g : Mat R n) (i j) :
    pad R h g i j =
      if H : i.val < n ∧ j.val < n then g ⟨_, H.1⟩ ⟨_, H.2⟩
      else if i = j then 1 else 0 := rfl

theorem pad_refl (g : Mat R n) :
    pad R le_rfl g = g := by
  ext i j
  simp [pad_entry]

theorem pad_pad (h : n ≤ m) (h' : m ≤ k) (g : Mat R n) :
    pad R h' (pad R h g) = pad R (h.trans h') g := by
  ext i j
  rw [pad_entry, pad_entry]
  split
  · simp [pad_entry, Fin.ext_iff]
  · rw [_root_.dite_eq_right (by omega)]

theorem pad_transpose (h : n ≤ m) (g : Mat R n) :
    pad R h gᵀ = (pad R h g)ᵀ := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le h
  rw [pad_add, pad_add, ← block_transpose, transpose_one]

theorem pad_map (h : n ≤ m) (g : Mat R n) (f : R →+* S) :
    pad S h (g.map f) = (pad R h g).map f := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le h
  rw [pad_add, pad_add, ← block_map]
  simp

end Mat

namespace SquareGL

variable (R : Type) [CommRing R]

def block (n m : ℕ) :
    SquareGL R n × SquareGL R m →* SquareGL R (n + m) :=
  ((Mat.block R n m).comp ((Units.coeHom _).prodMap (Units.coeHom _))).toHomUnits

def twice (n : ℕ) :
    SquareGL R n →* SquareGL R (n + n) :=
  (block R n n).comp ((MonoidHom.id _).prod (.id _))

def pad {n m : ℕ} (h : n ≤ m) :
    SquareGL R n →* SquareGL R m :=
  Units.map (Mat.pad R h)

variable {R} {S : Type} [CommRing S] {n m k : ℕ}

theorem map_val (f : R →+* S) (g : SquareGL R n) :
    (map f n g).val = g.val.map f := rfl

theorem block_val (p : SquareGL R n × SquareGL R m) :
    (block R n m p).val = Mat.block R n m (p.1.val, p.2.val) := rfl

theorem twice_apply (g : SquareGL R n) :
    twice R n g = block R n n (g, g) := rfl

theorem pad_val (h : n ≤ m) (g : SquareGL R n) :
    (pad R h g).val = Mat.pad R h g.val := rfl

theorem pad_add (g : SquareGL R n) (m : ℕ) :
    pad R (Nat.le_add_right n m) g = block R n m (g, 1) :=
  Units.ext (Mat.pad_add g.val m)

theorem map_block (f : R →+* S) (p : SquareGL R n × SquareGL R m) :
    map f _ (block R n m p) = block S n m (map f n p.1, map f m p.2) :=
  Units.ext (Mat.block_map p.1.val p.2.val f).symm

theorem map_pad (f : R →+* S) (h : n ≤ m) (g : SquareGL R n) :
    map f _ (pad R h g) = pad S h (map f n g) :=
  Units.ext (Mat.pad_map h g.val f).symm

theorem pad_refl :
    pad R (le_refl n) = MonoidHom.id _ :=
  MonoidHom.ext fun g => Units.ext (Mat.pad_refl g.val)

theorem pad_comp_pad (h : n ≤ m) (h' : m ≤ k) :
    (pad R h').comp (pad R h) = pad R (h.trans h') :=
  MonoidHom.ext fun g => Units.ext (Mat.pad_pad h h' g.val)

end SquareGL

theorem Operations.pad_eq {R : Type} [CommRing R] (O : Operations R)
    {n m : ℕ} (h : n ≤ m) : O.pad h = SquareGL.pad R h := by
  ext g i j
  rw [O.pad_entry, SquareGL.pad_val, Mat.pad_entry]

end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.RegImage
