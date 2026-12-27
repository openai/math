module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WW.WrdAct
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WW.Erase

/-!
# Shape-matrix change of word, uniform in letter-wise actions

This common generalization of integer matrices between scalar multiplicities,
and permutations of factors (including units/associativity), has good closure
properties under forgetting a group of coefficient occurrences.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WW

open scoped _root_.Matrix Kronecker Classical
variable {L M : Type}

section Act

variable {R : Type*} [Semiring R]
variable (D : (a : Letter) → L → Matrix a.ι a.ι R)

theorem act_of_length_eq_zero {x : WW L} (h : x.length = 0) :
    x.act D = 1 :=
  (act_congr (E := fun _ _ => 1) (by
    unfold length at h
    simp [All, List.length_eq_zero_iff.mp h])).trans (act_ones x)

theorem act_erase (x : WW L) (p : Letter → L → Prop) :
    (x.erase p).act D = x.act (fun a l => if p a l then 1 else D a l) := by
  induction x with
  | base => rfl
  | atom a l =>
    change @Eq (Matrix a.ι a.ι R)
      (act D ⟨a.ι, if p a l then _ else _⟩) (if p a l then 1 else D a l)
    by_cases h : p a l
    · rw [_root_.ite_eq_left h, _root_.ite_eq_left h]; rfl
    · rw [_root_.ite_eq_right h, _root_.ite_eq_right h]; rfl
  | mul x y hx hy =>
    exact congrArg₂ (· ⊗ₖ ·) hx hy

end Act

/-- An integer matrix on shapes is a *uniform* operation if the two words
have the same occurrences up to permutation, and the matrix intertwines
every simultaneous per-letter action over every commutative ring. -/
structure Uniform (x y : WW L) (F : Matrix y.ι x.ι ℤ) : Prop where
  perm : x.atoms.Perm y.atoms
  act {R : Type} [CommRing R] (D : (a : Letter) → L → Matrix a.ι a.ι R) :
    F.map (Int.castRingHom R) * x.act D = y.act D * F.map (Int.castRingHom R)

namespace Uniform

variable {x y z x' y' : WW L}
variable {F F' : Matrix y.ι x.ι ℤ}

theorem scalar (hx : x.length = 0) (hy : y.length = 0)
    (F : Matrix y.ι x.ι ℤ) : Uniform x y F where
  perm := by
    simp only [length, List.length_eq_zero_iff] at hx hy
    rw [hx, hy]
  act _ := by rw [act_of_length_eq_zero _ hx, act_of_length_eq_zero _ hy,
    Matrix.one_mul, Matrix.mul_one]

theorem base (s t : Shape) (F : Matrix t s ℤ) :
    Uniform (L := L) (.base s) (.base t) F :=
  by apply scalar <;> rfl

theorem one (x : WW L) : Uniform x x 1 where
  perm := .refl _
  act {R} _ _ := by
    rw [Matrix.map_one _ (map_zero _) (_root_.map_one _), Matrix.one_mul, Matrix.mul_one]

theorem zero (h : x.atoms.Perm y.atoms) : Uniform x y 0 where
  perm := h
  act _ := by rw [Matrix.map_zero _ (map_zero _), Matrix.zero_mul, Matrix.mul_zero]

theorem add (h : Uniform x y F) (h' : Uniform x y F') : Uniform x y (F + F') where
  perm := h.perm
  act _ := by
    rw [Matrix.map_add _ (map_add _), Matrix.add_mul, h.act, h'.act, Matrix.mul_add]

theorem neg (h : Uniform x y F) : Uniform x y (-F) where
  perm := h.perm
  act {R} _ _ := by
    have : (-F).map (Int.castRingHom R) = -(F.map (Int.castRingHom R)) :=
      Matrix.ext fun _ _ => map_neg (Int.castRingHom R) _
    rw [this, Matrix.neg_mul, Matrix.mul_neg, h.act]

theorem mul {G : Matrix z.ι y.ι ℤ} (h' : Uniform y z G) (h : Uniform x y F) :
    Uniform x z (G * F) where
  perm := h.perm.trans h'.perm
  act _ := by
    rw [Matrix.map_mul, Matrix.mul_assoc, h.act, ← Matrix.mul_assoc, h'.act, Matrix.mul_assoc]

theorem prod {G : Matrix y'.ι x'.ι ℤ} (h : Uniform x y F) (h' : Uniform x' y' G) :
    Uniform (x * x') (y * y') (F ⊗ₖ G) where
  perm := h.perm.append h'.perm
  act {R} _ _ := by
    have : (F ⊗ₖ G).map (Int.castRingHom R) =
        F.map (Int.castRingHom R) ⊗ₖ G.map (Int.castRingHom R) :=
      Matrix.ext fun _ _ => _root_.map_mul (Int.castRingHom R) _ _
    rw [this, act_mul, act_mul]
    exact (Matrix.mul_kronecker_mul ..).symm.trans
      ((congrArg₂ (· ⊗ₖ ·) (h.act _) (h'.act _)).trans (Matrix.mul_kronecker_mul ..))

theorem transpose (h : Uniform x y F) : Uniform y x Fᵀ where
  perm := h.perm.symm
  act {R} _ D := by
    apply Matrix.transpose_injective
    rw [Matrix.transpose_mul, Matrix.transpose_mul, transpose_act, transpose_act]
    exact (h.act _).symm

theorem dual (h : Uniform x y F) : Uniform x.dual y.dual F where
  perm := by
    rw [atoms_dual, atoms_dual]
    exact h.perm.map _
  act _ := by
    rw [act_dual, act_dual]
    exact h.act _

theorem map (h : Uniform x y F) (f : L → M) : Uniform (x.map f) (y.map f) F where
  perm := by
    rw [atoms_map, atoms_map]
    exact h.perm.map _
  act _ := by
    rw [act_map, act_map]
    exact h.act _

theorem erase (h : Uniform x y F) (p : Letter → L → Prop) :
    Uniform (x.erase p) (y.erase p) F where
  perm := by
    rw [atoms_erase, atoms_erase]
    exact h.perm.filter _
  act _ := by
    rw [act_erase, act_erase]
    exact h.act _

theorem length_eq (h : Uniform x y F) : x.length = y.length :=
  h.perm.length_eq

theorem all_iff (h : Uniform x y F) (p : Letter → L → Prop) :
    x.All p ↔ y.All p := by
  simp_rw [All, h.perm.mem_iff]

theorem bare (h : Uniform x y F) : Uniform x.bare y.bare F :=
  h.map _

variable {I J : Type}

theorem focus (h : Uniform x y F) (i : I) (c : ℝ) :
    Uniform (x.focus i c) (y.focus i c) F :=
  h.map _

variable {x y : Wrd I} {F : Matrix y.ι x.ι ℤ}

theorem reaxis (h : Uniform x y F) (f : I → J) :
    Uniform (x.reaxis f) (y.reaxis f) F :=
  h.map _

theorem bleach (h : Uniform x y F) (i : I) (c : ℝ) :
    Uniform (x.bleach i c) (y.bleach i c) F :=
  h.erase _

end Uniform
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WW
