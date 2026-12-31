module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Reel.Ink
public import OAI.NumberTheory.Langlands.OC.Rounding

/-!
# Changes of frame for literal matrices
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Reel

open Filter

structure Twist (p : ℕ) [Fact p.Prime] (X Y : Block) where
  hom : Ink X Y (QpBar p)
  inv : Ink Y X (QpBar p)

variable {p : ℕ} [Fact p.Prime] {X Y Z X' Y' : Block}

namespace Twist

structure Good (S : Twist p X Y) : Prop where
  small : S.hom.Small
  inv_small : S.inv.Small
  left : ∀ᶠ l in atTop, S.inv l * S.hom l = 1
  right : ∀ᶠ l in atTop, S.hom l * S.inv l = 1

/-- Convenient symmetric cost. -/
structure Bound (S : Twist p X Y) (c : ℝ) : Prop where
  hom : S.hom.Bound c
  inv : S.inv.Bound c

def refl (p : ℕ) [Fact p.Prime] (X : Block) : Twist p X X where
  hom := .id X
  inv := .id X

def symm (S : Twist p X Y) : Twist p Y X where
  hom := S.inv
  inv := S.hom

def seq (S : Twist p X Y) (T : Twist p Y Z) : Twist p X Z where
  hom := S.hom.seq T.hom
  inv := T.inv.seq S.inv

def pair (S : Twist p X Y) (T : Twist p X' Y') :
    Twist p (X.pair X') (Y.pair Y') where
  hom := S.hom.blocks 0 0 T.hom
  inv := S.inv.blocks 0 0 T.inv

lemma good_refl : Good (refl p X) where
  small := .id
  inv_small := .id
  left := .of_forall fun _ => mul_one _
  right := .of_forall fun _ => mul_one _

variable {S : Twist p X Y} {T : Twist p Y Z} {U : Twist p X' Y'} {c d : ℝ}

lemma Good.symm (h : S.Good) : S.symm.Good := ⟨h.inv_small, h.small, h.right, h.left⟩

lemma Good.seq (h : S.Good) (k : T.Good) : (S.seq T).Good where
  small := h.small.seq k.small
  inv_small := k.inv_small.seq h.inv_small
  left := by
    filter_upwards [h.left, k.left] with l a b
    simp only [Twist.seq, Ink.seq]
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc (T.inv l), b, Matrix.one_mul, a]
  right := by
    filter_upwards [h.right, k.right] with l a b
    simp only [Twist.seq, Ink.seq]
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc (S.hom l), a, Matrix.one_mul, b]

lemma Good.pair (h : S.Good) (k : U.Good) : (S.pair U).Good where
  small := h.small.blocks .zero .zero k.small
  inv_small := h.inv_small.blocks .zero .zero k.inv_small
  left := by
    filter_upwards [h.left, k.left] with l a b
    have : Matrix.fromBlocks (S.inv l) 0 0 (U.inv l) *
        Matrix.fromBlocks (S.hom l) 0 0 (U.hom l) = 1 := by
      simp [Matrix.fromBlocks_multiply, a, b]
    exact this
  right := by
    filter_upwards [h.right, k.right] with l a b
    have : Matrix.fromBlocks (S.hom l) 0 0 (U.hom l) *
        Matrix.fromBlocks (S.inv l) 0 0 (U.inv l) = 1 := by
      simp [Matrix.fromBlocks_multiply, a, b]
    exact this

lemma bound_refl : Bound (refl p X) 0 := ⟨.id, .id⟩

lemma Bound.symm (h : S.Bound c) : S.symm.Bound c := ⟨h.inv, h.hom⟩

lemma Bound.mono (h : S.Bound c) (e : c ≤ d) : S.Bound d :=
  ⟨h.hom.mono e, h.inv.mono e⟩

lemma Bound.seq (h : S.Bound c) (k : T.Bound d) : (S.seq T).Bound (c + d) :=
  ⟨h.hom.seq k.hom, (k.inv.seq h.inv).mono (add_comm ..).le⟩

lemma Bound.pair (h : S.Bound c) (k : U.Bound c) : (S.pair U).Bound c :=
  ⟨h.hom.blocks .zero .zero k.hom, h.inv.blocks .zero .zero k.inv⟩

/-- Rounded scalar shift here and below uses unscaled costs. -/
def shift (p : ℕ) [Fact p.Prime] (X : Block) (c : ℝ) : Twist p X X where
  hom l := (OC.rounding p).val (c * l) • 1
  inv l := ((OC.rounding p).val (c * l))⁻¹ • 1

lemma shift_bound : (shift p X c).hom.Bound c := by
  apply Ink.Bound.of_eventually (.of_forall _)
  intro l i j
  simp only [shift, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply]
  split
  · rw [mul_one]
    exact (OC.rounding p).bound _
  · rw [mul_zero, norm_zero]
    positivity

lemma shift_inv_bound : (shift p X c).inv.Bound (-c) := by
  intro d hd
  let r := OC.rounding p
  have a : 0 < d + c := by linarith
  filter_upwards [
    (tendsto_natCast_atTop_atTop.const_mul_atTop a).eventually (eventually_ge_atTop r.error)
  ] with l h i j
  change r.error ≤ (d + c) * l at h
  simp only [shift, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply]
  split
  · rw [mul_one]
    exact (r.bound_inv _).trans (Real.exp_le_exp.mpr (by linarith))
  · rw [mul_zero, norm_zero]
    positivity

lemma bound_shift : (shift p X c).Bound |c| :=
  ⟨shift_bound.mono (le_abs_self _), shift_inv_bound.mono (neg_le_abs _)⟩

lemma good_shift : Good (shift p X c) where
  small := by
    refine ⟨?_, _, shift_bound⟩
    filter_upwards [(OC.rounding p).fixed] with E h
    refine .of_forall fun l i j => ?_
    simp only [shift, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply]
    apply E.mul_mem (h _)
    split
    · exact E.one_mem
    · exact E.zero_mem
  inv_small := by
    refine ⟨?_, _, shift_inv_bound⟩
    filter_upwards [(OC.rounding p).fixed] with E h
    refine .of_forall fun l i j => ?_
    simp only [shift, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply]
    apply E.mul_mem (E.inv_mem (h _))
    split
    · exact E.one_mem
    · exact E.zero_mem
  left := .of_forall fun l => by
    simp only [shift, smul_mul_assoc, one_mul]
    exact inv_smul_smul₀ ((OC.rounding p).ne_zero _) _
  right := .of_forall fun l => by
    simp only [shift, smul_mul_assoc, one_mul]
    exact smul_inv_smul₀ ((OC.rounding p).ne_zero _) _

def shear (M : Ink X Y (QpBar p)) : Twist p (X.pair Y) (X.pair Y) where
  hom := Ink.blocks (.id X) 0 M (.id Y)
  inv := Ink.blocks (.id X) 0 (-M) (.id Y)

variable {M : Ink X Y (QpBar p)}

/-- Lower shear. -/
def lower {k I J : Type} [DecidableEq I] [DecidableEq J] [Ring k] (A : Matrix J I k) :
    Matrix (I ⊕ J) (I ⊕ J) k := Matrix.fromBlocks 1 0 A 1

lemma good_shear (h : M.Small) : Good (shear M) where
  small := .blocks .id .zero h .id
  inv_small := .blocks .id .zero h.neg .id
  left := .of_forall fun l => by
    have : lower (-M l) * lower (M l) = 1 := by
      simp [lower, Matrix.fromBlocks_multiply]
    exact this
  right := .of_forall fun l => by
    have : lower (M l) * lower (-M l) = 1 := by
      simp [lower, Matrix.fromBlocks_multiply]
    exact this

lemma bound_shear (hc : 0 ≤ c) (h : M.Bound c) : (shear M).Bound c :=
  ⟨.blocks (.mono .id hc) .zero h (.mono .id hc),
    .blocks (.mono .id hc) .zero h.neg (.mono .id hc)⟩

def frame (r s : ℝ) (M : Ink X Y (QpBar p)) : Twist p (X.pair Y) (X.pair Y) :=
  ((shift p X r).pair (shift p Y s)).seq (shear M)

lemma good_frame {r s : ℝ} (h : M.Small) : Good (frame r s M) :=
  (good_shift.pair good_shift).seq (good_shear h)

lemma bound_frame (r s : ℝ) (hc : 0 ≤ c) (h : M.Bound c) :
    (frame r s M).Bound (max |r| |s| + c) :=
  ((bound_shift.mono (le_max_left ..)).pair (bound_shift.mono (le_max_right ..))).seq
    (bound_shear hc h)

end Twist
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Reel
