module
public import OAI.NumberTheory.BSD.AG.End.FLFMap
public import OAI.NumberTheory.BSD.AG.Curve.Over

/-!
# Multiplication on the relative curve: API

`Curve.mul` acts by scalar multiplication in the fiber. We specify
finite locally free, division, and torsion results for it. Gaps
`IsogenyAPI` and `TorsionAPI` (to fill separately).
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.AG.Curve
open RankCircuits.EC (Geo)
set_option autoImplicit false

variable (E : Geo) (S : Space)

/-- Multiplication by an integer over a base. -/
@[implicit_reducible] def mul (n : ℤ) : Hom (Curve.over E S) (Curve.over E S) :=
  (Hom.id S).prod (n • Hom.id _)

/-- Torsion subgroup killed by `n`. -/
def torsion (R : LR) (n : ℕ) : AddSubgroup (Curve E R) :=
  (nsmulAddMonoidHom n).ker

variable {R : LR}

@[simp]
theorem mul_apply (n : ℤ) (x : Curve.over E S R) :
    mul E S n x = (x.1, n • x.2) := rfl

@[simp]
theorem fst_mul (n : ℤ) :
    (Hom.fst _ _).comp (mul E S n) = Hom.fst _ _ := rfl

@[simp]
theorem snd_mul (n : ℤ) :
    (Hom.snd _ _).comp (mul E S n) = n • Hom.snd _ _ := rfl

theorem isOver_mul (A : Type) [CommRing A] [Over A S] (n : ℤ) :
    (mul E S n).IsOver A := fun _ => rfl

@[simp] theorem mul_one_map : mul E S 1 = Hom.id _ :=
  Hom.ext _ _ fun _ => by simp

theorem mul_comp_mul (m n : ℤ) :
    (mul E S m).comp (mul E S n) = mul E S (m*n) :=
  Hom.ext _ _ fun _ => by simp [mul_smul]

@[simp]
theorem mul_origin (n : ℤ) :
    (mul E S n).comp (origin E S) = origin E S :=
  Hom.ext _ _ fun _ => by simp

variable {E S}

@[simp]
theorem mem_torsion {P : Curve E R} {n : ℕ} :
    P ∈ torsion E R n ↔ n • P = 0 := Iff.rfl

@[simp]
theorem mul_graph (n : ℤ) (f : Hom S (Curve E)) :
    (mul E S n).comp (graph f) = graph (n • f) := rfl

theorem mul_shift (n : ℤ) (f : Hom S (Curve E)) :
    (mul E S n).comp (shift f) = (shift (n • f)).comp (mul E S n) :=
  Hom.ext _ _ fun _ => by simp [smul_add]

theorem bc_mul (E : Geo) {T : Space} (g : Hom S T) (n : ℤ) :
    (bc E g).comp (mul E S n) = (mul E T n).comp (bc E g) := rfl

/-- Multiplication maps finite locally free, and surjective on geometric points. -/
class IsogenyAPI : Prop where
  flf_mul {E : Geo} {S : Space} (h : GoodOn E S) (n : ℤ) (hn : n ≠ 0) :
    (mul E S n).FLF (n.natAbs ^ 2)
  surjective_nsmul (E : Geo) (K : Type) [Field K] [IsAlgClosed K] (n : ℕ) (hn : n ≠ 0) :
    Function.Surjective (fun x : Curve E (.of K) => n • x)

export IsogenyAPI (flf_mul surjective_nsmul)

theorem flf_mul_nat [IsogenyAPI] (h : GoodOn E S) (n : ℕ) (hn : n ≠ 0) :
    (mul E S n).FLF (n ^ 2) := by
  simpa using flf_mul h n (by exact_mod_cast hn)

/-- Size and constancy of torsion when the index is invertible. -/
class TorsionAPI : Prop where
  card_torsion (E : Geo) (K : Type) [Field K] [IsAlgClosed K] [Smooth E K] (n : ℕ)
      (hn : (n : K) ≠ 0) :
    Nat.card (torsion E (.of K) n) = n ^ 2
  constant_torsion {E : Geo} {K : Type} [Field K] [IsAlgClosed K] [Smooth E K] {R : LR}
      (i : K →+* R) {n : ℕ} (hn : (n : K) ≠ 0) {x : Curve E R} (hx : n • x = 0) :
    ∃ y : Curve E (.of K), n • y = 0 ∧ (Curve E).map i y = x

export TorsionAPI (card_torsion constant_torsion)

theorem finite_torsion [TorsionAPI] (E : Geo) (K : Type) [Field K] [IsAlgClosed K] [Smooth E K]
    (n : ℕ) (hn : (n : K) ≠ 0) :
    Finite (torsion E (.of K) n) := by
  apply Nat.finite_of_card_ne_zero
  rw [card_torsion E K n hn]
  exact pow_ne_zero _ (by rintro rfl; exact hn (Nat.cast_zero))

end OAI.NumberTheory.BSD.AG.Curve
