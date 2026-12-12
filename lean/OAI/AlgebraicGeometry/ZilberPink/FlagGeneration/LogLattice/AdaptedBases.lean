module

public import OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.LogLattice.BaseChange
public import Mathlib.Algebra.Polynomial.Reverse
import Mathlib.Algebra.Polynomial.FieldDivision
import OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.LogLattice.ColumnOperations

/-!
# Adapted bases from column operations
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.LogLattice
open Polynomial Matrix OAI.NumberTheory.Transcendence

variable {A R n : Type} [CommRing A] [CommRing R]

def flip (f : A[X]) (d : ℤ) := f.reflect d.toNat

lemma Deg.unflip {f : A[X]} {d} (h : Deg f d) (φ : A →+* R) (z : Rˣ) :
    eval₂RingHom φ z.val f =
      eval₂RingHom φ (z⁻¹).val (flip f d) * (z ^ d).val := by
  by_cases e : f = 0
  · simp [e, flip]
  have := h.natDegree e
  lift d to ℕ using (by omega)
  let : Invertible z.val := z.invertible
  rw [zpow_natCast, flip, Int.toNat_natCast]
  exact (eval₂_reflect_mul_pow φ z.val d f (by omega)).symm

private def rev (δ : n → ℤ) (d : ℤ) (M : Matrix n n A[X]) :=
  Matrix.of fun i j => flip (M i j) (d - δ j)

variable [Fintype n] [DecidableEq n]

/-- The adapted finite and infinite bases match grades on the overlap. -/
def MatchGrades (κ δ : n → ℤ) (S T : GL n A[X]) : Prop :=
  ∀ {R : Type} [CommRing R] (φ : A →+* R) (z : Rˣ),
    ShiftGE κ κ 0 (S.val.map (eval₂RingHom φ z.val) *
      (gradeUnit δ z).val * T.val.map (eval₂RingHom φ (z⁻¹).val))

lemma MatchGrades.one (κ δ : n → ℤ) : MatchGrades (A := A) κ δ 1 1 := by
  intro R _ φ z
  simp [gradeUnit_val]
  intro i j hij
  exact diagonal_apply_ne _ (by rintro rfl; omega)

abbrev rebase (φ : A →+* R) := GeneralLinearGroup.map (n := n) (mapRingHom φ)

private lemma of_rev {κ δ : n → ℤ} {d : ℤ} {S T : GL n A[X]}
    (deg : ∀ i j, Deg (S.val i j) (d - δ j))
    (h : ShiftGE κ κ 0 (rev δ d S.val * T.val)) :
    MatchGrades κ δ S T := by
  intro R _ φ z
  let r := eval₂RingHom φ (z⁻¹).val
  have eq : S.val.map (eval₂RingHom φ z.val) * (gradeUnit δ z).val =
      (z ^ d).val • (rev δ d S.val).map r := Matrix.ext (fun i j => by
        rw [gradeUnit_val, mul_diagonal, Matrix.map_apply, (deg i j).unflip, mul_assoc,
          ← Units.val_mul, ← zpow_add, sub_add_cancel,mul_comm]; rfl)
  rw [eq, Matrix.smul_mul, ← Matrix.map_mul]
  exact (h.map' r (map_zero _)).smul _

variable {K : Type} [Field K]

lemma exists_match (κ δ : n → ℤ) (S : GL n K[X]) :
    ∃ T, ∀ {A : Type} [CommRing A] (φ : A →+* K), Function.Injective φ →
      ∀ X Y, rebase φ X = S → rebase φ Y = T → MatchGrades κ δ X Y := by
  obtain ⟨d,h⟩ := (Set.finite_range (fun ij : n × n =>
    ((S.val ij.1 ij.2).natDegree : ℤ) + δ ij.2)).bddAbove
  have deg (i j : n) : Deg (S.val i j) (d - δ j) :=
    Deg.natural.mono (le_sub_iff_add_le.mpr (h (Set.mem_range_self (i,j))))
  obtain ⟨T,hT⟩ := euclid κ (rev δ d S.val)
  refine ⟨T,?_⟩
  rintro A _ φ inj X Y rfl rfl
  have eq : rev δ d (rebase φ X).val = (rev δ d X.val).map (mapRingHom φ) :=
    Matrix.ext fun _ _ => reflect_map φ _ _
  rw [eq] at hT
  change ShiftGE _ _ _ (_ * Y.val.map (mapRingHom φ)) at hT
  rw [← Matrix.map_mul] at hT
  apply of_rev (d := d) (fun i j => Deg.of_map (deg i j) inj) (S := X) (T := Y)
  exact fun i j hij => (Polynomial.map_eq_zero_iff inj).mp (hT hij)
