module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Exponential
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Points
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCatShape

/-!
# Realizations of 1-motives: Betti coordinates

For a commutative (typically semiabelian) group scheme Y over ℚ,
a map from a constant free ℤ-lattice of finite rank to Y amounts
to marked points in Y(ℚ). We include choices of logarithms to give
coordinates on the Betti fiber. Our `OneMotive` here always refers
to this setting with constant lattice and logarithm choices, not a
general 1-motive.

We work concretely throughout. On the chosen Betti coordinates the
period map to the Lie algebra (over ℂ) is given by the absolute
periods (`Y.bettiCol`, a basis of the exponential kernel) and the
chosen logarithms. Its kernel will play the role of Fil^0. For
the trivial case with no markings we use the same definitions,
including the indexing shape with a `Fin 0` block.

This file contains definitions that need no geometric hypotheses.
For the basis property and the interpretation via the pullback
lattice we require Y smooth of finite type. For surjectivity of
the period map we require Y semiabelian.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory

namespace BSD.Common

/-- A 1-motive with constant source lattice ℤ^a, and logarithm choices. -/
@[ext]
structure OneMotive (Y : GS ℚ) (a : Shape) where
  point : a → Y.pts ℚ
  log : a → Y.LieOver ℂ
  exp_log (i : a) : Y.expOver ℂ (log i) = Y.extend ℚ ℂ (point i)

namespace OneMotive

variable {Y : GS ℚ} {a : Shape} (M : OneMotive Y a)

/-- The split marking with zero logarithms. -/
instance : Zero (OneMotive Y a) :=
  ⟨⟨0, 0, fun _ => (map_zero _).trans (map_zero _).symm⟩⟩

@[simp] lemma zero_point : (0 : OneMotive Y a).point = 0 := rfl
@[simp] lemma zero_log : (0 : OneMotive Y a).log = 0 := rfl

instance [IsEmpty a] : Subsingleton (OneMotive Y a) where
  allEq _ _ := by ext1 <;> exact Subsingleton.elim _ _

/-- The map from the source lattice to Y(ℚ). -/
def points : (a → ℤ) →ₗ[ℤ] Y.pts ℚ :=
  Fintype.linearCombination ℤ M.point

/-- Linear extension of the logarithms. -/
def logs : (a → ℤ) →ₗ[ℤ] Y.LieOver ℂ :=
  Fintype.linearCombination ℤ M.log

lemma exp_logs (v : a → ℤ) : Y.expOver ℂ (M.logs v) = Y.extend ℚ ℂ (M.points v) := by
  simp [points, logs, Fintype.linearCombination_apply, exp_log]

/-- Pull back the marking along a matrix. -/
def pullback {b : Shape} (f : Matrix a b ℤ) : OneMotive Y b where
  point i := M.points (f.col i)
  log i := M.logs (f.col i)
  exp_log _ := M.exp_logs _

end OneMotive

namespace GS

variable (Y : GS ℚ)

/-- No markings. -/
def emptyMotive : OneMotive Y (.fin 0) := 0

def rankBetti : ℕ := Module.finrank ℤ Y.betti

/-- Indexing shape for a basis of the absolute Betti lattice. -/
abbrev bettiShape : Shape := .fin Y.rankBetti

def bettiBasis [Module.Free ℤ Y.betti] [Module.Finite ℤ Y.betti] :
    Module.Basis Y.bettiShape ℤ Y.betti :=
  Module.finBasis ℤ _

open Classical in
/-- The chosen absolute Betti columns. -/
def bettiCol : Y.bettiShape → Y.betti :=
  if _ : Module.Free ℤ Y.betti then
    if _ : Module.Finite ℤ Y.betti then Y.bettiBasis else 0
  else 0

lemma bettiCol_eq [Module.Free ℤ Y.betti] [Module.Finite ℤ Y.betti] (i : Y.bettiShape) :
    Y.bettiCol i = Y.bettiBasis i := by
  unfold bettiCol
  rw [_root_.dite_eq_left (inferInstance : Module.Free ℤ Y.betti),
      _root_.dite_eq_left (inferInstance : Module.Finite ℤ Y.betti)]

end GS

namespace OneMotive

variable {Y : GS ℚ} {a : Shape} (M : OneMotive Y a)

/-- Indexing shape for the Betti coordinates. -/
abbrev shape (_M : OneMotive Y a) : Shape := Y.bettiShape.sum a

/-- The period columns. -/
def perCol : M.shape → Y.LieOver ℂ :=
  Sum.elim (fun i => Y.bettiCol i) M.log

@[simp] lemma perCol_inl (i : Y.bettiShape) : M.perCol (.inl i) = Y.bettiCol i := rfl
@[simp] lemma perCol_inr (i : a) : M.perCol (.inr i) = M.log i := rfl

/-- Period map to Lie(Y)(ℂ). -/
def per : (M.shape → ℂ) →ₗ[ℂ] Y.LieOver ℂ :=
  Fintype.linearCombination ℂ M.perCol

/-- Period map on integral vectors. -/
def perZ : (M.shape → ℤ) →ₗ[ℤ] Y.LieOver ℂ :=
  Fintype.linearCombination ℤ M.perCol

lemma per_apply (v : M.shape → ℂ) : M.per v = ∑ i, v i • M.perCol i :=
  Fintype.linearCombination_apply ..

lemma perZ_apply (v : M.shape → ℤ) : M.perZ v = ∑ i, v i • M.perCol i :=
  Fintype.linearCombination_apply ..

lemma perZ_eq (v : M.shape → ℤ) : M.perZ v = M.per (fun i => v i) := by
  rw [perZ_apply, per_apply]
  exact Finset.sum_congr rfl (fun i _ => (Int.cast_smul_eq_zsmul ℂ _ _).symm)

@[simp] lemma per_single (i : M.shape) (z : ℂ) :
    M.per (Pi.single i z) = z • M.perCol i := by
  rw [per_apply]
  rw [Finset.sum_eq_single i (fun j _ h => by rw [Pi.single_eq_of_ne h, zero_smul])
    (fun h => False.elim (h (Finset.mem_univ i))), Pi.single_eq_same]

@[simp] lemma perZ_single (i : M.shape) (z : ℤ) :
    M.perZ (Pi.single i z) = z • M.perCol i := by
  rw [perZ_apply]
  rw [Finset.sum_eq_single i (fun j _ h => by rw [Pi.single_eq_of_ne h, zero_smul])
    (fun h => False.elim (h (Finset.mem_univ i))), Pi.single_eq_same]

/-- Last block projection. -/
def proj {R : Type*} [Semiring R] : (M.shape → R) →ₗ[R] (a → R) where
  toFun v i := v (.inr i)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- First block projection. -/
def fst {R : Type*} [Semiring R] : (M.shape → R) →ₗ[R] (Y.bettiShape → R) where
  toFun v i := v (.inl i)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

lemma perZ_blocks (v : M.shape → ℤ) :
    M.perZ v = (∑ i, M.fst v i • (Y.bettiCol i : Y.LieOver ℂ)) + M.logs (M.proj v) := by
  rw [perZ_apply]
  change (∑ i : Y.bettiShape ⊕ a, v i • M.perCol i) = _
  rw [Fintype.sum_sum_type]
  exact congrArg (_ + ·) (Fintype.linearCombination_apply ..).symm

lemma exp_perZ (v : M.shape → ℤ) :
    Y.expOver ℂ (M.perZ v) = Y.extend ℚ ℂ (M.points (M.proj v)) := by
  have h i := (Y.mem_betti _).mp (Y.bettiCol i).prop
  rw [perZ_blocks, map_add, exp_logs, map_sum]
  simp only [map_zsmul, h, smul_zero, Finset.sum_const_zero, zero_add]

end OneMotive

namespace GS

variable (Y : GS ℚ)

/-- Indexing shape for the Betti coordinates (no markings).

The empty last block lets the unmarked coefficient system be
definitionally a marked one. -/
abbrev cofShape : Shape := Y.emptyMotive.shape

abbrev perCol : Y.cofShape → Y.LieOver ℂ := Y.emptyMotive.perCol

/-- Absolute period map to Lie(Y)(ℂ). -/
abbrev per : (Y.cofShape → ℂ) →ₗ[ℂ] Y.LieOver ℂ := Y.emptyMotive.per

abbrev perZ : (Y.cofShape → ℤ) →ₗ[ℤ] Y.LieOver ℂ := Y.emptyMotive.perZ

def toBetti : (Y.cofShape → ℤ) →ₗ[ℤ] Y.betti :=
  Y.perZ.codRestrict Y.betti fun v => (Y.mem_betti _).mpr <| by
    unfold perZ
    rw [Y.emptyMotive.exp_perZ, Subsingleton.elim (Y.emptyMotive.proj v) 0, map_zero, map_zero]

lemma coe_toBetti (v : Y.cofShape → ℤ) : (Y.toBetti v : Y.LieOver ℂ) = Y.perZ v := rfl

end GS

namespace OneMotive

variable {Y : GS ℚ} {a : Shape} (M : OneMotive Y a)

/-- First block inclusion on basis indices. -/
def left : Y.cofShape → M.shape := Sum.elim Sum.inl (fun i : Fin 0 => Fin.elim0 i)

lemma left_inl (i : Y.bettiShape) : M.left (.inl i) = .inl i := rfl

/-- Last block inclusion on basis indices. -/
abbrev right : a → M.shape := Sum.inr

/-- The two blocks. -/
def blocks : (Y.cofShape ⊕ a) ≃ M.shape where
  toFun := Sum.elim M.left M.right
  invFun := Sum.elim (fun i => .inl (.inl i)) .inr
  left_inv := by rintro ((_ | i) | _); exact rfl; exact Fin.elim0 i; exact rfl
  right_inv := by rintro (_ | _) <;> rfl

end OneMotive

end BSD.Common

end OAI.NumberTheory.BirchSwinnertonDyer
