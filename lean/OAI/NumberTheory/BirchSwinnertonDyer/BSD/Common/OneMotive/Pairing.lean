module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Action
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.BettiRoot
public import OAI.NumberTheory.BirchSwinnertonDyer.Ops
import Mathlib.LinearAlgebra.FreeModule.Finite.Quotient

/-!
# A lemma for constructing pairings

Suppose we have a family of finite level pairings on Betti lattices,
Galois-equivariant and perfect. Suppose they are integral in this sense:
for fixed inputs x,y, the values for all n are given by a single integer
via ℤ → ℤ/n → μₙ, using positive roots of unity.

Then the resulting integral pairing of Betti lattices is perfect
and exhibits the realized coefficients as Cartier dual to one another.

This lemma just involves linear algebra and the construction of
the Galois action in terms of endpoint transport.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.OneMotive

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open P4 CategoryTheory _root_.Matrix Matrix

variable {Y Z : GS ℚ} {a d : Shape}
variable (M : OneMotive Y a) (N : OneMotive Z d)

/-- Input to the construction of a pairing. Biadditivity and
integrality imply the forms factor through reduction mod n.
Nondegeneracy is considered separately. -/
structure Pairing where
  val (n : ℕ) (x : M.shape → ℤ) (y : N.shape → ℤ) : (AlgebraicClosure ℚ)ˣ
  add_left (n) [NeZero n] (x x' y) : val n (x + x') y = val n x y * val n x' y
  add_right (n) [NeZero n] (x y y') : val n x (y + y') = val n x y * val n x y'
  integral (x y) : ∃ z : ℤ, ∀ (n) [NeZero n], bettiRootUnit n ^ z = val n x y
  transform {σ} {n} [NeZero n] {x y x' y'} :
    M.Transform σ n x x' → N.Transform σ n y y' →
      (val n x' y').val = σ (val n x y).val

namespace Pairing

variable {M N} (b : Pairing M N)

private lemma int_zero (x : ℤ) (h : ∀ (n : ℕ) [NeZero n], (n : ℤ) ∣ x) : x = 0 := by
  by_contra he
  have hl := Int.natAbs_le_of_dvd_ne_zero (h (x.natAbs + 1)) he
  rw [Int.natAbs_natCast] at hl
  exact Nat.not_succ_le_self _ hl

private lemma int_ext {x y : ℤ}
    (h : ∀ (n : ℕ) [NeZero n], bettiRootUnit n ^ x = bettiRootUnit n ^ y) : x = y :=
  (sub_eq_zero.mp (int_zero (y - x) (fun n _ =>
    (ZMod.intCast_eq_intCast_iff_dvd_sub x y n).mp
      (bettiRoot_zpow_inj.mp (by
        simpa only [Units.val_zpow_eq_zpow_val, bettiRootUnit_val] using
          congrArg Units.val (h n)))))).symm

/-- The integral pairing. -/
def pair (x : M.shape → ℤ) (y : N.shape → ℤ) : ℤ :=
  (b.integral x y).choose

lemma root_pair (x y) (n) [NeZero n] :
    bettiRootUnit n ^ b.pair x y = b.val n x y :=
  (b.integral x y).choose_spec n

lemma pair_add_left (x x' y) : b.pair (x + x') y = b.pair x y + b.pair x' y :=
  int_ext fun n _ => by rw [zpow_add, root_pair, root_pair, root_pair, add_left]

lemma pair_add_right (x y y') : b.pair x (y + y') = b.pair x y + b.pair x y' :=
  int_ext fun n _ => by rw [zpow_add, root_pair, root_pair, root_pair, add_right]

lemma val_one_of_pair (n : ℕ) [NeZero n] (x y) (h : (n : ℤ) ∣ b.pair x y) :
    b.val n x y = 1 := by
  obtain ⟨z, hz⟩ := h
  rw [← root_pair, hz, zpow_mul, zpow_natCast, (bettiRootUnit_primitive (NeZero.ne n)).pow_eq_one,
      one_zpow]

lemma val_nsmul (n) [NeZero n] (x y) : b.val n x (n • y) = 1 := by
  apply b.val_one_of_pair
  let f := AddMonoidHom.mk' _ (b.pair_add_right x)
  exact ⟨_, (map_nsmul f n y).trans (nsmul_eq_mul _ _)⟩

/-- Its matrix. -/
def matrix : Matrix M.shape N.shape ℤ :=
  .of fun i j => b.pair (Pi.single i 1) (Pi.single j 1)

private lemma expand {ι : Type} [Fintype ι] [DecidableEq ι]
    (f : (ι → ℤ) →+ ℤ) (x : ι → ℤ) :
    f x = ∑ i, x i * f (Pi.single i 1) := by
  nth_rw 1 [← Finset.univ_sum_single x]
  rw [map_sum]
  exact Finset.sum_congr rfl fun i _ => by
    have h : Pi.single i (x i) = x i • (Pi.single i 1 : ι → ℤ) := by
      funext j
      simp [Pi.single_apply]
    rw [h, map_zsmul]
    rfl

lemma pair_single (i) (y) : b.pair (Pi.single i 1) y = (b.matrix *ᵥ y) i :=
  (expand (.mk' _ (b.pair_add_right _)) y).trans (Finset.sum_congr rfl fun _ _ => mul_comm _ _)

lemma pair_eq (x y) : b.pair x y = x ⬝ᵥ (b.matrix *ᵥ y) :=
  (expand (.mk' (fun z => b.pair z y) (fun _ _ => b.pair_add_left _ _ _)) x).trans
    (Finset.sum_congr rfl fun i _ => congrArg _ (b.pair_single i y))

lemma val_pair (x y) (n) [NeZero n] :
    (bettiRootIso n (b.pair x y)).toMul.val.val = (b.val n x y).val := by
  rw [bettiRootIso_int, ← root_pair, Units.val_zpow_eq_zpow_val, bettiRootUnit_val]

lemma pair_transform {σ} {n} [NeZero n] {x y x' y'}
    (hx : M.Transform σ n x x') (hy : N.Transform σ n y y') :
    (b.pair x' y' : ZMod n) = (cycMod ℚ n σ).val * b.pair x y := by
  apply bettiRootIso_injective
  beta_reduce
  rw [bettiRootIso_cyc, val_pair, val_pair, b.transform hx hy]

section

variable [Y.IsSemiAV] [Z.IsSemiAV] (p : Nat.Primes) (σ : GalAbs ℚ)

lemma act :
    (M.cof.act p σ)ᵀ * (b.matrix.castInt ℤ_[p] * N.cof.act p σ) =
      (cyc ℚ p σ).val • b.matrix.castInt ℤ_[p] := by
  apply mat_ext_red
  intro k
  obtain ⟨X, hX⟩ := M.exists_transformMat σ (pow_ne_zero k p.prop.ne_zero)
  obtain ⟨Y', hY⟩ := N.exists_transformMat σ (pow_ne_zero k p.prop.ne_zero)
  rw [Matrix.map_mul, Matrix.map_mul, map_castInt, transpose_map, act_red hX, act_red hY,
    ← castInt_transpose, ← castInt_mul, ← castInt_mul]
  ext i j
  rw [map_apply, Matrix.smul_apply, smul_eq_mul, _root_.map_mul, cyc_toZModPow, castInt_apply,
    castInt_apply, map_intCast]
  have h := b.pair_transform (hX.col i) (hY.col j)
  rw [pair_eq] at h
  exact h

/-- The induced morphism from the second coefficient to the
twisted dual of the first. -/
def morphism : N.cof ⟶ M.cof.cartier where
  matrix := b.matrix
  isEquivariant p σ := by
    rw [Coeff.cartier_act, Matrix.smul_mul, ← Matrix.mul_smul, ← b.act,
      ← Matrix.mul_assoc, ← transpose_mul, ← _root_.map_mul, mul_inv_cancel,
      _root_.map_one, transpose_one, Matrix.one_mul]

end

/-- The transposed pairing. Here we do not take its negative. -/
def transpose : Pairing N M where
  val n y x := b.val n x y
  add_left n _ y y' x := b.add_right n x y y'
  add_right n _ y x x' := b.add_left n x x' y
  integral y x := b.integral x y
  transform hy hx := b.transform hx hy

lemma transpose_pair (y x) : b.transpose.pair y x = b.pair x y :=
  int_ext fun n _ => by rw [root_pair, root_pair]; rfl

lemma transpose_matrix : b.transpose.matrix = b.matrixᵀ :=
  Matrix.ext fun _ _ => b.transpose_pair _ _

/-- Nondegenerate on the right modulo every positive integer. -/
def Nondeg : Prop :=
  ∀ (n) [NeZero n] (y), (∀ x, b.val n x y = 1) → ∃ z, y = n • z

variable {b}

private lemma Nondeg.saturated (h : b.Nondeg) (n : ℕ) [NeZero n]
    (y : N.shape → ℤ) (v : M.shape → ℤ) (hy : b.matrix.toLin' y = n • v) :
    ∃ z, y = n • z := by
  rw [toLin'_apply] at hy
  exact h n y fun x => b.val_one_of_pair n x y (by
    rw [pair_eq, hy, dotProduct_smul, nsmul_eq_mul]
    exact dvd_mul_right _ _)

lemma Nondeg.injective (h : b.Nondeg) : Function.Injective b.matrix.toLin' := by
  apply (injective_iff_map_eq_zero _).mpr
  intro y hy
  funext i
  apply int_zero
  intro n _
  obtain ⟨z, rfl⟩ := h.saturated n y 0 (by rw [hy, smul_zero])
  rw [Pi.smul_apply, nsmul_eq_mul]
  exact dvd_mul_right _ _

lemma Nondeg.rank_le (h : b.Nondeg) :
    Module.finrank ℤ (N.shape → ℤ) ≤ Module.finrank ℤ (M.shape → ℤ) :=
  LinearMap.finrank_le_finrank_of_injective h.injective

variable (b) (h : b.Nondeg) (h' : b.transpose.Nondeg)
include h h'

lemma bijective : Function.Bijective b.matrix.toLin' := by
  refine ⟨h.injective, ?_⟩
  let S := LinearMap.range b.matrix.toLin'
  have := S.finiteQuotientOfFreeOfRankEq
    ((LinearMap.finrank_range_of_inj h.injective).trans (h.rank_le.antisymm h'.rank_le))
  let n := Nat.card ((M.shape → ℤ) ⧸ S)
  have hn : n ≠ 0 := Nat.card_pos.ne'
  have : NeZero n := ⟨hn⟩
  intro v
  obtain ⟨y, hy⟩ := (Submodule.Quotient.mk_eq_zero (x := n • v) S).mp
    (by rw [Submodule.Quotient.mk_smul]; exact card_nsmul_eq_zero')
  obtain ⟨z, rfl⟩ := h.saturated n y v hy
  rw [map_nsmul] at hy
  exact ⟨z, nsmul_right_injective hn hy⟩

variable [Y.IsSemiAV] [Z.IsSemiAV]

/-- An isomorphism of coefficients, provided that the pairing is
nondegenerate on both sides. -/
def iso : N.cof ≅ M.cof.cartier :=
  let e := LinearEquiv.ofBijective _ (b.bijective h h')
  have eq : b.morphism.matrix = LinearMap.toMatrix' e.toLinearMap :=
    (LinearMap.toMatrix'_toLin' b.matrix).symm
  b.morphism.iso (LinearMap.toMatrix' e.symm.toLinearMap)
    (by erw [eq, ← LinearMap.toMatrix'_comp, e.symm_comp, LinearMap.toMatrix'_id])
    (by erw [eq, ← LinearMap.toMatrix'_comp, e.comp_symm, LinearMap.toMatrix'_id])

@[simp] lemma iso_matrix : (b.iso h h').hom.matrix = b.matrix := rfl

end Pairing

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.OneMotive
