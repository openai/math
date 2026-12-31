module

public import OAI.ArithmeticGeometry.Langlands.PeriodRR.Orbit
public import OAI.NumberTheory.Langlands.PeriodPair
public import OAI.ArithmeticGeometry.Langlands.PeriodRR.Pair.Order
public import OAI.ArithmeticGeometry.Langlands.PeriodRR.Matrix
import Mathlib.LinearAlgebra.Vandermonde

/-!
# Standard frames in the crystalline ring

Assuming a section in slope `1/n` vanishing at infinity (nonzero),
we construct standard frames of slope `d/n` and track determinants.
We also give the negative degree vanishing (via norm).

This uses the abstract period rings; on realizing them via FF,
the input sections can be obtained by analytic series.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.ArithmeticGeometry.Langlands.PeriodRR

namespace Standard

open NumberTheory.Langlands

open Matrix
open scoped BigOperators

variable [PeriodRings] {p : ℕ} [Fact p.Prime] {n : ℕ}

local notation "φ" => BCris.phi p
local notation "P" => BdR.pair p
local notation "ι" => algebraMap (BCris p) (BdR p)

variable {x : BCris p}

/-- Norm along the `n` Frobenius conjugates. -/
def norm (n : ℕ) : BCris p →* BCris p where
  toFun x := ∏ i : Fin n, (φ ^ i.val) x
  map_one' := by simp
  map_mul' := by intros; simp [Finset.prod_mul_distrib]

theorem norm_eq (x : BCris p) : norm n x = ∏ i : Fin n, (φ ^ i.val) x := rfl

theorem norm_range (x : BCris p) :
    norm n x = ∏ i ∈ Finset.range n, (φ ^ i) x :=
  Fin.prod_univ_eq_prod_range (fun i => (φ ^ i) x) n

theorem norm_step (x : BCris p) :
    norm (n+1) x = φ (norm n x) * x := by
  rw [norm_range, norm_range, Finset.prod_range_succ']
  simp only [pow_succ', AlgEquiv.mul_apply, pow_zero, AlgEquiv.one_apply, map_prod]

variable [PeriodRingFacts]

theorem norm_prop {d : ℕ} (hne : x ≠ 0) (hx : (φ ^ n) x = p ^ d * x)
    (hi : ι (norm n x) / (P).t ^ d ∈ (P).O) :
    IsUnit (norm n x) ∧ (P).Order (ι (norm n x)) d := by
  obtain ⟨b, hb⟩ := ((BCris.isUnit_t p).pow d).dvd (a := norm n x)
  have hbne : b ≠ 0 := by
    have hn : norm n x ≠ 0 := by
      rw [norm_eq]
      exact Finset.prod_ne_zero_iff.mpr fun i _ => (map_ne_zero_iff _ (φ^i.val).injective).mpr hne
    intro h
    rw [hb, h, mul_zero] at hn
    contradiction
  have hbφ : φ b = b := by
    have h : φ (norm n x) = p ^ d * norm n x := by
      apply mul_right_cancel₀ hne
      rw [← norm_step, norm_range, Finset.prod_range_succ, ← norm_range, hx, mul_left_comm, mul_assoc]
    rw [hb, map_mul, map_pow, BCris.phi_t, mul_pow, ← mul_assoc] at h
    have hp : (p : BCris p) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
    exact mul_left_cancel₀
      (mul_ne_zero (pow_ne_zero _ hp) (pow_ne_zero _ (BCris.t_ne_zero p))) h
  rw [hb, map_mul, map_pow, BCris.map_t, ← BdR.pair_t] at hi ⊢
  rw [mul_div_cancel_left₀ _ (pow_ne_zero _ (P).t_ne)] at hi
  constructor
  · apply ((BCris.isUnit_t p).pow d).mul
    obtain ⟨a, rfl⟩ := BCris.constants b hbφ hi
    exact IsUnit.map _ (isUnit_iff_ne_zero.mpr (fun h => hbne (by rw [h, map_zero])))
  · have hu := ((P).constants (BdR.map_mem_affine.mpr hbφ) hi).2
    have hb0 := Pair.Order.zero ((map_ne_zero_iff _ (BCris.injective p)).mpr hbne) hi hu
    simpa only [one_mul, add_zero] using ((Pair.Order.t P).pow d).mul hb0

theorem vanishing {d J : ℕ} (deg : d < J * n) (hx : (φ ^ n) x = p ^ d * x)
    (hi : ∀ i : Fin n, ι ((φ ^ i.val) x) / (P).t ^ J ∈ (P).O) :
    x = 0 := by
  by_contra hne
  have hj : ι (norm n x) / (P).t ^ (J * n) ∈ (P).O := by
    have := (P).O.prod_mem (t := Finset.univ) (fun i _ => hi i)
    rwa [Finset.prod_div_distrib, ← map_prod, Finset.prod_const, Finset.card_univ,
      Fintype.card_fin, ← pow_mul] at this
  have hd : ι (norm n x) / (P).t ^ d ∈ (P).O := by
    rw [← Nat.sub_add_cancel deg.le, pow_add, mul_comm, ← div_div] at hj
    have := (P).O.mul_mem hj ((P).O.pow_mem (P).t_mem (J*n - d))
    rwa [div_mul_cancel₀ _ (pow_ne_zero _ (P).t_ne)] at this
  have := ((norm_prop hne hx hd).2.div ((Pair.Order.t P).pow _)).nonneg hj
  omega

/-- Seed in slope `1/n`. -/
structure Seed (p : ℕ) [Fact p.Prime] (n : ℕ) (y : BCris p) : Prop where
  ne : y ≠ 0
  eig : (BCris.phi p ^ n) y = p * y
  int : ∀ i : ℕ, algebraMap _ _ ((BCris.phi p ^ i) y) ∈ (BdR.pair p).O
  zero : algebraMap _ _ y / (BdR.pair p).t ∈ (BdR.pair p).O

theorem seed_prop [NeZero n] (h : Seed p n x) :
    IsUnit x ∧ (P).Order (ι (norm n x)) 1 := by
  obtain _ | n := n
  · exact (NeZero.ne 0 rfl).elim
  have he : (φ ^ (n + 1)) x = p ^ 1 * x := by rw [pow_one]; exact h.eig
  have hi : ι (norm (n+1) x) / (P).t ^ 1 ∈ (P).O := by
    rw [norm_step, map_mul, pow_one, mul_div_assoc]
    refine (P).O.mul_mem ?_ h.zero
    rw [norm_eq, map_prod, map_prod]
    exact (P).O.prod_mem (fun i _ => by
      simpa only [pow_succ', AlgEquiv.mul_apply] using h.int (i.val+1))
  obtain ⟨hu, ho⟩ := norm_prop h.ne he hi
  rw [norm_step] at hu
  exact ⟨isUnit_of_mul_isUnit_right hu, ho⟩

def factor (p : ℕ) [Fact p.Prime] (d : ℤ) : BCris p :=
  algebraMap ℚ_[p] _ ((p : ℚ_[p]) ^ d)

omit [PeriodRingFacts] in
theorem factor_nat (d : ℕ) : factor p d = p ^ d := by
  simp only [factor, zpow_natCast, map_pow, map_natCast]

omit [PeriodRingFacts] in
theorem factor_unit (d : ℤ) : IsUnit (factor p d) :=
  IsUnit.map _ (zpow_ne_zero d (Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero)).isUnit

omit [PeriodRingFacts] in
theorem unit_pow {M : Type} [Monoid M] (f : M →* BdR p) (u : Mˣ) (d : ℤ) :
    f ↑(u ^ d) = f u ^ d := by
  rw [← Units.coe_map, map_zpow, Units.val_zpow_eq_zpow_val, Units.coe_map]

theorem slope [NeZero n] (h : Seed p n x) (d : ℤ) :
    ∃ y : BCris p, IsUnit y ∧ (φ ^ n) y = factor p d * y ∧
      (P).Order (ι (norm n y)) d := by
  obtain ⟨hu, ho⟩ := seed_prop h
  obtain ⟨u, rfl⟩ := hu
  refine ⟨↑(u ^ d), (u ^ d).isUnit, ?_, ?_⟩
  · apply BCris.injective p
    have hp : ι (factor p d) = (p : BdR p) ^ d := by
      rw [factor, ← IsScalarTower.algebraMap_apply, map_zpow₀, map_natCast]
    have e : ι ((φ ^ n) ↑(u ^ d)) = ι ((φ ^ n) ↑u) ^ d :=
      unit_pow ((ι).toMonoidHom.comp (φ ^ n).toAlgHom.toMonoidHom) u d
    have b : ι ↑(u ^ d) = ι ↑u ^ d := unit_pow (ι).toMonoidHom u d
    rw [e, h.eig, map_mul, map_natCast, mul_zpow, map_mul, hp, b]
  · have e : ι (norm n ↑(u ^ d)) = ι (norm n ↑u) ^ d :=
      unit_pow ((ι).toMonoidHom.comp (norm n)) u d
    rw [e]
    simpa only [one_mul] using ho.zpow d

theorem int_unram (a : periodUnram p) : ι (BCris.unram p a) ∈ (P).O := by
  rw [BCris.map_unram, IsScalarTower.algebraMap_apply _ (BdRPlus p)]
  exact ⟨_, rfl⟩

theorem order_unram {a : periodUnram p} (ha : a ≠ 0) :
    (P).Order (ι (BCris.unram p a)) 0 := by
  let f := (ι).comp (BCris.unram p).toRingHom
  refine .zero ((map_ne_zero f).mpr ha) (int_unram _) ?_
  change (f a)⁻¹ ∈ (P).O
  rw [← map_inv₀]
  exact int_unram _

variable [NeZero n]

/-- A standard frame in slope `d/n`. -/
structure Frame (d : ℤ) (F : Matrix (Fin n) (Fin n) (BCris p)) : Prop where
  unit : UnitMat F
  order : (P).Order (F.map (ι)).det d
  row : ∀ (i j : Fin n), (φ ^ i.val) (F 0 j) = F i j
  eig : ∀ j, (φ ^ n) (F 0 j) = factor p d * F 0 j

theorem frame (h : Seed p n x) (d : ℤ) :
    ∃ F : Matrix (Fin n) (Fin n) (BCris p), Frame d F := by
  obtain ⟨y, hu, he, ho⟩ := slope h d
  obtain ⟨a, ha, hn, hi⟩ := orbit p (Nat.pos_of_ne_zero (NeZero.ne n))
  let V := vandermonde (fun i : Fin n => a i.val)
  have hv : V.det ≠ 0 := det_vandermonde_ne_zero_iff.mpr hi
  let f := (BCris.unram p).toRingHom
  let F := diagonal (fun i : Fin n => (φ ^ i.val) y) * V.map f
  have hd : F.det = norm n y * f V.det := by
    unfold F
    rw [det_mul, det_diagonal, ← map_det_mat]
    rfl
  have entry (i j) : F i j = (φ ^ i.val) y * f (a i.val) ^ j.val := by
    simp only [F, V, diagonal_mul, map_apply, vandermonde_apply, map_pow]
  have it (k : ℕ) : (φ ^ k) (f (a 0)) = f (a k) := by
    induction k with
    | zero => rw [pow_zero, AlgEquiv.one_apply]
    | succ k ih =>
      rw [pow_succ', AlgEquiv.mul_apply, ih]
      exact ha k
  refine ⟨F, ?_, ?_, fun i j => ?_, fun j => ?_⟩
  · rw [UnitMat, hd]
    exact (hu.map _).mul (hv.isUnit.map _)
  · rw [← map_det_mat, hd, map_mul]
    have hh := ho.mul (order_unram hv)
    rw [add_zero] at hh
    exact hh
  · rw [entry, entry, Fin.val_zero, pow_zero, AlgEquiv.one_apply, map_mul, map_pow, it]
  · rw [entry, Fin.val_zero, pow_zero, AlgEquiv.one_apply, map_mul, map_pow, it, he, hn, mul_assoc]

/-- Read off cyclic sections in frame coordinates. -/
theorem Frame.section {d : ℤ} {F : Matrix (Fin n) (Fin n) (BCris p)}
    (h : Frame d F) (v : Fin n → BdR p) (hv : ∀ j, v j ∈ (P).A) :
    ∃ y : BCris p, (φ ^ n) y = factor p d * y ∧
      ∀ i : Fin n, ι ((φ ^ i.val) y) = (F.map (ι) *ᵥ v) i := by
  choose x hx hv using (fun j => BdR.mem_affine.mp (hv j))
  have hx' (k : ℕ) (j) : (φ ^ k) (x j) = x j := by
    induction k with
    | zero => rw [pow_zero, AlgEquiv.one_apply]
    | succ k ih => rw [pow_succ', AlgEquiv.mul_apply, ih, hx]
  refine ⟨∑ j, F 0 j * x j, ?_, fun i => ?_⟩
  · simp only [map_sum, map_mul, h.eig, hx', _root_.mul_assoc, Finset.mul_sum]
  · simp only [map_sum, map_mul, h.row, hx', hv, mulVec, dotProduct, map_apply]

end Standard
end OAI.ArithmeticGeometry.Langlands.PeriodRR
