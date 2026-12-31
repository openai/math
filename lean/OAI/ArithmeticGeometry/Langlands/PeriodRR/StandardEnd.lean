module

public import OAI.ArithmeticGeometry.Langlands.PeriodRR.Standard
public import Mathlib.Algebra.Ring.Fin

/-!
# Standard-frame endomorphisms

Galois action and classical generating operators (shift and
simple-spectrum diagonal) in standard frames.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.ArithmeticGeometry.Langlands.PeriodRR

open Matrix

variable {K : Type} [Field K]

namespace Generate

section Diag

variable {I : Type} [Fintype I] [DecidableEq I]
variable (R : Subalgebra K (Matrix I I K))

private theorem separate (a : I → K) (hi : Function.Injective a)
    (ha : diagonal a ∈ R) (i : I) (s : Finset I) (hs : i ∉ s) :
    ∃ b : I → K, diagonal b ∈ R ∧ b i = 1 ∧ ∀ j ∈ s, b j = 0 := by
  induction s using Finset.induction_on with
  | empty =>
    exact ⟨1, by simp, rfl, by simp⟩
  | @insert j s hj ih =>
    simp only [Finset.mem_insert, not_or] at hs
    obtain ⟨b, hb, hbi, hbj⟩ := ih hs.2
    have hm := R.smul_mem R.one_mem (a j)
    rw [← diagonal_one, ← diagonal_smul] at hm
    have hm := R.smul_mem (R.mul_mem (R.sub_mem ha hm) hb) (a i - a j)⁻¹
    rw [diagonal_sub, diagonal_mul_diagonal, ← diagonal_smul] at hm
    refine ⟨_, hm, ?_, ?_⟩
    · simpa [hbi] using inv_mul_cancel₀ (sub_ne_zero.mpr (hi.ne hs.1))
    · intro k hk
      rcases Finset.mem_insert.mp hk with rfl | hk
      · simp
      · simp [hbj _ hk]

theorem diagonal_units (a : I → K) (hi : Function.Injective a)
    (ha : diagonal a ∈ R) (i : I) :
    single i i 1 ∈ R := by
  obtain ⟨b, hb, hbi, hbj⟩ :=
    separate R a hi ha i (Finset.univ.erase i) (Finset.notMem_erase _ _)
  convert hb using 1
  ext j k
  by_cases h : j = i
  · subst j
    simp [single, diagonal_apply, hbi]
  · simp [single, Ne.symm h, diagonal_apply, hbj j (by simpa using h)]


end Diag

variable {n : ℕ} [NeZero n]

open scoped Fin.CommRing

theorem all (R : Subalgebra K (Matrix (Fin n) (Fin n) K))
    (a : Fin n → K) (hi : Function.Injective a) (ha : diagonal a ∈ R)
    (C : Matrix (Fin n) (Fin n) K) (hc : ∀ i, C i (i+1) ≠ 0) (hC : C ∈ R)
    (X : Matrix (Fin n) (Fin n) K) : X ∈ R := by
  rw [matrix_eq_sum_single X]
  refine R.sum_mem (fun i _ => R.sum_mem fun j _ => ?_)
  have hd := diagonal_units R a hi ha
  have hm (k : ℕ) : single i (i+k) 1 ∈ R := by
    induction k with
    | zero => rw [Nat.cast_zero, add_zero]; exact hd i
    | succ k ih =>
      have := R.mul_mem (R.mul_mem ih hC) (hd (i+k+1))
      have := R.smul_mem this (C (i+k) (i+k+1))⁻¹
      rw [Nat.cast_succ, ← add_assoc]
      rwa [single_mul_mul_single, one_mul, mul_one, smul_single, smul_eq_mul,
        inv_mul_cancel₀ (hc _)] at this
  have := R.smul_mem (hm (j-i).val) (X i j)
  rwa [Fin.cast_val_eq_self, add_sub_cancel, smul_single, smul_eq_mul, mul_one] at this

end Generate

def UnitMat.conj {n : Type} [Fintype n] [DecidableEq n]
    {M : Matrix n n K} (h : UnitMat M) :
    Matrix n n K →ₐ[K] Matrix n n K where
  toFun D := M⁻¹ * D * M
  map_zero' := by rw [mul_zero, zero_mul]
  map_add' X Y := by rw [mul_add, add_mul]
  map_one' := by rw [mul_one, h.inv_mul]
  map_mul' X Y := by simp only [Matrix.mul_assoc, h.mul_inv_left]
  commutes' a := by rw [Matrix.mul_assoc, Algebra.commutes, h.inv_mul_left]

namespace Standard

open NumberTheory.Langlands

open Matrix
open scoped BigOperators

variable [PeriodRings] {p : ℕ} [Fact p.Prime] {n : ℕ}

local notation "φ" => BCris.phi p
local notation "P" => BdR.pair p
local notation "ι" => algebraMap (BCris p) (BdR p)

local notation "Φ" => AlgHom.toRingHom (AlgEquiv.toAlgHom φ)

variable [NeZero n]

omit [PeriodRings] in
theorem step_val (i : Fin n) :
    (i + 1).val = if i.val + 1 = n then 0 else i.val + 1 := by
  obtain _ | n := n
  · exact i.elim0
  rw [Fin.val_add_one]
  have : i = Fin.last n ↔ i.val + 1 = n + 1 := by simp [Fin.ext_iff]
  simp only [this]

def weight (p : ℕ) [Fact p.Prime] (d : ℤ) (i : Fin n) : ℚ_[p] :=
  if i.val + 1 = n then (p : ℚ_[p]) ^ d else 1

def shift (p : ℕ) [Fact p.Prime] (d : ℤ) : Matrix (Fin n) (Fin n) (BCris p) :=
  Matrix.of fun i j => if j = i + 1 then algebraMap _ _ (weight p d i) else 0

variable {d : ℤ}

theorem shift_fixed (σ : BCris p →+* BCris p)
    (h : ∀ x : ℚ_[p], σ (algebraMap _ _ x) = algebraMap _ _ x) :
    (shift p d (n := n)).map σ = shift p d := by
  ext i j
  simp only [map_apply, shift, of_apply]
  split
  · exact h _
  · exact map_zero _

variable [PeriodRingFacts] {F : Matrix (Fin n) (Fin n) (BCris p)}

theorem Frame.step (h : Frame d F) : F.map (Φ) = shift p d * F := by
  ext i j
  simp [Matrix.mul_apply, shift]
  rw [← h.row i j, ← AlgEquiv.mul_apply, ← pow_succ', ← h.row (i + 1) j,
    step_val, weight]
  split
  · rename_i hi
    rw [hi, h.eig, pow_zero, AlgEquiv.one_apply]
    rfl
  · rw [map_one, one_mul]

theorem Frame.change (h : Frame d F) (X : Matrix (Fin n) (Fin n) (BCris p))
    (hx : X.map (Φ) = shift p d * X) :
    Lives (P).A ((F.map (ι))⁻¹ * X.map (ι)) := by
  have hm : (F⁻¹ * X).map (Φ) = F⁻¹ * X := by
    apply (h.unit.map (Φ)).cancel
    rw [← Matrix.map_mul, h.unit.mul_inv_left, hx, h.step,
      Matrix.mul_assoc, h.unit.mul_inv_left]
  rw [← h.unit.map_inv, ← Matrix.map_mul]
  exact fun i j => BdR.map_mem_affine.mpr (congrFun (congrFun hm i) j)

/-- The Galois cocycle on the standard factor lives in the affine ring. -/
theorem Frame.action (h : Frame d F) (g : Gp p) :
    Lives (P).A ((F.map (ι))⁻¹ *
      (F.map (ι)).map (MulSemiringAction.toRingHom _ _ g)) := by
  let σ := MulSemiringAction.toRingHom _ (BCris p) g
  have : (F.map (ι)).map (MulSemiringAction.toRingHom _ _ g) =
      (F.map σ).map (ι) := Matrix.ext fun i j => BdR.smul_cris g (F i j)
  rw [this]
  apply h.change
  have : (F.map σ).map (Φ) = (F.map (Φ)).map σ :=
    Matrix.ext fun i j => (BCris.smul_phi g (F i j)).symm
  rw [this, h.step, Matrix.map_mul, shift_fixed _ (smul_algebraMap g)]

theorem shift_int : Lives (P).O ((shift p d (n := n)).map (ι)) := by
  intro i j
  rw [map_apply, shift, of_apply]
  split
  · rw [← IsScalarTower.algebraMap_apply, IsScalarTower.algebraMap_apply _ (BdRPlus p)]
    exact ⟨_, rfl⟩
  · rw [map_zero]
    exact (P).O.zero_mem

omit [PeriodRingFacts] in
theorem shift_step (i : Fin n) :
    (shift p d).map (ι) i (i+1) ≠ 0 := by
  rw [map_apply, shift, of_apply, ite_eq_left rfl, ← IsScalarTower.algebraMap_apply]
  apply (map_ne_zero _).mpr
  unfold weight
  split
  · exact zpow_ne_zero _ (Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero)
  · exact one_ne_zero

theorem diagonal_exists :
    ∃ b : Fin n → BCris p, Function.Injective (fun i => ι (b i)) ∧
      Lives (P).O ((diagonal b).map (ι)) ∧
      (diagonal b).map (Φ) * shift p d = shift p d * diagonal b := by
  obtain ⟨a, ha, hn, hi⟩ := orbit p (Nat.pos_of_ne_zero (NeZero.ne n))
  let b (i : Fin n) := BCris.unram p (a i.val)
  refine ⟨b, fun i j e => hi ((BCris.unram p).injective (BCris.injective p e)), ?_, ?_⟩
  · intro i j
    rw [map_apply, diagonal_apply]
    split
    · exact int_unram _
    · rw [map_zero]
      exact (P).O.zero_mem
  · have he (i : Fin n) : φ (b i) = b (i + 1) := by
      unfold b
      rw [ha, step_val]
      split
      · rename_i h
        rw [h, hn]
      · rfl
    rw [diagonal_map (map_zero _)]
    ext i j
    rw [diagonal_mul, mul_diagonal]
    by_cases h : j = i + 1
    · subst j
      change φ (b i) * _ = _
      rw [he, mul_comm]
    · rw [shift, of_apply, ite_eq_right h, mul_zero, zero_mul]

/-- Endomorphisms in the affine ring that also preserve the standard-frame
lattice generate all matrices as an algebra over the local field. -/
theorem Frame.generate (h : Frame d F)
    (R : Subalgebra (BdR p) (Matrix (Fin n) (Fin n) (BdR p)))
    (hr : ∀ X, Lives (P).A X →
      Lives (P).O (F.map (ι) * X * (F.map (ι))⁻¹) → X ∈ R)
    (X) : X ∈ R := by
  have u := h.unit.map (ι)
  let S := R.comap u.conj
  have mem (D : Matrix (Fin n) (Fin n) (BCris p)) (hi : Lives (P).O (D.map (ι)))
      (he : D.map (Φ) * shift p d = shift p d * D) : D.map (ι) ∈ S := by
    change (F.map (ι))⁻¹ * D.map (ι) * F.map (ι) ∈ R
    apply hr
    · rw [Matrix.mul_assoc, ← Matrix.map_mul]
      exact h.change _ (by rw [Matrix.map_mul, h.step, ← Matrix.mul_assoc, he, Matrix.mul_assoc])
    · rwa [← Matrix.mul_assoc, u.mul_inv_right, u.mul_inv_left]
  obtain ⟨b, hin, hi, he⟩ := diagonal_exists (p := p) (n := n) (d := d)
  have hb := mem _ hi he
  rw [diagonal_map (map_zero _)] at hb
  let F' := F.map (ι)
  have := Generate.all S _ hin hb _ shift_step
    (mem _ shift_int (by rw [shift_fixed _ ((φ).commutes)]))
    (F' * X * F'⁻¹)
  change F'⁻¹ * (F' * X * F'⁻¹) * F' ∈ R at this
  rwa [Matrix.mul_assoc, u.inv_mul_right, u.inv_mul_left] at this

end Standard
end OAI.ArithmeticGeometry.Langlands.PeriodRR
