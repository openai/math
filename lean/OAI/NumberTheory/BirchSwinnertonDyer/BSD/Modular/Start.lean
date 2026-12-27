module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Conj
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Local
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.CycloDefs
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Hodge.Cp
public import Mathlib.LinearAlgebra.Matrix.Trace

public import Mathlib.Topology.Instances.ZMod

/-!
# Modular residual datum

Conventions for the modularity development (`OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular`). Use covariant Galois
representations in chosen bases (columns), arithmetic Frobenius, trace
eigenvalues. At a prime `p : Nat.Primes` (usually 3 or 5) we work with
a fixed absolutely irreducible residual representation over the prime
field.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular

open Common

/-- Two-by-two matrix abbreviation. -/
abbrev Mat (R : Type*) := Matrix (Fin 2) (Fin 2) R

/-- Continuous two-by-two representation of `G` (`G` a monoid, usually group). -/
abbrev GRep (G : Type*) [Monoid G] [TopologicalSpace G] (R : Type*) [Semiring R]
    [TopologicalSpace R] := G →ₜ* Mat R

/-- The completion of the algebraic closure of ℚ_p (opaque version). -/
abbrev Cp (p : Nat.Primes) := Hodge.Cp p

variable (p : Nat.Primes)

scoped instance (q : ℕ) [Fact q.Prime] : Algebra ℤ_[q] (ZMod q) :=
  PadicInt.toZMod.toAlgebra

scoped instance : Algebra ℤ_[p] (Cp p) :=
  -- Match TiltExtra's restricted-scalars action, not the
  -- RingHom.toAlgebra one (SMul can differ definitionally).
  (inferInstance : Algebra (LocalInt ℚ_[p]) (Cp p))

scoped instance : IsScalarTower ℤ_[p] ℚ_[p] (Cp p) :=
  IsScalarTower.of_algebraMap_eq' rfl

theorem red_eq_zero {q : ℕ} [Fact q.Prime] (x : ℤ_[q]) :
    algebraMap ℤ_[q] (ZMod q) x = 0 ↔ ‖x‖ < 1 := by
  change PadicInt.toZMod x = 0 ↔ _
  rw [← RingHom.mem_ker, PadicInt.ker_toZMod, PadicInt.maximalIdeal_eq_span_p,
    Ideal.mem_span_singleton, PadicInt.norm_lt_one_iff_dvd]

open Topology in
scoped instance (q : ℕ) [Fact q.Prime] : ContinuousSMul ℤ_[q] (ZMod q) := by
  apply continuousSMul_of_algebraMap
  apply continuous_of_continuousAt_zero
  rw [ContinuousAt, map_zero]
  refine tendsto_nhds_of_eventually_eq ?_
  filter_upwards [continuous_norm.continuousAt (gt_mem_nhds
    (show ‖(0 : ℤ_[q])‖ < 1 by simp))] with x hx
  exact (red_eq_zero x).mpr hx

@[simp] theorem norm_zcp (x : ℤ_[p]) : ‖algebraMap ℤ_[p] (Cp p) x‖ = ‖x‖ :=
  norm_algebraMap' _ (x : ℚ_[p])

scoped instance : ContinuousSMul ℤ_[p] (Cp p) :=
  continuousSMul_of_algebraMap _ _
    (AddMonoidHomClass.isometry_of_norm _ (norm_zcp p)).continuous

/-- Matrix at complex conjugation after normalization. -/
def signMat (R : Type*) [Ring R] : Mat R := !![1,0; 0,-1]

@[simp] theorem signMat_map {R S : Type*} [Ring R] [Ring S] (f : R →+* S) :
    (signMat R).map f = signMat S := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [signMat]

namespace GRep

variable {G : Type*} [Monoid G] [TopologicalSpace G]
variable {R S : Type*} [CommRing R] [CommRing S] [TopologicalSpace R] [TopologicalSpace S]

/-- Trace character. -/
def tr (ρ : GRep G R) (g : G) : R := (ρ g).trace

@[simp] theorem tr_one (ρ : GRep G R) : ρ.tr 1 = 2 := by simp [tr]

theorem tr_mul_comm (ρ : GRep G R) (g h : G) : ρ.tr (g * h) = ρ.tr (h * g) := by
  simp only [tr, map_mul]
  exact Matrix.trace_mul_comm ..

@[fun_prop]
theorem continuous_tr [ContinuousAdd R] (ρ : GRep G R) : Continuous ρ.tr :=
  ρ.continuous.matrix_trace

/-- Change scalars by a continuous ring homomorphism. -/
def change (ρ : GRep G R) (f : R →+* S) (hf : Continuous f) : GRep G S where
  __ := f.mapMatrix.toMonoidHom.comp ρ.toMonoidHom
  continuous_toFun := ρ.continuous.matrix_map hf

theorem change_apply (ρ : GRep G R) (f : R →+* S) (hf : Continuous f) (g : G) :
    ρ.change f hf g = (ρ g).map f := rfl

@[simp] theorem change_tr (ρ : GRep G R) (f : R →+* S) (hf : Continuous f) (g : G) :
    (ρ.change f hf).tr g = f (ρ.tr g) := by
  simp [tr, change_apply, Matrix.trace_fin_two]

@[simp] theorem change_det (ρ : GRep G R) (f : R →+* S) (hf : Continuous f) (g : G) :
    (ρ.change f hf g).det = f (ρ g).det :=
  (f.map_det _).symm

/-- Determinant is the cyclotomic character on absolute Galois. -/
def Cyclo {K : Type*} [Field K] [Algebra ℤ_[p] R] (ρ : GRep (GalAbs K) R) : Prop :=
  ∀ g, (ρ g).det = algebraMap ℤ_[p] R (cyc K p g)

variable {p}

section extend
variable (S) [Algebra R S] [ContinuousSMul R S]

/-- Change scalars along the algebra map. -/
def extend (ρ : GRep G R) : GRep G S :=
  ρ.change (algebraMap R S) (continuous_algebraMap R S)

theorem extend_apply (ρ : GRep G R) (g : G) :
    ρ.extend S g = (ρ g).map (algebraMap R S) := rfl

@[simp] theorem extend_entry (ρ : GRep G R) (g : G) (i j : Fin 2) :
    ρ.extend S g i j = algebraMap R S (ρ g i j) := rfl

@[simp] theorem extend_tr (ρ : GRep G R) (g : G) :
    (ρ.extend S).tr g = algebraMap R S (ρ.tr g) := by simp [extend]

@[simp] theorem extend_det (ρ : GRep G R) (g : G) :
    (ρ.extend S g).det = algebraMap R S (ρ g).det := by simp [extend]

theorem Cyclo.extend {K : Type*} [Field K] [Algebra ℤ_[p] R] [Algebra ℤ_[p] S]
    [IsScalarTower ℤ_[p] R S] {ρ : GRep (GalAbs K) R} (h : ρ.Cyclo p) :
    (ρ.extend S).Cyclo p := fun g => by
  rw [extend_det, h, ← IsScalarTower.algebraMap_apply]

end extend
end GRep

/-- Basic modular residual datum. Complex conjugation normalized to be diagonal.
Here `big` detects absolute irreducibility even after restricting to the
kernel of the residual cyclotomic character. -/
structure Start where
  small : p.val = 3 ∨ p.val = 5
  r : GRep Gℚ (ZMod p)
  cyclo : r.Cyclo p
  conj : r qbarConj = signMat _
  big : ∃ x y, (r x).det = 1 ∧ (r y).det = 1 ∧ (r x * r y - r y * r x).det ≠ 0

namespace Start

variable {p} (X : Start p)

/-- Traces at Frobenius, lifted to integers, for Hecke localization. -/
def eigen (q : Nat.Primes) : ℤ := (X.r.tr (Frob q)).val

@[simp] theorem cast_eigen (q : Nat.Primes) :
    (X.eigen q : ZMod p) = X.r.tr (Frob q) := by simp [eigen]

include X

theorem two_lt : 2 < p.val := by rcases X.small with h|h <;> simp [h]

theorem odd : Odd p.val := by rcases X.small with h|h <;> rw [h] <;> decide

theorem two_ne : (2 : ZMod p) ≠ 0 := by
  rw [← Nat.cast_ofNat, Ne, CharP.cast_eq_zero_iff _ p]
  exact Nat.not_dvd_of_pos_of_lt (by decide) X.two_lt

theorem two_unit : IsUnit (2 : ℤ_[p]) := by
  rw [PadicInt.isUnit_iff]
  refine le_antisymm (PadicInt.norm_le_one _) (not_lt.mp ?_)
  rw [← red_eq_zero, map_ofNat]
  exact X.two_ne

theorem upper : ∃ g, X.r g 0 1 ≠ 0 := by
  by_contra! h
  obtain ⟨x,y,_,_,he⟩ := X.big
  apply he
  simp [Matrix.det_fin_two, Matrix.mul_apply, Fin.sum_univ_two, h, mul_comm]

theorem lower : ∃ g, X.r g 1 0 ≠ 0 := by
  by_contra! h
  obtain ⟨x,y,_,_,he⟩ := X.big
  apply he
  simp [Matrix.det_fin_two, Matrix.mul_apply, Fin.sum_univ_two, h, mul_comm]

end Start

variable {p}

/-- Correspondence between C_p and F_p elements by reduction.
Of course, not every element of C_p has reduction in F_p. -/
def Reduces (x : Cp p) (a : ZMod p) : Prop := ‖x - a.val‖ < 1

namespace Reduces

open IsUltrametricDist

variable {x y : Cp p} {a b : ZMod p}

theorem norm_lt (h : Reduces x a) : ‖x - a.val‖ < 1 := h

theorem norm_le (h : Reduces x a) : ‖x‖ ≤ 1 := by
  rw [← sub_add_cancel x ↑a.val]
  exact (norm_add_le_max ..).trans (max_le h.norm_lt.le (norm_natCast_le_one ..))

theorem close (h : Reduces x a) (hy : ‖y - x‖ < 1) : Reduces y a := by
  rw [Reduces, ← sub_add_sub_cancel y x]
  exact (norm_add_le_max ..).trans_lt (max_lt hy h.norm_lt)

@[simp] theorem zcp_iff (u : ℤ_[p]) :
    Reduces (algebraMap ℤ_[p] (Cp p) u) a ↔ algebraMap ℤ_[p] (ZMod p) u = a := by
  rw [Reduces, ← map_natCast (algebraMap ℤ_[p] (Cp p)), ← map_sub, norm_zcp,
    ← red_eq_zero, map_sub, map_natCast, ZMod.natCast_zmod_val, sub_eq_zero]

theorem zcp (u : ℤ_[p]) :
    Reduces (algebraMap ℤ_[p] (Cp p) u) (algebraMap ℤ_[p] (ZMod p) u) := by simp

theorem unique (h : Reduces x a) (h' : Reduces x b) : a = b := by
  have h'' : Reduces (algebraMap ℤ_[p] (Cp p) a.val) b :=
    h'.close (by rw [map_natCast, norm_sub_rev]; exact h.norm_lt)
  simpa using h''

theorem eq_iff (h : Reduces x a) (h' : Reduces y b) : a = b ↔ ‖x - y‖ < 1 := by
  refine ⟨?_, fun e => h.unique (h'.close e)⟩
  rintro rfl
  rw [← sub_add_sub_cancel x ↑a.val]
  refine (norm_add_le_max ..).trans_lt (max_lt h.norm_lt ?_)
  rw [norm_sub_rev]
  exact h'.norm_lt

theorem intCast (n : ℤ) : Reduces (n : Cp p) n := by simpa using zcp (n : ℤ_[p])
theorem natCast (n : ℕ) : Reduces (n : Cp p) n := by simpa using zcp (n : ℤ_[p])
theorem zero : Reduces (0 : Cp p) 0 := by simpa using zcp (0 : ℤ_[p])
theorem one : Reduces (1 : Cp p) 1 := by simpa using zcp (1 : ℤ_[p])

theorem norm_eq_one (h : Reduces x a) (ha : a ≠ 0) : ‖x‖ = 1 := by
  simpa using le_antisymm h.norm_le (not_lt.mp (by simpa using (h.eq_iff zero).not.mp ha))

theorem ne_zero (h : Reduces x a) (ha : a ≠ 0) : x ≠ 0 :=
  norm_ne_zero_iff.mp ((h.norm_eq_one ha).symm ▸ one_ne_zero)

theorem add (h : Reduces x a) (h' : Reduces y b) : Reduces (x + y) (a + b) := by
  have h'' : Reduces ((a.val : Cp p) + (b.val : Cp p)) (a + b) := by
    simpa only [map_add, map_natCast, ZMod.natCast_zmod_val] using
      zcp ((a.val : ℤ_[p]) + (b.val : ℤ_[p]))
  apply h''.close
  rw [add_sub_add_comm]
  exact (norm_add_le_max ..).trans_lt (max_lt h.norm_lt h'.norm_lt)

theorem mul (h : Reduces x a) (h' : Reduces y b) : Reduces (x * y) (a * b) := by
  have h'' : Reduces ((a.val : Cp p) * (b.val : Cp p)) (a * b) := by
    simpa only [map_mul, map_natCast, ZMod.natCast_zmod_val] using
      zcp ((a.val : ℤ_[p]) * (b.val : ℤ_[p]))
  apply h''.close
  rw [← sub_add_sub_cancel _ (x * b.val), ← mul_sub, ← sub_mul]
  refine (norm_add_le_max ..).trans_lt (max_lt ?_ ?_) <;> rw [norm_mul]
  · exact (mul_le_of_le_one_left (norm_nonneg _) h.norm_le).trans_lt h'.norm_lt
  · exact (mul_le_of_le_one_right (norm_nonneg _) (norm_natCast_le_one ..)).trans_lt h.norm_lt

theorem neg (h : Reduces x a) : Reduces (-x) (-a) := by simpa using (intCast (-1)).mul h

theorem sub (h : Reduces x a) (h' : Reduces y b) : Reduces (x - y) (a - b) := by
  simpa only [sub_eq_add_neg] using h.add h'.neg

theorem inv (h : Reduces x a) (ha : a ≠ 0) : Reduces x⁻¹ a⁻¹ := by
  have e : Reduces ((a⁻¹).val : Cp p) a⁻¹ := by
    simpa only [ZMod.natCast_zmod_val] using natCast (p := p) a⁻¹.val
  rw [Reduces, ← mul_one ‖_‖, ← h.norm_eq_one ha, ← norm_mul,
    sub_mul, inv_mul_cancel₀ (h.ne_zero ha), h.norm_eq_one ha]
  exact (one.eq_iff (e.mul h)).mp (inv_mul_cancel₀ ha).symm

theorem div (h : Reduces x a) (h' : Reduces y b) (hb : b ≠ 0) :
    Reduces (x/y) (a/b) := by
  rw [div_eq_mul_inv, div_eq_mul_inv]
  exact h.mul (h'.inv hb)

end Reduces

namespace Start

variable (X : Start p)

/-- Normalized lift to C_p. No conditions on ramification included here. -/
structure Lift (ρ : GRep Gℚ (Cp p)) : Prop where
  cyclo : ρ.Cyclo p
  conj : ρ qbarConj = signMat _
  red (g) (i j : Fin 2) : Reduces (ρ g i j) (X.r g i j)

/-- Normalized lift to the ground ring. -/
structure Restore (ρ : GRep Gℚ ℤ_[p]) : Prop where
  cyclo : ρ.Cyclo p
  conj : ρ qbarConj = signMat _
  red : ρ.extend (ZMod p) = X.r

variable {X}

theorem Lift.red_tr {ρ : GRep Gℚ (Cp p)} (h : X.Lift ρ) (g : Gℚ) :
    Reduces (ρ.tr g) (X.r.tr g) := by
  simp only [GRep.tr, Matrix.trace_fin_two]
  exact (h.red ..).add (h.red ..)

theorem Restore.lift {ρ : GRep Gℚ ℤ_[p]} (h : X.Restore ρ) :
    X.Lift (ρ.extend (Cp p)) where
  cyclo := h.cyclo.extend _
  conj := by rw [GRep.extend_apply, h.conj, signMat_map]
  red g i j := by rw [← h.red]; exact Reduces.zcp (ρ g i j)

end Start

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular
