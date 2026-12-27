module

public import Mathlib.NumberTheory.Padics.PadicIntegers
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Primes
public import Mathlib.NumberTheory.Padics.RingHoms
public import Mathlib.Data.Matrix.Basic
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.RingTheory.Localization.BaseChange
import Mathlib.RingTheory.TensorProduct.Basic

/-!
# Bounded tower operator rings

Abstract API for P4–5: the ring over `ℚ_[p]` of bounded tower operators
(those with one denominator over all depths). Constructed as `FDiagram.tower`
as the rationalization of the inverse limit of finite-depth rings.
-/

namespace OAI.NumberTheory.BirchSwinnertonDyer

@[expose] public section
noncomputable section

namespace BSD.P3

universe u

/-- Finite-depth diagram. -/
structure FDiagram (p : Nat.Primes) where
  R (k : ℕ) : Type u
  [ring : ∀ k, Ring (R k)]
  red {m n : ℕ} (h : m ≤ n) : R n →+* R m
  red_refl {m} (x : R m) : red le_rfl x = x
  red_red {m n k} (h : m ≤ n) (h' : n ≤ k) (x : R k) :
    red h (red h' x) = red (h.trans h') x
  kill {k} (x : R k) : (p.val ^ k) • x = 0
  cancel {m n} (x : R (m + n)) :
    (p.val ^ m) • x = 0 → red (Nat.le_add_left n m) x = 0
  divide {m n} (x : R (m + n)) :
    red (Nat.le_add_right m n) x = 0 →
    ∃ y : R n, (p.val ^ m) • y = red (Nat.le_add_left n m) x

attribute [instance] FDiagram.ring

variable {p : Nat.Primes}

/-- Compatibility of finite levels. -/
def FDiagram.Compatible (d : FDiagram p) (x : ∀ k, d.R k) : Prop :=
  ∀ ⦃m n⦄ (h : m ≤ n), d.red h (x n) = x m


/-- Bounded tower operator package. -/
structure FTower (d : FDiagram.{u} p) where
  /-- Bounded operators. -/
  F : Type u
  [ring : Ring F]
  [alg : Algebra ℚ_[p] F]
  [rat : Algebra ℚ F]
  /-- Integral operators. -/
  fi : Subring F
  scalar_mem (x : ℤ_[p]) : algebraMap ℚ_[p] F x ∈ fi
  clear (x : F) : ∃ k : ℕ, (p.val ^ k) • x ∈ fi
  red (k : ℕ) : fi →+* d.R k
  red_red {m n} (h : m ≤ n) (x : fi) : d.red h (red n x) = red m x
  red_ext {x y} : (∀ k, red k x = red k y) → x = y
  exists_lift {x} : d.Compatible x → ∃ f, ∀ k, red k f = x k

attribute [instance] FTower.ring FTower.alg FTower.rat

namespace FTower

variable {d : FDiagram p} (T : FTower d)

/-- Integral operators. -/
abbrev Fi := ↥T.fi

/-- Integral scalars. -/
def scalar : ℤ_[p] →+* T.Fi :=
  ((algebraMap ℚ_[p] T.F).comp (algebraMap ℤ_[p] ℚ_[p])).codRestrict T.fi T.scalar_mem

@[simp] theorem scalar_val (x : ℤ_[p]) :
    (T.scalar x : T.F) = algebraMap ℚ_[p] T.F x := rfl

/-- Lift compatible reductions. -/
def lift (x : ∀ k, d.R k) (hx : d.Compatible x) : T.Fi := (T.exists_lift hx).choose

@[simp] theorem red_lift (x : ∀ k, d.R k) (hx : d.Compatible x) (k) :
    T.red k (T.lift x hx) = x k := (T.exists_lift hx).choose_spec k


/-- Assemble a compatible family of ring homomorphisms. -/
def liftHom {A : Type*} [Ring A] (f : ∀ k, A →+* d.R k)
    (hf : ∀ a, d.Compatible (fun k ↦ f k a)) : A →+* T.Fi where
  toFun a := T.lift _ (hf a)
  map_one' := T.red_ext fun _ ↦ by simp
  map_zero' := T.red_ext fun _ ↦ by simp
  map_mul' _ _ := T.red_ext fun _ ↦ by simp
  map_add' _ _ := T.red_ext fun _ ↦ by simp

@[simp] theorem red_liftHom {A : Type*} [Ring A] (f : ∀ k, A →+* d.R k)
    (hf : ∀ a, d.Compatible (fun k ↦ f k a)) (a) (k) :
    T.red k (T.liftHom f hf a) = f k a := T.red_lift _ (hf a) _

theorem red_zero_iff (x : T.Fi) (m) :
    T.red m x = 0 ↔ ∃ y, (p.val ^ m) • y = x := by
  constructor
  · intro h
    have hh (n) : ∃ y : d.R n, (p.val ^ m) • y = T.red n x := by
      simpa only [T.red_red] using d.divide (m := m) (n := n)
        (T.red _ x) (by rwa [T.red_red])
    choose y hy using hh
    -- The chosen quotients are compatible after trimming m levels.
    let z (n) := d.red (Nat.le_add_left n m) (y _)
    have hz : d.Compatible z := by
      intro n k h
      have h' := Nat.add_le_add_left h m
      have e : d.red (Nat.le_add_left n m) (d.red h' (y _) - y _) = 0 := by
        apply d.cancel
        rw [smul_sub, ← map_nsmul, hy, hy, T.red_red, sub_self]

      simpa only [z, map_sub, sub_eq_zero, d.red_red] using e
    refine ⟨T.lift _ hz, T.red_ext fun n ↦ ?_⟩
    rw [map_nsmul, T.red_lift]
    dsimp only [z]
    rw [← map_nsmul, hy, T.red_red]
  · rintro ⟨y, rfl⟩
    rw [map_nsmul, d.kill]

/-- Kernel of reduction via rational division. -/
theorem red_zero_iff' (x : T.Fi) (m) :
    T.red m x = 0 ↔ ((p.val ^ m : ℕ) : ℚ)⁻¹ • (x : T.F) ∈ T.fi := by
  rw [T.red_zero_iff]
  have hp : ((p.val ^ m : ℕ) : ℚ) ≠ 0 := by exact_mod_cast pow_ne_zero m p.prop.ne_zero
  constructor
  · rintro ⟨y, rfl⟩
    change _ • ((p.val ^ m) • (y : T.F)) ∈ _
    rw [← Nat.cast_smul_eq_nsmul ℚ, inv_smul_smul₀ hp]
    exact y.property
  · intro h
    refine ⟨⟨_, h⟩, Subtype.ext ?_⟩
    change (p.val ^ m) • (_ • (x : T.F)) = _
    rw [← Nat.cast_smul_eq_nsmul ℚ]
    exact smul_inv_smul₀ hp _


theorem scalar_mem_of_norm_le {x : ℚ_[p]} (hx : ‖x‖ ≤ 1) :
    algebraMap ℚ_[p] T.F x ∈ T.fi :=
  T.scalar_mem ⟨x, hx⟩

theorem inv_nat_mem (n : ℕ) (hn : ¬ p.val ∣ n) :
    (n : ℚ)⁻¹ • (1 : T.F) ∈ T.fi := by
  rw [Algebra.smul_def, mul_one, IsScalarTower.algebraMap_apply ℚ ℚ_[p], map_inv₀, map_natCast]
  apply T.scalar_mem_of_norm_le
  have h : ‖(n : ℚ_[p])‖ = 1 := by
    rw [← PadicInt.coe_natCast]
    exact PadicInt.norm_natCast_eq_one_iff.mpr (p.prop.coprime_iff_not_dvd.mpr hn)
  simp [h]

/-- Any denominator can be replaced by a `p`-power, uniformly. -/
theorem replace_denom (n : ℕ) (hn : 0 < n) :
    ∃ k : ℕ, ∀ x, n • x ∈ T.fi → (p.val ^ k) • x ∈ T.fi := by
  obtain ⟨y, k, hk⟩ : ∃ y : ℤ_[p], ∃ k : ℕ, y * n = p.val ^ k := by
    have h : (n : ℤ_[p]) ≠ 0 := by exact_mod_cast hn.ne'
    exact ⟨↑(PadicInt.unitCoeff h)⁻¹, _, by
      conv_lhs => rhs; rw [PadicInt.unitCoeff_spec h]
      exact Units.inv_mul_cancel_left _ _⟩
  refine ⟨k, fun x hx ↦ ?_⟩
  let f := T.fi.subtype.comp T.scalar
  have hk' := congrArg f hk
  rw [map_mul, map_pow, map_natCast, map_natCast] at hk'

  rw [nsmul_eq_mul, Nat.cast_pow, ← hk', mul_assoc, ← nsmul_eq_mul]
  exact T.fi.mul_mem (T.scalar y).property hx

end FTower
end BSD.P3



namespace BSD.P3.FTower

variable {p : Nat.Primes} {d : FDiagram p} (T : FTower d)

/-- Explicit finite scalar. -/
theorem red_scalar (x : ℤ_[p]) (k) :
    T.red k (T.scalar x) = (PadicInt.toZModPow k x).val := by
  let n := (PadicInt.toZModPow k x).val
  have h : x - n ∈ RingHom.ker (PadicInt.toZModPow k) := by
    rw [RingHom.mem_ker, map_sub, map_natCast, sub_eq_zero]
    exact (ZMod.natCast_zmod_val _).symm
  rw [PadicInt.ker_toZModPow, Ideal.mem_span_singleton] at h
  obtain ⟨y, hy⟩ := h
  have e := congrArg ((T.red k).comp T.scalar) hy
  rw [map_sub, map_natCast, map_mul, map_pow, map_natCast, ← Nat.cast_pow, ← nsmul_eq_mul,
    d.kill, sub_eq_zero] at e
  exact e


variable (s t : ∀ k, Subring (d.R k))

/-- Integral supported tower. -/
def intSupport : Subring T.Fi where
  carrier := { x | ∀ k, T.red k x ∈ s k }
  one_mem' _ := by simp
  zero_mem' _ := by simp
  add_mem' hx hy k := by rw [map_add]; exact (s k).add_mem (hx k) (hy k)
  mul_mem' hx hy k := by rw [map_mul]; exact (s k).mul_mem (hx k) (hy k)
  neg_mem' hx k := by rw [map_neg]; exact (s k).neg_mem (hx k)

theorem mem_intSupport (x) : x ∈ T.intSupport s ↔ ∀ k, T.red k x ∈ s k := Iff.rfl

theorem scalar_intSupport (x : ℤ_[p]) : T.scalar x ∈ T.intSupport s :=
  fun k ↦ by rw [T.red_scalar]; exact natCast_mem _ _

/-- Supported with denominator bound. -/
def Supported (k : ℕ) (x : T.F) : Prop :=
  ∃ y ∈ T.intSupport s, (p.val ^ k) • x = (y : T.F)

theorem supported_mk {k : ℕ} {x : T.F} (h : (p.val ^ k) • x ∈ T.fi) :
    T.Supported s k x ↔ (⟨_, h⟩ : T.Fi) ∈ T.intSupport s :=
  ⟨fun ⟨_, hy, e⟩ ↦ (Subtype.ext e : (⟨_, h⟩ : T.Fi) = _) ▸ hy, fun hx ↦ ⟨_, hx, rfl⟩⟩


namespace Supported
variable {T s} {k l : ℕ} {x y : T.F}

theorem mono (hx : T.Supported s k x) (hk : k ≤ l) : T.Supported s l x := by
  obtain ⟨y, hy, e⟩ := hx
  rw [← Nat.sub_add_cancel hk]
  exact ⟨_, (T.intSupport s).nsmul_mem hy (p.val ^ (l - k)), by rw [pow_add, mul_smul, e]; rfl⟩

theorem add (hx : T.Supported s k x) (hy : T.Supported s k y) :
    T.Supported s k (x + y) :=
  let ⟨_, hx, ex⟩ := hx
  let ⟨_, hy, ey⟩ := hy
  ⟨_, (T.intSupport s).add_mem hx hy, by rw [smul_add, ex, ey]; rfl⟩

theorem mul (hx : T.Supported s k x) (hy : T.Supported s l y) :
    T.Supported s (k + l) (x * y) :=
  let ⟨_, hx, ex⟩ := hx
  let ⟨_, hy, ey⟩ := hy
  ⟨_, (T.intSupport s).mul_mem hx hy, by
    rw [pow_add, mul_smul, ← mul_smul_comm, ← smul_mul_assoc, ex, ey]; rfl⟩

end Supported


theorem exists_integral_mul (x : ℚ_[p]) :
    ∃ k : ℕ, ∃ y : ℤ_[p], (p.val ^ k) • x = (y : ℚ_[p]) := by
  have h : 0 < (‖x‖ + 1)⁻¹ := by positivity
  obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one h (Padic.norm_p_lt_one (p := p))
  refine ⟨k, ⟨_, ?_⟩, rfl⟩
  rw [nsmul_eq_mul, Nat.cast_pow, norm_mul, norm_pow]
  exact (mul_le_mul hk.le (le_add_of_nonneg_right zero_le_one) (norm_nonneg _) h.le).trans
    (inv_mul_cancel₀ (by positivity)).le

theorem supported_algebraMap (x : ℚ_[p]) :
    ∃ k, T.Supported s k (algebraMap ℚ_[p] T.F x) := by
  obtain ⟨k, y, e⟩ := exists_integral_mul x
  exact ⟨k, _, T.scalar_intSupport s y, by rw [← map_nsmul, e, T.scalar_val]⟩

/-- Rational supported tower subalgebra. -/
def support : Subalgebra ℚ_[p] T.F where
  carrier := { x | ∃ k, T.Supported s k x }
  algebraMap_mem' := T.supported_algebraMap s
  add_mem' := fun ⟨_, hx⟩ ⟨_, hy⟩ ↦
    ⟨_, (hx.mono (le_max_left _ _)).add (hy.mono (le_max_right _ _))⟩
  mul_mem' := fun ⟨_, hx⟩ ⟨_, hy⟩ ↦ ⟨_, hx.mul hy⟩

theorem mem_support (x) : x ∈ T.support s ↔ ∃ k, T.Supported s k x := Iff.rfl


variable {s t}

theorem intSupport_mono (h : s ≤ t) : T.intSupport s ≤ T.intSupport t :=
  fun _ hx k ↦ h k (hx k)

theorem support_mono (h : s ≤ t) : T.support s ≤ T.support t :=
  fun _ ⟨_, _, hx, e⟩ ↦ ⟨_, _, T.intSupport_mono h hx, e⟩

theorem mem_support_of_int {x : T.Fi} (h : x ∈ T.intSupport s) :
    (x : T.F) ∈ T.support s :=
  ⟨0, x, h, by simp⟩

theorem intSupport_commute
    (h : ∀ k x, x ∈ s k → ∀ y, y ∈ t k → Commute x y)
    (x) (hx : x ∈ T.intSupport s) (y) (hy : y ∈ T.intSupport t) : Commute x y :=
  T.red_ext fun k ↦ by rw [map_mul, map_mul]; exact h k _ (hx k) _ (hy k)

theorem support_commute
    (h : ∀ k x, x ∈ s k → ∀ y, y ∈ t k → Commute x y)
    (x) (hx : x ∈ T.support s) (y) (hy : y ∈ T.support t) : Commute x y := by
  obtain ⟨k, a, hx, ex⟩ := hx
  obtain ⟨l, b, hy, ey⟩ := hy
  have e := (T.intSupport_commute h a hx b hy).map T.fi.subtype
  change Commute (a : T.F) (b : T.F) at e
  rw [← ex, ← ey, ← Nat.cast_smul_eq_nsmul ℚ, ← Nat.cast_smul_eq_nsmul ℚ] at e

  have hp (n : ℕ) : ((p.val ^ n : ℕ) : ℚ) ≠ 0 := by exact_mod_cast pow_ne_zero n p.prop.ne_zero
  rw [← inv_smul_smul₀ (hp k) x, ← inv_smul_smul₀ (hp l) y]
  exact (e.smul_left _).smul_right _

variable (s t)

theorem support_inf : T.support (s ⊓ t) = T.support s ⊓ T.support t := by
  refine le_antisymm (le_inf (T.support_mono inf_le_left) (T.support_mono inf_le_right)) ?_
  rintro x ⟨⟨k, hx⟩, ⟨l, hy⟩⟩
  obtain ⟨a, ha, ea⟩ := hx.mono (le_max_left k l)
  obtain ⟨b, hb, eb⟩ := hy.mono (le_max_right k l)
  obtain rfl : a = b := Subtype.ext (ea.symm.trans eb)
  exact ⟨_, a, fun n ↦ ⟨ha n, hb n⟩, ea⟩

/-- Integral support is p-saturated. -/
def Saturated : Prop :=
  ∀ (x : T.Fi) (k : ℕ), (p.val ^ k) • x ∈ T.intSupport s → x ∈ T.intSupport s

variable {T s}

theorem Saturated.iff (hs : T.Saturated s) (x : T.Fi) :
    (x : T.F) ∈ T.support s ↔ ∀ k, T.red k x ∈ s k := by
  refine ⟨?_, fun h ↦ T.mem_support_of_int h⟩
  rintro ⟨k, y, hy, e⟩
  apply hs x k
  rwa [show (p.val ^ k) • x = y from Subtype.ext e]


theorem Saturated.supported_iff (hs : T.Saturated s) (x : T.F) (k : ℕ) :
    T.Supported s k x ↔ x ∈ T.support s ∧ (p.val ^ k) • x ∈ T.fi := by
  constructor
  · intro h
    refine ⟨⟨k, h⟩, ?_⟩
    obtain ⟨y, _, e⟩ := h
    rw [e]
    exact y.property
  · rintro ⟨hx, hk⟩
    rw [T.supported_mk s hk, T.mem_intSupport, ← hs.iff]
    exact (T.support s).toSubring.nsmul_mem hx _

end BSD.P3.FTower

/-!
# Tower matrices

Entrywise lift; inversion of `1+pX` preserving support.
-/


namespace BSD.P3.FTower

variable {p : Nat.Primes} {d : FDiagram p} (T : FTower d)
variable {a b : Type*}

/-- Lift compatible matrices. -/
def liftMatrix (X : ∀ k, Matrix a b (d.R k))
    (hX : ∀ ⦃k l⦄ (h : k ≤ l), (X l).map (d.red h) = X k) : Matrix a b T.Fi :=
  Matrix.of fun i j ↦ T.lift (fun k ↦ X k i j)
    (fun _ _ h ↦ Matrix.ext_iff.mpr (hX h) i j)

@[simp] theorem red_liftMatrix (X : ∀ k, Matrix a b (d.R k)) (hX) (k) :
    (T.liftMatrix X hX).map (T.red k) = X k := by
  ext i j
  simp [liftMatrix]

theorem matrix_ext {X Y : Matrix a b T.Fi}
    (h : ∀ k, X.map (T.red k) = Y.map (T.red k)) : X = Y :=
  Matrix.ext fun i j ↦ T.red_ext fun k ↦ Matrix.ext_iff.mpr (h k) i j

variable [Fintype a] [DecidableEq a]


theorem lift_inverse (X : Matrix a a T.Fi) (Y : ∀ k, Matrix a a (d.R k))
    (hYX : ∀ k, Y k * (T.red k).mapMatrix X = 1)
    (hXY : ∀ k, (T.red k).mapMatrix X * Y k = 1) :
    ∃ Z, Z * X = 1 ∧ X * Z = 1 ∧ ∀ k, (T.red k).mapMatrix Z = Y k := by
  have c {k l} (h : k ≤ l) : (Y l).map (d.red h) = Y k := by
    have e : (d.red h).mapMatrix ((T.red l).mapMatrix X) = (T.red k).mapMatrix X :=
      Matrix.ext fun _ _ ↦ T.red_red h _
    exact left_inv_eq_right_inv
      (show (d.red h).mapMatrix (Y l) * (T.red k).mapMatrix X = 1 by
        rw [← e, ← map_mul, hYX, map_one]) (hXY k)
  let Z := T.liftMatrix Y @c
  have hZ (k) : (T.red k).mapMatrix Z = Y k := T.red_liftMatrix _ _ _
  refine ⟨Z, T.matrix_ext fun k ↦ ?_, T.matrix_ext fun k ↦ ?_, hZ⟩
  · change (T.red k).mapMatrix _ = (T.red k).mapMatrix _
    rw [map_mul, hZ, hYX, map_one]
  · change (T.red k).mapMatrix _ = (T.red k).mapMatrix _
    rw [map_mul, hZ, hXY, map_one]


theorem neumann {s : ∀ k, Subring (d.R k)} (X : Matrix a a T.Fi)
    (hX : ∀ i j, X i j ∈ T.intSupport s) :
    ∃ Y, Y * (1 + p.val • X) = 1 ∧ (1 + p.val • X) * Y = 1 ∧
      ∀ i j, Y i j ∈ T.intSupport s := by
  let z k := p.val • (-(T.red k).mapMatrix X)
  let y k := ∑ i ∈ Finset.range k, z k ^ i
  have nil (k) : z k ^ k = 0 := by
    dsimp only [z]
    rw [smul_pow]
    exact Matrix.ext fun i j ↦ d.kill _
  have e (k) : (T.red k).mapMatrix (1 + p.val • X) = 1 - z k := by
    rw [map_add, map_one, map_nsmul]
    simp [z]
  obtain ⟨Y, hYX, hXY, hY⟩ := T.lift_inverse (1 + p.val • X) y
    (fun k ↦ by rw [e]; dsimp only [y]; rw [geom_sum_mul_neg, nil, sub_zero])
    (fun k ↦ by rw [e]; dsimp only [y]; rw [mul_neg_geom_sum, nil, sub_zero])
  have hy (k) : (T.red k).mapMatrix Y ∈ (s k).matrix := by
    have hx : (T.red k).mapMatrix X ∈ (s k).matrix := fun i j ↦ hX i j k
    have hz : z k ∈ (s k).matrix := (s k).matrix.nsmul_mem ((s k).matrix.neg_mem hx) _
    rw [hY]
    dsimp only [y]
    apply Subring.sum_mem
    intro i _
    exact Subring.pow_mem _ hz i
  exact ⟨Y, hYX, hXY, fun i j k ↦ hy k i j⟩


theorem neumann_rat {s : ∀ k, Subring (d.R k)} (hs : T.Saturated s)
    (X : Matrix a a T.F)
    (hI : ∀ i j, X i j ∈ T.fi) (hX : ∀ i j, X i j ∈ T.support s) :
    ∃ Y, (∀ i j, Y i j ∈ T.fi) ∧ (∀ i j, Y i j ∈ T.support s) ∧
      Y * (1 + p.val • X) = 1 ∧ (1 + p.val • X) * Y = 1 := by
  let x : Matrix a a T.Fi := Matrix.of fun i j ↦ ⟨_, hI i j⟩
  obtain ⟨y, hyx, hxy, hy⟩ := T.neumann (s := s) x (fun i j ↦ (hs.iff _).mp (hX i j))
  let f := T.fi.subtype.mapMatrix (m := a)
  have e : f (1 + p.val • x) = 1 + p.val • X := by
    rw [map_add, map_one, map_nsmul]
    rfl
  exact ⟨f y, fun i j ↦ (y i j).property,
    fun i j ↦ T.mem_support_of_int (hy i j),
    by rw [← e, ← map_mul, hyx, map_one],
    by rw [← e, ← map_mul, hxy, map_one]⟩

end BSD.P3.FTower

end
end

/-!
# Construct the bounded tower ring

Give the compatible sequences their canonical `ℤ_[p]` algebra structure
and localize to `ℚ_[p]`. The diagram's cancellation hypothesis guarantees
that the integral tower embeds.
-/

noncomputable section

namespace BSD.P3.FDiagram

variable {p : Nat.Primes} (d : FDiagram p)

/-- The inverse limit. -/
def lim : Subring (∀ k, d.R k) where
  carrier := { x | d.Compatible x }
  one_mem' := fun _ _ _ ↦ map_one _
  zero_mem' := fun _ _ _ ↦ map_zero _
  add_mem' hx hy _ _ h := by simp only [Pi.add_apply, map_add, hx h, hy h]
  mul_mem' hx hy _ _ h := by simp only [Pi.mul_apply, map_mul, hx h, hy h]
  neg_mem' hx _ _ h := by simp only [Pi.neg_apply, map_neg, hx h]


def proj (k) : d.lim →+* d.R k :=
  (Pi.evalRingHom _ k).comp d.lim.subtype

theorem proj_ext {x y} (h : ∀ k, d.proj k x = d.proj k y) : x = y :=
  Subtype.ext (funext h)

def castHom (k) : ZMod (p.val ^ k) →+* d.R k :=
  ZMod.castHom (show ringChar (d.R k) ∣ p.val ^ k from
    (CharP.cast_eq_zero_iff (d.R k) _ _).mp (by simpa [nsmul_eq_mul] using d.kill (1 : d.R k))) _

def δ : ℤ_[p] →+* d.lim :=
  (RingHom.pi (fun k ↦ (d.castHom k).comp (PadicInt.toZModPow k))).codRestrict d.lim <| by
    intro a m n h
    have e : (d.red h).comp (d.castHom n) =
        (d.castHom m).comp (ZMod.castHom (pow_dvd_pow p.val h) _) := Subsingleton.elim _ _
    simpa only [RingHom.comp_apply, ZMod.castHom_apply, PadicInt.cast_toZModPow m n h]
      using! DFunLike.congr_fun e (PadicInt.toZModPow n a)

local instance alg : Algebra ℤ_[p] d.lim :=
  d.δ.toAlgebra' fun a x ↦ d.proj_ext fun k ↦ by
    simp only [map_mul]
    change d.castHom k _ * _ = _ * d.castHom k _
    generalize PadicInt.toZModPow k a = z
    rw [← ZMod.natCast_zmod_val z, map_natCast]
    exact Nat.cast_commute .. |>.eq


/-- Any nonzero `ℤ_[p]` scalar divides a p-power. -/
theorem scalar_dvd {a : ℤ_[p]} (ha : a ≠ 0) :
    ∃ b : ℤ_[p], ∃ k : ℕ, b * a = (p.val ^ k : ℕ) :=
  ⟨↑(PadicInt.unitCoeff ha)⁻¹, a.valuation, by
    conv_lhs => rhs; rw [PadicInt.unitCoeff_spec ha]
    rw [Nat.cast_pow]
    exact Units.inv_mul_cancel_left _ _⟩

theorem nt {a : ℤ_[p]} (ha : a ≠ 0) (x : d.lim) (hx : a • x = 0) : x = 0 := by
  obtain ⟨b, m, h⟩ := scalar_dvd ha
  have e : (p.val ^ m) • x = 0 := by
    rw [← Nat.cast_smul_eq_nsmul ℤ_[p], ← h, mul_smul, hx, smul_zero]
  refine d.proj_ext fun n ↦ ?_
  rw [map_zero]
  have hh : d.red (Nat.le_add_left n m) (d.proj _ x) = _ := x.property _
  exact hh.symm.trans (d.cancel _ (by rw [← map_nsmul, e, map_zero]))

open scoped TensorProduct nonZeroDivisors

abbrev Q := ℚ_[p] ⊗[ℤ_[p]] d.lim

def inc : d.lim →ₐ[ℤ_[p]] d.Q :=
  Algebra.TensorProduct.includeRight


local instance : IsLocalizedModule (ℤ_[p])⁰ d.inc.toLinearMap := by
  change IsLocalizedModule _ (TensorProduct.mk ℤ_[p] ℚ_[p] d.lim 1)
  infer_instance

theorem inj : Function.Injective d.inc := by
  refine (injective_iff_map_eq_zero _).mpr fun x hx ↦ ?_
  obtain ⟨a, ha⟩ := IsLocalizedModule.exists_of_eq (S := (ℤ_[p])⁰)
    (show d.inc.toLinearMap x = d.inc.toLinearMap 0 by rw [map_zero]; exact hx)
  exact d.nt (a := a.val) (nonZeroDivisors.ne_zero a.prop) _ (by rw [smul_zero] at ha; exact ha)

theorem scalar_inc (a : ℤ_[p]) :
    d.inc (algebraMap ℤ_[p] d.lim a) = algebraMap ℚ_[p] d.Q a := by
  rw [AlgHom.commutes, IsScalarTower.algebraMap_apply ℤ_[p] ℚ_[p]]
  rfl

theorem clear (x : d.Q) : ∃ k : ℕ, ∃ y, d.inc y = (p.val ^ k) • x := by
  obtain ⟨⟨y, a⟩, h⟩ := IsLocalizedModule.surj (ℤ_[p])⁰ d.inc.toLinearMap x
  change a.val • x = d.inc y at h
  obtain ⟨b, k, hb⟩ := scalar_dvd (nonZeroDivisors.ne_zero a.prop)
  exact ⟨k, b • y, by rw [map_smul, ← h, ← mul_smul, hb, Nat.cast_smul_eq_nsmul]⟩



def ofLoc {Q : Type*} [Ring Q] [Algebra ℚ_[p] Q] [Algebra ℚ Q] [Algebra ℤ_[p] Q]
    (inc : d.lim →ₐ[ℤ_[p]] Q)
    (hi : Function.Injective inc)
    (hs : ∀ a : ℤ_[p], inc (algebraMap ℤ_[p] d.lim a) = algebraMap ℚ_[p] Q a)
    (hc : ∀ x : Q, ∃ k : ℕ, ∃ y, inc y = (p.val ^ k) • x) : FTower d :=
  let E : inc.range.toSubring ≃+* d.lim := (AlgEquiv.ofInjective inc hi).symm.toRingEquiv
  { F := Q
    fi := inc.range.toSubring
    scalar_mem := fun a ↦ ⟨_, hs a⟩
    clear := hc
    red := fun k ↦ (d.proj k).comp E
    red_red := fun h x ↦ (E x).property h
    red_ext := fun h ↦ E.injective (d.proj_ext h)
    exists_lift := fun {x} hx ↦ by
      obtain ⟨y, hy⟩ := E.surjective ⟨x, hx⟩
      exact ⟨y, fun k ↦ congrArg (d.proj k) hy⟩ }


/-- The bounded tower ring. -/
public def tower : FTower d :=
  d.ofLoc d.inc d.inj d.scalar_inc d.clear

end BSD.P3.FDiagram

end
end OAI.NumberTheory.BirchSwinnertonDyer
