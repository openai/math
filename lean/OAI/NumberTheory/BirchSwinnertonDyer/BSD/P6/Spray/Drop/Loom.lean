module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Spray.Drop.Zinc

/-!
# Input language for the finite ordered cup calculation
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Spray.Drop

open Filter BSD.Common Hodge

variable {p : Nat.Primes}


section Labels

variable (J : Subgroup (Zephyr p))
variable {I : Type} [MulAction J I]

/-- A unit at each label, equivariantly. -/
structure Strings (u : I → Sea p) : Prop where
  ne (i) : u i ≠ 0
  smul (g : J) (i) : g • u i = u (g • i)

/-- Optional forward difference by a permutation of labels.
The permutation fixes the other argument `r`; the weight change
by `ℓ=c+1` is explicit. -/
def Shift {n : ℕ} (c : ℕ) (w : I → ZMod (p.val ^ n))
    (u v r : I → Sea p) : Prop :=
  (v = u ∧ c = 1) ∨
  ∃ π : I ≃ I,
    (∀ (g : J) i, π (g • i) = g • π i) ∧
    (∀ i, v i = u (π i) / u i) ∧
    (∀ i, r (π i) = r i) ∧
    ∀ i, w i = (c+1) * w (π i)

end Labels

/-- Tower data; `m` is the base weight. -/
structure Loom (J : Subgroup (Zephyr p)) (D : ℕ) (m : Sea p) where
  ne : D ≠ 0
  dvd : p.val ∣ D
  I : ℕ → Type
  [fin (j) : Finite (I j)]
  [act (j) : MulAction J (I j)]
  bottom : Nonempty (Unique (I 0))
  near {j} (i : I j) : ∀ᶠ g in mist J, g • i = i
  cyclo {j} {g : J} {i : I j} (hg : g • i = i)
      (z : Sea p) (hz : z ^ (D * p.val ^ j) = 1) : g • z = z
  toric {j} {g : J} {i : I j} (hg : g • i = i)
      (t : Sea p) (ht : t ^ (p.val ^ j) = Sea.S p) : g • t = t

  weight {j} : I j → Sea p
  bound {j} (i : I j) : ‖weight i‖ ≤ 1
  smul_weight {j} (g : J) (i : I j) : g • weight i = weight (g • i)
  base (i : I 0) : weight i = m
  lower {j} : I (j+1) → I j
  lower_smul {j} (g : J) (i : I (j+1)) : lower (g • i) = g • lower i
  trace {j} (i : I j) :
    ∑ᶠ i' : {i' : I (j+1) // lower i' = i}, weight i'.val = (p : Sea p)^2 * weight i

attribute [instance] Loom.fin Loom.act

variable {J : Subgroup (Zephyr p)} {D : ℕ} {m : Sea p}

/-- Full precision at the j-th layer. -/
def plies (p : Nat.Primes) (D j : ℕ) : ℕ := padicValNat p D + j

lemma le_plies (p : Nat.Primes) (D j : ℕ) : j ≤ plies p D j :=
  Nat.le_add_left _ _

lemma plies_dvd (p : Nat.Primes) (D j : ℕ) :
    p.val ^ plies p D j ∣ D * p.val ^ j := by
  rw [plies, pow_add]
  exact mul_dvd_mul_right pow_padicValNat_dvd _

/-- One row at the top. `u` is the unit to be cupped. The
possibly adjusted unit `v` has vertical symbol law with respect
to monomial `x`, with derivative parameter `d`. -/
structure ShuttleRow (Φ : Sea p ≃+* ℂ) (A : Loom J D m) (j : ℕ) where
  u : A.I j → Sea p
  units : Strings J u
  v : A.I j → Sea p
  adjusted : Strings J v
  x : A.I j → Sea p
  clocks : Strings J x
  s : A.I j → ℕ
  slope (i) : x i ^ (D * p.val ^ j) = (Sea.S p ^ D) ^ s i
  slope_smul (g : J) (i) : s (g • i) = s i
  d : A.I j → Sea p
  bound (i) : ‖d i‖ ≤ 1
  smul_d (g : J) (i) : g • d i = d (g • i)
  vertical (i) : Vertical Φ (plies p D j) j (x i) (v i) (d i)

/-- The two ordered rows, the dual-ink twist, and a primitive phase
lifting the determinant (up to prime-to-p part). -/
structure Shuttle (Φ : Sea p ≃+* ℂ) (A : Loom J D m) (j c c' : ℕ) where
  P : ShuttleRow Φ A j
  Q : ShuttleRow Φ A j
  ink : A.I j → ZMod (p.val ^ plies p D j)
  shift₁ : Shift J c ink P.u P.v Q.u
  shift₂ : Shift J c' ink Q.u Q.v P.v
  weight (i) : A.weight i = P.d i * Q.d i
  z : A.I j → Sea p
  primitive (i) : IsPrimitiveRoot (z i) (D * p.val ^ j)
  smul_z (g : J) (i) : g • z i = z (g • i)
  ink_spec (i) :
    (z i ^ ((D * p.val ^ j) / p.val ^ plies p D j)) ^ (ink i).val =
      tooth Φ (1 : ZMod (p.val ^ plies p D j))
  det (i) :
    (Q.x i ^ P.s i / P.x i ^ Q.s i) ^ ((D * p.val ^ j) / p.val ^ plies p D j) =
      z i ^ ((D * p.val ^ j) / p.val ^ plies p D j)

variable {Φ : Sea p ≃+* ℂ} {A : Loom J D m} {j c c' : ℕ}

/-- Ink at working precision j. -/
def Shuttle.low (W : Shuttle Φ A j c c') (i : A.I j) : ZMod (p.val ^ j) :=
  ZMod.castHom (pow_dvd_pow _ (le_plies ..)) _ (W.ink i)

section

variable {I : Type} [MulAction J I] {n : ℕ}

/-- Kummer tags: values in our basis, thus cocycles with the cyclotomic action. -/
def Tunes (Φ : Sea p ≃+* ℂ) (u : I → Sea p)
    (a : J → I → ZMod (p.val ^ n)) : Prop :=
  ∃ f : I → Sea p,
    (∀ i, f i ^ (p.val ^ n) = u i) ∧
    ∀ (g : J) i, g • f (g⁻¹ • i) = tooth Φ (a g i) * f i

/-- Ordered trace of the cup with the twist. -/
def spun (w : I → ZMod (p.val ^ n)) (a b : J → I → ZMod (p.val ^ n)) (g h : J) :
    ZMod (p.val ^ n) :=
  ∑ᶠ i, a g i * chi n g * b h (g⁻¹ • i) * w i

/-- Two degree-2 cochains agree modulo boundaries, using primitives
vanishing near 1 on restriction to the geometric Galois group. -/
def Rinsed (a b : J → J → Zinc p n) : Prop :=
  ∃ e : J → Zinc p n, (∀ᶠ g in mist J, e g = 0) ∧ ∀ g h,
    a g h - b g h = (Zinc.chi n g * (g • e h) - e (g*h) + e g)

end

/-- Normalization `2p² · 2(ζ_p−1)²` (see the cup computation). -/
def wheel (Φ : Sea p ≃+* ℂ) : Sea p := (2 * p.val ^ 2) * (2 * thorn Φ ^ 2)

lemma wheel_ne : wheel Φ ≠ 0 := by
  unfold wheel; have := thorn_ne Φ; exact mul_ne_zero (by simp [NeZero.ne]) (by simp [this])

lemma wheel_le : ‖wheel Φ‖ ≤ 1 := by
  change wheel Φ ∈ localSubring (Sea p)
  have h : thorn Φ ∈ localSubring (Sea p) := thorn_le Φ
  unfold wheel
  exact mul_mem
    (mul_mem (ofNat_mem ..) (pow_mem (natCast_mem ..) _))
    (mul_mem (ofNat_mem ..) (pow_mem h _))

namespace Loom

variable (A : Loom J D m)

include A

lemma bound_base : ‖m‖ ≤ 1 := by
  let := A.bottom.some
  rw [← A.base default]; exact A.bound _

lemma fixed_base (g : J) : g • m = m := by
  let := A.bottom.some
  convert A.smul_weight g (default : A.I 0) using 1 <;> rw [A.base]

lemma fixed_thorn (Φ : Sea p ≃+* ℂ) (g : J) : g • thorn Φ = thorn Φ := by
  let := A.bottom.some
  rw [thorn, smul_sub, smul_one]
  congr 1
  apply A.cyclo (i := (default : A.I 0)) (Subsingleton.elim _ _)
  rw [pow_zero, mul_one]; obtain ⟨k,hk⟩ := A.dvd
  rw [hk, pow_mul, tooth_pow, one_pow]

lemma fixed_wheel (Φ : Sea p ≃+* ℂ) (g : J) : g • wheel Φ = wheel Φ := by
  let f := MulSemiringAction.toRingHom J (Sea p) g
  have : f (thorn Φ) = thorn Φ := A.fixed_thorn ..
  change f _ = _
  simp [wheel, this, map_ofNat]

end Loom

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Spray.Drop
