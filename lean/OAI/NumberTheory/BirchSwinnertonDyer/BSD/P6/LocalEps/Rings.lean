module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Hodge.Base
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.LocalEps.GlowPitch

/-!
# The rings of the square for Glow

A one-dimensional interface. We need a pair of rings (`Loop` and `ColumnDisc`) and a
joint ring permitting restriction to slices (`Screen`). No coherence across parameter
values is necessary. We also don't need any true *two-dimensional* properties of the
joint ring.

The interface rings, here, are arbitrary. They will be realized in a separate development.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.LocalEps




open Common.Hodge

/-- Bundled p-adic Banach coefficient algebra. -/
structure Keg (p : Nat.Primes) where
  carrier : Type
  [ring : NormedCommRing carrier]
  [alg : NormedAlgebra ℚ_[p] carrier]
  [one : NormOneClass carrier]
  [ultra : IsUltrametricDist carrier]
  [complete : CompleteSpace carrier]

attribute [instance] Keg.ring Keg.alg Keg.one Keg.ultra Keg.complete

variable {p : Nat.Primes}

instance : CoeSort (Keg p) Type := ⟨Keg.carrier⟩

/-- A continuous quotient by one element, local PIR finite over ℚp
(with bundled norm on the quotient). -/
structure Punch (R : Keg p) (x : R) where
  S : Keg p
  [finite : Module.Finite ℚ_[p] S]
  [loc : IsLocalRing S]
  [pir : IsPrincipalIdealRing S]
  map : R →A[ℚ_[p]] S
  surj : Function.Surjective map
  ker (y : R) : map y = 0 ↔ x ∣ y

attribute [instance] Punch.finite Punch.loc Punch.pir


/-- Points for annular specialization. -/
structure Pad (K : Base p) (h : ℕ) where
  x : K
  ne : x ≠ 0
  bounds : |pitch p x| ≤ h

/-- Closed annulus model. -/
structure Loop (K : Base p) (h : ℕ) where
  R : Keg p
  [alg : NormedAlgebra K R]
  [tower : IsScalarTower ℚ_[p] K R]
  [dom : IsDomain R]
  [pid : IsPrincipalIdealRing R]
  a : Rˣ
  spec : Pad K h → R →A[ℚ_[p]] K
  spec_a (x) : spec x a = x.x
  spec_const (x) (u : K) : spec x (algebraMap K R u) = u
  affine (f : R) (hf : IsUnit f) : ∃ k b : ℝ, ∀ x : Pad K h,
    pitch p (spec x f) = k * pitch p x.x + b
  punch (x : R) (hx : Prime x) (n : ℕ) (hn : n ≠ 0) : Nonempty (Punch R (x^n))

attribute [instance] Loop.alg Loop.tower Loop.dom Loop.pid

/-- Closed disc model. -/
structure ColumnDisc (K : Base p) (b : K) where
  R : Keg p
  [alg : NormedAlgebra K R]
  [tower : IsScalarTower ℚ_[p] K R]
  [dom : IsDomain R]
  [pid : IsPrincipalIdealRing R]
  b_ne : b ≠ 0
  b_small : ‖b‖ < 1
  w : R
  small : ‖w‖ < 1
  bot : R →A[ℚ_[p]] K
  top : R →A[ℚ_[p]] K
  bot_w : bot w = 0
  top_w : top w = b
  bot_const (u) : bot (algebraMap K R u) = u
  top_const (u) : top (algebraMap K R u) = u
  ker_bot (x) : bot x = 0 ↔ w ∣ x
  balance (f : R) (hf : IsUnit f) : pitch p (bot f) = pitch p (top f)

attribute [instance] ColumnDisc.alg ColumnDisc.tower ColumnDisc.dom ColumnDisc.pid

/-- The square. There need be no map down from the individual axes to it! -/
structure Screen (K : Base p) (h : ℕ) (b : K) where
  L : Loop K h
  D : ColumnDisc K b
  R : Keg p
  a : Rˣ
  w : R
  small : ‖w‖ < 1
  low : R →A[ℚ_[p]] L.R
  high : R →A[ℚ_[p]] L.R
  low_a : low a = L.a
  high_a : high a = L.a
  low_w : low w = 0
  high_w : high w = algebraMap K L.R b
  col (x : Pad K h) : R →A[ℚ_[p]] D.R
  col_a (x) : col x a = algebraMap K D.R x.x
  col_w (x) : col x w = D.w
  low_eq (x y) : L.spec x (low y) = D.bot (col x y)
  high_eq (x y) : L.spec x (high y) = D.top (col x y)

variable {K : Base p} {h : ℕ} {b : K}

abbrev fieldKeg (K : Base p) : Keg p where carrier := K

def Keg.const (R : Keg p) (K : Base p) [NormedAlgebra K R] [IsScalarTower ℚ_[p] K R] :
    K →A[ℚ_[p]] R where
  __ := IsScalarTower.toAlgHom ℚ_[p] K R
  cont := continuous_algebraMap K R

@[simp] lemma Keg.const_apply (R : Keg p) (K : Base p) [NormedAlgebra K R]
    [IsScalarTower ℚ_[p] K R] (x : K) :
    R.const K x = algebraMap K R x := rfl

lemma Loop.spec_surjective (L : Loop K h) (x) : Function.Surjective (L.spec x) :=
  fun y => ⟨_, L.spec_const x y⟩

namespace ColumnDisc
variable (D : ColumnDisc K b)

lemma bot_surjective : Function.Surjective D.bot :=
  fun y => ⟨_, D.bot_const y⟩

lemma top_surjective : Function.Surjective D.top :=
  fun y => ⟨_, D.top_const y⟩

lemma w_ne_zero : D.w ≠ 0 := by
  intro eq
  apply D.b_ne
  rw [← D.top_w, eq, map_zero]

lemma top_only : ∃ z, D.bot z = 0 ∧ D.top z = 1 :=
  ⟨D.w * algebraMap _ _ b⁻¹, by rw [map_mul, D.bot_w, zero_mul],
    by rw [map_mul, D.top_w, D.top_const, mul_inv_cancel₀ D.b_ne]⟩

end ColumnDisc

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.LocalEps
