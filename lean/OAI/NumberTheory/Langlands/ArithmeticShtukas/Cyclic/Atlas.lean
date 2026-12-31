module

public import OAI.NumberTheory.Langlands.PrimeFact
public import OAI.ArithmeticGeometry.Langlands.CpUnram
public import OAI.NumberTheory.Langlands.Tilt.TiltClosed
public import OAI.NumberTheory.Langlands.LatticeModifications.J.Volume
public import OAI.NumberTheory.Langlands.ResidueGal
public import OAI.NumberTheory.Langlands.MGL.AtPrime.Prime
import Mathlib.Data.ZMod.QuotientGroup

/-!
# Arithmetic indexing

Exactly one orbit per place in a complete chart. Gauge convention:
map a local matrix along all embeddings at its place.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Cyclic

open ArithmeticGeometry.Langlands

open LatticeModifications Matrix MGL _root_.OAI.NumberTheory.Langlands.Witt
open scoped Laurent.PAdic

/-- Our algebraic closure of the prime field (periodicity: `CpUnram.periodic`). -/
abbrev Base (p : Nat.Primes) := resField (Tilt p (Cp p))

structure Atlas (F : Type) [Field F] [NumberField F] (p : Nat.Primes) (n : ℕ) where
  Emb : Type
  [finite : Finite Emb]
  perm : Equiv.Perm Emb
  above : Emb → AbovePrime F p
  surjective : Function.Surjective above
  above_eq_iff {σ τ} : above σ = above τ ↔ ∃ i : ℤ, (perm ^ i) σ = τ
  card (σ) : resCard (above σ).1.Comp = p.val ^ Function.minimalPeriod perm σ
  emb (σ) : (above σ).1.Comp →ₐ[ℚ_[p.val]] CpUnram p
  isometry_emb (σ) : Isometry (emb σ)
  rise : AtPrime n F p ≃ₜ* J p.val (Base p) n perm
  unit (j) : rise.symm j ∈ AtPrime.maxK n F p ↔ j ∈ J.unit _ _ _ _
  gauge_rise (σ g) : J.gauge (rise g) σ =
    GeneralLinearGroup.map (emb σ).toRingHom (g (above σ))
  res (σ) : resField (above σ).1.Comp →+* Base p
  digit_zero (σ) (x : integers (above σ).1.Comp) :
    (emb σ x).digit 0 = res σ (IsLocalRing.residue _ x)
  range_res (σ) :
    Set.range (res σ) = {x | x ^ (p.val ^ Function.minimalPeriod perm σ) = x}

attribute [instance] Atlas.finite

variable {F : Type} [Field F] [NumberField F] {p : Nat.Primes} {n : ℕ}
  (l : Atlas F p n)

abbrev Atlas.J := _root_.OAI.NumberTheory.Langlands.LatticeModifications.J p.val (Base p) n l.perm

def Atlas.point (σ : l.Emb) : F →ₐ[ℚ] CpUnram p :=
  ((l.emb σ).toRingHom.comp (algebraMap _ _)).toRatAlgHom

structure Atlas.Complete : Prop where
  point_bijective : Function.Bijective l.point
  points : Nat.card l.Emb = Module.finrank ℚ F
  frob (σ x) : Laurent.frob (l.point σ x) = l.point (l.perm σ) x

lemma orbit_card {E : Type} [Finite E] (θ : Equiv.Perm E) (σ : E) :
    Nat.card {τ // ∃ i : ℤ, (θ ^ i) σ = τ} = Function.minimalPeriod θ σ := by
  have e : MulAction.orbit (Subgroup.zpowers θ) σ = {τ | ∃ i : ℤ, (θ ^ i) σ = τ} := by
    ext τ
    exact ⟨by rintro ⟨⟨_,i,rfl⟩,h⟩; exact ⟨i,h⟩,
      by rintro ⟨i,h⟩; exact ⟨⟨_,i,rfl⟩,h⟩⟩
  let := Fintype.ofFinite (MulAction.orbit (Subgroup.zpowers θ) σ)
  rw [show Function.minimalPeriod θ σ = _ from MulAction.minimalPeriod_eq_card θ σ,
    ← Nat.card_eq_fintype_card, e]
  rfl

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Cyclic
