module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Patch.Vector
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Conj
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.CycloDefs

/-!
Basic Galois coordinate notions for patching: unramifiedness and relative cocycles.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Patch

open Nat (Primes)
open Common

/-- The absolute Galois group of ℚ. -/
abbrev Γ := GalAbs ℚ

variable {R : Type*} [CommRing R] {M : Type*} [AddCommGroup M] [Module R M]
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Testing unramifiedness at fixed inertia groups. -/
def Quiet {X : Type*} (S : Finset Primes) (f : Γ → X) (a : X) : Prop :=
  ∀ q : Primes, q ∉ S → ∀ g ∈ (ratPlace q).inertia, f g = a

/-- Continuous, unramified outside S. -/
structure Ready [TopologicalSpace R] (S : Finset Primes) (ρ : RepMat Γ ι R) : Prop where
  continuous : Continuous ρ
  quiet : Quiet S ρ 1

/-- Actual continuous cocycle, vanishing at infinity and unramified outside S. -/
structure Relative [TopologicalSpace M] (S : Finset Primes) (ρ : RepMat Γ ι R)
    (z : Γ → ι → M) : Prop where
  law : Law ρ z
  continuous : Continuous z
  quiet : Quiet S z 0
  arch : z qbarConj = 0

def SmallRel (S : Finset Primes) (ρ : RepMat Γ ι R) (z : Γ → ι → M) : Prop :=
  letI : TopologicalSpace M := ⊥
  Relative S ρ z

variable {S S' : Finset Primes} {ρ : RepMat Γ ι R}

theorem Quiet.mono {X : Type*} {f : Γ → X} {a : X} (h : Quiet S f a) (e : S ⊆ S') : Quiet S' f a :=
  fun q hq => h q (fun hs => hq (e hs))

section
variable [TopologicalSpace R]

theorem Ready.mono (h : Ready S ρ) (e : S ⊆ S') : Ready S' ρ :=
  ⟨h.continuous, h.quiet.mono e⟩

theorem Ready.push {A : Type*} [CommRing A] [TopologicalSpace A] {φ : R →+* A}
    (h : Ready S ρ) (hc : Continuous φ) : Ready S (pushM φ ρ) where
  continuous := by
    apply continuous_matrix
    exact fun i j => hc.comp (h.continuous.matrix_elem i j)
  quiet q hq g hg := by
    rw [pushM_apply, h.quiet q hq g hg]
    exact φ.mapMatrix.map_one

theorem Ready.dual (h : Ready S ρ) : Ready S (dualM ρ) where
  continuous := (h.continuous.comp continuous_inv).matrix_transpose
  quiet q hq g hg := by
    rw [dualM_apply, h.quiet q hq _ ((ratPlace q).inertia.inv_mem hg), Matrix.transpose_one]

theorem Ready.twist [IsTopologicalRing R] (h : Ready S ρ)
    {χ : Γ →* R} (hc : Continuous χ) (hu : Quiet S χ 1) :
    Ready S (twistM χ ρ) where
  continuous := hc.smul h.continuous
  quiet q hq g hg := by rw [twistM_apply, h.quiet q hq g hg, hu q hq g hg, one_smul]

end

namespace Relative

variable [TopologicalSpace M] {z : Γ → ι → M}

theorem mono (h : Relative S ρ z) (e : S ⊆ S') : Relative S' ρ z :=
  ⟨h.law, h.continuous, h.quiet.mono e, h.arch⟩

theorem zero : Relative S ρ (0 : Γ → ι → M) :=
  ⟨Law.zero, continuous_const, fun _ _ _ _ => rfl, rfl⟩

theorem add [ContinuousAdd M] {y : Γ → ι → M} (h : Relative S ρ z) (k : Relative S ρ y) :
    Relative S ρ (z + y) where
  law := h.law.add k.law
  continuous := h.continuous.add k.continuous
  quiet q hq g hg := by rw [Pi.add_apply, h.quiet q hq g hg, k.quiet q hq g hg, add_zero]
  arch := by rw [Pi.add_apply, h.arch, k.arch, add_zero]

theorem smul [ContinuousConstSMul R M] (h : Relative S ρ z) (c : R) :
    Relative S ρ (c • z) where
  law := h.law.smul c
  continuous := h.continuous.const_smul _
  quiet q hq g hg := by rw [Pi.smul_apply, h.quiet q hq g hg, smul_zero]
  arch := by rw [Pi.smul_apply, h.arch, smul_zero]

def space (S : Finset Primes) (ρ : RepMat Γ ι R) (M : Type*) [AddCommGroup M] [Module R M]
    [TopologicalSpace M] [ContinuousAdd M] [ContinuousConstSMul R M] :
    Submodule R (Γ → ι → M) where
  carrier := {z | Relative S ρ z}
  zero_mem' := zero
  add_mem' := add
  smul_mem' c _ h := smul h c

theorem mapₛₗ {A : Type*} [CommRing A] {φ : R →+* A}
    {N : Type*} [AddCommGroup N] [Module A N] [TopologicalSpace N] {f : M →ₛₗ[φ] N}
    (h : Relative S ρ z) (hc : Continuous f) :
    Relative S (pushM φ ρ) (fun g => f ∘ z g) where
  law := h.law.mapₛₗ f
  continuous := continuous_pi fun i => hc.comp ((continuous_apply i).comp h.continuous)
  quiet q hq g hg := by
    change f ∘ z g = 0
    rw [h.quiet q hq g hg]
    exact funext fun _ => map_zero f
  arch := by rw [h.arch]; exact funext fun _ => map_zero f

theorem map {N : Type*} [AddCommGroup N] [Module R N] [TopologicalSpace N] {f : M →ₗ[R] N}
    (h : Relative S ρ z) (hc : Continuous f) :
    Relative S ρ (fun g => f ∘ z g) :=
  h.mapₛₗ hc

theorem push {A : Type*} [CommRing A] [TopologicalSpace R] [TopologicalSpace A]
    {φ : R →+* A} {z : Γ → ι → R} (h : Relative S ρ z) (hc : Continuous φ) :
    Relative S (pushM φ ρ) (fun g => φ ∘ z g) :=
  h.mapₛₗ (f := { φ.toAddMonoidHom with map_smul' := map_mul φ }) hc

end Relative

theorem smallRel_iff [t : TopologicalSpace M] [DiscreteTopology M] {z : Γ → ι → M} :
    SmallRel S ρ z ↔ Relative S ρ z := by
  have : t = ⊥ := DiscreteTopology.eq_bot
  subst t
  rfl

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Patch
