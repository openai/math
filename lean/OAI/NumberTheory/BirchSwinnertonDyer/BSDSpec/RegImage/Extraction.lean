module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.RegImage.Reader
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Ports.Anchors
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Core

/-!
# Regulator columns of an extension
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.RegImage

set_option autoImplicit false

open scoped TensorProduct Abelian

open Samples Ports Matrix

/-- Read kernel coordinates in U. -/
def columns {ι : Type} [Fintype ι] [DecidableEq ι]
    {U : Type} [AddCommGroup U] [Module ℚ U] {K : Type} [AddCommGroup K] [Module ℚ K]
    (slot : (ι → ℚ) →ₗ[ℚ] U) (x : ι → K) : K ⊗[ℚ] U :=
  ∑ i, x i ⊗ₜ slot (Pi.single i 1)


/-- A short exact sequence, calibrating a relation on marks as
the regulator columns with multiplier `c`.

* Archimedean column: rational-real lift minus filtered lift.
* Finite columns: coboundary of the lift, in the middle term.

Everything here in Tate-twisted coordinates.
-/
structure Extraction (W : Profile) (U : Packet)
    (slot : (W.ι → ℚ) →ₗ[ℚ] U.space) (pr : U.space →ₗ[ℚ] ℚ)
    (c : ℚ) (rel : Mark W → Prop) : Prop where
  injective : Function.Injective slot
  middle (y) : pr y = 0 ↔ ∃ x, slot x = y
  gal_pr (p : Nat.Primes) (g : G) (x) :
    pr.baseChange ℚ_[p] (U.gal p g x) = pr.baseChange ℚ_[p] x
  gal_slot (p : Nat.Primes) (g : G) (x) :
    U.gal p g (columns slot x) = columns slot (W.actQ p g *ᵥ x)
  real_lift : ∃ z, pr z = 1 ∧ U.real z = z
  F_lift : ∃! v, v ∈ U.F 0 ∧ pr.baseChange ℂ v = 1 ⊗ₜ 1
  marks (m) : rel (c • m) ↔
    ∃ z, pr z = 1 ∧ U.real z = z ∧
      1 ⊗ₜ[ℚ] z - columns slot m.arch ∈ U.F 0 ∧
      ∀ p g, U.gal p g (1 ⊗ₜ z) - 1 ⊗ₜ z = columns slot (m.z p g)

/-- Tate twist by reindexing the basis. -/
def Reindexes (V W : Profile) (n : ℕ) (ι : V.ι ≃ W.ι) : Prop :=
  W.conj.submatrix ι ι = (-1 : ℤ)^n • V.conj ∧
  ∀ p g, (W.act p g).submatrix ι ι = (Samples.cyclo p g)^n • V.act p g

namespace Polarization

open Matrix Abelian Reader

variable {X : Points ℚ} {V : Profile} {j : Qbar →ₐ[ℚ] ℂ}

/-- Betti loops as edges. The identity ring map is just to adjust
between the two ℚ→ℂ maps. -/
def loop (b : Betti V j X) (i : V.ι) (t : Reader.Box 1) :
    (geo (.ofPoints X)).pt j.toRingHom :=
  X.map (.id ℂ) (Subsingleton.elim _ _) (b.path (Pi.single i 1) (t 0))

/-- Either choice of unimodular skew in rank two. -/
def Normalized (V : Profile) (J : Matrix V.ι V.ι ℚ) : Prop :=
  Jᵀ = -J ∧ J * J = -1

/-- Calibrate cochains as the dual via J: evaluate and apply J to
recover homology coordinates. -/
def Calibrated (b : Betti V j X) (nice : (Space.ofPoints X).Nice)
    (S : Reader.Singular j.toRingHom ℚ)
    (J : Matrix V.ι V.ι ℚ)
    (e : (V.ι → ℚ) → (S.T.objQ (.ofPoints X) nice).A) : Prop :=
  (∀ i, (geo (.ofPoints X)).SmoothCube j.toRingHom (loop b i)) ∧
  (∀ v, (S.T.objQ _ nice).Cocycle 1 (e v)) ∧
  ∀ v, J *ᵥ (fun i => S.eval (Geo _ nice) 1 (e v) (loop b i)) = v

end Polarization
end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.RegImage
