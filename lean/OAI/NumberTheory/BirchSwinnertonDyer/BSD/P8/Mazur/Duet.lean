module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Patch.Tight
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.QModZ.Fraction
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Talk
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Length.Goals
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.PassField

/-!
# A Poitou–Tate interface

Over a complete local coefficient ring. Given a compact-discrete dual pair,
the interface exposes two connecting maps and their exactness up to real-place
factors. It includes a cochain-level rule for computing one component using
roots of unity.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.Mazur

open Common Common.CRep _root_.CategoryTheory CategoryTheory Function P6.Length
open Nat (Primes)

variable {S : Finset Primes} {R : Type} [CommRing R]
variable {M D : CRep R (GalS ℚ S)}

/-- Product over finite places in S. -/
abbrev Here (D : CRep R (GalS ℚ S)) := (q : S) → (localAt D q).H1

abbrev visit (S : Finset Primes) (q : Primes) : GalAbs ℚ_[q] →ₜ* GalS ℚ S :=
  GalS.loc S (.canon ℚ) (.finite (ratPlace q))

def hear (D : CRep R (GalS ℚ S)) : D.H1 →ₗ[R] Here D :=
  LinearMap.pi (fun q => D.restH1 (visit S q))

def Here.map (f : D ⟶ M) : Here D →ₗ[R] Here M :=
  LinearMap.pi (fun q => (f.res (visit S q)).H1.comp (LinearMap.proj q))

variable {p : Primes}

def sing (D : CRep R (GalS ℚ S)) (hp : p ∈ S) :
    (localAt D p).H1 →ₗ[R] Here D :=
  LinearMap.single R (fun q : S => (localAt D q).H1) (⟨p,hp⟩ : S)

lemma sing_injective (D : CRep R (GalS ℚ S)) (hp : p ∈ S) :
    Injective (sing D hp) :=
  Pi.single_injective (M := fun q : S => (localAt D q).H1) ⟨p,hp⟩

lemma hear_map (f : D ⟶ M) (x : D.H1) :
    hear M (f.H1 x) = Here.map f (hear D x) :=
  funext (fun q => DFunLike.congr_fun (restH1_naturality (visit S q) f) x)

lemma sing_map (hp : p ∈ S) (f : D ⟶ M) (x : (localAt D p).H1) :
    sing M hp ((f.res (visit S p)).H1 x) = Here.map f (sing D hp x) := by
  funext q
  let i : S := ⟨p,hp⟩
  change Pi.single (M := fun q : S => (localAt M q).H1) i ((f.res (visit S p)).H1 x) q =
    (f.res (visit S q)).H1 (Pi.single (M := fun q : S => (localAt D q).H1) i x q)
  by_cases h : q = i
  · subst q
    rw [Pi.single_eq_same, Pi.single_eq_same]
  · rw [Pi.single_eq_of_ne h, Pi.single_eq_of_ne h, map_zero]

variable [TopologicalSpace R]

/-- A compact-discrete dual pair. -/
structure Duet (p : Primes) [Algebra ℤ_[p] R] (M D : CRep R (GalS ℚ S)) where
  finite : Module.Finite R M
  topology : IsModuleTopology R M
  disc : DiscreteTopology D
  smooth : ContinuousSMul R D
  pair : D →+ M →+ QModZ
  lc (x : D) : IsLocallyConstant (pair x)
  left : Injective pair
  onto (χ : M →+ QModZ) (hχ : IsLocallyConstant χ) : ∃ x, pair x = χ
  balanced (r : R) (x : D) (y : M) : pair (r • x) y = pair x (r • y)
  cyclo (g : GalAbs ℚ) (x : D) (y : M) :
    pair (D.absGal.ρ g x) (M.absGal.ρ g y) =
      pair x (algebraMap ℤ_[p] R (cyc ℚ p g).val • y)

variable [Algebra ℤ_[p] R]

def Duet.Adjoint (d : Duet p M D) (f : M ⟶ M) (g : D ⟶ D) : Prop :=
  ∀ x y, d.pair (g x) y = d.pair x (f y)

open CharacterModule (dual)
open scoped LocalNorm

/-- Middle of a Poitou–Tate sequence (finite local terms).
Composition/accuracy factors of 2 account for the omitted infinite place. -/
structure PT (hp : p ∈ S) (d : Duet p M D) where
  fg : Module.Finite R (CharacterModule D.H1)
  local_finite : Finite (localAt D p).invariants → Finite ((localAt M p).H 2) ∧
    Nat.card ((localAt M p).H 2) ≤ Nat.card (localAt D p).invariants
  probe : M.H1 →ₗ[R] CharacterModule (Here D)
  stop : CharacterModule D.H1 →ₗ[R] minimal p M
  probe_nat f g (adj : d.Adjoint f g) z :
    probe (f.H1 z) = dual (Here.map g) (probe z)
  stop_nat f g (adj : d.Adjoint f g) z :
    (stop (dual g.H1 z)).1 = f.H 2 (stop z).1
  comp_probe z : 2 • dual (hear D) (probe z) = 0
  exact_probe ℓ : dual (hear D) ℓ = 0 → ∃ z, probe z = ℓ
  comp_stop ℓ : stop (dual (hear D) ℓ) = 0
  exact_stop z : stop z = 0 → ∃ ℓ, dual (hear D) ℓ = 2 • z
  sunk z : restriction M p 2 (stop z).1 = 0
  onto (y : minimal p M) : restriction M p 2 y.1 = 0 → ∃ z, stop z = 2 • y
  talk (K : Common.Port p) (x : (localAt D p).Z1) (y : M.Z1)
    (m : ℕ) (a : GalAbs K → GalAbs K → ZMod (p.val ^ m))
    (ha : ∀ g h, QModZ.ofZMod _ (a g h) = d.pair (x (GalAbs.restrict K.enter g))
      (M.absGal.ρ (K.res g) (y (GalS.proj ℚ S (K.res h))))) :
    Module.finrank ℚ_[p] K • probe (H1.mk y) (sing D hp (H1.mk x)) =
      @Br.talk K (inferInstance : NontriviallyNormedField K) K.emb (p.val ^ m) inferInstance a

lemma PT.local_trivial {hp : p ∈ S} {d : Duet p M D}
    (t : PT hp d) (h : Subsingleton (localAt D p).invariants) :
    Subsingleton ((localAt M p).H 2) := by
  obtain ⟨_, bound⟩ := t.local_finite inferInstance
  exact Finite.card_le_one_iff_subsingleton.mp
    (bound.trans (Finite.card_le_one_iff_subsingleton.mpr h))

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.Mazur
