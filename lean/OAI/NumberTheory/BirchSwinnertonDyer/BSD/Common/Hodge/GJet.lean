module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Hodge.HodgeJet
public import Mathlib.Topology.ContinuousMap.Algebra
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.ArchSectorDefs

/-!
# Continuous families of jets indexed by global Galois elements

This coefficient ring is useful on a leg: at each phase and frequency we
will use the family at index g given by the Galois component of the phase
representative. In particular it admits algebraic numbers, via g⁻¹.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Hodge

instance Jet.algebraQ (p : Nat.Primes) (n : ℕ) : Algebra ℚ (Jet p n) :=
  Algebra.compHom _ (algebraMap _ ℚ_[p])

abbrev GJet (p : Nat.Primes) (n : ℕ) := C(GalAbs ℚ, Jet p n)

namespace GJet

variable (p : Nat.Primes) (n : ℕ)

/-- The algebraic constant family (inversely conjugated). -/
def embed : AlgebraicClosure ℚ →ₐ[ℚ] GJet p n :=
  RingHom.toRatAlgHom {
    toFun x := ⟨fun g =>
      algebraMap (PadicAlgCl p) _ ((ratPlace p).prolong ((g⁻¹) x)), by
        apply IsLocallyConstant.continuous
        exact ((gal_isLocallyConstant x).comp_continuous continuous_inv).comp
          (fun y => algebraMap (PadicAlgCl p) (Jet p n) ((ratPlace p).prolong y))⟩
    map_zero' := ContinuousMap.ext fun g => by simp
    map_one' := ContinuousMap.ext fun g => by simp
    map_add' x y := ContinuousMap.ext fun g => by simp
    map_mul' x y := ContinuousMap.ext fun g => by simp }

theorem embed_apply (x g) : embed p n x g =
    algebraMap (PadicAlgCl p) _ ((ratPlace p).prolong ((g⁻¹) x)) := rfl

/-- Residue at positive multiplicity. -/
def res [NeZero n] : GJet p n →ₐ[ℚ_[p]] C(GalAbs ℚ, Cp p) :=
  AlgHom.compLeftContinuous ℚ_[p] (Jet.θ.restrictScalars _) (Jet.continuous_θ p)

theorem res_apply [NeZero n] (x g) : res p n x g = Jet.θ (x g) := rfl

theorem res_embed [NeZero n] (x g) : res p n (embed p n x) g =
    algebraMap (PadicAlgCl p) _ ((ratPlace p).prolong ((g⁻¹) x)) :=
  by rw [res_apply, embed_apply, Jet.θ.commutes]

variable {p} {m n : ℕ}

def trunc (h : m ≤ n) : GJet p n →ₐ[ℚ_[p]] GJet p m :=
  AlgHom.compLeftContinuous ℚ_[p] ((Jet.trunc h).restrictScalars _) (Jet.continuous_trunc p h)

theorem trunc_apply (h : m ≤ n) (x : GJet p n) (g) :
    trunc h x g = Jet.trunc h (x g) := rfl

@[simp] theorem trunc_embed (h : m ≤ n) (x) :
    trunc h (embed p n x) = embed p m x := by
  apply ContinuousMap.ext; intro g
  rw [trunc_apply, embed_apply, embed_apply]
  exact ((Jet.trunc h).restrictScalars (PadicAlgCl p)).commutes _

variable (p)

theorem res_injective_one : Function.Injective (res p 1) :=
  fun _ _ h => ContinuousMap.ext fun g =>
    Jet.θ_injective_one p (congrArg (fun f => f g) h)

variable {p} [NeZero n]

theorem res_trunc [NeZero m] (h : m ≤ n) (x : GJet p n) :
    res p m (trunc h x) = res p n x := by
  apply ContinuousMap.ext; intro g
  rw [res_apply, trunc_apply, res_apply]
  obtain ⟨y,hy⟩ := Jet.surjective p n (x g)
  rw [← hy, AlgHom.commutes, Jet.θ_algebraMap, Jet.θ_algebraMap]

/-- At multiplicity at most two, the residue kernel is square-zero. -/
theorem square_zero (h : n ≤ 2) (x y : GJet p n)
    (hx : res p n x = 0) (hy : res p n y = 0) : x * y = 0 := by
  apply ContinuousMap.ext; intro g
  have aux (z : GJet p n) (hz : res p n z = 0) :
      ∃ a, algebraMap (BDRPlus p) _ (BDRPlus.t p * a) = z g := by
    obtain ⟨a,ha⟩ := Jet.surjective p n (z g)
    have ht : Jet.θ (z g) = 0 := congrArg (fun f => f g) hz
    rw [← ha, Jet.θ_algebraMap, ← Jet.t_dvd_iff] at ht
    obtain ⟨b,rfl⟩ := ht
    exact ⟨_, ha⟩
  obtain ⟨a,ha⟩ := aux _ hx; obtain ⟨b,hb⟩ := aux _ hy

  change x g * y g = 0
  rw [← ha, ← hb, ← map_mul, Jet.eq_zero, mul_mul_mul_comm, ← sq]
  exact (pow_dvd_pow _ h).trans (dvd_mul_right ..)

end GJet
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Hodge
