module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.CycloDefs
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.CRep.CRep
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.FieldBasic
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.PadicContinuous

/-!
# Tate twists

`tateChar K p R n`, `tateZ K p n`, `tateQ K p n`, `CRep.tateTwist`.
-/

public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common

variable (K : Type) [Field K]
variable (p : Nat.Primes) (R : Type) [CommRing R] [TopologicalSpace R]
  [Algebra ℤ_[p] R] [ContinuousSMul ℤ_[p] R]

def tateChar (n : ℤ) : GalAbs K →ₜ* R where
  toFun g := algebraMap ℤ_[p] R (cyc K p g ^ n : ℤ_[p]ˣ)
  map_one' := by simp
  map_mul' := by simp [mul_zpow]
  continuous_toFun := by
    have := cyc_continuous K p
    fun_prop

lemma tateChar_apply (n : ℤ) (g : GalAbs K) :
    tateChar K p R n g = algebraMap ℤ_[p] R (cyc K p g ^ n : ℤ_[p]ˣ) := by rfl


lemma tateChar_zero (g : GalAbs K) : tateChar K p R 0 g = 1 := by simp [tateChar_apply]

lemma tateChar_one (g : GalAbs K) :
    tateChar K p R 1 g = algebraMap ℤ_[p] R (cyc K p g) := by simp [tateChar_apply]

lemma tateChar_add (m n : ℤ) (g : GalAbs K) :
    tateChar K p R (m + n) g = tateChar K p R m g * tateChar K p R n g := by
  simp [tateChar_apply, zpow_add]

lemma isUnit_tateChar (n : ℤ) (g : GalAbs K) : IsUnit (tateChar K p R n g) :=
  (Group.isUnit g).map _

abbrev tateZ (n : ℤ) : CRep ℤ_[p] (GalAbs K) :=
  .line (tateChar K p ℤ_[p] n)

abbrev tateQ (n : ℤ) : CRep ℚ_[p] (GalAbs K) :=
  .line (tateChar K p ℚ_[p] n)

lemma tateZ_ρ (n : ℤ) (g : GalAbs K) (x : ℤ_[p]) :
    (tateZ K p n).ρ g x = tateChar K p ℤ_[p] n g * x := rfl
lemma tateQ_ρ (n : ℤ) (g : GalAbs K) (x : ℚ_[p]) :
    (tateQ K p n).ρ g x = tateChar K p ℚ_[p] n g * x := rfl

namespace CRep

variable {K R}
open CategoryTheory

section Twist
variable (V : CRep R (GalAbs K)) [ContinuousSMul R V]

abbrev tateTwist (n : ℤ) : CRep R (GalAbs K) :=
  V.twist (tateChar K p R n)


lemma tateTwist_ρ (n : ℤ) (g : GalAbs K) (x : V) :
    (V.tateTwist p n).ρ g x = tateChar K p R n g • V.ρ g x := rfl

abbrev tateTwistIso (m n k : ℤ) (h : m+n=k) :
    (V.tateTwist p m).tateTwist p n ≅ V.tateTwist p k where
  hom := ⟨LinearMap.id, fun g x => by
    subst k; rw [LinearMap.id_apply, LinearMap.id_apply, tateTwist_ρ, tateTwist_ρ, tateTwist_ρ,
      smul_smul, tateChar_add, mul_comm], continuous_id⟩
  inv := ⟨LinearMap.id, fun g x => by
    subst k; rw [LinearMap.id_apply, LinearMap.id_apply, tateTwist_ρ, tateTwist_ρ, tateTwist_ρ,
      smul_smul, tateChar_add, mul_comm], continuous_id⟩
  hom_inv_id := rfl
  inv_hom_id := rfl

abbrev tateTwistZeroIso : V.tateTwist p 0 ≅ V where
  hom := ⟨LinearMap.id, fun g x => by
    rw [LinearMap.id_apply, LinearMap.id_apply, tateTwist_ρ, tateChar_zero, one_smul], continuous_id⟩
  inv := ⟨LinearMap.id, fun g x => by
    rw [LinearMap.id_apply, LinearMap.id_apply, tateTwist_ρ, tateChar_zero, one_smul], continuous_id⟩
  hom_inv_id := rfl
  inv_hom_id := rfl


variable {V} {W : CRep R (GalAbs K)} [ContinuousSMul R W]

abbrev Hom.tateTwist (n : ℤ) (f : V ⟶ W) :
    V.tateTwist p n ⟶ W.tateTwist p n :=
  f.twist (tateChar K p R n)


variable (V)
variable {L : Type} [Field L]
variable (φ : GalAbs L →ₜ* GalAbs K)

abbrev tateTwistRes (hφ : ∀ g, cyc K p (φ g) = cyc L p g) (n : ℤ) :
    (V.tateTwist p n).res φ ≅ (V.res φ).tateTwist p n where
  hom := ⟨LinearMap.id, fun g x => by
    change (V.tateTwist p n).ρ (φ g) x = _
    rw [LinearMap.id_apply, tateTwist_ρ, tateTwist_ρ, tateChar_apply, tateChar_apply, hφ]; rfl,
    continuous_id⟩
  inv := ⟨LinearMap.id, fun g x => by
    change _ = (V.tateTwist p n).ρ (φ g) x
    rw [LinearMap.id_apply, tateTwist_ρ, tateTwist_ρ, tateChar_apply, tateChar_apply, hφ]; rfl,
    continuous_id⟩
  hom_inv_id := rfl
  inv_hom_id := rfl

end Twist

variable [IsTopologicalRing R]
  (V : CRep R (GalAbs K)) [Module.Free R V] [Module.Finite R V] [IsModuleTopology R V]
open scoped BSD.ModuleTop

/-- Tate dual. Underlying module is `Module.Dual R V`. -/
abbrev tateDual : CRep R (GalAbs K) := V.dual.tateTwist p 1

lemma tateDual_ρ (g : GalAbs K) (x : Module.Dual R V) (v : V) :
    ((V.tateDual p).ρ g x) v = tateChar K p R 1 g * x (V.ρ g⁻¹ v) := rfl

lemma tateDual_ρ_apply (g : GalAbs K) (x : Module.Dual R V) (v : V) :
    ((V.tateDual p).ρ g x) (V.ρ g v) = tateChar K p R 1 g * x v := by
  rw [tateDual_ρ, ← Module.End.mul_apply, ← map_mul, inv_mul_cancel, map_one, Module.End.one_apply]


abbrev toTateDoubleDual : V ≅ (V.tateDual p).tateDual p :=
  isoOfRepEquiv { Module.evalEquiv R V with
    isIntertwining' := fun g => LinearMap.ext fun x => LinearMap.ext fun l => by
      change l (V.ρ g x) = tateChar K p R 1 g * (((V.tateDual p).ρ g⁻¹ l) x)
      rw [tateDual_ρ, inv_inv, ← mul_assoc, ← map_mul, mul_inv_cancel, map_one, one_mul] }

variable {V} {W : CRep R (GalAbs K)} [Module.Free R W] [Module.Finite R W]
  [IsModuleTopology R W]

abbrev Hom.tateDual (f : V ⟶ W) :
    W.tateDual p ⟶ V.tateDual p :=
  f.dual.tateTwist p 1

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.CRep
