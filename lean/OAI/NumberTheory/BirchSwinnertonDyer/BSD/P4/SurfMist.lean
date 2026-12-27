module
public import OAI.NumberTheory.BirchSwinnertonDyer.SimpleFunc
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Defs

/-!
# Simple functions on phase, valued in Ainf
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4
open Common.Hodge P3 _root_.MeasureTheory MeasureTheory

/-- Simple functions on phase, valued in Ainf. -/
abbrev Mist (p : Nat.Primes) := SimpleFunc (Phase p) (AInf p)

namespace Mist

def z (p : Nat.Primes) : Mist p :=
  SimpleFunc.const (Phase p) (AInf.z p)

def red (p : Nat.Primes) (n : ℕ) :
    Mist p →+* SimpleFunc (Phase p) (WInt p n) :=
  SimpleFunc.mapRingHom (WInt.map p n)

variable {p : Nat.Primes}

@[simp] lemma z_apply (θ : Phase p) :
    z p θ = AInf.z p := rfl

lemma red_apply (n) (a : Mist p) (θ) :
    red p n a θ = WInt.map p n (a θ) := rfl

lemma red_z (p : Nat.Primes) (n) :
    red p n (z p) = SimpleFunc.const (Phase p) (WInt.z p n) := rfl

lemma red_surjective (p : Nat.Primes) (n) : Function.Surjective (red p n) :=
  SimpleFunc.map_surjective_of_surjective WInt.map_surjective

lemma red_eq_zero (n) (a : Mist p) :
    red p n a = 0 ↔ (p : Mist p)^n ∣ a := by
  rw [SimpleFunc.dvd_iff]
  simp [DFunLike.ext_iff, red_apply, WInt.map_eq_zero]

lemma reduce_red {m n} (h : m ≤ n) (a : Mist p) :
    SimpleFunc.mapRingHom (WInt.reduce h) (red p n a) = red p m a :=
  SimpleFunc.ext fun _ => WInt.reduce_map h _

lemma z_pow_dvd (n) (a : Mist p) :
    z p ^ n ∣ a ↔ ∀ θ, AInf.z p ^ n ∣ a θ := by
  rw [SimpleFunc.dvd_iff]
  simp

variable (p)

lemma algebraMap_apply (x : ℤ_[p]) (θ) :
    algebraMap _ (Mist p) x θ = algebraMap _ _ x := rfl

lemma red_algebraMap (n) (x : ℤ_[p]) :
    red p n (algebraMap _ _ x) = algebraMap _ _ x :=
  SimpleFunc.ext fun _ => (IsScalarTower.algebraMap_apply _ _ _ x).symm

end Mist
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4
