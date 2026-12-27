module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.RealizationBasic
public import OAI.NumberTheory.BirchSwinnertonDyer.CoeffBasic
public import Mathlib.NumberTheory.Padics.RingHoms


@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

namespace BSD.Common.OneMotive

open P4 _root_.Matrix Matrix

variable {Y : GS ℚ} {a : Shape} (M : OneMotive Y a)

/-- The endpoint in Y(ℚbar) obtained by dividing the logarithm
of v by n before exponentiating. This definition uses the fixed
complex embedding. Specified when Y is semiabelian. -/
def endpoint (n : ℕ) (v : M.shape → ℤ) : Y.pts (AlgebraicClosure ℚ) :=
  Classical.epsilon fun x =>
    Y.mapPts qbarComplex x = Y.expOver ℂ ((n : ℂ)⁻¹ • M.perZ v)

/-- Relation coding Galois transport. For fixed σ and v and positive n,
w is to be determined mod n, but we require *exact* equality on the
last block, as the endpoint also depends on that block integrally. -/
def Transform (σ : GalAbs ℚ) (n : ℕ) (v w : M.shape → ℤ) : Prop :=
  M.proj w = M.proj v ∧ M.endpoint n w = σ • M.endpoint n v

/-- An integral matrix effecting Galois transport at level n. -/
def TransformMat (σ : GalAbs ℚ) (n : ℕ) (X : Matrix M.shape M.shape ℤ) : Prop :=
  ∀ v, M.Transform σ n v (X *ᵥ v)

namespace Coefficient

/-- Data to define a coefficient on a given shape s. -/
structure Data (s : Shape) where
  conj : Matrix s s ℤ
  act (p : Nat.Primes) : GalAbs ℚ →* Matrix s s ℤ_[p]
  continuous_act (p : Nat.Primes) : Continuous (act p)
  act_conj (p : Nat.Primes) : act p qbarConj = conj.castInt ℤ_[p]

instance (s : Shape) : Nonempty (Data s) := by
  exact ⟨⟨1, fun _ =>
    { toFun := fun _ => 1
      map_one' := rfl
      map_mul' := fun _ _ => (one_mul _).symm },
    fun _ => continuous_const, fun _ => (castInt_one _).symm⟩⟩

/-- Characterizing condition for the actions. -/
def Spec (d : Data M.shape) : Prop :=
  ∀ (p : Nat.Primes) (σ : GalAbs ℚ) (k : ℕ) (X : Matrix M.shape M.shape ℤ),
    M.TransformMat σ ((p : ℕ) ^ k) X →
      (d.act p σ).map (PadicInt.toZModPow k) = X.castInt _

def chosen : Data M.shape := Classical.epsilon (Spec M)

end Coefficient

/-- The coefficient system of M, indexed by `M.shape`.
Its actions have specified meaning when Y is semiabelian.
-/
@[instance_reducible] def cof : Coeff where
  ι := M.shape
  conj := (Coefficient.chosen M).conj
  act := (Coefficient.chosen M).act
  continuous_act := (Coefficient.chosen M).continuous_act
  act_conj := (Coefficient.chosen M).act_conj

lemma cof_ι : M.cof.ι = M.shape := rfl

lemma Coefficient.spec_of_exists (h : ∃ d, Spec M d) (p : Nat.Primes)
    (σ : GalAbs ℚ) (k : ℕ) (X : Matrix M.shape M.shape ℤ)
    (hX : M.TransformMat σ ((p : ℕ) ^ k) X) :
    (M.cof.act p σ).map (PadicInt.toZModPow k) = X.castInt _ :=
  Classical.epsilon_spec h p σ k X hX

end BSD.Common.OneMotive

namespace BSD.Common.GS

/-- Absolute coefficient system. -/
abbrev cof (Y : GS ℚ) : P4.Coeff := Y.emptyMotive.cof

lemma cof_ι (Y : GS ℚ) : Y.cof.ι = Y.cofShape := rfl

end BSD.Common.GS

end OAI.NumberTheory.BirchSwinnertonDyer
