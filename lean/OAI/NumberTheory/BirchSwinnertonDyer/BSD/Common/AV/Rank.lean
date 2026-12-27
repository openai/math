module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.MWBasis
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GeoBasic
public import Mathlib.NumberTheory.NumberField.Basic
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.CoreB.Descent.Descent

/-!
# Mordell–Weil group: rank and torsion order
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common

open scoped TensorProduct

namespace AV

variable {K L : Type} [Field K] [Field L]

/-- Mordell–Weil rank (for use over number fields). -/
def rank (A : AV K) : ℕ := Module.finrank ℤ (A.pts K)

/-- Size of the rational torsion subgroup (for use over number fields). -/
def torsCount (A : AV K) : ℕ := Nat.card (Submodule.torsion ℤ (A.pts K))

/-- The Mordell–Weil theorem. -/
theorem mordellWeil (K : Type) [Field K] [NumberField K] (A : AV K) :
    Module.Finite ℤ (A.pts K) := by
  exact CoreB.Descent.mordellWeil K A

theorem fg [NumberField L] (A : AV K) (f : K →+* L) : Module.Finite ℤ (A.pt f) :=
  mordellWeil L (A.bc f)

attribute [local instance] fg

theorem rank_congr (A : AV K) (B : AV L) (e : A.pts K ≃+ B.pts L) : A.rank = B.rank :=
  (e.toIntLinearEquiv : A.pts K ≃ₗ[ℤ] B.pts L).finrank_eq

theorem torsCount_congr (A : AV K) (B : AV L) (e : A.pts K ≃+ B.pts L) :
    A.torsCount = B.torsCount :=
  card_torsion_eq e

variable [NumberField K] (A : AV K)

theorem finite_torsion : Finite (Submodule.torsion ℤ (A.pts K)) := Common.finite_torsion _

theorem torsCount_pos : 0 < A.torsCount :=
  have := A.finite_torsion
  Nat.card_pos

theorem exists_isMWBasis : ∃ P : Fin A.rank → A.pts K, IsMWBasis P :=
  Common.exists_isMWBasis _

theorem exists_isMWBasis_of_rank {n : ℕ} (h : A.rank = n) :
    ∃ P : Fin n → A.pts K, IsMWBasis P := h ▸ A.exists_isMWBasis

theorem finrank_tensor_pts (S : Type*) [CommRing S] [Algebra ℚ S] [Nontrivial S] :
    Module.finrank S (S ⊗[ℤ] A.pts K) = A.rank :=
  finrank_baseChange_int S

end AV

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common
