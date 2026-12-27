module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Coeff.Viscosity
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.CRep.Mag
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.ZWeight.Weight
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Coeff.Shower

/-!
# Strict frames in the rigid case
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Coeff
open Common
open Function
open Module hiding Finite
open ZWeight

variable {V : Coeff} {S : Finset Nat.Primes} {p q : Nat.Primes}

local notation "Γ" => GalAbs ℚ
local notation "K" => ℚ_[p]

lemma Rigid.full_iff (g : V.Rigid p) (hp : p ∈ S) (h : V.Small S p) :
    V.Full p ↔ (V.repS h).PrOK := by
  exact g.full_impl hp h

variable {ι : Type} {z : ι → GalAbs ℚ → V.ι → ℚ_[p]}

lemma Rigid.based [Finite ι] (g : V.Rigid p) (hp : p ∈ S) (h : V.Small S p)
    (hf : V.Full p) (card : Nat.card ι = Nat.card V.ι)
    (hz : ∀ i, z i ∈ V.sDrops p) (hi : LinearIndependent K z) :
    Based p (V.prLift h) z := by
  exact g.based_impl hp h hf card hz hi

lemma Mag_change [Fintype ι] [DecidableEq ι] {w : ι → Γ → V.ι → K}
    (h : V.Small S p) (hz : Based p (V.prLift h) z)
    (D : Matrix ι ι K) (hw : ∀ j, w j = ∑ i, D i j • z i) (hne : D.det ≠ 0) :
    V.Mag S p w = V.Mag S p z + D.det.valuation := by
  rw [V.Mag_eq_weight _ _ _ h, V.Mag_eq_weight _ _ _ h, (hz.change_matrix D hw hne).2]
  abel

lemma Mag_scale [Fintype ι]
    (h : V.Small S p) (hz : Based p (V.prLift h) z)
    (r : ι → K) (hr : ∀ i, r i ≠ 0) :
    V.Mag S p (fun i => r i • z i) = V.Mag S p z + (∏ i, r i).valuation := by
  rw [V.Mag_eq_weight _ _ _ h, V.Mag_eq_weight _ _ _ h, (hz.scale r hr).2]
  abel

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Coeff
