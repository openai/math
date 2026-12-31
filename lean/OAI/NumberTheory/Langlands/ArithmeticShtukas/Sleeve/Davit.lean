module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Sleeve.API
public import OAI.NumberTheory.Langlands.LatticeModifications.Sweep.Inn
import OAI.NumberTheory.Langlands.MassBasic
import OAI.NumberTheory.Langlands.DG.DMap.DMapExact

/-!
# Stations for running a sleeve

The workspace together with coefficients, periods and discrepancy is called
a davit. It does **not** fix the choice of Γ. One can choose X and Y readings
at each step (possibly using a newly chosen activation). The gap mechanics
only see the persistent dial, price family and homes.
-/

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Sleeve

open LatticeModifications.Sweep _root_.CategoryTheory UpperHalfPlane

-- As for `Trusted.roll`, but use shift invariance directly to not
-- require book bounds on the choice of gamma.
private lemma rolls {X : Berth} (b : X.TruePrice) (z : ℍ) (R) : (X.port z R).Roll := by
  intro n e h v pay i
  change Debit _ _ _ _ _ at pay ⊢
  induction pay with
  | @narrow _ _ Y p slim m a =>
    refine .narrow (p := p + i) ⟨?_, ?_⟩ ?_ ?_
    · rw [add_sub_right_comm, ge_shift]; exact slim.1
    · rw [add_right_comm, low_shift]; exact slim.2
    · rwa [mass_shift]
    · intro η f hη test
      refine le_of_eq_of_le ?_ (a _ _ hη test)
      obtain ⟨g, _, _, rfl⟩ := test
      exact (g.Q.mass_iso (((b z).exact.comp g.G.exact).shift Y i).some).trans (mass_shift ..)
  | cone t _ _ j k => exact .cone (t.shift i) j k
  | mono _ j k h => exact h.mono j k
  | iso _ j h => exact h.iso (TriCat.shift_iso j i).some

@[expose] public section
noncomputable section

/-- An effective station with specified discrepancy, but without choice of readings. -/
structure Davit where
  Act : TriCat.{0}
  P : ℍ → Price Act
  Coef : TriCat.{0}
  Q : Price Coef
  dial : Dial
  home : ℚ → Set dial.C.Obj
  enter : Act ⥤ dial.C.Obj
  view (z) : (P z).Display (dial.price z) enter
  loom : Loom (P I)
  fee : dial.C.triCat → ℝ
  charge : IsCharge fee

namespace Davit

open ArithmeticGeometry.Langlands

variable (X : Davit)

abbrev Reading := ℚ → X.Act ⥤ X.Coef

def y : X.Act → ℝ := X.fee ∘ X.enter.obj

lemma charge_y : IsCharge X.y :=
  fun _ _ _ h => X.charge (h.map (X.view I).exact)

abbrev slot (Γ : X.Reading) : Slot.RatSlot := ⟨X.Act, X.P, X.Coef, X.Q, Γ⟩

abbrev inn (Γ : X.Reading) : Inn :=
  ⟨⟨X.slot Γ, X.dial, X.enter⟩, X.home⟩

-- Public lemma so `shelf` can be exposed.
lemma roll (Γ : X.Reading) (r : Schedule) (n : ℕ) : ((X.inn Γ).port r n).Roll :=
  rolls (X := (X.inn Γ).toBerth) X.view (r.z _) ((X.inn Γ).stand r n)

def shelf (Γ : X.Reading) (r : Schedule) (n : ℕ) : Shelf where
  X := X.slot Γ
  port := (X.inn Γ).port r n
  roll := X.roll Γ r n
  loom := X.loom
  y := X.y
  charge := X.charge_y

end Davit
