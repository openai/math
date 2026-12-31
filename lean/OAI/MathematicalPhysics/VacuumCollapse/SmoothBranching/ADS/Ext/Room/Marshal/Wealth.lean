module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Room.Marshal.Receipt
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.RSiloCrownPrices
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Room.Marshal.Underwriting
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.MenuPrice

/-!
# Paying for the synthetic calls
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Room.Marshal

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

public section
noncomputable section

open Ultra ZoomCalc Radial Crown Counter

variable [Request] [Design] [Forecast] [Zoom]
variable {d : Docket} {i : Ink} {w : Year}

lemma Roster.Bills.dues {r : Roster} (b : r.Bills w) : w.netDues ≤ r.fare := by
  refine (r.meter w).net_le.trans (b.mileage.dues.trans ?_)
  eprice [r.y.pos]

lemma pay {β ρ : Type} (v : d.Valid) (b : d.Bills w) (hi : d.Usable i)
    {e : Terrain d.plan β ρ} {A}
    (u : User (d.table w e A)) (play : Screenplay d.plan β ρ)
    (c : Score.Cases β ρ) (t) (pen : ∀ j, play.program j c = i t j.stand j.cell)
    (symm : ∀ x, (play.bed c x).IsSymm) :
    u.WellPaid play.plays c where
  deposit :=
    { cap := fun _ h => h
      guest := fun h => (d.cells.no_guest h).elim
      tone := fun _ _ h => (d.cells.no_tone h).elim
      pen := fun j θ l s t z => by
        change Price _ (play.program j c _ _ _ _)
        rw [pen]
        exact ((Pigment.funded v b hi j l _).bound s t z).mono b.dues
      symmetric := fun {n} _ x => by
        change (Series.single 0 (play.bed c) n x).IsSymm
        by_cases h : n = 0
        · rw [h, Series.single_same]
          exact symm _
        · rw [Series.single_ne h]
          exact Matrix.isSymm_zero }
  bed {n} _ h := by
    change Price _ (Series.single 0 (play.bed c) n)
    rw [Series.single_ne h]
    exact Price.zero

lemma Docket.Trusted.wellPaid {W} {g : Sheet}
    (hg : d.Trusted g) (v : d.Valid) (b : d.Bills w) (hi : d.Usable i)
    (u : User (d.relay w W)) (c : Score.Cases ℕ Unit) :
    u.WellPaid (d.screenplay i g).plays c :=
  pay v b hi u _ c _ (fun _ => rfl) (fun _ => (hg.symm _).map _)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Room.Marshal
