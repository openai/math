module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Timepiece.Escapement.Ramp.Carrier.Lease.Index
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Timepiece.Comb.Independence


@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Timepiece.Escapement.Ramp
open _root_.CategoryTheory CategoryTheory Limits BSD.SharedCat
open scoped Classical

open BSDSpec.Timepiece.Comb FM Finset

variable {C : Type*} [Category* C] [Abelian C] [Length C] [Length.Complete C] {W : C}
  {G : Grid (End W)} {P : G.Pair} {V : WSys C} {c : Carrier P V}
  {r : ℝ} {U : Slot P r} {ι : Type} [Fintype ι] [DecidableEq ι] {s : ι → ℝ}
  {D : ∀ j, Slot P (s j)} {L : V.Roster ι} {M : ℝ}

/-- Defect of restriction on the entire step at `a`. -/
theorem Carrier.Lease.stepDefect (h : c.Lease U D L M) (S : Split U D) (a : ℝ) :
    RankEq (Energy.stepDefect D a) (density len P * L.index univ) := by
  have hw : ∑ j, s j = r := by
    simpa only [WSys.Roster.width, h.rates] using h.total
  obtain ⟨h₁, h₂, _⟩ := Energy.index_windows S (h.cost S)
    (fun j ↦ (h.branch j).regular.nonneg) hw
    (mul_nonneg (sub_nonneg.mpr h.law.margin) h.front.regular.nonneg) (a := a) le_rfl
  have e : density len P * L.index univ = Energy.colength D := by
    linear_combination h₂.unique (h.rank le_rfl)
  rwa [e]

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Timepiece.Escapement.Ramp
