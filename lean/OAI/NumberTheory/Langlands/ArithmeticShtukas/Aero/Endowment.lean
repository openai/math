module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Aero.Wages
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Estate.MotionLaw
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.MotionKit
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Aero.Bourse
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Day
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Gov.Radiant.Doors

/-!
# Estate escrow on a sunny street
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Aero

open LatticeModifications

variable {F : Type} [Field F] [NumberField F] {g : Config F}
variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Evaluators K]

open Supply Emission
open scoped MotionKit

variable {L : Ac.{0}} [Tensor L] [Serre.Available.{0}]
variable {s : Street g K L}

private theorem toUnary {D : Depot L} {R : RGov g K L}
    {d : District g (Acre g K) MainIdx} (h : R.Radiant D mainU d) :
    R.Unary D mainU d := by
  intro i p m col hp ha paint
  have eq (a) (mem : a ∈ ({m.card} : Deck mainU)) : a.shape = p.shape := by
    obtain ⟨b,⟨l,r⟩,-,e⟩ := ha.small a mem
    exact e.symm.trans (Finset.Subset.antisymm r l)
  have u : ({m.card} : Deck mainU).Under p.shape :=
    ⟨ha.valid, ⟨_,Finset.mem_singleton_self _⟩,
      fun a mem => (eq a mem).symm ▸ hp.eligible.nonempty, fun a mem => (eq a mem).le⟩
  exact h.nominal hp.eligible u ha.works hp (show p ≤ p from le_rfl) (fun a mem => (eq a mem).ge) paint

variable [MotionKit]

theorem openMarket (h : s.Sunny) : OpenMarket s where
  law := h.law
  market :=
    ⟨StandardLaw.main_valid,h.rUp,fun p ok =>
      ⟨(h.rRad (c := .absolute p) ok).matinee h.law.toBasicLaw (h.rUp.noon (c := .absolute p) ok),h.law.toBasicLaw,h.plus⟩⟩
  unary p ok := toUnary (h.rRad (c := .absolute p) ok)
  ovation _ := ⟨h.rOvation _ _⟩
  theta _ := h.theta _ _

theorem endowment [HasDonors g K]
    (law : ∀ e : Estate s, e.PayrollLaw) :
    EstateEscrow s := by
  intro h e₀ e o₀ o c₀ c cft₀ cft near₀ near
  exact escrow (x := wage e o c) (y := wage e₀ o₀ c₀) (openMarket h)
    ⟨near₀.fair,fun _ => (law e₀).velocity h cft₀ near₀ _ _⟩
    ⟨near.fair,fun _ => (law e).velocity h cft near _ _⟩
    ⟨fun _ => cft _ _,fun p => near.cash p.d p.good⟩

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Aero
