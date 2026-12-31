module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Jewel.Typhoon

/-! # Chronology at a bad sequence -/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Jewel

open scoped Ac

open _root_.CategoryTheory LatticeModifications Emission Supply Diagonal Caravel PIT Filter Bench

variable {K : Ac.{0}} [Tensor K] {σ : SpoolData K} {S : Store.{0}}
  {s : Stage σ S} [QLinear s.D.C] [Wires.ExtensionKit.{0, 0}] [Serre.Available.{0}]
  {y : Yard s}
open Topology

/-- The width-choice frame. -/
def fetch : UFrame ℕ := ⟨Ultrafilter.of atTop⟩

omit [Wires.ExtensionKit] [Serre.Available] in
theorem fetch_atTop : fetch.f ≤ atTop := Ultrafilter.of_le _

namespace Quay

variable (x : Quay y)

/-- M months. -/
abbrev Months := Σ _ : ℕ, x.I
abbrev Slow := Σ _ : x.I, x.Months
abbrev Rows := Σ _ : x.I, ℕ

abbrev months : UFrame x.Months := fetch.bind fun _ => x.U
abbrev slow : UFrame x.Slow := x.U.bind fun _ => x.months
abbrev rows : UFrame x.Rows := x.U.bind fun _ => fetch

abbrev swell : (x.rows.bind (fun _ => x.U)).Reindex x.slow where
  toFun b := ⟨b.1.1, b.1.2, b.2⟩
  tendsto' := fun _ h => h

abbrev fold (b : x.Slow) : Σ _ : x.Rows, x.I := ⟨⟨b.1, b.2.1⟩, b.2.2⟩

omit [Wires.ExtensionKit] [Serre.Available] in
theorem bijective : Function.Bijective x.swell :=
  ⟨fun _ _ h => congrArg x.fold h, fun b => ⟨x.fold b, rfl⟩⟩

end Quay

namespace Typhoon

variable {x : Quay y} (t : Typhoon x)

abbrev width (m : x.Months) := t.d m.1

theorem width_zero : Tendsto (fun m => (t.width m).val) x.months.f (𝓝 0) := by
  refine t.thin.comp (f := Sigma.fst) (Tendsto.mono_right ?_ fetch_atTop)
  intro W h
  change ∀ᶠ j in fetch.f, ∀ᶠ _ in x.U.f, j ∈ W
  exact Eventually.mono h fun _ hh => .of_forall fun _ => hh

abbrev outer : Lock y := ⟨x.Slow, x.slow, fun i => t.width i.2⟩

/-- Slow officers: records appointed in the original year. -/
abbrev old : t.outer.Officers := fun i => x.m i.1
/-- Swift officers: records appointed in the last year. -/
abbrev swift : t.outer.Officers := fun i => x.m i.2.2

/-- Rows of the Swift slot. -/
abbrev row (b : x.Rows) : Lock y := x.lock (t.d b.2)

end Typhoon

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Jewel
