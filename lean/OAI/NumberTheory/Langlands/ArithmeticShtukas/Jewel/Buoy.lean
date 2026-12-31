module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Jewel.Badge
public import OAI.NumberTheory.Langlands.LatticeModifications.Emission.EmissionBare
public import OAI.NumberTheory.Langlands.LatticeModifications.Emission.ScanLaw
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Caravel.Crew

/-! # Year-clocked scan at a lock -/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Jewel

open scoped Ac

open _root_.CategoryTheory LatticeModifications Emission Supply Diagonal Caravel PIT Filter Bench

variable {K : Ac.{0}} [Tensor K] {σ : SpoolData K} {S : Store.{0}}
  {s : Stage σ S} [QLinear s.D.C] [Wires.ExtensionKit.{0, 0}] [Serre.Available.{0}]
  {y : Yard s} {L : Lock y} {m : L.Officers}

open Topology

variable {J : Type} {W : UFrame J} {H : J → Type} {Z : ∀ j, UFrame (H j)}

namespace Buoy
variable (π : (W.bind Z).Reindex L.U)

abbrev row (j : J) : Lock y := ⟨H j, Z j, L.w ∘ π.piece j⟩

abbrev officer (m : L.Officers) (j : J) : (row π j).Officers := m.pull (π.piece j)

abbrev pier (m : L.Officers) (j : J) := (row π j).pier (officer π m j)

abbrev fleet (m : L.Officers) := (bareDepot K y.p.c).crowd L.years π y.p.F m

abbrev scan (m : L.Officers) := (bareDepot K y.p.c).scan L.years π y.p.F m

structure Floats (u : (L.pier m).Rate) (v : ∀ j, (pier π m j).Rate) : Prop where
  valid (j) : (pier π m j).Valid (v j)
  price :
    ∃ r : (fleet π m).book.C.Obj → ℝ,
      IsCharge (C := (fleet π m).book.C.triCat) r ∧
      (∀ X : (fleet π m).bup.pre.Obj,
        Tendsto (fun j => v j (X.1 j)) W.f (𝓝 (r ((fleet π m).bup.ob X)))) ∧
      (∀ X, r ((scan π m).obj X) = u X)

end Buoy
end OAI.NumberTheory.Langlands.ArithmeticShtukas.Jewel
