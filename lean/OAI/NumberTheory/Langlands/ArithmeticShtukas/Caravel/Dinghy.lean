module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Caravel.Chart.Boathouse
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Double.Cabin

/-! # Using Cabin to dock -/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Caravel

open _root_.CategoryTheory

open LatticeModifications Emission Diagonal Double PIT

variable {K : Ac.{0}} [Tensor K] {σ : SpoolData K} {S : Store.{0}}
  {s : Stage σ S} [QLinear s.D.C] [Wires.ExtensionKit.{0, 0}] [Serre.Available.{0}]
  {x : Plan s} {z : Chart x} {a : x.Flag} {l : z.Live a} {f : z.Fees} {k : ℝ}

theorem dock_of_cabin (clear : z.Clearance l)
    (cabins : ∀ d (o : z.Oar d),
      ∃ c : Cabin s.D (l.trimmed d) o (z.beacon d) d.val,
        c.toFrame.Sound (z.port d).price (f.port d) k) :
    Dock l f k := by
  refine ⟨clear, ?_⟩
  intro d r le gap
  obtain ⟨o, h⟩ := z.moored d le gap
  obtain ⟨c, g⟩ := cabins d o
  exact ⟨l.sounding o le h c.toFrame c.seat c.mirror c.fresh, g⟩

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Caravel
