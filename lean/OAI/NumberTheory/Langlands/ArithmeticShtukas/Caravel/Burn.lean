module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Caravel.Alarm
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Caravel.Plan.Engine
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Confluence.Filament

/-! # A burn of sparks -/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Caravel

open _root_.CategoryTheory


open LatticeModifications Emission Diagonal

variable {K : Ac.{0}} [Tensor K] {σ : SpoolData K} {S : Store.{0}}
  {s : Stage σ S} [QLinear s.D.C] [Wires.ExtensionKit.{0, 0}] [Serre.Available.{0}]

open Filter Topology Confluence Bench
open scoped Ac

variable {x : Plan s} {q : Budget} {j : x.Battery} {P B : x.Cargo}

namespace Plan

/-- A spark pair is chosen for each slow index and angle. Its region of first
resort is the whole seed. The reserve for acceleration will be chosen later. -/
abbrev Sparks (q : Budget) (j : x.Battery) (P B : x.Cargo) (i : x.tide.Slow) :=
  Crack (j i.2) (q.depth (x.width i.2)) x.seed (P.X i.1) (B.X i.1)

structure Burn (q : Budget) (j : x.Battery) (P B : x.Cargo) where
  spark (i : x.tide.Slow) : s.I → Sparks q j P B i
  small (i) : Tendsto (fun a => (spark i a).flaw) s.U.f (𝓝 0)

abbrev Burn.leading (c : Burn q j P B) (i) (a) :=
  (c.spark i a).liveL

end Plan

namespace Chart
variable {z : Chart x} {a : x.Flag} {h : x.Helm} {u : z.slow.Rate}
  {g : z.Gust h} {l : z.Live a}
  [Brew]

def Alarm.Lit (A : Alarm q g l u P B) (r : s.Repeat) (c : Plan.Burn q j P B) : Prop :=
  ∃ w : Thread.Arr P.slow P.slow,
    (∀ i, (w i).IsIso) ∧ Thread.Supported x.slow.portside w ∧
    ∀ᶠ (i : x.tide.Slow) in x.tide.slow.f, Replays r (X := P.X i.1) (Y := B.X i.1)
      (w i ≫ₐ A.n i ≫ₐ A.f i) (c.leading i)

end Chart
end OAI.NumberTheory.Langlands.ArithmeticShtukas.Caravel
