module

public import OAI.NumberTheory.Langlands.BlochKato.SR.Shine
import OAI.NumberTheory.Langlands.BlochKato.Cal.Exposure.ExposureLaw

/-!
# Moulds for taking exposures

Marker charts at a lantern, camera-ready and admitting calibrated
wiring. Here we have them on passive markers (the direct furnishings
of the loom), including in the presence of arbitrary background states.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.BlochKato.SR

open Filter
open scoped Topology

open _root_.MeasureTheory EN Lab Cal
open scoped ENNReal

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K]
  {n m : ℕ} {B : Movie K n m} {S : Roll K}
  {T : Screen B S} {a : T.R}

open Probability.Langlands.Cov

variable {I : Type} {U : UFrame I}

namespace Lantern

variable (l : Lantern T U)
    {ι : Type} [Fintype ι] [DecidableEq ι]
    {L H : I → Lab finiteKit}

/-- Chart trace -/
abbrev Trace (L : I → Lab finiteKit) (ι : Type) :=
  ∀ i, Point ι → State (l.X i) (L i)

/-- Reward on the chart, word-normalized -/
abbrev snap (x : l.Trace L ι) :=
  snapshot U (speed n) l.w.e l.w.atPhase x

structure Mould (α : Stack (Blocks n T.top) ι)
    (x : l.Trace L ι) (p : Cal.Ports L ι l.Letter) : Prop where
  light : l.Illuminated
  view : Exposure U (speed n) l.w.e l.w.atPhase x
  dock : Dockable l.X (speed n) l.circuit α (l.snap x) p

lemma Illuminated.right [Hearing] {l : Lantern T U} (h : l.Illuminated)
    (α : Stack (Blocks n T.top) ι)
    (x : ∀ i, State (l.X i) (L i)) :
    l.Mould α (L := fun i => (L i).prod (Cal.Strip (l.Letter i) ι))
      (fun i Q => x i ⊗ₑ l.loom i α Q) (fun _ => Port.right) :=
  ⟨h,(h.hears.exposure α).right x,h.heard.dock_right α x⟩

lemma Illuminated.gate [Hearing] {l : Lantern T U} (h : l.Illuminated)
    (α : Stack (Blocks n T.top) ι)
    (x : ∀ i, State (l.X i) (H i))
    (g : ∀ i, Gate ((H i).prod (Cal.Strip (l.Letter i) ι)) (L i)) :
    l.Mould α (fun i Q => push (g i) (x i ⊗ₑ l.loom i α Q))
      (fun i => Port.right.pull (g i).symm.toEquiv) :=
  ⟨h,(h.right α x).view.gate g, h.heard.dock_gate α x g⟩

namespace Mould
variable {l} {α : Stack (Blocks n T.top) ι}
    {x : l.Trace L ι} {p : Cal.Ports L ι l.Letter}
    (h : l.Mould α x p) {t : Probes L}
include h

lemma sees (ht : Moderate U.f l.X t) (P Q) :
    Tendsto (fun i => l.w.K t i (x i Q) - l.w.K t i (x i P)) U.f
      (𝓝 (l.snap x t Q * speed n - l.snap x t P * speed n)) := by
  rw [←sub_mul,mul_comm]
  exact h.view.tendsto_sub ht P Q

lemma response [Compression] {d} (fit : Fits U.f l.X p t d) :
    Reaction l.circuit α p t d (l.snap x t) :=
  Compression.reaction h.light.rate h.dock fit

end Mould
end Lantern
end OAI.NumberTheory.Langlands.BlochKato.SR
