module
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FifthPlantBase

/-!
# Estimates for supplied runs

Rough plant disk (`PlantOK`):

* Executes with cuts plugged as prescribed; all oscillator cuts matched.
* Plots, including the journal.
* Lipschitz on the disk in circuit prices, including on each cell's
  residual at its floor price minus `stepLoss`.

Plot closure is available on the *whole* rough disk and the
hypotheses for the Lipschitz estimate are scaled accordingly.

See `Plant.Supply`; proof in `Plant.Journal`.
-/

public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors

set_option autoImplicit false

section
namespace Ep

open Fifth
variable [Epoch]

/-- Rough plant estimates. -/
structure PlantStats (x : ℝ) (W : ℋ Witness) (f : ℋ LF) (d : ℋ Cuts) : Prop where
  exec : Exec x (plantRun W f d)
  supply : HasSupply layout W (plantRun W f d)
  reply : Cuts.OK x (-derating-runBudget) (plantRun W f d).reply
  joined {sock : ℋ Socket} (hs : Live sock)
      (hne : Ev (¬∃ i, used i ∧ sock = jack i)) :
    K.TSimilar ((plantRun W f d).take sock) ((plantRun W f d).give sock)
  band {p : ℝ} {c : ℋ Cell} (hc : Ev c.Ok) (hp : Ev (p ≤ c.zone.floor)) :
    (Cell.view c).Band 0 x (stepLoss-p) ((plantRun W f d).residue c)

/-- Plots through to fields. -/
structure PlantPlots (m : PlotKind) (r : ℋ (ℝ → Run)) : Prop extends RunPlots m r where
  reply (o : ℋ Bus.Out) : K.TPlots m (fun t => (r t).reply o)
  journal {c : ℋ Cell} (hc : Ev c.Ok) (tag : FieldTag) :
    EntryPlots (Cell.view c) m (fun t => (r t).journal c tag)
  residue {c : ℋ Cell} (hc : Ev c.Ok) :
    (Cell.view c).Plot m (fun t => (r t).residue c)

/-- Difference estimates given cost z on difference of inputs
measured in rough plant disk units. -/
structure PlantDiff (z : ℝ) (r r' : ℋ Run) : Prop where
  take {sock : ℋ Socket} (hs : Live sock) :
    K.TPays (z-runBudget) (r.take sock - r'.take sock)
  give {sock : ℋ Socket} (hs : Live sock) :
    K.TPays (z-runBudget) (r.give sock - r'.give sock)
  reply (o : ℋ Bus.Out) :
    K.TPays (z-runBudget-derating) (r.reply o - r'.reply o)
  residue {p : ℝ} {c : ℋ Cell} (hc : Ev c.Ok) (hp : Ev (p ≤ c.zone.floor)) :
    (Cell.view c).Bd (stepLoss-z-p) (r.residue c - r'.residue c)

/-- Plant disk theorem for any certified program. -/
class SupplyKit : Prop where
  jack_open {i : ℋ Bus.Out} (hi : Ev (used i)) : OpenSocket (jack i)
  jack_take (W : ℋ Witness) (f : ℋ LF) (d : ℋ Cuts) {i : ℋ Bus.Out} (hi : Ev (used i)) :
    Ev ((plantRun W f d).take (jack i) = K.val ^ (-derating) • d i)

  stats {x : ℝ} {W : ℋ Witness} {f : ℋ LF} {d : ℋ Cuts} (h : PlantOK x W f d) :
    PlantStats x W f d
  plots {x : ℝ} {m : PlotKind} {W : ℋ Witness} {f : ℋ (ℝ → LF)} {d : ℋ (ℝ → Cuts)}
      (h : ∀ t : ℋ ℝ, K.PlotDom m t → PlantOK x W (f t) (d t))
      (hf : lfView.Plot m f)
      (hd : ∀ o : ℋ Bus.Out, K.TPlots m (fun t => d t o)) :
    PlantPlots m (fun t => plantRun W (f t) (d t))
  lip {x z : ℝ} {W : ℋ Witness} {f f' : ℋ LF} {d d' : ℋ Cuts}
      (h : PlantOK x W f d) (h' : PlantOK x W f' d')
      (hf : lfView.Bd (-z-0.01*b) (f - f'))
      (hd : ∀ o : ℋ Bus.Out, K.TPays (z-derating) (d o - d' o)) :
    PlantDiff z (plantRun W f d) (plantRun W f' d')

end Ep
end

namespace Fifth.Run
open Ep
variable [Epoch] [Designed] (r : ℋ Run)

/-- Log on a gate step. -/
theorem journal_gate {g : ℋ Gate} (hg : OnBoard g) {c : ℋ Cell}
    (h : Ev (c.vertex = .gate g.addr)) :
    Ev (r.journal c = c.run r.lf (g.unprice (r.input g c.ep))) := by
  evt [hg, h, design_ok.wired] with hg h w
  change c.run _ (r.cutData c.vertex c.ep) = _
  rw [h, cutData, w.get_addr hg]
  rfl

omit [Designed] in
/-- Log on a print vertex. -/
theorem journal_print {k : ℋ Bool} {c : ℋ Cell}
    (h : Ev (c.vertex = .print k)) :
    Ev (r.journal c = c.run r.lf (r.printInput k c.ep)) := by
  evt [h]
  change c.run _ (r.cutData c.vertex c.ep) = _
  rw [h]
  rfl

end Fifth.Run

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors
