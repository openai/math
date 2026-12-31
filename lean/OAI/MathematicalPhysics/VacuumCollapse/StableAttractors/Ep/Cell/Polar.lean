module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Cell.FifthBeamScriptAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Cell.FifthBeamFlow -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FifthBeamReach -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.View.FifthCarrierRules -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.FifthPelInstallAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Pel.Moving -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Scale.FifthPlotCap -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FifthPlotPd -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.View.FourthViewAlgebra -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ladder.EpochPrice -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Accelerate -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcFastAdditive -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Price -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSymAlgebra

-- internal

/-!
# Plotting stage of polarization

Propagate plots on fields. Used to prove plot preservation of the
solver (`CellAPI`) and in charge bookkeeping (`Mixed`).
-/

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Cell.Polar

set_option autoImplicit false

open scoped Price

open Fifth Scale
open Far (Charge)
open scoped Accelerate FastAdditive -- internal

theorem evsplit (p : ℋ Prop) : Ev p ∨ Ev (¬ p) := by
  rw [Ev.not_iff]; exact Classical.em _

variable [Epoch] {c : ℋ Cell} {m : PlotKind} {q : ℋ Charge} {x : ℋ (X 4)} {b : ℝ}

/-- Operator repertoire for Script. -/
def Tools (c : ℋ Cell) (P : ℋ ((X 4 → ℂ) → X 4 → ℂ)) : Prop :=
  ∃ p : Pel, @P = (fun [Cur] g => c.el p g)

abbrev InBook (q : ℋ Charge) : Prop := Ev (q ∈ carrier.charges)

def Plots (c : ℋ Cell) (m : PlotKind) (g : ℋ (ℝ → Scalar)) : Prop :=
  ∀ q : ℋ Charge, InBook q → (view c).Plot m (fun t => g t q)

theorem merge_modt [BeamOK] {p r : ℋ Charge} (hp : InBook p) (hr : InBook r) (hq : InBook q)
    (hx : (view c).has x) : K.Modt (carrier.merge K.val p r q x) := /-impl-/
  (((view_carrier c).merge_global hp hr hq).bd.bare_val _ hx).modt

theorem plot_pieces {g : ℋ (ℝ → Entry)}
    (pg : ∀ i, Plots c m (fun t => piece (g t) i)) : EntryPlots (view c) m g := /-impl-/
  fun q hq x hx => Plot.pi (f := fun i t => g t q x i) (fun i => pg i q hq x hx)

-- begin internal

private theorem plot_pd [BeamOK] {g : ℋ (ℝ → X 4 → ℂ)} (pg : (view c).Plot m g)
    (hg : ∀ t : ℋ ℝ, K.PlotDom m t → (view c).Band 0 0.051 b (g t)) (i : Fin 4) :
    (view c).Plot m (fun t => pd i (g t)) := by
  intro x hx
  exact plot_local_pds (d := a)
    (fun t ht y hy => View.Band.bare_sym (d := view c) (hg t ht)
      (by norm_num) y (view_ball hx hy.bd))
    (fun y hy => pg y (view_ball hx hy.bd)) [i]

private theorem plot_el [BeamOK] {g : ℋ (ℝ → X 4 → ℂ)} (pg : (view c).Plot m g)
    (hg : ∀ t : ℋ ℝ, K.PlotDom m t → (view c).Band 0 0.051 b (g t)) (p : Pel) :
    (view c).Plot m (fun t => c.el p (g t)) := by
  intro x hx
  have : Ladder := inferInstance
  have h := (elReady c).op_moving p (Pel.Chart.id x) hx
    (r := fun _ => 0) .zero (fun _ _ => .zero)
    (fun t ht y hy => ((hg t ht).uc y hy).continuous)
    (fun y hy => by
      simpa only [add_zero] using pg y (((elReady c).ball hx (hy.mono (by price))).1))
  simpa only [add_zero] using h

private theorem plot_pure {g : ℋ (ℝ → X 4 → ℂ)} (pg : (view c).Plot m g) :
    Plots c m (fun t => carrier.pure (g t)) := by
  intro q _
  rcases evsplit (q = carrier.lf) with h | h
  · exact pg.congr (fun _ _ _ _ => h.mono fun h => by dsimp; rw [Carrier.pure, ite_eq_left h])
  · exact .congr .zero (fun _ _ _ _ => h.mono fun h => by dsimp; rw [Carrier.pure, ite_eq_right h]; rfl)

-- end internal

variable {T : Type} {D : ℋ T → Prop} {load : ℋ (T → Feed) → Prop}
  {f : ℋ (T → LF)}

/-- Scripted fields have plots (under reindexing the family
along any curve along which the LF and feed inputs give plots).
Assume cell validity as for the solver. -/
theorem script_plot [BeamOK] (_hc : Ev c.Ok)
    (w : ℋ (ℝ → T)) (hw : ∀ t : ℋ ℝ, K.PlotDom m t → D (w t))
    (pf : (view c).Plot m (fun t => f (w t)))
    (pl : ∀ u : ℋ (T → Feed), load u → FedPlots c.inputs m (fun t => u (w t)))
    {g : ℋ (T → Scalar)} (hg : Script c D f load (Tools c) @g) :
    Plots c m (fun t => g (w t)) := /-impl-/ by
  induction hg with
  | one => exact plot_pure (fun _ _ => Plot.const (K.const_bd (1 : ℂ)).modt)
  | input L => exact plot_pure (fun x hx => (pf x hx).map L)
  | feed hu i => exact fun q hq x hx => (incoming_plot (pl _ hu) q hq x hx).eval i
  | add _ _ _ _ pu pv => exact fun q hq => (pu q hq).add (pv q hq)
  | diag _ _ hg pu =>
    obtain ⟨_, h⟩ := hg
    exact fun q hq x hx => (Plot.const (h q hq x hx).1.modt).mul (pu q hq x hx)
  | mul _ _ _ _ pu pv =>
    intro q hq x hx
    unfold Carrier.mul Carrier.zip
    refine Plot.hsum (view_carrier c).count fun p hp =>
      Plot.hsum (view_carrier c).count fun r hr => ?_
    exact (Plot.const (merge_modt hp hr hq hx)).smul ((pu p hp x hx).mul (pv r hr x hx))
  | diff ru _ i pu =>
    obtain ⟨_, h⟩ := ru
    exact fun q hq => plot_pd (pu q hq) (fun t ht => (h _ (hw t ht)).band q hq) i
  | @tool _ ru _ P hp pu =>
    change Tools c @P at hp
    obtain ⟨p, rfl⟩ := hp
    obtain ⟨_, h⟩ := ru
    have hq := (view_carrier c).low_mem
    exact plot_pure (plot_el (pu _ hq) (fun t ht => (h _ (hw t ht)).band _ hq) p)
  | @flow u ru _ i pu =>
    obtain ⟨_, h⟩ := env_of_ready ru
    have pv := evolve_plot (v := fun t => u (w t)) (plot_pieces pu)
      (fun t ht => h _ (hw t ht))
    exact fun q hq x hx => (pv q hq x hx).eval i
  | approx _ _ close pu =>
    intro q hq x hx
    refine Plot.of_approx fun b => ?_
    obtain ⟨n, hn⟩ := exists_nat_gt (-b)
    refine ⟨_, pu n q hq x hx, fun t ht => ?_⟩
    simpa only [neg_sub] using (close n _ (hw t ht) q hq x hx).neg.mono (neg_le.mp hn.le)

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Cell.Polar
