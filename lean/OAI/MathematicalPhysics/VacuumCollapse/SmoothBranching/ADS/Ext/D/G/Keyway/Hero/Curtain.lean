module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.G.Keyway.Credit
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.G.Keyway.Hero.Sleeve
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Engine.After

import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.G.Yard.CutAPISlice
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Engine.Butterfly.Spin.Inflate
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Engine.BoilerDeflate

/-!
# Collect the invoice and its sleeve observations
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.G.Keyway.Hero

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

public section
noncomputable section

open ZoomCalc E.Engine E.Engine.Butterfly
open scoped Classical FastAdd

section
open scoped RealArith
variable [Zoom]

lemma Batch.Ready.clear [AfterTheory] {ι : Type} [Finite ι] {n : ℕ} {b : Batch ι n}
    (h : b.Ready) : b.Clear := by
  intro k pk
  have previous (l : Load) (p : b.hearth.Paid b.stove l k) :
      b.hearth.Paid b.stove l.prev k :=
    ⟨⟨p.metric.1, fun a => h.valid.prev_ready (p.metric.2 a)⟩, p.wave,
      p.price.mono (by gcongr; exact h.valid.floor_prev l)⟩
  have step {l} (ne : l ≠ Load.bare) (p : b.hearth.Paid b.stove l k) :
      (b.stove.solve l k).Close b.Ω (100000 * b.M) (b.stove.solve l.prev k) :=
    ((h.lit _).toggle_solve (h.lit _) p).mono
      (by rarith [h.fee, h.valid.pos, h.reserve, h.toll l ne])
  have a := previous _ pk
  exact (step (by decide) pk).trans
    ((step (by decide) a).trans (step (by decide) (previous _ a)))

end

open Head Lyre

variable [Request] [Design] [Forecast]

section

variable [Zoom] [E.Size] [FourierTheory] {m : Menu} {n : ℕ}

lemma Studio.split (s : Studio m n) : s.Split where
  lifted l k := Yard.lifts_fiber l (Yard.lifts_trim _) k
  mode := by
    intro f k l lift per ik il
    refine (Yard.fourierCoeffZ_fiber lift per (Yard.lifts_trim _) ik il
      (Yard.cartInt_trim _ il) (Yard.pairZ_trim _ _)).trans ?_
    by_cases e : k = Yard.trim s.hue l
    · rw [ite_eq_left e, ite_eq_left e.symm]
    · rw [ite_eq_right e, ite_eq_right (Ne.symm e)]

variable [Pen.Press] [Cal.ZoomTheory]

lemma Show.chair {s : Show m n} (h : s.Ready)
    (g : s.Seated s.p) (i : s.p.Dab s.ink s.c) : s.Chair where
  ready := h
  split := s.split
  room := g.toRoom
  shiny := ⟨g.hit_lifts.mono (Set.subset_univ _), g.jac_lifts, fun hx => (g.fits hx).valid⟩
  fits := g.fits
  bg := g.bg
  vol := g.vol
  cosmo _ := g.cosmo _
  dab := i
  warp := g.a
  left := g.left
  right := g.right
  hinge := g.hinge
  taper := g.taper
  lower := g.lower
  upper := g.upper
  pol := g.pol
  amp := g.amp
  ν hx := (g.ν hx).trans (g.μ _)
  det := g.clip

end

lemma Studio.Ready.baton [Zoom] [E.Size] [HullTheory] {m : Menu} {n : ℕ} {s : Studio m n}
    (h : s.Ready) : s.Baton := by
  have H := h.lit .bare
  have l := Spin.puff_full (ρ := Empty) H.valid.pos.le
  exact ⟨_, l, fun f => ⟨Hearth.Nice.constant H.full.stable l.one,
    fun w => w.specialize H.full.stable 0⟩⟩

variable [Pen.Press]
variable [Cal.ZoomTheory] [Axis.Theory] [ButterflyTheory] [BoilerTheory] [AfterTheory]
variable [Solo.FolioTheory] [EE.Theory] [RawTheory] [HullTheory]
variable [ArcTheory] [GenericTheory] [IntegrationTheory] [FourierTheory]
variable [TransferTheory] [FilterTheory] [ElemTheory]

theorem Studio.Ready.receipt [Zoom] [E.Size] {m : Menu} {n : ℕ} {s : Studio m n}
    (h : s.Ready) : s.Receipt s.hue s.g s.ink s.lot.invoice where
  toHonors := h.lot.honors h.turns h.lot.clear
  away σ _ hx := ⟨h.invoice_away σ hx, fun _ hw => h.ray_away σ hw hx⟩
  poses p seat ink :=
    let v : Show m n := ⟨s, p⟩
    have l : v.Chair := Show.chair h seat ink
    ⟨v.track, l.projected, fun _ => l.energy, l.viewed (h.master h.baton)⟩

theorem credit : Credit where
  receipt b h _ g J a p u :=
    let s : Studio _ _ := ⟨b, g, h,J⟩
    have r : s.Ready := ⟨a, p, u⟩
    ⟨_, r.receipt⟩

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Ext.D.G.Keyway.Hero.credit

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.G.Keyway.Hero
