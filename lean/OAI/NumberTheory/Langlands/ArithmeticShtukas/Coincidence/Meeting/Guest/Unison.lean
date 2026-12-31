module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Level
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Config.Lining
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Config.ArcCenter
public import OAI.NumberTheory.Langlands.LatticeModifications.BP.Credit
public import OAI.NumberTheory.Langlands.LatticeModifications.XP.Pair
public import OAI.NumberTheory.Langlands.LatticeModifications.Lab.Book
public import OAI.NumberTheory.Langlands.LatticeModifications.SealSpec
import OAI.NumberTheory.Langlands.LatticeModifications.Shiny
import OAI.NumberTheory.Langlands.LatticeModifications.ClockBasic

/-!
# Unison by horizontal lining

When two guests quote gross wages at a shared rank gadget,
BP credits against ermines force equality. We never compare numerical
constants on density estimates across the two primes. The writing
corrections must agree too for the BP uniqueness argument.
-/

public section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas

open ArithmeticIntersections Arith FundamentalCurve LatticeModifications GlobalLanglandsGroup Couture _root_.Filter
open Supply Emission

variable {F : Type} [Field F] [NumberField F] {g : Config F}
variable [HaveSun] [GenericKit.{0}] [Wires.ExtensionKit.{0, 0}]
  [Serre.Available.{0}] [Brew] [Blend] [VelocityKit.{0}] [Reamp.{0}]

variable {W : Hanger g}

namespace Coincidence.Meeting.Guest

variable {m : Meeting W.street} (j : m.Guest)

open LatticeModifications.Lab XP
variable [g.ValidBig]
variable {ι : Type} {L : _root_.OAI.NumberTheory.Langlands.LatticeModifications.Lab ι} {M : _root_.OAI.NumberTheory.Langlands.LatticeModifications.Lab (Option m.b.face)} {A : Scene L}
variable (s : Seal.Mode) (p : Route ι (Option m.b.face)) (X : BP.Gadget A M)

structure Quotes (w : (A.sec s).C.Obj → ℂ) : Prop where
  valid : BP.Valid s p X
  credit (u) (hu : (g.arcDial j.l m.b.face (j.terrain.sched.paint m.b.face)).Lifts u) :
    ∃ k, BP.Credit s p X
      (some ((g.arcCenter j.l).ermine.correction (fun i => duo (u i) 0) (duo 0 (-1))))
      k ((j.booking.vol : ℂ)⁻¹ • w)

variable {s p X} {w v : (A.sec s).C.Obj → ℂ} {j} {k : m.Guest}
variable [BookLaw] [SealLaw]

theorem unison (sun : W.street.Sunny)
    (h : j.Quotes s p X w) (h' : k.Quotes s p X v) :
    w = v := by
  obtain ⟨_, basis⟩ := (j.axes sun).2
  obtain ⟨x, spokes⟩ := g.spokes_of_basis _ basis
  obtain ⟨_, c⟩ := h.credit _ ((g.spokes_iff _).mp spokes)
  have t : g.Spokes (k.terrain.sched.paint m.b.face) x := spokes
  obtain ⟨_, d⟩ := h'.credit _ ((g.spokes_iff _).mp t)
  have e := g.lining_correction j.l k.l (g.arcCenter _) (g.arcCenter _)
    ((g.sashMosaic_eq _).trans (g.sashMosaic_eq _).symm)
    (fun i => duo (x i) 0) (duo 0 (-1))
  simp only [Function.comp_def] at c d e
  rw [e] at c
  have eq := c.unique d h.valid
  rw [j.volume, k.volume] at eq
  have ne : (g.clock.vol m.p.vista.r : ℂ) ≠ 0 := by
    exact_mod_cast (g.clock.vol_pos _).ne'
  exact smul_right_injective _ (inv_ne_zero ne) eq

end Coincidence.Meeting.Guest
end OAI.NumberTheory.Langlands.ArithmeticShtukas
