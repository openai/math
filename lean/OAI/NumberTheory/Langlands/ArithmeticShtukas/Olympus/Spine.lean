module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Olympus.Remarkable
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Assemble
import OAI.NumberTheory.Langlands.PlaceTower.Enlarge
import OAI.NumberTheory.Langlands.LatticeModifications.Spine
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Config.InstallPolicy
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Bandstand.BandClosure
import OAI.NumberTheory.Langlands.ArithmeticShtukas.YearClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Festival.VoucherClosure
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Concerto.DiskClosure
import OAI.NumberTheory.Langlands.RankQuotClosure
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Display.Closure
import OAI.NumberTheory.Langlands.Low.SpiresClosure
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Raiment.TrioClosure
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Maestro.VirtuosoProof

/-! # A world with any input tower -/

public section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas
open ArithmeticIntersections Arith FundamentalCurve LatticeModifications
variable {F : Type} [Field F] [NumberField F]
variable [HaveSun] [GenericKit.{0}] [Wires.ExtensionKit.{0, 0}]
variable [Serre.Available.{0}] [Brew] [Blend]
variable [VelocityKit.{0}] [HaveStabilizers]

/-- Every palace and tower (with the splitter among placement stages)
go upstairs to an Olympus. -/
theorem Olympus.upstairs_inked (g : Config F)
    {P : (V : Palace g.setup) → [V.Excellent] → (T : Tower V.B) → [T.Valid] →
      Marking V.B → Prop}
    (consume : ∀ W : Olympus g, [W.Remarkable] → ∀ m, W.MixesWith m → P W.toPalace W.T m)
    (W : Palace g.setup) [W.Excellent] (T : Tower W.B) [T.Valid]
    (hr : ∃ n, g.split = W.P.K n)
    (ink : Marking W.B) (suit : W.f.SuitableInk ink) :
    P W T ink := by
  refine g.installPolicy T ?_
  intro _ _ _ _ _ _ _
  have := Bandstand.encoreAPI
  have := yearLaws
  have := Festival.voucherAPI
  have := Concerto.proved
  have := Display.kit
  have := Low.churchAPI
  have := Raiment.proved
  have := Maestro.proved
  exact Olympus.assemble consume W T hr ink suit

theorem Olympus.upstairs (g : Config F)
    {P : (V : Palace g.setup) → [V.Excellent] → (T : Tower V.B) → [T.Valid] → Prop}
    (consume : ∀ W : Olympus g, [W.Remarkable] → P W.toPalace W.T)
    (W : Palace g.setup) [W.Excellent] (T : Tower W.B) [T.Valid]
    (hr : ∃ n, g.split = W.P.K n) :
    P W T := by
  exact Olympus.upstairs_inked g (P := fun V _ T _ _ => P V T)
    (fun W _ _ _ => consume W) W T hr _ W.headliner.suitableInk

/-- CPS formulation: for any valid base and tower, there's
a remarkable world over that input. -/
theorem Olympus.withRemarkable (g : Config F) [g.ValidBig]
    {P : (B : Base) → [B.Valid] → (T : Tower B) → [T.Valid] → Prop}
    (consume : ∀ W : Olympus g, [W.Remarkable] → P W.B W.T)
    (B : Base) [B.Valid] (T : Tower B) [T.Valid] :
    P B T := by
  obtain ⟨Q, eq⟩ := PlaceTower.exists_starting g.split
  obtain ⟨W, rfl, rfl, _⟩ := Palace.exists_excellent g.setup B Q
  exact Olympus.upstairs g (P := fun V _ T _ => P V.B T) consume W T ⟨0, eq.symm⟩

end OAI.NumberTheory.Langlands.ArithmeticShtukas
