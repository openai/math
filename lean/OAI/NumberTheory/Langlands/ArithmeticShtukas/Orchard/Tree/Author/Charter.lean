module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Orchard.Tree.Author
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Charter
public import OAI.NumberTheory.Langlands.LatticeModifications.Author.JogKit
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Orchard.Tree.Author.Settle
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Orchard.Tree.Spin

/-!
# Regular charter
-/

public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas

open LatticeModifications FieldSetup Supply Filter _root_.Topology

variable {F : Type} [Field F] [NumberField F]
variable {g : Config F} {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Evaluators K]
variable {p : Nat.Primes} {I J : Type} {U : UFrame I} {V : UFrame J}

namespace Orchard.Tree

open Tender

variable [GenericKit.{0}] [VelocityKit.{0}]
  {B : Backdrop} {W : WireSys B.N} (t : Tree g K B W)

variable [Author.JogKit] {t}

theorem Author.charter (h : t.Author) (he : ∀ d, (t.o d).choir.Echo)
    (q : Fuel) : (t.bureau q).RCharter where
  settled _ _ hh := h.settled q hh.stable
  drop hh x := t.drop q hh x
  tip ht hp hq := by
    cases ht with
    | rotate _ _ _ _ k =>
      exact step_lets hp hq fun d => step_rotate h.toLocated d (he d) k
    | left _ _ _ _ k =>
      exact step_lets hp hq fun d => step_wall h.toLocated d (he d) k false
    | right _ _ _ _ k =>
      exact step_lets hp hq fun d => step_wall h.toLocated d (he d) k true

end Orchard.Tree
end OAI.NumberTheory.Langlands.ArithmeticShtukas
