module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Orchard.Tree.Author
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Charter
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Orchard.Tree.Author.Ripe
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Orchard.Tree.Refine
import OAI.NumberTheory.Langlands.LatticeModifications.MatureLot

/-!
# Regular settlement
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

variable {t} {c : County g K I}

theorem Author.settled (h : t.Author) (q : Fuel) (hc : c.Stable U) :
    (t.bureau q).Settled U c.district where
  can := by
    intro x D hx hd
    have hm : c.Mild U x := ⟨hx,hc⟩
    exact can_of_ripe (p := t.purse c x) hd fun E =>
      (hm.cascade E.cascade).mono fun _ hi => h.ripe hi
  ext _ _ h k := t.ext_ok h k

end Orchard.Tree
end OAI.NumberTheory.Langlands.ArithmeticShtukas
