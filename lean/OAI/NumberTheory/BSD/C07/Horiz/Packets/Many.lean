module

public import OAI.NumberTheory.BSD.C07.Pair.Horiz
public import OAI.NumberTheory.BSD.C07.Horiz.Packets.PanelSpec
public import OAI.NumberTheory.BSD.C04.Packet.TensorSpec
public import OAI.NumberTheory.BSD.C07.Horiz.Translation
import OAI.NumberTheory.BSD.C03.Nary
import OAI.NumberTheory.BSD.Cat.Grid.NCutFlat

/-! # Horizontal packets on independent variables -/

public section
open OAI.NumberTheory.RankCircuits OAI.NumberTheory.RankCircuits.EC OAI.NumberTheory.ShaFiniteness OAI.NumberTheory.ShaFiniteness.Stage Filter

namespace OAI.NumberTheory.BSD.C07
open Horiz
open scoped HeckeWeil.AR.DualLen
variable {η : Type} [Finite η]

section

variable [PktPanelAPI] [LocalPanel.TensorAPI] (S : ArithSys) (E : Geo)
variable {pr : Set Nat.Primes} [Fact (pr ∈ cofinite)]
variable {c : η → ℚ}

theorem horizPkt_localPanel (hp : pr ⊆ goodPrimes E) (i : η) (hi : 0 < c i) :
    LocalPanel (S.env pr) (horizObj S.coord c) (c i)
      (fun g : Dyad => horizPkt S.coord E c i g) :=
  (pkt_localPanel S E hp hi).cyl (fun j => Z S.coord (c j)) i

theorem horizPkt_comm (hp : pr ⊆ goodPrimes E) {i j : η}
    (hi : 0 < c i) (hj : 0 < c j) (hne : i ≠ j) :
    (horizPkt_localPanel S E hp i hi).panel.Comm
      (horizPkt_localPanel S E hp j hj).panel :=
  (pkt_localPanel S E hp hi).comm_cyl (fun k => Z S.coord (c k))
    (pkt_localPanel S E hp hj) hne

end

theorem horizPkt_shift [Translation] {A : AC} [A.Tensor] (C : A.Coord ⊤) (E : Geo)
    (c : η → ℚ) (σ : η → Dyad) :
    ∃ e : horizObj C c ≅ᵦ horizObj C c, ∀ (i : η) (g : Dyad) (r : ℝ),
      e.fiber.hom.dmap (horizPkt C E c i g r) = horizPkt C E c i (↑(g + σ i)) r := by
  classical
  choose e he using fun i => Translation.exists_shift C E (c i) (σ i)
  refine ⟨AC.Bundle.Iso.tensor e, fun i g r => ?_⟩
  unfold horizPkt
  rw [← he]
  change OrderDual.toDual ((Obj.Hom.tensor (fun j => (e j).fiber.hom)).comap (Obj.cyl ..)) = _
  rw [Obj.cyl_def, Obj.cyl_def,
    Obj.Hom.comap_tensor_of_injective (fun j => (e j).fiber.injective)]
  apply congrArg OrderDual.toDual
  apply congrArg Obj.Cut.tensor
  funext j
  by_cases h : j = i
  · subst j
    rw [Function.update_self, Function.update_self]
    rfl
  · rw [Function.update_of_ne h, Function.update_of_ne h]
    exact Obj.Hom.comap_top _

end OAI.NumberTheory.BSD.C07
