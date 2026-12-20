module
public import OAI.NumberTheory.EllipticRank.Ambient.Host
public import OAI.NumberTheory.EllipticRank.Star.Spec
import OAI.NumberTheory.EllipticRank.Apex.Leak.Spirit
import OAI.NumberTheory.EllipticRank.Apex.Relay.Call
import OAI.NumberTheory.EllipticRank.Apex.Bank.FromScene

public section
set_option autoImplicit false
noncomputable section
open scoped Classical

namespace OAI.NumberTheory.EllipticRank.Apex

open OAI.NumberTheory.RankCircuits Spectrum

private def chart (ι : Type) [Fintype ι] : Wind.Chart Star.scene ι :=
  ⟨_,Star.flat_chart ((Fintype.equivFin ι).toEmbedding.trans
    ⟨Fin.val, Fin.val_injective⟩)
    (r := fun _ => 0) (s := fun _ => 1) (fun _ => show (0 : Star.Ray) ≠ 1 by decide)⟩

/-- Supplies one host (costs, desk, etc.) with activation in every
normalization. The main Apex deliverable; uses arenas over two. -/
theorem hospitality [WAPI] (h : Star.Goal) : Casting.Hospitality := by
  intro K _ _ _ _ d
  obtain ⟨C,f⟩ := from_scene K h
  choose R bank using f
  obtain ⟨k,⟨e⟩⟩ := DeskTheory.Proof.exists_estate (C := C) R
  let v : FinEmb K Beacon.two := Classical.ofNonempty
  exact ⟨{
    scene := Star.scene
    costs := C
    desk := k
    chart := chart _
    tripods := Star.tripods
    estate := e
    spirit := fun _ _ => by
      apply Call.spirit
      exact call (bank _ v)
  }⟩

end OAI.NumberTheory.EllipticRank.Apex
