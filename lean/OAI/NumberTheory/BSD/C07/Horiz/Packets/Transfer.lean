module

public import OAI.NumberTheory.BSD.C07.Horiz.Packets.Spec
public import OAI.NumberTheory.BSD.Central.Arith.Ext
import OAI.NumberTheory.BSD.Cat.LinkCut

/-! # Compatibility of unary packets with arithmetic extensions -/

public section
open OAI.NumberTheory.RankCircuits OAI.NumberTheory.RankCircuits.EC OAI.NumberTheory.ShaFiniteness

namespace OAI.NumberTheory.BSD.ArithSys.Ext
open Horiz

/-- Unary packet of positive width at an algebraic point is respected by any extension. -/
theorem relCut_pkt [PktAPI] {S T : ArithSys} (e : S.Ext T)
    {E : Geo} {w : ℚ} (hw : 0 < w) {P : Pt} (hP : P ∈ Algebraic E) (d : ℝ) :
    (e.coord (unarySpace w)).fiber.relCut
      (pkt S.coord E w P d).ofDual (pkt T.coord E w P d).ofDual := by
  obtain ⟨K, _, h⟩ := exists_defined hP
  let p : Nat.Primes := ⟨2, Nat.prime_two⟩
  rw [pkt_eq _ hw h p, pkt_eq _ hw h p]
  exact (e.rel_map (jet_good hw h p d)).ker

end OAI.NumberTheory.BSD.ArithSys.Ext
