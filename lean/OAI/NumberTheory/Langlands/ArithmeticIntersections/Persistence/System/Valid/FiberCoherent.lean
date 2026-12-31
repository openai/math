module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Persistence.System.Valid
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Persistence.Horizon.HorizonRange
import OAI.NumberTheory.Langlands.LMS.Basic

/-! # Refinement compatibility on each fiber -/

public section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Persistence.System.Valid
open Arith PhysSG
open scoped SG
variable {B : Base} [HaveSun] [Full B.R] {T : Meters.Script finiteKit}
    {D : System B T} {r} (h : D.Valid r) {p : Nat.Primes} {a b : PosReal}
    {X Y : Lab finiteKit} (e : GA (slot a X) (slot b Y))
include h

theorem act_integrated {x : (B.prime p).system (D.row a X)}
    (hx : (D.states a p).Integrated x) :
    (D.states b p).Integrated ((B.prime p).system.act (D.regs.iso e) x) := by
  change x ∈ {x | (D.states a p).Integrated x} at hx
  rw [(h.states a p).integrated] at hx
  change _ ∈ {x | (D.states b p).Integrated x}
  rw [(h.states b p).integrated]
  refine Set.MapsTo.closure ?_ ?_ hx
  · exact fun _ => h.coherent.regular _ e
  · exact ((B.prime p).system.isometry_act _).continuous

theorem act_evaluated {ω : (B.prime p).Eval} {x : ω.system (D.row a X)}
    (hx : (D.states a p).Evaluated x) :
    (D.states b p).Evaluated (ω.system.act (D.regs.iso e) x) := by
  change x ∈ {x | (D.states a p).Evaluated x} at hx
  rw [(h.states a p).evaluated] at hx
  change _ ∈ {x | (D.states b p).Evaluated x}
  rw [(h.states b p).evaluated]
  refine Set.MapsTo.closure ?_ ?_ hx
  · rintro _ ⟨y,hy,rfl⟩
    exact ⟨_,h.coherent.regular _ e hy, ((h.states a p).good_regular hy).rep_act ..⟩
  · exact (ω.system.isometry_act _).continuous

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Persistence.System.Valid
