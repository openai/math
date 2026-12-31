module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.TapeMap.Cases
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.TapeMap.TapeAPI
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.SatDegree
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.ExtensionBs

/-!
# Validity and fullness under amplification and extensions
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.TapeMap

open scoped Ac Topology
open Filter Arith

variable {R S : Arith} {P : PrimePlaces R} {Q : PrimePlaces S} {L}
variable {t : Tape P L} {u : Tape Q L}

namespace Change

variable {m : AddMap R S} {r : ℝ} (c : Change m r t u)

include c in
theorem full_iff : u.Full ↔ t.Full := by
  refine forall_congr' fun B => ?_
  have k : (fun w => (u.S B w).deg + ((u.T w).d (u.evG B w).ker).toReal) =
      fun w => r * ((t.S B w).deg + ((t.T w).d (t.evG B w).ker).toReal) := by
    funext w
    rw [mul_add, c.scales.cmp_deg _ _ (c.j B w), Tape.evG, Tape.evG,
      (Bundle.isSat_ker ..).d_eq, (Bundle.isSat_ker ..).d_eq,
      EReal.toReal_coe, EReal.toReal_coe, ← c.ev.subVia_ker m.exactC, c.scales.deg_sub]
  rw [k]
  constructor
  · intro h
    simpa only [mul_zero, inv_mul_cancel_left₀ c.scales.pos.ne'] using h.const_mul r⁻¹
  · intro h
    simpa only [mul_zero] using h.const_mul r

end Change

namespace Change

variable {m : Map R S}

theorem neutral (hm : m.Strong) (A : R.Bundle) (h : A.Neutral) :
    (m.bundle A).Neutral :=
  ⟨(m.deg_eq _).trans h.deg, fun X => by
    simpa using ((hm.slopesIn_iff A _ _).mpr h.slopesIn).upper X⟩

theorem valid_iff_matches (c : Change m.toAddMap 1 t u)
    (hm : m.Matches P Q t.uses) : u.Valid ↔ t.Valid :=
  let k := c.laws_iff (neutral hm.strong)
  ⟨fun h => ⟨k.mp h.toLaws, hm.source⟩,
    fun h => ⟨k.mpr h.toLaws, by rw [c.uses]; exact hm.target⟩⟩

end Change

theorem tapeAPI : TapeAPI where
  valid_map hm := ((Change.map hm).valid_iff_matches hm).mpr
  full_map hm := (Change.map hm).full_iff.mpr
  valid_amplify hn hp := valid_amplify _ hn hp
  full_amplify hn hp := (Change.amplify _ hn hp).full_iff.mpr

end OAI.NumberTheory.Langlands.ArithmeticIntersections.TapeMap
