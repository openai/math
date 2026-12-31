module

public import OAI.NumberTheory.Langlands.ED.Physical.Journey
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.TiltBonus

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.ED.Physical

open ArithmeticIntersections
open scoped ComplexConjugate

variable [Division] {R : Arith} {s : Scalar R}
variable [Division.Laws] [PencilExtension.{0}]

theorem Voyager.along {S : Arith} {t : Scalar S} {p : Tests R}
    (h : Voyager s p) (hs : s.Valid) {m : R.Map S} (hm : m.Strong)
    (k : ∀ a, m.cT.mapUnit (s a) = t a) :
    t.Valid ∧ Voyager t (fun q => (p q).post m.bundleT) := by
  have ht : t.Valid :=
    { add := fun _ _ => by rw [← k,hs.add,TFun.mapUnit_add,k,k]
      mul := fun _ _ => by rw [← k,hs.mul,TFun.mapUnit_seq,k,k]
      one := by rw [← k,hs.one,TFun.mapUnit_aid] }
  exact ⟨ht,h.post (m.heightSimilarity hs ht k) (fun X => (hm.neutral_iff X).mpr)⟩

end OAI.NumberTheory.Langlands.ED.Physical
