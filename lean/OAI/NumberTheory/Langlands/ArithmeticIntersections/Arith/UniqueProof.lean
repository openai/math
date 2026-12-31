module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Unique
import OAI.NumberTheory.Langlands.AF.FormGenerates.WireExt
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.BasedAddMap.BasedAILift
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.SquareTensor
import OAI.NumberTheory.Langlands.TFun.Respects.DenseTest
import OAI.NumberTheory.Langlands.AFExact

/-! Proof of based uniqueness and comparison lifts. -/

public section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith

open scoped Ac

theorem basedUniqueAPI [SquareAPI] : BasedUniqueAPI where
  at_ext m n _ _ _ hf h := hf.at_ext m n h
  additive m n e _ hf hm hn he := by
    obtain ⟨c, g, h, hc, _⟩ := m.lift_at n e hf hm hn he
    exact ⟨c, g, h, (m.fits_iff ..).mpr hc⟩
  tensor := by
    intro C _ R S F G H m n e close hf hm hn he
    obtain ⟨c, g, h, hc, hg⟩ := m.lift_ai n.toBasedAddMap e.toAI hf hm hn he
    have htg : m.gT.Respects n.gT g.hom := by
      refine .of_dense (F.seq R.genT) hf.generic R.exact_leftG
        m.exactG.rightExact n.exactG.leftExact ?_
      let i := m.gTI.trans ((e.post S.genT).trans n.gTI.symm)
      have he : i.hom.toAT = g.hom.pre (F.seq R.genT).toAF :=
        AT.ext fun X => (hg X).symm
      rw [← he]
      exact TFun.respects i.hom
    have htc := m.toTMap.respects_of_square n.toTMap h htg
    exact ⟨⟨htc.ti, htg.ti, h⟩, (m.fits_iff _ e.toAI.hom c.hom).mpr hc⟩

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith
