module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Portability.Engine
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Portability.Split
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Portability.Fresh

import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Portability.Loss

/-!
# Portable: correction engine proof

P1.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Portability

open scoped Ac

theorem engine [NeutralEchoAPI] [Transverse.ApproxAPI] [HaveCanSpec] : Engine := by
  constructor
  rintro R _ _ _ _ A V hs ⟨ι,hi,v,cop,hw,hv⟩ h
  have g (c) : ∃ Z : R.Bundle, Z.Neutral ∧ Z.rank = 1 ∧
      Nonempty (Correction (A.tensor Z) A.slope V c) := by
    obtain ⟨Z,z,z1,G,hG⟩ := split (stocks hs) h c
    refine ⟨Z,z,z1,?_⟩
    rw [← amplified_slope A Z z z1]
    exact via_places cop hw hv hG
  refine ⟨?_,g⟩
  obtain ⟨Z,z,z1,⟨k⟩⟩ := g 0
  exact ⟨Z,k.P,z,z1,k.semistable.neutral,
    ⟨k.hf.generic.iso.symm.trans k.hg.generic.iso⟩⟩

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Portability
