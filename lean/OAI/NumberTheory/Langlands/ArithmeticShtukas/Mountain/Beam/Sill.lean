module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Mountain.Beam.Lodge
public import OAI.NumberTheory.Langlands.LatticeModifications.Emission.Years.Screen

/-!
# Beam homes lie among the sifted homes
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Mountain

set_option autoImplicit false
open LatticeModifications PIT Supply Emission Stamen
open scoped Ac

variable {K : Ac.{0}} [Tensor K] {I : Type} {T : Theme I} [Serre.Available.{0}]
  {x : Years K T} {U : UFrame I} {F : Face} {m : T.Records}
  {b : Beam F}

lemma Beam.home_sifted (pos : b.Positive) (slits) (s : ℚ) :
    b.home x U m s ⊆ x.sifted U F m slits (F.extend b.ray) s := by
  rintro v ⟨c,h,⟨iso⟩⟩
  refine Studio.iso_mem_mullion _ _ _ _ _ _ _ ?_ iso.symm
  refine Studio.gen_mem_mullion _ _ _ _ _ _ _ ?_
  change Tube _ c.val.width _
  rw [h]
  apply tube
  · simpa only [Beam.width, neg_smul] using
      pos.mono (show -(|s|+1) ≤ -s by linarith [le_abs_self s])
  · exact pos.mono (by linarith [neg_le_abs s])

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Mountain
