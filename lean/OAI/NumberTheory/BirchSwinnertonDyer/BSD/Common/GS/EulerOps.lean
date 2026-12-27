module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.TateEulerDefs
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS.Finite
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS.NatHom.IsIsogeny.Isogeny
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.TateProduct
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.FrobOps

/-!
# Elementary operations on Euler factors
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS

variable {K : Type} [Field K] [NumberField K] [Places K]
  {G H : GS K} [G.FiniteType] [G.IsSmooth] [H.FiniteType] [H.IsSmooth]

lemma Isogenous.euler_eq (h : G.Isogenous H) : G.euler = H.euler := by
  obtain ⟨f, hf⟩ := h
  funext v
  let := padicComplex (auxPrime v)
  exact frobPoly_equiv true (hf.equivVpC (auxPrime v)) v

variable (G H)

lemma euler_prod : (G.prod H).euler = G.euler * H.euler := by
  funext v
  let := padicComplex (auxPrime v)
  let e := prodVpC (auxPrime v) G H
  have := Module.Finite.equiv e.toLinearEquiv.symm
  exact (frobPoly_equiv true e v).trans (frobPoly_prod ..)

lemma euler_pi {ι : Type} [Fintype ι] (X : ι → GS K)
    [∀ i, (X i).FiniteType] [∀ i, (X i).IsSmooth] :
    (pi X).euler = ∏ i, (X i).euler := by
  funext v
  rw [Finset.prod_apply]
  let := padicComplex (auxPrime v)
  let e := piVpC (auxPrime v) X
  have := Module.Finite.equiv e.toLinearEquiv.symm
  exact (frobPoly_equiv true e v).trans (frobPoly_pi ..)

lemma euler_trivial : (trivial K).euler = 1 := by
  let X : Empty → GS K := fun _ => trivial K
  rw [← (Isogenous.of_iso (piEmpty X)).euler_eq, euler_pi]
  simp

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS
