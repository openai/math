module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS.GS
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Tate.Tower
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS.Torsion

/-!
# Finiteness and rank of Tate modules
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS

variable {K : Type} [Field K]

instance {L : Type} [Field L] (G : GS K) [G.FiniteType] [G.IsSmooth]
    (a : K →+* L) (n : ℕ) [NeZero (n : K)] : Finite (ntors (G.pt a) n) :=
  letI := a.toAlgebra
  have := NeZero.of_faithfulSMul K L n
  G.finite_ntors a n

variable (G : GS K) (p : Nat.Primes) [NeZero (p.val : K)]

section

variable [G.FiniteType] [G.IsSmooth]

lemma finrank_Vp_eq :
    Module.finrank ℚ_[p] (G.Vp p) = Module.finrank ℤ_[p] (G.Tp p) :=
  Module.finrank_baseChange

lemma finrank_VpC_eq [Algebra ℚ_[p] ℂ] :
    Module.finrank ℂ (G.VpC p) = Module.finrank ℤ_[p] (G.Tp p) :=
  Module.finrank_baseChange.trans (G.finrank_Vp_eq p)

lemma surjective_nsmul_ac [G.GeomConnected] :
    Function.Surjective (fun x : G.pts (AlgebraicClosure K) => p.val • x) :=
  have := NeZero.of_faithfulSMul K (AlgebraicClosure K) p.val
  G.surjective_nsmul _ _

lemma surjective_proj [G.GeomConnected] (n : ℕ) :
    Function.Surjective (fun x : G.Tp p => x.proj n) :=
  Tate.proj_surjective (G.surjective_nsmul_ac p) _

end

variable [G.IsAV]

lemma finrank_Tp : Module.finrank ℤ_[p] (G.Tp p) = 2 * G.dim :=
  have := NeZero.of_faithfulSMul K (AlgebraicClosure K) p.val
  Tate.finrank_of_card (G.surjective_nsmul_ac p) _ (G.card_ntors _ _)

lemma finrank_Vp : Module.finrank ℚ_[p] (G.Vp p) = 2 * G.dim :=
  (G.finrank_Vp_eq p).trans (G.finrank_Tp p)

lemma finrank_VpC [Algebra ℚ_[p] ℂ] :
    Module.finrank ℂ (G.VpC p) = 2 * G.dim :=
  (G.finrank_VpC_eq p).trans (G.finrank_Tp p)

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS
