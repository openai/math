module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.LocalEps.Coord
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.BKTate

/-!
# Tate-dual coordinates
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.LocalEps.Coord
open Common Common.Hodge Module

variable {p : Nat.Primes} {V : CRep ℚ_[p] (Gp p)} [Module.Finite ℚ_[p] V]
  [IsModuleTopology ℚ_[p] V] (c : Coord V)

/-- Dual basis on the Tate dual. -/
def codo : Coord (V.tateDual p) where
  ι := c.ι
  b := c.b.dualBasis

lemma ρ_codo (g : Gp p) (i j : c.ι) :
    c.codo.ρ g i j = tateChar ℚ_[p] p ℚ_[p] 1 g * c.ρ g⁻¹ j i := by
  rw [ρ, ρ, LinearMap.toMatrix_apply, LinearMap.toMatrix_apply]
  change (c.b.dualBasis.repr ((V.tateDual p).ρ g (c.b.dualBasis j))) i = _
  rw [Basis.dualBasis_repr, CRep.tateDual_ρ, Basis.dualBasis_apply]

lemma Integral.codo {c : Coord V} (h : c.Integral) : c.codo.Integral := by
  intro g i j
  rw [ρ_codo, norm_mul, tateChar_one]
  exact _root_.le_trans (_root_.mul_le_of_le_one_left (norm_nonneg _) (PadicInt.norm_le_one _)) (h ..)

lemma etAct_codo {R : Type*} [CommRing R] [Algebra ℚ_[p] R]
    (g : Gp p) (x y : c.ι → R) :
    c.etAct g x ⬝ᵥ c.codo.etAct g y =
      tateChar ℚ_[p] p ℚ_[p] 1 g • (x ⬝ᵥ y) := by
  let t := tateChar ℚ_[p] p ℚ_[p] 1 g
  set z := c.etAct g x
  have : c.etAct g⁻¹ z = x := by rw [show z = c.etAct g x from rfl, ← etAct_mul, inv_mul_cancel, etAct_one]
  have ay (i : c.ι) : c.codo.etAct g y i = ∑ j : c.ι, t • c.ρ g⁻¹ j i • y j := by
    rw [etAct_apply]; exact Finset.sum_congr rfl fun j _ => by rw [ρ_codo, mul_smul]
  rw [← this]
  simp only [dotProduct, ay, Finset.mul_sum, etAct_apply, Finset.sum_mul, Finset.smul_sum,
    smul_mul_assoc, mul_smul_comm]
  exact Finset.sum_comm

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.LocalEps.Coord
