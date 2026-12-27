module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Hodge.Cp
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.CRep.CRep

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.LocalEps

open Common.Hodge

variable {p : Nat.Primes}


open Common Module

structure Coord (V : CRep ℚ_[p] (Gp p)) where
  ι : Type
  [fin : Fintype ι]
  [dec : DecidableEq ι]
  b : Basis ι ℚ_[p] V

namespace Coord

attribute [instance] fin dec

variable {V : CRep ℚ_[p] (Gp p)} (c : Coord V)

def ρ (g : Gp p) : Matrix c.ι c.ι ℚ_[p] :=
  LinearMap.toMatrix c.b c.b (V.ρ g)

def Integral : Prop := ∀ g i j, ‖c.ρ g i j‖ ≤ 1

include c in
lemma finiteDimensional : FiniteDimensional ℚ_[p] V :=
  Module.Finite.of_basis c.b

lemma ρ_mul (g h : Gp p) : c.ρ (g*h) = c.ρ g * c.ρ h := by
  rw [ρ,map_mul,LinearMap.toMatrix_mul]
  rfl

lemma ρ_one : c.ρ 1 = 1 := by
  rw [ρ,map_one,LinearMap.toMatrix_one]

lemma continuous_ρ [IsModuleTopology ℚ_[p] V] (i j : c.ι) :
    Continuous fun g => c.ρ g i j := by
  simp only [ρ,LinearMap.toMatrix_apply]
  exact (IsModuleTopology.continuous_of_linearMap (c.b.coord i)).comp
    (V.cont.comp (continuous_id.prodMk continuous_const))

section action

variable {R S : Type*} [AddCommGroup R] [Module ℚ_[p] R]
  [AddCommGroup S] [Module ℚ_[p] S]

def etAct (g : Gp p) : (c.ι → R) →ₗ[ℚ_[p]] (c.ι → R) where
  toFun x i := ∑ j, c.ρ g i j • x j
  map_add' x y := by ext; simp [smul_add, Finset.sum_add_distrib]
  map_smul' a x := by ext; simp [smul_comm a, Finset.smul_sum]

lemma etAct_apply (g : Gp p) (x : c.ι → R) (i : c.ι) :
    c.etAct g x i = ∑ j, c.ρ g i j • x j := rfl

lemma etAct_mul (g h : Gp p) (x : c.ι → R) :
    c.etAct (g*h) x = c.etAct g (c.etAct h x) := by
  ext
  simp only [etAct_apply, ρ_mul, Matrix.mul_apply, Finset.sum_smul, mul_smul, Finset.smul_sum]
  rw [Finset.sum_comm]

lemma etAct_one (x : c.ι → R) : c.etAct 1 x = x := by
  ext
  simp [etAct_apply, ρ_one, Matrix.one_apply]

lemma etAct_map (f : R →ₗ[ℚ_[p]] S) (g : Gp p) (x : c.ι → R) :
    c.etAct g (fun i => f (x i)) = fun i => f (c.etAct g x i) := by
  ext
  simp [etAct_apply]

end action

lemma repr_ρ (g : Gp p) (x : V) :
    c.b.equivFun (V.ρ g x) = c.etAct g (c.b.equivFun x) := by
  exact (LinearMap.toMatrix_mulVec_repr c.b c.b (V.ρ g) x).symm

variable {R : Type*} [NormedAddCommGroup R] [NormedSpace ℚ_[p] R]

@[fun_prop]
lemma continuous_etAct (g : Gp p) :
    Continuous (c.etAct (R:=R) g) := by
  refine continuous_pi (fun i => ?_)
  simp only [etAct_apply]
  fun_prop

lemma continuous_etAct' [IsModuleTopology ℚ_[p] V] :
    Continuous (fun u : Gp p × (c.ι → R) => c.etAct u.1 u.2) := by
  refine continuous_pi (fun i => ?_)
  simp only [etAct_apply]
  exact continuous_finsetSum _ fun j _ =>
    ((c.continuous_ρ i j).comp continuous_fst).smul ((continuous_apply j).comp continuous_snd)

lemma norm_etAct [IsUltrametricDist R] (hc : c.Integral) (g : Gp p) (x : c.ι → R) :
    ‖c.etAct g x‖ = ‖x‖ := by
  have h (g : Gp p) (x : c.ι → R) : ‖c.etAct g x‖ ≤ ‖x‖ := by
    rw [pi_norm_le_iff_of_nonneg (norm_nonneg _)]
    intro i
    rw [etAct_apply]
    exact IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (norm_nonneg _)
      (by
        intro j _
        rw [norm_smul]
        exact (mul_le_of_le_one_left (norm_nonneg _) (hc ..)).trans (norm_le_pi_norm x j))
  exact le_antisymm (h ..) (by simpa [← etAct_mul, etAct_one] using h g⁻¹ (c.etAct g x))

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.LocalEps.Coord
