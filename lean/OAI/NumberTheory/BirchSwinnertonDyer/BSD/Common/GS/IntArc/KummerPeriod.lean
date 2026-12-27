module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS.Arc
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Hodge.Boundary

/-!
# The period primitive of an arc

The model supplies (through inclusion of its integral Tate module into
the rational representation) a period attached to each arc. It has three
key properties:

1. crystalline coefficients, Frobenius fixed;
2. Galois differences given by the tower;
3. scaling law for the polar part.
-/

public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common
open Hodge Module
open scoped BSD.LocalIntAlgebra

variable {p : Nat.Primes}

namespace GS.IntArc

variable {K : Base p} {M : GS (LocalInt K)} [M.IsSmooth]
  (e : M.CharPairing K) (a : M.IntArc K)

local notation "T" => M.intTate K

/-- Divide the numerator by t. -/
def coef : Dual ℤ_[p] T →ₗ[ℤ_[p]] BDR p where
  toFun m := algebraMap _ _ (a.numerator e m) / BDR.t p
  map_add' m m' := by rw [map_add,map_add,add_div]
  map_smul' c m := by rw [map_smul,algebraMap.smul,smul_div_assoc]; rfl

lemma coef_mul_t (m) :
    a.coef e m * BDR.t p = algebraMap _ _ (a.numerator e m) :=
  div_mul_cancel₀ _ (BDR.t_ne_zero p)

lemma coef_mem_cris (m) : a.coef e m ∈ BDR.cris p := by
  change algebraMap (ACris p) (BDR p) (a.numerator e m) / _ ∈ _
  rw [div_eq_mul_inv]
  refine (BDR.cris p).mul_mem ?_ (BDR.t_inv_mem_cris p)
  rw [IsScalarTower.algebraMap_apply (ACris p) (BCris p)]
  exact (BDR.mem_cris_iff p _).mpr ⟨_,rfl⟩

lemma coef_phi (m) : BDR.phi (a.coef e m) = a.coef e m := by
  have hn : BDR.phi (BDR.t p) ≠ 0 := by
    rw [BDR.phi_t]
    exact mul_ne_zero (NeZero.ne _) (BDR.t_ne_zero p)
  apply mul_right_cancel₀ hn
  rw [← BDR.phi_mul (BDR.cris_le_st p (a.coef_mem_cris e m))
      (BDR.cris_le_st p (BDR.t_mem_cris p)),BDR.phi_t,
    mul_left_comm (a.coef e m),coef_mul_t,← ACris.algebraMap_phi]
  have h : ACris.phi (a.numerator e m) = p * a.numerator e m :=
    a.numerator_phi e m (F := ACris.phi.toRingHom) ACris.phi_ainf
  rw [h,map_mul,map_natCast]

lemma coef_shift {g t} (h : a.Shift g t) (m : Dual ℤ_[p] T) :
    K.iota g • a.coef e (m.comp (M.intTateAction K g)) =
      a.coef e m + algebraMap _ _ (m t) := by
  have hn : K.iota g • BDR.t p ≠ 0 := by
    intro he
    apply BDR.t_ne_zero p
    rw [← inv_smul_smul (K.iota g) (BDR.t p),he,smul_zero]
  apply mul_right_cancel₀ hn
  rw [← smul_mul',coef_mul_t,← algebraMap.smul',a.numerator_shift _ h,algebraMap.smul,
    map_add,algebraMap.smul, ACris.algebraMap_t, BDR.smul_t, mul_smul_comm, add_mul, coef_mul_t,
    Algebra.smul_def (m t)]

variable (V : CRep ℚ_[p] (GalAbs K))
  (ι : M.intTate K →ₛₗ[algebraMap ℤ_[p] ℚ_[p]] V)

variable [M.Separated] [M.FiniteType]

local notation "basis" => finBasis ℤ_[p] T

/-- The pole primitive attached to an arc. -/
def period : Periods p V :=
  ∑ j, a.coef e ((basis).coord j) • Periods.pure p V (ι (basis j))

lemma period_eq :
    a.period e V ι =
      ∑ j, a.coef e ((basis).coord j) • Periods.pure p V (ι (basis j)) := by rfl

lemma period_fixed : a.period e V ι ∈ Periods.be p V := by
  rw [period_eq]
  refine Submodule.sum_mem _ fun j _ l => ?_
  exact (BDR.be p).mul_mem ⟨a.coef_mem_cris _ _, a.coef_phi _ _⟩
    ((BDR.be p).algebraMap_mem _)


lemma clear (l : Dual ℚ_[p] V) :
    ∃ c : ℚ_[p], c ≠ 0 ∧ ∃ m : Dual ℤ_[p] T,
      ∀ x, algebraMap _ _ (m x) = (c • l) (ι x) := by
  obtain ⟨d,hd⟩ := IsLocalization.exist_integer_multiples_of_finite
    (nonZeroDivisors ℤ_[p]) (fun j => l (ι (basis j)))
  choose a ha using hd
  let m := (basis).constr ℤ_[p] a
  let c := algebraMap _ ℚ_[p] d.val
  refine ⟨c, (IsLocalization.map_units ℚ_[p] d).ne_zero, m, ?_⟩
  intro x
  refine LinearMap.congr_fun (show
    (algebraMap _ _).toSemilinearMap.comp m = (c • l).comp ι
    from (basis).ext fun j => ?_) x
  change algebraMap _ _ (((basis).constr ℤ_[p] a) (basis j)) = c • l (ι (basis j))
  unfold c
  rw [Basis.constr_basis,IsScalarTower.algebraMap_smul]
  exact ha j

lemma period_apply (l : Dual ℚ_[p] V) (m : Dual ℤ_[p] T)
    (hm : ∀ x, algebraMap _ _ (m x) = l (ι x)) :
    a.period e V ι l = a.coef e m := by
  rw [← Periods.eval_apply,period_eq,map_sum]
  conv_rhs => rw [← (basis).sum_dual_apply_smul_coord m,map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_smul,Periods.eval_apply,Periods.pure_apply, ← hm,
    ← IsScalarTower.algebraMap_apply,map_smul, smul_eq_mul, Algebra.smul_def,mul_comm]

lemma period_shift {g t} (h : a.Shift g t)
    (hi : ∀ z, ι (M.intTateAction K g z) = V.ρ g (ι z)) :
    Periods.gal K V g (a.period e V ι) - a.period e V ι =
      Periods.pure p V (ι t) := by
  rw [sub_eq_iff_eq_add']
  refine Periods.ext fun l => ?_
  obtain ⟨c,hc,m,hm⟩ := clear V ι l
  rw [← smul_right_inj hc]
  rw [← map_smul, ← map_smul, Periods.gal_apply, Periods.add_apply, Periods.pure_apply,
    period_apply _ _ _ _ _ _ hm,
    period_apply _ _ _ _ _ (m.comp (M.intTateAction K g)),
    a.coef_shift _ h, IsScalarTower.algebraMap_apply ℤ_[p] ℚ_[p],hm]
  intro x
  rw [LinearMap.comp_apply,hm,hi,LinearMap.comp_apply]

end GS.IntArc

namespace GS
open scoped TensorProduct
open IntArc Filter Topology

lemma IntArc.exists_shift {L : Base p} {M : GS (LocalInt L)} [M.IsSmooth]
    (a : M.IntArc L) (g : GalAbs L)
    (h0 : M.mapPts (L.actCpInt g) (a.m 0) = a.m 0) : ∃ t, a.Shift g t := by
  refine ⟨⟨fun n => M.mapPts (L.actCpInt g) (a.m n) - a.m n, sub_eq_zero.mpr h0, ?_⟩, fun n => (add_sub_cancel ..).symm⟩
  intro n
  rw [smul_sub,← map_nsmul,a.step]

end GS
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common
