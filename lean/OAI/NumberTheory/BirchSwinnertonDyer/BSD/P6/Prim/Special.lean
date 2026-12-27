module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Prim.Tip
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.LocalInt
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.SemiMap
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.ExtResidue

/-!
# Specializing at odd primes
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Prim

open Common
open Nat (Primes)

open scoped West

open CategoryTheory AlgebraicGeometry
open Common.Cubic _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Star
open IsLocalRing

variable {K : Type} [NormedField K] [IsUltrametricDist K] [Algebra ℚ K]

local notation "O" => LocalInt K
local notation "ι" => algebraMap (LocalInt K) K

namespace Special

abbrev curve (K : Type) [NormedField K] [IsUltrametricDist K] := modelR 1 (LocalInt K)

instance [Fact (IsUnit (2:O))] : (curve K).IsElliptic := elliptic_modelR _ (by simpa using (Fact.out : IsUnit (2:O)))

section
variable {F : Type} [Field F] {U V : WeierstrassCurve F} [U.IsElliptic] [V.IsElliptic]

def castEq (h : U = V) : Point U ≃+ Point V := by subst V; exact .refl _

theorem cast_xy (h : U = V) (P) : x (castEq h P) = x P ∧ y (castEq h P) = y P := by
  subst V; exact ⟨rfl, rfl⟩

end

variable [Fact (IsUnit (2 : LocalInt K))]

local notation "G" => grp (curve K)

def extend : (G).pt (.id O) ≃+ (G).pt ι :=
  AddEquiv.ofBijective ((G).map ι rfl) ((G).map_bijective_valuation _)

def norm : (G).pt ι ≃+ refE.pts K := castEq (modelR_eq ..)

def integral : refE.pts K ≃+ (G).pt (.id O) := (extend.trans norm).symm

theorem norm_integral (P : refE.pts K) : norm ((G).map ι rfl (integral P)) = P :=
  integral.symm_apply_apply _

def red : refE.pts K →+ (G).pt (residue O) :=
  ((G).map (residue O) rfl).comp integral.toAddMonoidHom

theorem redD : red (D 1 K) ≠ 0 := by
  intro h
  apply D_ne 1 K
  apply integral.injective
  refine (G).nsmul_ext_residue 2 (by simpa using (Fact.out : IsUnit (2:O))) ?_ ?_
  · change red _ = red _
    rw [h, map_zero]
  rw [←map_nsmul, two_smul, dup_D, map_zero, smul_zero]

theorem red_neq (P : refE.pts K) (d : ℕ) (h : (2*d) • P = D 1 K) :
    red P ≠ -red P := by
  intro e
  apply redD (K:=K)
  rw [←h, map_nsmul, mul_comm, mul_smul, two_smul,
    add_eq_zero_iff_eq_neg.mpr e, smul_zero]

theorem red_nonzero {P : refE.pts K} (h : red P ≠ -red P) : red P ≠ 0 :=
  fun e => h (by rw [e, neg_zero])

theorem x_nonzero {P : refE.pts K} (h : red P ≠ -red P) : x (red P) ≠ 0 := by
  intro e
  have hx := red_nonzero h
  apply h
  rw [← add_eq_zero_iff_eq_neg, dup_zero_iff hx, e]
  have hy : y (red P) = 0 := by
    have eq := equation hx
    rw [e, WeierstrassCurve.Affine.equation_iff] at eq
    simpa [curve, modelR, model] using eq
  rw [hy]
  simp [curve, modelR, model]

theorem x_value {P : refE.pts K} (h : red P ≠ 0) :
    ∃ t : O, ι t = x P ∧ residue O t = x (red P) := by
  have hr : ((integral P).proj.map (residue O)).InChart 2 := by
    change (red P).proj.InChart 2
    rw [Point.inChart_iff]
    exact exists_affine h
  obtain ⟨i, hi⟩ := PS.Point.exists_inChart (integral P).proj
  have ha : (integral P).proj.InChart 2 :=
    (hi.coords.inChart_iff _).mpr (isUnit_of_map_unit (residue O) _
      (((hi.coords.map _).inChart_iff _).mp hr))
  refine ⟨ha.normed 0, ?_, ?_⟩
  · have hx : x ((G).map ι rfl (integral P)) = x P :=
      (cast_xy _ _).1.symm.trans (congrArg _ (norm_integral P))
    rw [←hx, x, _root_.dite_eq_left (by exact ha.map ι)]
    exact (ha.map_normed _ _).symm
  rw [x, _root_.dite_eq_left (by exact hr)]
  exact (ha.map_normed _ _).symm

end Special

omit [Algebra ℚ K] in
theorem unit_two {p : Primes} (hp : p.val ≠ 2) [NormedAlgebra ℚ_[p] K] : IsUnit (2 : O) := by
  rw [LocalInt.isUnit_iff, ←LocalInt.norm_coe]
  have : (ι (2 : O)) = algebraMap ℚ_[p] K 2 := by rw [map_ofNat, map_ofNat]
  change ‖ι 2‖ = 1
  rw [this, norm_algebraMap']

  exact_mod_cast (Padic.norm_natCast_eq_one_iff (n:=2) (p:=p.val)).mpr
    (p.prop.coprime_iff_not_dvd.mpr
      ((Nat.prime_dvd_prime_iff_eq p.prop Nat.prime_two).not.mpr hp))

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Prim
