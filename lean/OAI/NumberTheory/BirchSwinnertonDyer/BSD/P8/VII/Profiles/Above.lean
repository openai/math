module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Sch.GeoCharts
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.VII.Profiles.Basic
import Mathlib.RingTheory.Valuation.LocalSubring

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.VII.Profiles

open BSD.Common

variable {R A : Type} [CommRing R] [CommRing A]
variable {K Ω : Type} [Field K] [Field Ω]

/-- Valuation ring of a test field dominating a given local ring. -/
structure Above (i : A →+* Ω) where
  O : ValuationSubring Ω
  j : A →+* O
  [localHom : IsLocalHom j]
  over : O.subtype.comp j = i

attribute [instance] Above.localHom

namespace Above

instance [IsLocalRing A] (i : A →+* Ω) : Nonempty (Above i) := by
  obtain ⟨V, h, h'⟩ := IsLocalRing.exists_factor_valuationRing i
  exact ⟨{ O := V, j := i.codRestrict V.toSubring h, localHom := h', over := rfl }⟩


variable [IsDomain A] [Algebra A K] [IsFractionRing A K] (i : K →+* Ω)

theorem valuative [ValuationRing A]
    (v : Above (i.comp (algebraMap A K))) (x : K) (hx : i x ∈ v.O) :
    x ∈ (algebraMap A K).range := by
  by_cases h : x = 0
  · simp [h]
  rcases ValuationRing.isInteger_or_isInteger A x with w | ⟨y, hy⟩
  · exact w
  have u : IsUnit y := by
    rw [← isUnit_map_iff v.j]
    apply isUnit_iff_exists_inv.mpr
    refine ⟨⟨_, hx⟩, Subtype.ext ?_⟩
    change (v.O.subtype.comp v.j) y * i x = 1
    rw [v.over, RingHom.comp_apply, hy, ← map_mul, inv_mul_cancel₀ h, map_one]
  obtain ⟨a, ha⟩ := u.exists_right_inv
  refine ⟨a, ?_⟩
  have e := congrArg (algebraMap A K) ha
  rw [map_mul, hy, map_one] at e
  exact mul_left_cancel₀ (inv_ne_zero h) (e.trans (inv_mul_cancel₀ h).symm)

omit [IsDomain A]
theorem normal [IsLocalRing A] [IsIntegrallyClosed A] (x : K)
    (hx : ∀ v : Above (i.comp (algebraMap A K)), i x ∈ v.O) :
    x ∈ (algebraMap A K).range := by
  let B := LocalSubring.range (algebraMap A K)
  let e : A ≃+* B.toSubring := RingEquiv.ofBijective (algebraMap A K).rangeRestrict
    ⟨fun _ _ h => IsFractionRing.injective A K (congrArg Subtype.val h),
      RingHom.rangeRestrict_surjective _⟩
  have : IsIntegrallyClosedIn B.toSubring K := by
    refine Subring.isIntegrallyClosedIn_iff.mpr fun z hz =>
      (isIntegrallyClosed_iff (R := A) K).mp inferInstance ?_
    apply RingHom.IsIntegralElem.of_comp (f := e.symm.toRingHom)
    have h : (algebraMap A K).comp e.symm.toRingHom = algebraMap B.toSubring K :=
      RingHom.ext fun t => congrArg Subtype.val (e.apply_symm_apply t)
    rw [h]; exact hz
  by_contra h
  obtain ⟨V, ⟨le, loc⟩, ne⟩ :=
    LocalSubring.exists_le_valuationSubring_of_isIntegrallyClosedIn (R := B) h
  obtain ⟨w⟩ : Nonempty (Above (i.comp (algebraMap V K))) := inferInstance
  let j : B.toSubring →+* V := Subring.inclusion le
  have : IsLocalHom j := loc
  have : IsLocalHom e.toRingHom := IsLocalHom.of_surjective _ e.surjective
  let v : Above (i.comp (algebraMap A K)) :=
    ⟨w.O, (w.j.comp j).comp e.toRingHom, by
      rw [← RingHom.comp_assoc, ← RingHom.comp_assoc, w.over]; rfl⟩
  obtain ⟨a, ha⟩ := valuative i w x (hx v)
  exact ne (ha ▸ a.property)

end Above

theorem lift_affine {X : Sch R} [X.Aff] {B : Type} [CommRing B]
    {a : R →+* A} {b : R →+* B} {i : A →+* B}
    (inj : Function.Injective i) (hi : i.comp a = b) (x : X.pt b)
    (h : ∀ z : X.Func, X.eval x z ∈ i.range) :
    ∃ y, X.map i hi y = x := by
  let e : A ≃+* i.range := RingEquiv.ofBijective i.rangeRestrict
    ⟨fun _ _ h => inj (congrArg Subtype.val h), i.rangeRestrict_surjective⟩
  let f := e.symm.toRingHom.comp ((X.eval x).codRestrict _ h)
  have hh (z) : i (f z) = X.eval x z :=
    congrArg Subtype.val (e.apply_symm_apply _)
  have hf : f.comp (algebraMap R _) = a := by
    ext r
    apply inj
    rw [RingHom.comp_apply, hh, Sch.eval_algebraMap]
    exact DFunLike.congr_fun hi.symm _
  obtain ⟨y, hy⟩ := Sch.eval_surj hf
  exact ⟨y, Sch.eval_injective (RingHom.ext fun _ => by rw [Sch.eval_map_apply, hy, hh])⟩

def Spark.closure (a : R →+* K) : Spark R where
  K := AlgebraicClosure K
  ι := (algebraMap K _).comp a

open IsLocalRing

namespace Above

variable {s : Spark R} {i : A →+* s.K} (v : Above i)
variable {a : R →+* A} (h : i.comp a = s.ι)

def place : Place R where
  gen := s
  special := Spark.closure ((residue v.O).comp (v.j.comp a))
  O := v.O
  ι := v.j.comp a
  π := (algebraMap (ResidueField v.O) (AlgebraicClosure (ResidueField v.O))).comp (residue v.O)
  localHom := by change IsLocalHom ((algebraMap _ (AlgebraicClosure _)).comp _); infer_instance
  generic := by rw [← RingHom.comp_assoc, v.over, h]
  residue := rfl

theorem generic {X : Sch R} (x : X.pt a) :
    X.map _ (v.place h).generic (X.map v.j rfl x) = X.map i h x :=
  X.map_map_eq v.over x

theorem support {X : Sch R} [IsLocalRing A] (x : X.pt a) :
    X.support (X.map _ (v.place h).residue (X.map v.j rfl x)) = X.support x :=
  (Sch.support_map _ _ _).trans (Sch.support_map v.j _ _)

end Above
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.VII.Profiles
