module

public import OAI.ArithmeticGeometry.Langlands.DVRHull.DVRHullMap
public import OAI.ArithmeticGeometry.Langlands.PeriodRR.Pair

/-!
# Pair builders

Given a complete DVR and an affine ring in its fraction field satisfying
the fundamental sequence, build the corresponding `PeriodRR.Pair`.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.ArithmeticGeometry.Langlands

open PeriodRR

namespace CompleteDVR

variable {R O K k : Type} [Field R] [CommRing O] [Field K] [Field k]
variable [Algebra R O] [Algebra R K] [Algebra R k] [Algebra O K]
variable {θ : O →ₐ[R] k} {t : O} (D : CompleteDVR θ t)

/-- Fundamental sequence with affine ring `A`: intersection `R`, sum `K`. -/
structure Fundamental (_D : CompleteDVR θ t) (A : Subalgebra R K) : Prop where
  constants : ∀ {x : K}, x ∈ A → x ∈ (algebraMap O K).range → x ∈ (algebraMap R K).range
  approx : ∀ x : K, ∃ a ∈ A, x - a ∈ (algebraMap O K).range

section

variable [IsFractionRing O K]

/-- Identification with the image in the fraction field. -/
def rangeEquiv (O K : Type) [CommRing O] [Field K] [Algebra O K] [IsFractionRing O K] :
    O ≃+* (algebraMap O K).range :=
  RingEquiv.ofBijective (algebraMap O K).rangeRestrict
    ⟨fun _ _ h => IsFractionRing.injective O K (congrArg Subtype.val h),
      (algebraMap O K).rangeRestrict_surjective⟩

omit [Algebra R K] in
@[simp] theorem rangeEquiv_apply (x : O) :
    (rangeEquiv O K x : K) = algebraMap O K x := rfl

variable [IsScalarTower R O K] [CharZero k]
variable (A : Subalgebra R K) (F : D.Fundamental A)

/-- The resulting pair. -/
def pair : Pair K where
  O := (algebraMap O K).range
  t := algebraMap O K t
  t_ne := D.map_ne_zero
  t_mem := ⟨_, rfl⟩
  k := k
  res := θ.toRingHom.comp (rangeEquiv O K).symm.toRingHom
  surj_res := D.surjective.comp (rangeEquiv O K).symm.surjective
  res_t := by
    change θ ((rangeEquiv O K).symm (rangeEquiv O K t)) = 0
    rw [RingEquiv.symm_apply_apply]
    exact D.vanishes
  div_mem x hx := by
    obtain ⟨y, rfl⟩ := (rangeEquiv O K).surjective x
    change θ ((rangeEquiv O K).symm _) = 0 at hx
    rw [RingEquiv.symm_apply_apply, D.eq_zero_iff] at hx
    obtain ⟨z, rfl⟩ := hx
    refine ⟨z, ?_⟩
    rw [rangeEquiv_apply, map_mul, mul_div_cancel_left₀ _ D.map_ne_zero]
  inv_mem x hx := by
    obtain ⟨y, rfl⟩ := (rangeEquiv O K).surjective x
    change θ ((rangeEquiv O K).symm _) ≠ 0 at hx
    rw [RingEquiv.symm_apply_apply] at hx
    obtain ⟨u, rfl⟩ := D.isUnit hx
    refine ⟨↑u⁻¹, eq_inv_of_mul_eq_one_left ?_⟩
    rw [rangeEquiv_apply, ← map_mul, Units.inv_mul, map_one]
  clear x := D.clear x
  A := A.toSubring
  constants := fun hx hy => by
    obtain ⟨a, rfl⟩ := F.constants hx hy
    rw [← map_inv₀]
    exact ⟨A.algebraMap_mem _, algebraMap R O a⁻¹, (IsScalarTower.algebraMap_apply R O K _).symm⟩
  fundamental := F.approx

/-- Compatibility of residues. -/
theorem res_eq (z : (D.pair A F).O) (a : O) (h : algebraMap O K a = z) :
    (D.pair A F).res z = θ a := by
  change θ ((rangeEquiv O K).symm z) = _
  have : rangeEquiv O K a = z := Subtype.ext h
  rw [← this, RingEquiv.symm_apply_apply]

end

end CompleteDVR

namespace DVRHull

variable {R A A' k k' : Type} [Field R] [CommRing A] [CommRing A'] [Field k] [Field k']
variable [Algebra R A] [Algebra R k] [Algebra R A'] [Algebra R k']
variable {θ : A →ₐ[R] k} {t : A} {θ' : A' →ₐ[R] k'} {t' : A'}
variable (H : DVRHull θ t) (H' : DVRHull θ' t')
variable (f : A →ₐ[R] A') (hf : f t = t')

include hf in
theorem ne_of_map : H'.ι (f t) ≠ 0 := by rw [hf]; exact H'.dvr.ne_zero

/-- Shorthand when mapping `t` to `t'`. -/
abbrev mapK' : H.K →ₐ[R] H'.K :=
  H.mapK H' f (dvd_of_eq hf.symm) (H'.ne_of_map f hf)

variable [CharZero k] [CharZero k']
variable {B : Subalgebra R H.K} {B' : Subalgebra R H'.K}
variable (F : H.dvr.Fundamental B) (F' : H'.dvr.Fundamental B')
variable (g : k →ₐ[R] k') (hg : ∀ a, θ' (f a) = g (θ a))

/-- Induced map on pairs. -/
def pairHom (ha : ∀ x ∈ B, H.mapK' H' f hf x ∈ B') :
    PairHom (H.dvr.pair B F) (H'.dvr.pair B' F') where
  fieldMap := (H.mapK' H' f hf).toRingHom
  residue := g.toRingHom
  affine_mem := ha _
  int_mem := fun h => by
    obtain ⟨x, rfl⟩ := h
    exact ⟨_, (H.mapK_inc H' f (dvd_of_eq hf.symm) (H'.ne_of_map f hf) x).symm⟩
  compat z := by
    obtain ⟨x, hx⟩ := z.property
    rw [H.dvr.res_eq _ _ z x hx]
    exact (H'.dvr.res_eq _ _ _ _ (by
      change _ = H.mapK' H' f hf z
      rw [← hx, mapK', mapK_inc])).trans (H.res_map H' f (dvd_of_eq hf.symm) g hg x)
  map_t := by
    change H.mapK' H' f hf (algebraMap _ _ (H.ι t)) = algebraMap _ _ (H'.ι t')
    rw [mapK', mapK_inc, map_ι, hf]

end DVRHull
end OAI.ArithmeticGeometry.Langlands
