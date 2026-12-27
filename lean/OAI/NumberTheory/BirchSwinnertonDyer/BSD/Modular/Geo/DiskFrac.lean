module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Geo.DiskPos
import Mathlib.RingTheory.Valuation.ExtendToLocalization

/-!
# The fraction field of the disk
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Geo

open Common
open scoped NNReal nonZeroDivisors

variable {q : Nat.Primes}

namespace MakeDiskFrac

variable (q)

/-- An abstract fraction field with norm. -/
structure Package where
  E : Type
  [field : NontriviallyNormedField E]
  [ultra : IsUltrametricDist E]
  [algebra : Algebra (Disk q) E]
  [frac : IsFractionRing (Disk q) E]
  norm_map (x : Disk q) : ‖algebraMap _ E x‖ = ‖x‖

private def vn : Valuation (Disk q) ℝ≥0 where
  toFun x := ‖x‖₊
  map_zero' := nnnorm_zero
  map_one' := nnnorm_one
  map_mul' := nnnorm_mul
  map_add_le_max' x y := (NNReal.coe_le_coe.mp (IsUltrametricDist.norm_add_le_max x y))

private lemma hn : (Disk q)⁰ ≤ (vn q).supp.primeCompl :=
  fun _ h => show _ ≠ 0 from nnnorm_ne_zero_iff.mpr (nonZeroDivisors.ne_zero h)

private def v : Valuation (FractionRing (Disk q)) ℝ≥0 :=
  (vn q).extendToLocalization (hn q) _

private def av : AbsoluteValue (FractionRing (Disk q)) ℝ where
  toFun x := v q x
  nonneg' _ := NNReal.coe_nonneg _
  eq_zero' x := by rw [NNReal.coe_eq_zero,← not_iff_not]; exact (v q).ne_zero_iff
  map_mul' x y := congrArg NNReal.toReal (map_mul (v q) x y)
  add_le' x y := NNReal.coe_le_coe.mpr <| ((v q).map_add _ _).trans
    (max_le le_self_add le_add_self)

private abbrev normed : NormedField (FractionRing (Disk q)) :=
  (av q).toNormedField

attribute [local instance] normed

private lemma norm_map (x : Disk q) : ‖algebraMap _ (FractionRing (Disk q)) x‖ = ‖x‖ :=
  congrArg NNReal.toReal (Valuation.extendToLocalization_apply_map_apply _ (hn q) ..)

opaque pack : Package q :=
  letI : NontriviallyNormedField (FractionRing (Disk q)) := {
    non_trivial := by
      obtain ⟨x,hx⟩ := NormedField.exists_one_lt_norm (Cp q)
      exact ⟨algebraMap _ _ (algebraMap _ (Disk q) x), by rwa [norm_map,norm_algebraMap']⟩
  }
  { E := FractionRing (Disk q)
    ultra := IsUltrametricDist.isUltrametricDist_of_forall_norm_add_le_max_norm
      fun x y => NNReal.coe_le_coe.mpr ((v q).map_add x y)
    norm_map := norm_map q }

end MakeDiskFrac

open MakeDiskFrac

/-- The fraction field of the disk. -/
def DiskFrac (q : Nat.Primes) : Type := (pack q).E

namespace DiskFrac

instance : NontriviallyNormedField (DiskFrac q) := (pack q).field
instance : IsUltrametricDist (DiskFrac q) := (pack q).ultra
instance : Algebra (Disk q) (DiskFrac q) := (pack q).algebra
instance : IsFractionRing (Disk q) (DiskFrac q) := (pack q).frac

@[simp] lemma norm_disk (x : Disk q) : ‖algebraMap _ (DiskFrac q) x‖ = ‖x‖ :=
  (pack q).norm_map x

lemma isometry_disk : Isometry (algebraMap (Disk q) (DiskFrac q)) :=
  AddMonoidHomClass.isometry_of_norm _ norm_disk

lemma injective : Function.Injective (algebraMap (Disk q) (DiskFrac q)) :=
  isometry_disk.injective

instance : Algebra (Cp q) (DiskFrac q) :=
  ((algebraMap (Disk q) _).comp (algebraMap _ (Disk q))).toAlgebra

instance : IsScalarTower (Cp q) (Disk q) (DiskFrac q) :=
  IsScalarTower.of_algebraMap_eq' rfl

instance : NormedAlgebra (Cp q) (DiskFrac q) where
  norm_smul_le c x := by
    rw [Algebra.smul_def,norm_mul,IsScalarTower.algebraMap_apply _ (Disk q),
      norm_disk,norm_algebraMap']

instance : CharZero (DiskFrac q) := field_charZero q _

instance : Algebra ℂ (DiskFrac q) := archAlgebra q _
instance : IsScalarTower ℂ (Cp q) (DiskFrac q) := archTower q _
instance : IsScalarTower ℂ (Disk q) (DiskFrac q) :=
  IsScalarTower.of_algebraMap_eq (fun _ => rfl)

instance : Algebra (DiskPos q) (DiskFrac q) :=
  ((algebraMap (Disk q) _).comp (algebraMap _ (Disk q))).toAlgebra

instance : IsScalarTower (DiskPos q) (Disk q) (DiskFrac q) :=
  IsScalarTower.of_algebraMap_eq' rfl

instance : IsScalarTower (ballCp q) (DiskPos q) (DiskFrac q) :=
  IsScalarTower.of_algebraMap_eq fun x => by
    rw [IsScalarTower.algebraMap_apply (DiskPos q) (Disk q), DiskPos.toDisk_algebraMap]
    rfl

@[simp] lemma norm_posDisk (x : DiskPos q) :
    ‖algebraMap _ (DiskFrac q) x‖ = ‖algebraMap _ (Disk q) x‖ :=
  norm_disk (algebraMap _ _ x)

lemma norm_posDisk_le (x : DiskPos q) : ‖algebraMap _ (DiskFrac q) x‖ ≤ 1 := by
  rw [norm_posDisk]
  exact x.norm_le_one

local notation "ι" => algebraMap (Disk q) (DiskFrac q)
local notation "π" => algebraMap (DiskPos q) (DiskFrac q)

lemma divide (z : DiskFrac q) :
    ∃ (x : Disk q) (y : DiskPos q), z = ι x / π y ∧ ‖π y‖ = 1 ∧ ‖x‖ = ‖z‖ := by
  obtain ⟨a,b,hb,h⟩ := IsFractionRing.div_surjective (Disk q) z
  obtain ⟨i,u,e,hu,hc⟩ := b.normalize
  obtain ⟨y,rfl⟩ := DiskPos.range.mpr hu.le
  let t := b.coeff i
  have ht : t ≠ 0 := norm_ne_zero_iff.mp (hc.trans_ne
    (norm_ne_zero_iff.mpr (nonZeroDivisors.ne_zero hb)))
  let x := t⁻¹ • a
  have hz : z = ι x / π y := by
    rw [← h, ← e]
    have hx : t • x = a := smul_inv_smul₀ ht _
    rw [← hx, Algebra.smul_def, map_mul, Algebra.smul_def, map_mul,
      mul_div_mul_left _ _]
    · rfl
    exact (map_ne_zero (algebraMap (Cp q) (DiskFrac q))).mpr ht
  have hy : ‖π y‖ = 1 := (norm_posDisk y).trans hu
  exact ⟨x,y,hz,hy,by rw [hz,norm_div, norm_disk,hy,div_one]⟩

lemma divide_pos {z : DiskFrac q} (hz : ‖z‖ ≤ 1) :
    ∃ x y : DiskPos q, z = π x / π y ∧ ‖π y‖ = 1 := by
  obtain ⟨x,y,h,hy,hx⟩ := z.divide
  obtain ⟨a,rfl⟩ := DiskPos.range.mpr (hx.trans_le hz)
  exact ⟨a,y,h,hy⟩

lemma level (z : DiskFrac q) : ∃ a : Cp q, ‖a‖ = ‖z‖ := by
  obtain ⟨x,_,_,_,h⟩ := z.divide
  obtain ⟨i,hi⟩ := x.exists_norm_coeff
  exact ⟨_,hi.trans h⟩

instance : IsFractionRing (DiskPos q) (DiskFrac q) := by
  have : FaithfulSMul (DiskPos q) (DiskFrac q) :=
    (faithfulSMul_iff_algebraMap_injective ..).mpr (injective.comp DiskPos.injective)
  apply IsFractionRing.of_field
  intro z
  rcases le_total ‖z‖ 1 with l|l
  · obtain ⟨x,y,h,_⟩ := divide_pos l
    exact ⟨x,y,h⟩
  · obtain ⟨x,y,h,_⟩ := divide_pos (z := z⁻¹) (by rw [norm_inv]; exact inv_le_one_of_one_le₀ l)
    exact ⟨y,x,by rw [← inv_div,← h,inv_inv]⟩

private def twist (σ : Gq q) : DiskFrac q →+* DiskFrac q :=
  IsFractionRing.lift (g := (ι).comp (MulSemiringAction.toRingHom _ _ σ))
    (injective.comp (MulAction.injective σ))

private lemma twist_map (σ : Gq q) (x : Disk q) :
    twist σ (ι x) = ι (σ • x) :=
  by rw [twist, IsFractionRing.lift_algebraMap]; rfl

@[no_expose]
instance : MulSemiringAction (Gq q) (DiskFrac q) where
  smul σ := twist σ
  smul_zero _ := map_zero _
  smul_one _ := map_one _
  smul_add _ := map_add _
  smul_mul _ := map_mul _
  one_smul z := by
    change twist 1 z = z
    obtain ⟨a,b,_,rfl⟩ := IsFractionRing.div_surjective (Disk q) z
    rw [map_div₀,twist_map,twist_map,one_smul,one_smul]
  mul_smul σ τ z := by
    change twist (σ * τ) z = twist σ (twist τ z)
    obtain ⟨a,b,_,rfl⟩ := IsFractionRing.div_surjective (Disk q) z
    simp only [map_div₀,twist_map,mul_smul]

lemma gq_disk (σ : Gq q) (x : Disk q) : σ • ι x = ι (σ • x) :=
  twist_map ..

lemma gq_pos (σ : Gq q) (x : DiskPos q) : σ • π x = π (σ • x) := by
  simp only [IsScalarTower.algebraMap_apply (DiskPos q) (Disk q) (DiskFrac q),gq_disk,DiskPos.toDisk_gq]

lemma gq_algebraMap (σ : Gq q) (a : Cp q) :
    σ • algebraMap _ (DiskFrac q) a = algebraMap _ _ (σ • a) := by
  simp only [IsScalarTower.algebraMap_apply (Cp q) (Disk q) (DiskFrac q),gq_disk,Disk.gq_algebraMap]

lemma norm_gq (σ : Gq q) (z : DiskFrac q) : ‖σ • z‖ = ‖z‖ := by
  obtain ⟨a,b,_,rfl⟩ := IsFractionRing.div_surjective (Disk q) z
  simp only [div_eq_mul_inv,smul_mul',smul_inv'',norm_mul,norm_inv,gq_disk,norm_disk,Disk.norm_gq]

end DiskFrac

/-! ### Localization of positive ring at q -/

namespace DiskPos

local notation "ι" => algebraMap (DiskPos q) (Disk q)

instance : IsLocalization.Away (q.val : DiskPos q) (Disk q) := by
  apply IsLocalization.Away.mk
  · rw [map_natCast, ← map_natCast (algebraMap (Cp q) _)]
    exact (Nat.cast_ne_zero.mpr q.2.ne_zero).isUnit.map _
  · intro x
    open Filter in
    obtain ⟨n,hn⟩ :=
      ((tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg _) (norm_char_lt q)).const_mul ‖x‖).eventually
        (gt_mem_nhds (show ‖x‖*0 < 1 by simp)) |>.exists

    have : ‖x * ι q.val ^ n‖ ≤ 1 := by
      rw [norm_mul,norm_pow,map_natCast,← map_natCast (algebraMap (Cp q) _),norm_algebraMap']
      exact hn.le
    exact ⟨n,_,(ofDisk_spec _ this).symm⟩
  · intro a b e
    exact ⟨0,by rw [injective e]⟩

variable {A : Type*} [CommRing A] [Algebra (Cp q) A]

private def uu (f : DiskPos q →ₐ[ballCp q] A) : Disk q →+* A :=
  IsLocalization.Away.lift (q.val : DiskPos q) (g := f.toRingHom) (by
    rw [map_natCast, ← map_natCast (algebraMap (Cp q) A)]
    exact (Nat.cast_ne_zero.mpr q.2.ne_zero).isUnit.map _)

private lemma uu_apply (f : DiskPos q →ₐ[ballCp q] A) (x : DiskPos q) :
    uu f (ι x) = f x :=
  by rw [uu,IsLocalization.Away.lift_eq]; rfl

/-- Extending homomorphisms out of the positive ring. -/
@[no_expose]
def extend (f : DiskPos q →ₐ[ballCp q] A) : Disk q →ₐ[Cp q] A where
  toRingHom := uu f
  commutes' a := by
    suffices (uu f).comp (algebraMap (Cp q) _) = algebraMap _ _ by
      exact DFunLike.congr_fun this a
    refine IsLocalization.ringHom_ext (ballCp q)⁰ (RingHom.ext fun b => ?_)
    change uu f (algebraMap (Cp q) _ b) = _
    rw [← toDisk_algebraMap, uu_apply, f.commutes]
    rfl

lemma extend_apply (f : DiskPos q →ₐ[ballCp q] A) (x : DiskPos q) :
    extend f (ι x) = f x := uu_apply f x

end DiskPos
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Geo
