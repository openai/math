module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Geo.Disk
public import Mathlib.RingTheory.PowerSeries.Inverse
public import Mathlib.Analysis.Normed.Ring.Units

/-!
# Integral model of the disk
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Geo

open scoped PowerSeries
open Common

namespace MakeDiskPos

variable (q : Nat.Primes)

/-- Abstract characterization of the positive disk model. -/
structure Package where
  R : Type
  [ring : CommRing R]
  [algebra : Algebra (ballCp q) R]
  inj : R →ₐ[ballCp q] Disk q
  injective : Function.Injective inj
  range (x : Disk q) : (∃ y, inj y = x) ↔ ‖x‖ ≤ 1

private def model : Subalgebra (ballCp q) (Disk q) where
  carrier := {x | ‖x‖ ≤ 1}
  add_mem' := NA.add
  mul_mem' hx hy := (norm_mul_le _ _).trans (_root_.le_trans (_root_.mul_le_of_le_one_left (norm_nonneg _) hx) hy)
  algebraMap_mem' x := (norm_algebraMap' (Disk q) (x : Cp q)).trans_le x.property

opaque pack : Package q := {
  R := model q
  inj := (model q).val
  injective := Subtype.val_injective
  range _ := ⟨by rintro ⟨x,rfl⟩; exact x.property, fun h => ⟨⟨_,h⟩, rfl⟩⟩
}

end MakeDiskPos

open MakeDiskPos

/-- Integral model of the disk: power series over ballCp with relatively TB coefficients. -/
def DiskPos (q : Nat.Primes) : Type := (pack q).R

variable {q : Nat.Primes}

namespace DiskPos

instance : CommRing (DiskPos q) := (pack q).ring
instance : Algebra (ballCp q) (DiskPos q) := (pack q).algebra

def inj : DiskPos q →ₐ[ballCp q] Disk q := (pack q).inj

instance : Algebra (DiskPos q) (Disk q) := inj.toAlgebra
instance : IsScalarTower (ballCp q) (DiskPos q) (Disk q) :=
  IsScalarTower.of_algebraMap_eq (fun x => (inj.commutes x).symm)

local notation "ι" => algebraMap (DiskPos q) (Disk q)

lemma injective : Function.Injective ι := (pack q).injective

lemma range {x : Disk q} : (∃ y, ι y = x) ↔ ‖x‖ ≤ 1 := (pack q).range _

lemma norm_le_one (x : DiskPos q) : ‖ι x‖ ≤ 1 :=
  range.mp ⟨x,rfl⟩

/-- Lift a disk series of norm at most one. -/
@[no_expose]
def ofDisk (x : Disk q) (hx : ‖x‖ ≤ 1) : DiskPos q := (range.mpr hx).choose

@[simp] lemma ofDisk_spec (x : Disk q) (hx : ‖x‖ ≤ 1) :
    algebraMap _ (Disk q) (ofDisk x hx) = x :=
  (range.mpr hx).choose_spec

lemma toDisk_algebraMap (a : ballCp q) :
    ι (algebraMap (ballCp q) (DiskPos q) a) = algebraMap (Cp q) (Disk q) a :=
  inj.commutes _

/-- The coordinate as a positive series. -/
def X : DiskPos q := ofDisk Disk.X Disk.norm_X.le

@[simp] lemma toDisk_X : algebraMap _ (Disk q) (X (q := q)) = Disk.X := ofDisk_spec _ _

private def rawSeries (x : DiskPos q) : (ballCp q)⟦X⟧ :=
  PowerSeries.mk fun i => ⟨Disk.coeff i (ι x), (Disk.norm_coeff_le _ _).trans x.norm_le_one⟩

private def forget := PowerSeries.map (algebraMap (ballCp q) (Cp q))

private lemma fi : Function.Injective (forget (q := q)) :=
  PowerSeries.map_injective _ Subtype.val_injective

private lemma raw (x : DiskPos q) :
    forget (rawSeries x) = Disk.series (ι x) := by
  ext
  rw [forget, PowerSeries.coeff_map, rawSeries, PowerSeries.coeff_mk]; rfl

/-- Expansion as an integral power series. -/
@[no_expose]
def series : DiskPos q →ₐ[ballCp q] (ballCp q)⟦X⟧ where
  toFun := rawSeries
  map_zero' := by apply fi; simp [raw]
  map_one' := by apply fi; simp [raw]
  map_mul' x y := by apply fi; simp [raw]
  map_add' x y := by apply fi; simp [raw]
  commutes' a := by
    apply fi
    rw [raw,toDisk_algebraMap,Disk.series_algebraMap,PowerSeries.algebraMap_apply,
      forget,PowerSeries.map_C, Algebra.algebraMap_self_apply]
    rfl

def coeff (i : ℕ) : DiskPos q →ₗ[ballCp q] ballCp q :=
  (PowerSeries.coeff i).comp series.toLinearMap

@[simp] lemma coeff_series (x : DiskPos q) (i : ℕ) :
    PowerSeries.coeff i (series x) = coeff i x := rfl

lemma map_series (x : DiskPos q) :
    PowerSeries.map (algebraMap (ballCp q) (Cp q)) (series x) = Disk.series (ι x) :=
  raw x

lemma series_injective : Function.Injective (series (q := q)) :=
  fun _ _ h => injective (Disk.series_injective (by rw [← map_series, ← map_series,h]))

@[simp] lemma coeff_toDisk (x : DiskPos q) (i : ℕ) :
    Disk.coeff i (ι x) = (coeff i x : Cp q) := by
  rw [← Disk.coeff_series,← map_series,PowerSeries.coeff_map]; rfl

@[ext]
lemma ext {x y : DiskPos q} (h : ∀ i, coeff i x = coeff i y) : x = y :=
  series_injective (PowerSeries.ext h)

lemma series_algebraMap (a : ballCp q) :
    series (algebraMap (ballCp q) (DiskPos q) a) = PowerSeries.C a := by
  rw [series.commutes, PowerSeries.algebraMap_apply, Algebra.algebraMap_self_apply]

lemma coeff_algebraMap (a : ballCp q) (i : ℕ) :
    coeff i (algebraMap (ballCp q) (DiskPos q) a) = if i = 0 then a else 0 := by
  rw [← coeff_series,series_algebraMap,PowerSeries.coeff_C]

@[simp] lemma series_X : series (X (q := q)) = PowerSeries.X := by
  apply fi
  rw [forget,map_series,toDisk_X,Disk.series_X, PowerSeries.map_X]

lemma coeff_X (i : ℕ) : coeff i (X (q := q)) = if i = 1 then 1 else 0 := by
  rw [← coeff_series,series_X,PowerSeries.coeff_X]

lemma relTB (x : DiskPos q) : RelTB (Set.range fun i => (coeff i x : Cp q)) := by
  simpa only [coeff_toDisk] using Disk.relTB (ι x)

def mk (f : ℕ → ballCp q) (h : RelTB (Set.range fun i => (f i : Cp q))) : DiskPos q :=
  ofDisk (Disk.mk _ h) (Disk.norm_le.mpr fun i => by rw [Disk.coeff_mk]; exact (f i).property)

@[simp] lemma coeff_mk (f : ℕ → ballCp q) (h) (i : ℕ) : coeff i (mk f h) = f i := by
  apply Subtype.ext
  rw [← coeff_toDisk,mk,ofDisk_spec,Disk.coeff_mk]

lemma series_mk (f : ℕ → ballCp q) (h) :
    series (mk f h) = PowerSeries.mk f := by ext; simp

lemma range_series {f : (ballCp q)⟦X⟧} :
    (∃ x, series x = f) ↔ RelTB (Set.range fun i => (PowerSeries.coeff i f).val) := by
  refine ⟨?_, fun h => ⟨mk (fun i => PowerSeries.coeff i f) h, by ext; simp⟩⟩
  rintro ⟨x,rfl⟩
  exact x.relTB

/-! ### Reduction -/

/-- Reduction of a series with integral coefficients. -/
def side : DiskPos q →+* (kq q)⟦X⟧ :=
  (PowerSeries.map (redHom (Cp q))).comp series.toRingHom

@[simp] lemma coeff_side (x : DiskPos q) (i : ℕ) :
    PowerSeries.coeff i (side x) = redHom _ (coeff i x) :=
  PowerSeries.coeff_map ..

lemma side_algebraMap (a : ballCp q) :
    side (algebraMap (ballCp q) (DiskPos q) a) = PowerSeries.C (redHom _ a) := by
  rw [side, RingHom.comp_apply, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom,
    series_algebraMap, PowerSeries.map_C]

@[simp] lemma side_X : side (X (q := q)) = PowerSeries.X := by
  simp [side]

lemma side_zero {x : DiskPos q} : side x = 0 ↔ ‖ι x‖ < 1 := by
  rw [Disk.norm_lt]
  constructor
  · intro h i
    rw [coeff_toDisk]
    change ‖coeff i x‖ < 1
    rw [← redHom_zero, ← coeff_side, h, map_zero]
  · intro h
    ext i
    rw [coeff_side,map_zero,redHom_zero]
    change ‖(coeff i x : Cp q)‖ < 1
    simpa only [coeff_toDisk] using h i

lemma side_ne {x : DiskPos q} : side x ≠ 0 ↔ ‖ι x‖ = 1 := by
  rw [Ne,side_zero,not_lt]
  exact ⟨le_antisymm x.norm_le_one, fun h => h.ge⟩

lemma side_eq {x y : DiskPos q} : side x = side y ↔ ‖ι x - ι y‖ < 1 := by
  rw [← sub_eq_zero,← map_sub,side_zero,map_sub]

/-- Reduction of the constant term. -/
def center : DiskPos q →+* kq q := PowerSeries.constantCoeff.comp side

lemma center_eq (x : DiskPos q) : center x = redHom _ (coeff 0 x) := by
  simpa only [center,RingHom.comp_apply,PowerSeries.coeff_zero_eq_constantCoeff_apply]
    using coeff_side x 0

lemma center_algebraMap (a : ballCp q) :
    center (algebraMap (ballCp q) (DiskPos q) a) = redHom _ a := by
  rw [center_eq,coeff_algebraMap,_root_.ite_eq_left rfl]

@[simp] lemma center_X : center (X (q := q)) = 0 := by
  rw [center_eq,coeff_X,_root_.ite_eq_right (by decide),map_zero]

/-! ### From unramified coefficients -/

private def withUnram (f : (UO q)⟦X⟧) : DiskPos q :=
  mk (fun i => algebraMap _ (ballCp q) (PowerSeries.coeff i f)) <|
    (RelTB.UK_ball q).subset (by
      rintro _ ⟨i,rfl⟩
      exact ⟨PowerSeries.coeff i f,rfl⟩)

private lemma withUnram_spec (f : (UO q)⟦X⟧) :
    series (withUnram f) = PowerSeries.map (algebraMap _ _) f := by
  ext
  rw [coeff_series,withUnram,coeff_mk,PowerSeries.coeff_map]

/-- Include integral series over the unramified integers. -/
@[no_expose]
def unram : (UO q)⟦X⟧ →+* DiskPos q where
  toFun := withUnram
  map_zero' := by apply series_injective; simp [withUnram_spec]
  map_one' := by apply series_injective; simp [withUnram_spec]
  map_mul' _ _ := by apply series_injective; simp [withUnram_spec]
  map_add' _ _ := by apply series_injective; simp [withUnram_spec]

lemma series_unram (f : (UO q)⟦X⟧) :
    series (unram f) = PowerSeries.map (algebraMap _ _) f := withUnram_spec f

lemma coeff_unram (f : (UO q)⟦X⟧) (i : ℕ) :
    coeff i (unram f) = algebraMap _ _ (PowerSeries.coeff i f) := by
  rw [← coeff_series,series_unram,PowerSeries.coeff_map]

lemma side_unram (f : (UO q)⟦X⟧) :
    side (unram f) = PowerSeries.map unred f := by
  ext; rw [coeff_side,coeff_unram,PowerSeries.coeff_map]; rfl

lemma unram_C (a : UO q) :
    unram (PowerSeries.C a) = algebraMap _ _ (algebraMap _ (ballCp q) a) :=
  series_injective (by rw [series_unram,PowerSeries.map_C,series_algebraMap])

@[simp] lemma unram_X : unram PowerSeries.X = X (q := q) :=
  series_injective (by rw [series_unram,PowerSeries.map_X,series_X])

lemma side_surjective : Function.Surjective (side (q := q)) := by
  intro f
  obtain ⟨g,rfl⟩ := PowerSeries.map_surjective _ (unred_surjective q) f
  exact ⟨_,side_unram g⟩

/-! ### Scaling and norm -/

lemma normalize (x : DiskPos q) :
    ∃ n : ℕ, ∃ y : DiskPos q, algebraMap _ _ (coeff n x) * y = x ∧
      ‖ι y‖ = 1 ∧ ‖coeff n x‖ = ‖ι x‖ := by
  obtain ⟨n,z,e,hz,hc⟩ := Disk.normalize (ι x)
  rw [coeff_toDisk] at e hc
  obtain ⟨y,rfl⟩ := range.mpr hz.le
  exact ⟨n,y,injective (by rw [map_mul,toDisk_algebraMap,← Algebra.smul_def,e]), hz,hc⟩

lemma scale_dvd (a : ballCp q) (x : DiskPos q) :
    algebraMap _ _ a ∣ x ↔ ‖ι x‖ ≤ ‖a‖ := by
  constructor
  · rintro ⟨y,rfl⟩
    rw [map_mul,toDisk_algebraMap,← Algebra.smul_def,norm_smul]
    exact mul_le_of_le_one_right (norm_nonneg _) y.norm_le_one
  · intro h
    obtain ⟨n,y,e,_,hc⟩ := x.normalize
    have : a ∣ coeff n x := LocalInt.dvd_iff.mpr (hc.trans_le h)
    exact (map_dvd _ this).trans ⟨y,e.symm⟩

instance : NormMulClass (Disk q) where
  norm_mul x y := by
    obtain ⟨i,u,ex,hu,hcx⟩ := x.normalize
    obtain ⟨j,v,ey,hv,hcy⟩ := y.normalize
    obtain ⟨a,rfl⟩ := range.mpr hu.le
    obtain ⟨b,rfl⟩ := range.mpr hv.le
    have e : ‖ι (a*b)‖ = 1 := side_ne.mp (by
      rw [map_mul]
      exact mul_ne_zero (side_ne.mpr hu) (side_ne.mpr hv))
    calc
      _ = ‖(x.coeff i * y.coeff j) • ι (a*b)‖ := by rw [map_mul, ← smul_mul_smul_comm, ex, ey]
      _ = _ := by rw [norm_smul, norm_mul, hcx, hcy, e, mul_one]

instance : IsDomain (Disk q) := Function.Injective.isDomain _ Disk.series_injective
instance : IsDomain (DiskPos q) := Function.Injective.isDomain _ injective

/-! ### Locality -/

lemma isUnit_of_toDisk {x : DiskPos q} (h : IsUnit (ι x)) (hx : ‖ι x‖ = 1) : IsUnit x := by
  obtain ⟨y,e⟩ := isUnit_iff_exists_inv.mp h
  have : ‖y‖ = 1 := by rw [← one_mul ‖y‖,← hx,← norm_mul,e,norm_one,hx]
  obtain ⟨z,rfl⟩ := range.mpr this.le
  exact isUnit_iff_exists_inv.mpr ⟨z,injective (by rw [map_mul,e,map_one])⟩

lemma isUnit_of_side_one {x : DiskPos q} (h : side x = 1) : IsUnit x := by
  apply isUnit_of_toDisk _ (side_ne.mp (h.trans_ne one_ne_zero))
  rw [← sub_sub_cancel 1 (ι x)]
  exact (Units.oneSub _ (by
    rw [← map_one ι]
    exact side_eq.mp (by rw [map_one,h]))).isUnit

lemma center_ne {x : DiskPos q} : center x ≠ 0 ↔ IsUnit x := by
  constructor
  · intro h
    have hs : IsUnit (side x) := PowerSeries.isUnit_iff_constantCoeff.mpr
      (show IsUnit (center x) from h.isUnit)
    obtain ⟨y,hy⟩ := isUnit_iff_exists_inv.mp hs
    obtain ⟨z,rfl⟩ := side_surjective y
    exact isUnit_of_mul_isUnit_left (isUnit_of_side_one (by rw [map_mul,hy]))
  · intro h
    exact (h.map center).ne_zero

instance : IsLocalHom (center (q := q)) where
  map_nonunit _ h := center_ne.mp h.ne_zero

open IsLocalRing

instance : IsLocalRing (DiskPos q) where
  isUnit_or_isUnit_of_add_one {a b} e := by
    rw [← center_ne,← center_ne]
    have h : center a + center b ≠ 0 := by rw [← map_add,e,map_one]; exact one_ne_zero
    by_cases ha : center a = 0
    · rw [ha,zero_add] at h; exact .inr h
    exact .inl ha

lemma center_zero {x : DiskPos q} : center x = 0 ↔ x ∈ maximalIdeal _ := by
  rw [← not_iff_not,notMem_maximalIdeal]; exact center_ne

lemma center_surjective : Function.Surjective (center (q := q)) := by
  intro a
  obtain ⟨b,rfl⟩ := redHom_surjective (Cp q) a
  exact ⟨_, center_algebraMap b⟩

instance : IsLocalHom (side (q := q)) where
  map_nonunit _ h := center_ne.mp ((h.map PowerSeries.constantCoeff).ne_zero)

instance : IsLocalHom (algebraMap (ballCp q) (DiskPos q)) where
  map_nonunit x h := by
    rw [← center_ne,center_algebraMap] at h
    rw [← notMem_maximalIdeal,LocalInt.mem_maximalIdeal_iff]
    exact mt redHom_zero.mpr h

instance : IsLocalHom (unram (q := q)) where
  map_nonunit x h := by
    rw [← center_ne,center_eq,coeff_unram] at h
    rw [PowerSeries.isUnit_iff_constantCoeff,← unred_ne]
    rw [PowerSeries.coeff_zero_eq_constantCoeff_apply] at h
    exact h

lemma norm_unit {x : DiskPos q} (h : IsUnit x) : ‖ι x‖ = 1 :=
  side_ne.mp (h.map side).ne_zero

/-! ### Galois -/

end DiskPos

-- Matches Common.Hodge.restrictAction when imported.
scoped instance (priority := 50) : MulSemiringAction (Gq q) (ballCp q) where
  smul σ x := ⟨σ • x.val,(norm_gq σ _).trans_le x.property⟩
  one_smul _ := Subtype.ext (one_smul _ _)
  mul_smul _ _ _ := Subtype.ext (mul_smul _ _ _)
  smul_add _ _ _ := Subtype.ext (smul_add _ _ _)
  smul_zero _ := Subtype.ext (smul_zero _)
  smul_mul _ _ _ := Subtype.ext (smul_mul' _ _ _)
  smul_one _ := Subtype.ext (smul_one _)

lemma ballCp.coe_gq (σ : Gq q) (x : ballCp q) : (σ • x).val = σ • x.val := rfl
lemma ballCp.red_gq (σ : Gq q) (x : ballCp q) : redHom _ (σ • x) = σ • redHom _ x :=
  (red_int _).unique ((red_int x).gq σ) rfl
lemma UO.map_gq (σ : Gq q) (x : UO q) :
    algebraMap _ (ballCp q) (σ • x) = σ • algebraMap _ _ x :=
  Subtype.ext (UO.algebraMap_gq _ _)

namespace DiskPos

local notation "ι" => algebraMap (DiskPos q) (Disk q)

@[no_expose]
instance : SMul (Gq q) (DiskPos q) where
  smul σ x := ofDisk (σ • ι x) ((Disk.norm_gq _ _).trans_le x.norm_le_one)

@[simp] lemma toDisk_gq (σ : Gq q) (x : DiskPos q) : ι (σ • x) = σ • ι x := ofDisk_spec _ _

instance : MulSemiringAction (Gq q) (DiskPos q) where
  one_smul _ := injective (by simp)
  mul_smul _ _ _ := injective (by simp only [toDisk_gq,mul_smul])
  smul_zero _ := injective (by simp)
  smul_one _ := injective (by simp)
  smul_add _ _ _ := injective (by simp)
  smul_mul _ _ _ := injective (by simp only [toDisk_gq,map_mul,smul_mul'])

@[simp] lemma coeff_gq (σ : Gq q) (x : DiskPos q) (i : ℕ) :
    coeff i (σ • x) = σ • coeff i x := by
  apply Subtype.ext
  rw [← coeff_toDisk,toDisk_gq,Disk.coeff_gq,coeff_toDisk,ballCp.coe_gq]

lemma gq_algebraMap (σ : Gq q) (a : ballCp q) :
    σ • algebraMap _ (DiskPos q) a = algebraMap _ _ (σ • a) := by
  apply injective
  rw [toDisk_gq,toDisk_algebraMap,toDisk_algebraMap,Disk.gq_algebraMap,ballCp.coe_gq]

@[simp] lemma gq_X (σ : Gq q) : σ • (X : DiskPos q) = X := injective (by simp)

lemma side_gq (σ : Gq q) (x : DiskPos q) :
    side (σ • x) = PowerSeries.map (MulSemiringAction.toRingHom _ _ σ) (side x) := by
  ext
  rw [PowerSeries.coeff_map, coeff_side,coeff_side,coeff_gq,ballCp.red_gq]
  rfl

lemma center_gq (σ : Gq q) (x : DiskPos q) :
    center (σ • x) = σ • center x := by
  rw [center_eq,center_eq,coeff_gq,ballCp.red_gq]

lemma gq_unram (σ : Gq q) (f : (UO q)⟦X⟧) :
    σ • unram f = unram (PowerSeries.map (MulSemiringAction.toRingHom _ _ σ) f) := by
  ext i
  rw [coeff_gq,coeff_unram,coeff_unram,PowerSeries.coeff_map,← UO.map_gq]
  rfl

end DiskPos
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Geo
