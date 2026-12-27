module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Geo.DiskExpand
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Geo.DiskSplit
import Mathlib.RingTheory.Localization.AsSubring

/-!
# Punctured disks
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open BSD.Common.Hodge BSD.Modular.Geo Filter Topology
open scoped LaurentSeries PowerSeries

namespace BSD.P6.Spray.Drop

variable {p : Nat.Primes}

namespace RiftPkg

structure Package (p : Nat.Primes) where
  R : Type
  [ring : NormedCommRing R]
  [alg : Algebra (Disk p) R]
  [localization : IsLocalization.Away (Disk.X : Disk p) R]
  toFrac : R →ₐ[Disk p] DiskFrac p
  norm : ∀ x, ‖toFrac x‖ = ‖x‖

opaque pkg (p : Nat.Primes) : Package p :=
  have h : (Disk.X : Disk p) ≠ 0 := norm_ne_zero_iff.mp (by simp)
  let R := Localization.subalgebra (DiskFrac p) (Submonoid.powers (Disk.X : Disk p))
    (by rintro _ ⟨n, rfl⟩; exact mem_nonZeroDivisors_of_ne_zero (pow_ne_zero n h))
  { R := R
    toFrac := R.val
    norm := fun _ => rfl }

end RiftPkg

open RiftPkg

/-- Localize the disk at the coordinate. -/
def Rift (p : Nat.Primes) := (pkg p).R

namespace Rift

instance : NormedCommRing (Rift p) := (pkg p).ring
instance : Algebra (Disk p) (Rift p) := (pkg p).alg
instance : IsLocalization.Away (Disk.X : Disk p) (Rift p) := (pkg p).localization

def toFrac : Rift p →ₐ[Disk p] DiskFrac p := (pkg p).toFrac

@[simp] lemma norm_toFrac (x : Rift p) : ‖toFrac x‖ = ‖x‖ := (pkg p).norm x

theorem isometry_toFrac : Isometry (toFrac (p := p)) :=
  AddMonoidHomClass.isometry_of_norm _ norm_toFrac

instance : IsDomain (Rift p) := Function.Injective.isDomain toFrac isometry_toFrac.injective

instance : NormMulClass (Rift p) where
  norm_mul x y := by rw [← norm_toFrac, map_mul, norm_mul, norm_toFrac, norm_toFrac]

instance : NormOneClass (Rift p) where
  norm_one := by rw [← norm_toFrac, map_one, norm_one]

instance : IsUltrametricDist (Rift p) :=
  IsUltrametricDist.isUltrametricDist_of_forall_norm_add_le_max_norm fun x y => by
    rw [← norm_toFrac, map_add, ← norm_toFrac x, ← norm_toFrac y]
    exact IsUltrametricDist.norm_add_le_max _ _

instance : CharZero (Rift p) := (toFrac (p := p)).toRingHom.charZero

local notation "ι" => algebraMap (Disk p) (Rift p)

@[simp] lemma norm_disk (x : Disk p) : ‖ι x‖ = ‖x‖ := by
  rw [← norm_toFrac, AlgHom.commutes, DiskFrac.norm_disk]

theorem injective_disk : Function.Injective ι :=
  (AddMonoidHomClass.isometry_of_norm _ norm_disk).injective

instance : Algebra (Cp p) (Rift p) := ((ι).comp (algebraMap _ _)).toAlgebra
instance : IsScalarTower (Cp p) (Disk p) (Rift p) := IsScalarTower.of_algebraMap_eq' rfl

instance : NormedAlgebra (Cp p) (Rift p) where
  norm_smul_le _ _ := by
    rw [Algebra.smul_def, norm_mul, IsScalarTower.algebraMap_apply _ (Disk p), norm_disk,
      norm_algebraMap']

instance : NormedAlgebra ℚ_[p] (Rift p) := .restrictScalars _ (Cp p) _
instance : IsScalarTower ℚ_[p] (Cp p) (Rift p) := IsScalarTower.of_algebraMap_eq' rfl

def X : Rift p := ι Disk.X
@[simp] lemma disk_X : ι Disk.X = X := rfl
lemma isUnit_X : IsUnit (X : Rift p) := IsLocalization.Away.algebraMap_isUnit _
def XUnit : (Rift p)ˣ := isUnit_X.unit
@[simp] lemma val_XUnit : (XUnit (p := p) : Rift p) = X := rfl
@[simp] lemma norm_X : ‖(X : Rift p)‖ = 1 := by rw [X, norm_disk, Disk.norm_X]

theorem surj (x : Rift p) : ∃ (n : ℕ) (a : Disk p), x * X ^ n = ι a :=
  IsLocalization.Away.surj _ x

def extend {T : Type*} [CommRing T] [Algebra (Cp p) T]
    (f : Disk p →ₐ[Cp p] T) (hf : IsUnit (f Disk.X)) : Rift p →ₐ[Cp p] T where
  toRingHom := IsLocalization.Away.lift _ (g := f.toRingHom) hf
  commutes' x := by
    rw [IsScalarTower.algebraMap_apply (Cp p) (Disk p)]
    exact (IsLocalization.Away.lift_eq ..).trans (f.commutes _)

lemma extend_disk {T : Type*} [CommRing T] [Algebra (Cp p) T]
    (f : Disk p →ₐ[Cp p] T) (hf : IsUnit (f Disk.X)) (x : Disk p) :
    extend f hf (ι x) = f x :=
  IsLocalization.Away.lift_eq _ (g := f.toRingHom) hf x

lemma hom_ext {T : Type*} [CommRing T] (f g : Rift p →+* T)
    (h : ∀ x, f (ι x) = g (ι x)) (y : Rift p) : f y = g y :=
  DFunLike.congr_fun (IsLocalization.ringHom_ext (Submonoid.powers (Disk.X : Disk p))
    (j := f) (k := g) (RingHom.ext h)) y

instance : IsPrincipalIdealRing (Rift p) where
  principal I := by
    rw [← IsLocalization.map_under (Submonoid.powers (Disk.X : Disk p)) (Rift p) I]
    obtain ⟨a, ha : _ = Ideal.span {a}⟩ := Submodule.IsPrincipal.principal (I.under (Disk p))
    rw [ha, Ideal.map_span, Set.image_singleton]
    exact ⟨_, rfl⟩

/-! ### Galois action -/

private def act (g : Gp p) : Rift p →+* Rift p :=
  IsLocalization.Away.lift Disk.X
    (g := (ι).comp (MulSemiringAction.toRingHom _ _ g)) (by
      change IsUnit (ι (g • Disk.X))
      rw [Disk.gq_X]; exact isUnit_X)

private lemma act_disk (g : Gp p) (x : Disk p) : act g (ι x) = ι (g • x) := by
  rw [act, IsLocalization.Away.lift_eq]; rfl

@[no_expose] instance : MulSemiringAction (Gp p) (Rift p) where
  smul g := act g
  one_smul := hom_ext (act 1) (RingHom.id _) fun x => by rw [act_disk, one_smul]; rfl
  mul_smul g h := hom_ext (act (g*h)) ((act g).comp (act h)) fun x => by
    simp [act_disk, mul_smul]
  smul_zero g := map_zero _
  smul_one g := map_one _
  smul_add g := map_add _
  smul_mul g := map_mul _

lemma smul_disk (g : Gp p) (x : Disk p) : g • ι x = ι (g • x) := act_disk ..

lemma smul_algebraMap (g : Gp p) (x : Cp p) :
    g • algebraMap _ (Rift p) x = algebraMap _ _ (g • x) := by
  simp only [IsScalarTower.algebraMap_apply (Cp p) (Disk p) (Rift p),
    smul_disk, Disk.gq_algebraMap]

@[simp] lemma smul_qp (g : Gp p) (x : ℚ_[p]) :
    g • algebraMap _ (Rift p) x = algebraMap _ _ x := by
  rw [IsScalarTower.algebraMap_apply _ (Cp p), smul_algebraMap,
    IsScalarTower.algebraMap_apply ℚ_[p] (PadicAlgCl p), Cp.smul_algebraMap, AlgEquiv.commutes]

@[simp] lemma smul_X (g : Gp p) : g • X = (X : Rift p) := by
  rw [X, smul_disk, Disk.gq_X]

lemma toFrac_smul (g : Gp p) (x : Rift p) : toFrac (g • x) = g • toFrac x := by
  refine hom_ext (toFrac.toRingHom.comp (MulSemiringAction.toRingHom _ _ g))
    ((MulSemiringAction.toRingHom _ _ g).comp toFrac.toRingHom) ?_ x
  intro a; change toFrac (g • ι a) = g • toFrac (ι a)
  rw [smul_disk, AlgHom.commutes, AlgHom.commutes, DiskFrac.gq_disk]

lemma norm_gq (g : Gp p) (x : Rift p) : ‖g • x‖ = ‖x‖ := by
  rw [← norm_toFrac, toFrac_smul, DiskFrac.norm_gq, norm_toFrac]

/-! ### Laurent expansion -/

def laur : Rift p →ₐ[Cp p] (Cp p)⸨X⸩ :=
  DiskFrac.laur.comp (toFrac.restrictScalars _)

theorem laur_injective : Function.Injective (laur (p := p)) :=
  DiskFrac.laur.injective.comp isometry_toFrac.injective

lemma laur_disk (x : Disk p) : laur (ι x) = Disk.series x := by
  change DiskFrac.laur (toFrac (ι x)) = _
  rw [AlgHom.commutes, DiskFrac.laur_disk]

lemma laur_smul (g : Gp p) (x : Rift p) :
    laur (g • x) = laurMap (MulSemiringAction.toRingHom _ _ g) (laur x) := by
  change DiskFrac.laur (toFrac (g • x)) = _
  rw [toFrac_smul, DiskFrac.laur_gq]; rfl

lemma laur_X_pow (n : ℕ) : laur ((X : Rift p) ^ n) = HahnSeries.single (n:ℤ) 1 := by
  rw [X, ← map_pow, laur_disk, map_pow, Disk.series_X, HahnSeries.ofPowerSeries_X_pow]

def coeff (i : ℤ) : Rift p →ₗ[Cp p] Cp p where
  toFun x := (laur x).coeff i
  map_add' _ _ := by rw [map_add, HahnSeries.coeff_add]
  map_smul' a x := by
    rw [Algebra.smul_def, map_mul, AlgHom.commutes, LaurentSeries.algebraMap_apply]
    change (HahnSeries.single (0:ℤ) a * laur x).coeff i = a * (laur x).coeff i
    rw [HahnSeries.coeff_single_mul, sub_zero]

lemma coeff_laur (x : Rift p) (i : ℤ) : (laur x).coeff i = coeff i x := rfl

@[ext] lemma ext {x y : Rift p} (h : ∀ i, coeff i x = coeff i y) : x = y :=
  laur_injective (by ext i; exact h i)

lemma coeff_disk_nat (x : Disk p) (n : ℕ) : coeff n (ι x) = Disk.coeff n x := by
  rw [← coeff_laur, laur_disk, LaurentSeries.coeff_coe_powerSeries, Disk.coeff_series]

lemma coeff_disk (x : Disk p) (i : ℤ) :
    coeff i (ι x) = if i < 0 then 0 else Disk.coeff i.natAbs x := by
  rw [← coeff_laur, laur_disk, PowerSeries.coeff_coe, Disk.coeff_series]

lemma coeff_mul_X_pow (x : Rift p) (n : ℕ) (i : ℤ) :
    coeff i (x * X ^ n) = coeff (i - n) x := by
  rw [← coeff_laur, map_mul, laur_X_pow, HahnSeries.coeff_mul_single, mul_one, coeff_laur]

lemma coeff_smul (g : Gp p) (x : Rift p) (i : ℤ) :
    coeff i (g • x) = g • coeff i x := by
  rw [← coeff_laur, laur_smul, laurMap_coeff]; rfl

lemma norm_coeff_le (x : Rift p) (i : ℤ) : ‖coeff i x‖ ≤ ‖x‖ := by
  obtain ⟨n, a, h⟩ := surj x
  suffices ‖coeff (i + n) (x * X ^ n)‖ ≤ ‖x * X ^ n‖ by
    simpa [coeff_mul_X_pow, norm_pow] using this
  rw [h, coeff_disk, norm_disk]
  split
  · simp
  · exact Disk.norm_coeff_le _ _

lemma exists_norm_coeff (x : Rift p) : ∃ i, ‖coeff i x‖ = ‖x‖ := by
  obtain ⟨n, a, h⟩ := surj x
  obtain ⟨i, hi⟩ := a.exists_norm_coeff
  refine ⟨i - n, ?_⟩
  rw [← coeff_mul_X_pow, h, coeff_disk_nat, hi, ← norm_disk, ← h]
  simp [norm_pow]

lemma norm_le {x : Rift p} {r : ℝ} : ‖x‖ ≤ r ↔ ∀ i, ‖coeff i x‖ ≤ r :=
  ⟨fun h i => (x.norm_coeff_le i).trans h,
    fun h => x.exists_norm_coeff.choose_spec.symm.trans_le (h _)⟩

lemma relTB (x : Rift p) : RelTB (Set.range fun i => coeff i x) := by
  obtain ⟨n, a, h⟩ := surj x
  refine (a.relTB.union (.finite (Set.finite_singleton 0))).subset ?_
  rintro _ ⟨i, rfl⟩
  dsimp only
  rw [← add_sub_cancel_right i n, ← coeff_mul_X_pow, h, coeff_disk]
  split
  · exact .inr rfl
  · exact .inl ⟨_, rfl⟩

lemma negative_tail (x : Rift p) : ∀ᶠ i in atBot, coeff i x = 0 := by
  obtain ⟨n, a, h⟩ := surj x
  filter_upwards [eventually_lt_atBot (-(n : ℤ))] with i hi
  rw [← add_sub_cancel_right i n, ← coeff_mul_X_pow, h, coeff_disk, _root_.ite_eq_left (by omega)]

lemma exists_coeff (f : ℤ → Cp p) (hf : RelTB (Set.range f))
    (h : ∀ᶠ i in atBot, f i = 0) : ∃ x : Rift p, ∀ i, coeff i x = f i := by
  obtain ⟨b, hb⟩ := eventually_atBot.mp h
  let n := (-b).toNat
  let a := Disk.mk (fun i => f (i - (n : ℤ))) (hf.subset (by rintro _ ⟨i, rfl⟩; exact ⟨_, rfl⟩))
  obtain ⟨x, hx⟩ : X ^ n ∣ ι a := (isUnit_X.pow n).dvd
  rw [mul_comm] at hx
  refine ⟨x, fun i => ?_⟩
  conv_lhs => rw [← add_sub_cancel_right i n, ← coeff_mul_X_pow, ← hx, coeff_disk]
  split
  · exact (hb i (by unfold n at *; omega)).symm
  · rw [Disk.coeff_mk]; congr 1; omega

/-! ### Point evaluation -/

/-- Evaluate at a point of the punctured open disk. -/
def eval (t : Cp p) (ht : ‖t‖ < 1) (h0 : t ≠ 0) : Rift p →ₐ[Cp p] Cp p :=
  extend (Disk.eval t ht) (by rw [Disk.eval_X]; exact h0.isUnit)

lemma eval_disk (t : Cp p) (ht : ‖t‖ < 1) (h0 : t ≠ 0) (a : Disk p) :
    eval t ht h0 (ι a) = Disk.eval t ht a := extend_disk ..

@[simp] lemma eval_X (t : Cp p) (ht : ‖t‖ < 1) (h0 : t ≠ 0) :
    eval t ht h0 X = t := by rw [X, eval_disk, Disk.eval_X]

theorem finite_zeros_disk (a : Disk p) (ha : a ≠ 0) :
    {t : Cp p | ∃ ht, Disk.eval t ht a = 0}.Finite := by
  revert a; apply Disk.induct
  · exact fun u hu => Set.finite_empty.subset (by
      rintro t ⟨ht, h⟩; exact ((hu.map (Disk.eval t ht)).ne_zero h).elim)
  · intro b _ u _ ih
    refine (ih.insert b).subset ?_
    rintro t ⟨ht, h⟩
    rw [map_mul, Disk.linear_eval, Algebra.algebraMap_self_apply, mul_eq_zero, sub_eq_zero] at h
    exact h.imp_right fun h => ⟨ht, h⟩

theorem eq_zero_of_infinite_eval_zero (x : Rift p)
    (h : {t : Cp p | ∃ ht h0, eval t ht h0 x = 0}.Infinite) : x = 0 := by
  obtain ⟨n, a, ha⟩ := x.surj
  by_contra hx
  have hne : a ≠ 0 := by
    rintro rfl
    rw [map_zero] at ha
    exact (mul_ne_zero hx (isUnit_X.pow n).ne_zero) ha
  refine h ((finite_zeros_disk a hne).subset ?_)
  rintro t ⟨ht, h0, he⟩
  exact ⟨ht, by rw [← eval_disk t ht h0, ← ha, map_mul, he, zero_mul]⟩

lemma split_unit (x : (Rift p)ˣ) : ∃ (n i : ℕ) (c : (Disk p)ˣ),
    (x : Rift p) * X ^ n = X ^ i * ι c := by
  obtain ⟨n, a, ha⟩ := surj x.val
  obtain ⟨m, b, hb⟩ := surj (x⁻¹).val
  have hp : Prime (Disk.X : Disk p) := by
    simpa [Disk.linear] using Disk.linear_prime (0 : Cp p) (by simp)
  have h : a ∣ Disk.X ^ (n+m) := by
    refine ⟨b, injective_disk ?_⟩
    rw [map_pow, disk_X, pow_add, map_mul, ← ha, ← hb, mul_mul_mul_comm, Units.mul_inv, one_mul]
  obtain ⟨i, _, hi⟩ := (dvd_prime_pow hp _).mp h
  obtain ⟨c, hc⟩ := hi.symm
  exact ⟨n, i, c, by rw [ha, ← hc, map_mul, map_pow, disk_X]⟩

end Rift
end BSD.P6.Spray.Drop

end OAI.NumberTheory.BirchSwinnertonDyer
