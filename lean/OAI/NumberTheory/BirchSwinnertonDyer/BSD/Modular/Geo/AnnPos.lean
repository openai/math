module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Geo.DiskPos
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Geo.DiskSplit
import Mathlib.Algebra.QuadraticAlgebra.Basic

/-!
# The positive annulus ring
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Geo

open Common

/-- The thickness element in an annulus equation. -/
@[ext]
structure Thickness (q : Nat.Primes) where
  c : Cp q
  ne : c ≠ 0
  small : ‖c‖ < 1

variable {q : Nat.Primes}

namespace Thickness
variable (t : Thickness q)

/-- Thickness as an integer of Cp. -/
def val : ballCp q := ⟨t.c,t.small.le⟩

@[simp] lemma val_val : t.val.val = t.c := rfl
@[simp] lemma norm_val : ‖t.val‖ = ‖t.c‖ := rfl
@[simp] lemma val_ne : t.val ≠ 0 := mt Subtype.ext_iff.mp t.ne
@[simp] lemma red : redHom _ t.val = 0 := redHom_zero.mpr t.small

/-- As a constant in the positive disk ring. -/
def scalar : DiskPos q := algebraMap _ _ t.val

lemma disk_scalar :
    algebraMap _ (Disk q) t.scalar = algebraMap (Cp q) _ t.c := DiskPos.toDisk_algebraMap _

lemma scalar_unit : IsUnit (algebraMap _ (Disk q) t.scalar) := by
  rw [disk_scalar]
  exact t.ne.isUnit.map _

lemma scalar_ne : t.scalar ≠ 0 :=
  mt (fun h => by rw [h,map_zero]) t.scalar_unit.ne_zero

@[simp] lemma side_scalar : DiskPos.side t.scalar = 0 := by
  rw [scalar, DiskPos.side_algebraMap,red,map_zero]

@[simp] lemma center_scalar : DiskPos.center t.scalar = 0 := by
  rw [scalar, DiskPos.center_algebraMap,red]

variable (q)

/-- Thickness q. -/
def prime : Thickness q := ⟨q.val,Nat.cast_ne_zero.mpr q.2.ne_zero,norm_char_lt q⟩

@[simp] lemma prime_c : (prime q).c = q.val := rfl

@[simp] lemma prime_val : (prime q).val = q.val := Subtype.ext (map_natCast (algebraMap (ballCp q) (Cp q)) q.val).symm

@[simp] lemma prime_scalar : (prime q).scalar = q.val := by simp [scalar]

end Thickness

namespace MakeAnn

variable (t : Thickness q)

/-- An opaque quadratic algebra over the disk. -/
structure Package where
  R : Type
  [ring : CommRing R]
  [algebra : Algebra (DiskPos q) R]
  X : R
  square : X * X = algebraMap (DiskPos q) R DiskPos.X * X - algebraMap _ R t.scalar
  basis : Function.Bijective (fun p : DiskPos q × DiskPos q =>
    algebraMap _ R p.1 + algebraMap _ R p.2 * X)

open QuadraticAlgebra in
lemma exists_package : Nonempty (Package t) := by
  let A := QuadraticAlgebra (DiskPos q) (-t.scalar) DiskPos.X
  refine ⟨{ R := A, X := omega, square := ?_, basis := ?_ }⟩
  · rw [omega_mul_omega_eq_add,Algebra.smul_def,Algebra.smul_def,mul_one,map_neg]; ring
  · convert (equivProd (-t.scalar) DiskPos.X).symm.bijective using 1
    ext1 ⟨a,b⟩
    change _ = QuadraticAlgebra.mk _ _
    rw [mk_eq_add_smul_omega,Algebra.smul_def]

def pkg : Package t := (exists_package t).some

end MakeAnn

open MakeAnn

/-- The positive annulus algebra with thickness t.
Local coordinates X, Y with XY = t. -/
def AnnPos (t : Thickness q) := (pkg t).R

namespace AnnPos

variable (t : Thickness q)

instance : CommRing (AnnPos t) := (pkg t).ring
instance : Algebra (DiskPos q) (AnnPos t) := (pkg t).algebra

local notation "ι" => algebraMap (DiskPos q) (AnnPos t)

instance : Algebra (ballCp q) (AnnPos t) :=
  ((ι).comp (algebraMap (ballCp q) _)).toAlgebra
instance : IsScalarTower (ballCp q) (DiskPos q) (AnnPos t) :=
  IsScalarTower.of_algebraMap_eq' rfl

lemma const (a : ballCp q) :
    algebraMap _ (AnnPos t) a = ι (algebraMap _ _ a) := rfl

lemma const_t :
    algebraMap _ (AnnPos t) t.val = ι t.scalar := rfl

def X : AnnPos t := (pkg t).X
def Y : AnnPos t := ι DiskPos.X - X t

lemma square : X t * X t = ι DiskPos.X * X t - ι t.scalar := (pkg t).square

lemma X_add_Y : X t + Y t = ι DiskPos.X := add_sub_cancel _ _

lemma X_mul_Y : X t * Y t = algebraMap _ _ t.val := by
  rw [Y,mul_sub,square,const_t]; ring

def pair (a b : DiskPos q) : AnnPos t := ι a + ι b * X t

lemma pair_inj {a b c d : DiskPos q} : pair t a b = pair t c d ↔ a = c ∧ b = d :=
  ((pkg t).basis.1.eq_iff (a := (a,b)) (b := (c,d))).trans Prod.ext_iff

lemma pair_add (a b c d) :
    pair t a b + pair t c d = pair t (a+c) (b+d) := by
  simp only [pair,map_add]; ring

lemma pair_mul (a b c d) :
    pair t a b * pair t c d =
      pair t (a*c - b*d*t.scalar) (a*d+b*c+b*d*DiskPos.X) := by
  simp only [pair,map_sub,map_mul,map_add]
  linear_combination ι b * ι d * square t

lemma pair_zero (a) : pair t a 0 = ι a := by simp [pair]

lemma pair_X : pair t 0 1 = X t := by simp [pair]

lemma injective : Function.Injective (ι) :=
  fun x y e => ((pair_inj t (b := 0) (d := 0)).mp (by rw [pair_zero,pair_zero,e])).1

instance : Nontrivial (AnnPos t) := (injective t).nontrivial

/-- Decomposition in the basis `1, X`. -/
def coords : AnnPos t ≃+ DiskPos q × DiskPos q :=
  AddEquiv.symm {
    toEquiv := Equiv.ofBijective (fun x => pair t x.1 x.2) (pkg t).basis
    map_add' := fun _ _ => (pair_add ..).symm
  }

@[simp] lemma coords_pair (a b) : coords t (pair t a b) = (a,b) :=
  (coords t).apply_symm_apply (a,b)

lemma coords_disk (a) : coords t (ι a) = (a,0) := by rw [← pair_zero, coords_pair]

lemma coords_X : coords t (X t) = (0,1) := by rw [← pair_X,coords_pair]

lemma disk_pair (e a b) : ι e * pair t a b = pair t (e*a) (e*b) := by
  simp only [pair,map_mul]; ring

variable {t}

lemma pair_coords (z : AnnPos t) : pair t (coords t z).1 (coords t z).2 = z :=
  (coords t).symm_apply_apply _

lemma exists_pair (z : AnnPos t) : ∃ a b, z = pair t a b :=
  ⟨_,_,(pair_coords z).symm⟩

variable {A : Type*} [CommRing A]

lemma hom_ext {f g : AnnPos t →+* A}
    (he : ∀ a, f (ι a) = g (ι a)) (hx : f (X t) = g (X t)) : f = g := by
  refine RingHom.ext (fun z => ?_)
  obtain ⟨a,b,rfl⟩ := z.exists_pair
  simp only [pair,map_add,map_mul,he,hx]

section Lift

variable (f : DiskPos q →+* A) (x : A)

private def into (z : AnnPos t) : A := f (coords t z).1 + f (coords t z).2 * x

private lemma into_pair (a b) : into f x (pair t a b) = f a + f b * x := by
  rw [into,coords_pair]

variable (hx : x*x = f DiskPos.X * x - f t.scalar)

include hx

/-- Ring map sending X to x. -/
@[no_expose]
def lift : AnnPos t →+* A where
  toFun := into f x
  map_zero' := by simp [into]
  map_one' := by rw [← map_one ι,← pair_zero,into_pair]; simp
  map_add' z w := by simp [into]; ring
  map_mul' z w := by
    obtain ⟨a,b,rfl⟩ := z.exists_pair
    obtain ⟨c,d,rfl⟩ := w.exists_pair
    simp only [pair_mul,into_pair,map_mul,map_add,map_sub]
    linear_combination - f b * f d * hx

lemma lift_pair (a b) : lift f x hx (pair t a b) = f a + f b * x := into_pair ..

lemma lift_disk (a) : lift f x hx (ι a) = f a := by
  rw [← pair_zero,lift_pair,map_zero,zero_mul,add_zero]

lemma lift_X : lift f x hx (X t) = x := by rw [← pair_X,lift_pair]; simp

end Lift

/-! ### Involution and quadratic norm -/

variable (t)

/-- Exchange the two sides. -/
def flip : AnnPos t →+* AnnPos t :=
  lift (ι) (Y t) (by
    rw [← X_add_Y,← const_t, ← X_mul_Y]; ring)

lemma flip_disk (a) : flip t (ι a) = ι a := lift_disk ..

lemma flip_X : flip t (X t) = Y t := lift_X ..

lemma flip_Y : flip t (Y t) = X t := by rw [Y,map_sub,flip_disk,flip_X,Y]; ring

lemma flip_flip (z : AnnPos t) : flip t (flip t z) = z := by
  obtain ⟨a,b,rfl⟩ := z.exists_pair
  simp only [pair,map_add,map_mul,flip_disk,flip_X,flip_Y]

private def form (a b : DiskPos q) := a^2 + a*b*DiskPos.X + b^2*t.scalar

private def det (z : AnnPos t) : DiskPos q := form t (coords t z).1 (coords t z).2

private lemma det_disk (z : AnnPos t) : ι (det t z) = z * flip t z := by
  obtain ⟨a,b,rfl⟩ := z.exists_pair
  rw [det,coords_pair]
  simp only [form,pair,map_add,map_mul,map_pow,flip_disk,flip_X]
  rw [← const_t,← X_mul_Y,← X_add_Y]; ring

/-- Quadratic norm. -/
@[no_expose]
def quad : AnnPos t →*₀ DiskPos q where
  toFun := det t
  map_one' := injective t (by simp [det_disk])
  map_zero' := injective t (by simp [det_disk])
  map_mul' _ _ := injective t (by simp only [det_disk,map_mul]; ring)

lemma disk_quad (z : AnnPos t) : ι (quad t z) = z * flip t z := det_disk ..

lemma quad_pair (a b) :
    quad t (pair t a b) = a^2 + a*b*DiskPos.X + b^2*t.scalar := by
  show det _ _ = _
  rw [det,coords_pair,form]

lemma quad_disk (a) : quad t (ι a) = a^2 := by rw [← pair_zero,quad_pair]; ring

lemma quad_X : quad t (X t) = t.scalar := by rw [← pair_X,quad_pair]; ring

private lemma no_root (x y : DiskPos q) (he : x+y = DiskPos.X) (hp : x*y = t.scalar) : False := by
  have hz : DiskPos.center x + DiskPos.center y = 0 := by
    rw [← map_add,he,DiskPos.center_X]
  have hxy : DiskPos.center x * DiskPos.center y = 0 := by
    rw [← map_mul,hp,Thickness.center_scalar]
  have hx : DiskPos.center x = 0 := by
    rcases mul_eq_zero.mp hxy with h|h
    · exact h
    · simpa [h] using hz
  rw [hx,zero_add] at hz
  let j := algebraMap (DiskPos q) (Disk q)
  have hu : IsUnit (j x * j y) := by rw [← map_mul,hp]; exact t.scalar_unit
  have aux (a) (ha : IsUnit (j a)) (hc : DiskPos.center a = 0) :
      DiskPos.side a = 0 := by
    by_contra h
    exact DiskPos.center_ne.mpr
      (DiskPos.isUnit_of_toDisk ha (DiskPos.side_ne.mp h)) hc
  exact PowerSeries.X_ne_zero (R := kq q) (by
    rw [← DiskPos.side_X,← he,map_add,
      aux _ (isUnit_of_mul_isUnit_left hu) hx,aux _ (isUnit_of_mul_isUnit_right hu) hz,add_zero])

open Polynomial in
lemma quad_zero {z : AnnPos t} (hz : quad t z = 0) : z = 0 := by
  obtain ⟨a,b,rfl⟩ := z.exists_pair
  rw [quad_pair] at hz
  by_cases hb : b = 0
  · simp [hb] at hz; simp [hz,hb,pair_zero]
  exfalso
  let j := algebraMap (DiskPos q) (DiskFrac q)
  have ji : Function.Injective j := IsFractionRing.injective ..
  have bn : j b ≠ 0 := (map_ne_zero_iff _ ji).mpr hb
  let r := - j a / j b
  have he : r^2 - (j DiskPos.X * r - j t.scalar) = 0 := by
    apply_fun j at hz
    simp only [map_mul,map_pow,map_add,map_zero] at hz
    unfold r; field_simp
    linear_combination hz
  have hr : IsIntegral (DiskPos q) r := by
    refine ⟨Polynomial.X^2 - (C DiskPos.X * Polynomial.X - C t.scalar),
      monic_X_pow_sub (by compute_degree!), ?_⟩
    rw [← aeval_def]
    simpa using he
  obtain ⟨x,hx⟩ := IsIntegrallyClosed.isIntegral_iff.mp hr
  exact no_root t x (DiskPos.X - x) (add_sub_cancel ..) (ji (by
    change j x = r at hx
    rw [map_mul,map_sub,hx]; linear_combination -he))

instance : NoZeroDivisors (AnnPos t) := by
  constructor
  intro a b he
  exact Or.imp (quad_zero t) (quad_zero t) (mul_eq_zero.mp (by rw [← map_mul,he,map_zero]))

instance : IsDomain (AnnPos t) := NoZeroDivisors.to_isDomain _

lemma quad_ne {z : AnnPos t} (hz : z ≠ 0) : quad t z ≠ 0 := mt (quad_zero t) hz

lemma injective_of_disk (f : AnnPos t →+* A)
    (hf : Function.Injective (f.comp (ι))) : Function.Injective f := by
  refine (injective_iff_map_eq_zero f).mpr (fun z hz => quad_zero t (hf ?_))
  rw [map_zero,RingHom.comp_apply,disk_quad,map_mul,hz,zero_mul]

lemma const_injective : Function.Injective (algebraMap (ballCp q) (AnnPos t)) := by
  refine (injective t).comp (f := algebraMap (ballCp q) (DiskPos q)) (fun a b e => Subtype.ext ?_)
  exact (algebraMap (Cp q) (Disk q)).injective (by rw [← DiskPos.toDisk_algebraMap,
    ← DiskPos.toDisk_algebraMap,e])

instance : FaithfulSMul (ballCp q) (AnnPos t) :=
  (faithfulSMul_iff_algebraMap_injective ..).mpr (const_injective t)

/-! ### Reduction -/

open scoped PowerSeries

/-- Center residue. -/
def center : AnnPos t →+* kq q :=
  lift DiskPos.center 0 (by simp)

lemma center_pair (a b) :
    center t (pair t a b) = DiskPos.center a := by simp [center,lift_pair]

lemma center_disk (a) : center t (ι a) = DiskPos.center a := lift_disk ..

@[simp] lemma center_X : center t (X t) = 0 := lift_X ..

@[simp] lemma center_Y : center t (Y t) = 0 := by simp [Y, center_disk]

lemma center_quad (z) : DiskPos.center (quad t z) = center t z ^ 2 := by
  obtain ⟨a,b,rfl⟩ := z.exists_pair
  simp [center_pair,quad_pair]

lemma center_ne {z} : center t z ≠ 0 ↔ IsUnit z := by
  refine ⟨fun h => ?_, fun h => (h.map _).ne_zero⟩
  apply isUnit_of_mul_isUnit_left (y := flip t z)
  rw [← disk_quad]
  exact (DiskPos.center_ne.mp (by rw [center_quad]; exact pow_ne_zero _ h)).map _

instance : IsLocalHom (center t) where
  map_nonunit _ h := (center_ne t).mp h.ne_zero

open IsLocalRing

instance : IsLocalRing (AnnPos t) where
  isUnit_or_isUnit_of_add_one {a b} h := by
    rw [← center_ne,← center_ne]
    by_cases ha : center t a = 0
    · right
      apply_fun center t at h
      rw [map_add, ha, zero_add, map_one] at h
      exact h.trans_ne one_ne_zero
    · left; exact ha

lemma center_zero {z} : center t z = 0 ↔ z ∈ maximalIdeal _ := by
  rw [← not_iff_not, notMem_maximalIdeal]; exact center_ne t

lemma X_mem : X t ∈ maximalIdeal _ := (center_zero t).mp (center_X t)
lemma Y_mem : Y t ∈ maximalIdeal _ := (center_zero t).mp (center_Y t)

lemma center_const (a : ballCp q) :
    center t (algebraMap _ _ a) = redHom _ a := by
  rw [const,center_disk,DiskPos.center_algebraMap]

instance : IsLocalHom (ι) where
  map_nonunit _ h := DiskPos.center_ne.mp (by rw [← center_disk t, center_ne]; exact h)

instance : IsLocalHom (algebraMap (ballCp q) (AnnPos t)) :=
  show IsLocalHom ((ι).comp (algebraMap (ballCp q) _)) by infer_instance

/-- Side reduction. false = X side, true = Y side. -/
def side (i : Bool) : AnnPos t →+* (kq q)⟦X⟧ :=
  lift DiskPos.side (if i then 0 else PowerSeries.X) (by cases i <;> simp)

lemma side_disk (i) (a) : side t i (ι a) = DiskPos.side a := lift_disk ..

@[simp] lemma side_X (i) :
    side t i (X t) = if i then 0 else PowerSeries.X := lift_X ..

@[simp] lemma side_Y (i) :
    side t i (Y t) = if i then PowerSeries.X else 0 := by
  cases i <;> simp [Y,side_disk]

lemma center_side (i) (z) : PowerSeries.constantCoeff (side t i z) = center t z := by
  obtain ⟨a,b,rfl⟩ := z.exists_pair
  rw [center_pair]
  cases i <;> simp [pair,side_disk] <;> rfl

lemma side_const (i) (a : ballCp q) :
    side t i (algebraMap _ _ a) = PowerSeries.C (redHom _ a) := by
  rw [const,side_disk,DiskPos.side_algebraMap]

instance (i) : IsLocalHom (side t i) where
  map_nonunit _ h := (center_ne t).mp (by rw [← center_side t i]; exact (h.map _).ne_zero)

end AnnPos
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Geo
