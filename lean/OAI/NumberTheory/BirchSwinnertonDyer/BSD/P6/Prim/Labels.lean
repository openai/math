module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Prim.Beta

/-!
# Primary labels
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Prim

open Common
open Nat (Primes)

abbrev Mild [Plate] (u : Gauss ℤ) := (gNorm u).Coprime 6

variable [Palette] {d D : ℕ}

def betaRes (d : ℕ) : gSub →* GLabel d where
  toFun g := betaMod d g
  map_one' := betaMod_one d
  map_mul' g h := by
    change betaMod d (g.val * h.val) = _
    rw [betaMod_mul, skewU_pos g.prop]

def mainGroup (d : ℕ) := (betaRes d).range

abbrev Paint (d : ℕ) := ↥(mainGroup d)

theorem betaMod_mem (d : ℕ) (g : GalAbs ℚ) : betaMod d g ∈ mainGroup d := by
  by_cases hg : g ∈ gSub
  · exact ⟨⟨g,hg⟩, rfl⟩
  · have hc : g * qbarConj ∈ gSub := by
      rw [← gChar_eq_one, map_mul, (gChar_eq_neg _).mpr hg]; simp
    exact ⟨⟨_,hc⟩, show betaMod d (g * qbarConj) = _ from by simp [betaMod_mul]⟩

open Classical in
scoped instance : DecidablePred (· ∈ mainGroup d) := fun _ => inferInstance

def chip (d : ℕ) (g : GalAbs ℚ) : Paint d := ⟨betaMod d g,betaMod_mem d g⟩

@[simp] theorem val_chip (d : ℕ) (g : GalAbs ℚ) : (chip d g).val = betaMod d g := rfl

theorem chip_onto (a : Paint d) : ∃ g ∈ gSub, chip d g = a := by
  obtain ⟨g,hg⟩ := a.prop
  exact ⟨g,g.prop,Subtype.ext hg⟩

theorem skewU_mem (g : GalAbs ℚ) {a : GLabel d} (ha : a ∈ mainGroup d) :
    skewU g a ∈ mainGroup d := by
  obtain ⟨h,rfl⟩ := ha
  change skewU g (betaMod d h.val) ∈ _
  rw [← betaMod_conjugate _ _ h.prop]
  exact betaMod_mem ..

theorem star_mem_main {a : GLabel d} (ha : a ∈ mainGroup d) : star a ∈ mainGroup d := by
  simpa using skewU_mem qbarConj ha

scoped instance : StarMul (Paint d) where
  star a := ⟨star a.val, star_mem_main a.prop⟩
  star_involutive a := Subtype.ext (star_star a.val)
  star_mul a b := Subtype.ext (star_mul a.val b.val)

@[simp] theorem val_star_Paint (a : Paint d) : (star a).val = star a.val := rfl

def skewPaint (g : GalAbs ℚ) : Paint d ≃* Paint d where
  toFun a := ⟨_,skewU_mem g a.prop⟩
  invFun a := ⟨_,skewU_mem g a.prop⟩
  left_inv a := Subtype.ext (skewU_skewU g a.val)
  right_inv a := Subtype.ext (skewU_skewU g a.val)
  map_mul' a b := Subtype.ext (map_mul (skewU g) a.val b.val)

@[simp] theorem val_skewPaint (g : GalAbs ℚ) (a : Paint d) :
    (skewPaint g a).val = skewU g a.val := rfl

theorem skewPaint_pos {g : GalAbs ℚ} (hg : g ∈ gSub) (a : Paint d) :
    skewPaint g a = a := Subtype.ext (skewU_pos hg _)

theorem skewPaint_neg {g : GalAbs ℚ} (hg : g ∉ gSub) (a : Paint d) :
    skewPaint g a = star a := Subtype.ext (skewU_neg hg _)

theorem skewPaint_mul (g h : GalAbs ℚ) (a : Paint d) :
    skewPaint (g * h) a = skewPaint g (skewPaint h a) := Subtype.ext (skewU_mul ..)

@[simp] theorem skewPaint_conj (a : Paint d) : skewPaint qbarConj a = star a :=
  skewPaint_neg conj_not_mem a

@[simp] theorem skewPaint_skewPaint (g : GalAbs ℚ) (a : Paint d) :
    skewPaint g (skewPaint g a) = a := Subtype.ext (skewU_skewU ..)

theorem chip_mul (d : ℕ) (g h : GalAbs ℚ) :
    chip d (g * h) = chip d g * skewPaint g (chip d h) := Subtype.ext (betaMod_mul ..)

@[simp] theorem chip_one (d : ℕ) : chip d 1 = 1 := Subtype.ext (betaMod_one d)

@[simp] theorem chip_conj (d : ℕ) : chip d qbarConj = 1 := Subtype.ext (betaMod_conj d)

theorem lc_chip (d : ℕ) : IsLocallyConstant (chip d) := by
  apply (IsLocallyConstant.iff_eventually_eq _).mpr
  intro g
  filter_upwards [(IsLocallyConstant.iff_eventually_eq _).mp (lc_betaMod d) g] with h hh
  exact Subtype.ext hh

section
variable [NeZero D] (h : d ∣ D)

def dropPaint : Paint D →* Paint d :=
  ((dropLabel h).comp (mainGroup D).subtype).codRestrict _ (fun a => by
    obtain ⟨g,_,rfl⟩ := chip_onto a
    change dropLabel h (betaMod D g) ∈ _
    rw [dropLabel_betaMod h (NeZero.ne D)]
    exact betaMod_mem ..)

@[simp] theorem val_dropPaint (a : Paint D) :
    (dropPaint h a).val = dropLabel h a.val := rfl

@[simp] theorem dropPaint_skew (g : GalAbs ℚ) (a : Paint D) :
    dropPaint h (skewPaint g a) = skewPaint g (dropPaint h a) :=
  Subtype.ext (dropLabel_skewU ..)

@[simp] theorem dropPaint_star (a : Paint D) :
    dropPaint h (star a) = star (dropPaint h a) := Subtype.ext (dropLabel_star ..)

@[simp] theorem dropPaint_chip (g : GalAbs ℚ) :
    dropPaint h (chip D g) = chip d g :=
  Subtype.ext (dropLabel_betaMod h (NeZero.ne D) _)

@[simp] theorem dropPaint_refl (a : Paint D) : dropPaint (dvd_refl _) a = a :=
  Subtype.ext (dropLabel_refl _)

@[simp] theorem dropPaint_trans {M : ℕ} [NeZero M] (k : D ∣ M) (a : Paint M) :
    dropPaint h (dropPaint k a) = dropPaint (dvd_trans h k) a :=
  Subtype.ext (dropLabel_trans ..)

theorem dropPaint_surjective : Function.Surjective (dropPaint h) := by
  intro a
  obtain ⟨g,_,rfl⟩ := chip_onto a
  exact ⟨_,dropPaint_chip h g⟩
end

def badge (a : Paint d) := tor d a.val.val

theorem cm_badge (a b : Paint d) (u : Gauss ℤ) (ha : gCast _ u = a.val.val) :
    cm u (badge b) = badge (a * b) := by rw [badge, cm_tor, ha]; rfl

theorem badge_wave (a : Paint d) (u : Gauss ℤ) (ha : gCast _ u = a.val.val) :
    refE.mapPts qbarComplex (badge a) = wave (gArch u / d) := by
  rw [badge, ← ha, tor_wave]

theorem badge_drop {k : ℕ} [NeZero D] (h : D = k * d) (a : Paint D) :
    k • badge a = badge (dropPaint (show d ∣ D from h ▸ dvd_mul_left ..) a) :=
  tor_drop h (NeZero.ne D) _

variable [NeZero d]

theorem gal_badge (g : GalAbs ℚ) (a : Paint d) :
    g • badge a = badge (chip d g * skewPaint g a) := gal_tor (NeZero.ne d) _ _

theorem badge_injective : Function.Injective (badge (d := d)) :=
  fun _ _ h => Subtype.ext (Units.ext (tor_injective (NeZero.ne d) h))

@[simp] theorem smul_badge_eq_zero (a : Paint d) (n : ℕ) : n • badge a = 0 ↔ d ∣ n := by
  rw [badge, ← map_nsmul, map_eq_zero_iff _ (tor_injective (NeZero.ne d)),
    nsmul_eq_mul, a.val.isUnit.mul_left_eq_zero]
  simp [QuadraticAlgebra.ext_iff, ZMod.natCast_eq_zero_iff]

@[simp] theorem addOrderOf_badge (a : Paint d) : addOrderOf (badge a) = d :=
  dvd_antisymm (by simp [addOrderOf_dvd_iff_nsmul_eq_zero])
    ((smul_badge_eq_zero a _).mp (addOrderOf_dvd_iff_nsmul_eq_zero.mp dvd_rfl))

theorem smul_badge_ne {n : ℕ} (hd : 1 < d) (a : Paint d) (hc : Nat.Coprime n d) :
    n • badge a ≠ 0 :=
  fun h => hd.ne' (hc.symm.eq_one_of_dvd ((smul_badge_eq_zero ..).mp h))

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Prim
