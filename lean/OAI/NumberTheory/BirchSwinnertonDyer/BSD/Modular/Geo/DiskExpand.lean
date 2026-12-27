module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Geo.DiskFrac
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Geo.Clean

/-!
# Series expansions over the ground and residue fields
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Geo

open Common LaurentSeries
open scoped PowerSeries

variable {q : Nat.Primes}

namespace Disk

/-- Expansion as a complex power series. -/
@[no_expose]
def complexSeries : Disk q →ₐ[ℂ] ℂ⟦X⟧ where
  toRingHom := (PowerSeries.map (atPlace q).symm.toRingHom).comp series.toRingHom
  commutes' x := by
    change PowerSeries.map (atPlace q).symm.toRingHom (series (algebraMap _ _ x)) = _
    rw [← from_arch q _, series_algebraMap, PowerSeries.map_C,
      PowerSeries.algebraMap_apply,Algebra.algebraMap_self_apply]
    exact congrArg _ ((atPlace q).symm_apply_apply _)

lemma complexSeries_def (x : Disk q) :
    complexSeries x = PowerSeries.map (atPlace q).symm.toRingHom (series x) := by rfl

lemma coeff_complexSeries (x : Disk q) (i : ℕ) :
    PowerSeries.coeff i (complexSeries x) = (atPlace q).symm (coeff i x) := by
  rw [complexSeries_def,PowerSeries.coeff_map]; rfl

lemma map_complexSeries (x : Disk q) :
    PowerSeries.map (atPlace q).toRingHom (complexSeries x) = series x :=
  PowerSeries.ext (fun i => by
    rw [PowerSeries.coeff_map, coeff_complexSeries, coeff_series]
    exact (atPlace q).apply_symm_apply _)

lemma complexSeries_injective : Function.Injective (complexSeries (q := q)) :=
  fun _ _ h => series_injective (by rw [← map_complexSeries, ← map_complexSeries,h])

lemma range_complexSeries {f : ℂ⟦X⟧} :
    (∃ x : Disk q, complexSeries x = f) ↔
      RelTB (Set.range fun i => atPlace q (PowerSeries.coeff i f)) := by
  have : (∃ x : Disk q, complexSeries x = f) ↔
      ∃ x, series x = PowerSeries.map (atPlace q).toRingHom f :=
    exists_congr fun x => by
      rw [← map_complexSeries,(PowerSeries.map_injective _ (RingHom.injective _)).eq_iff]
  rw [this,range_series]
  simp only [PowerSeries.coeff_map]; rfl

@[simp] lemma complexSeries_X : complexSeries (X (q := q)) = PowerSeries.X := by
  simp [complexSeries_def]

lemma complexSeries_algebraMap (a : ℂ) :
    complexSeries (algebraMap _ (Disk q) a) = PowerSeries.C a := by
  rw [complexSeries.commutes,PowerSeries.algebraMap_apply,Algebra.algebraMap_self_apply]

lemma complexSeries_gq (σ : Gq q) (x : Disk q) :
    complexSeries (σ • x) = PowerSeries.map (atGal q σ).toRingHom (complexSeries x) :=
  PowerSeries.ext (fun i => by
    rw [PowerSeries.coeff_map, coeff_complexSeries, coeff_complexSeries, coeff_gq]
    apply (atPlace q).injective
    rw [RingEquiv.toRingHom_eq_coe,RingHom.coe_coe, atPlace_atGal,
      RingEquiv.apply_symm_apply,RingEquiv.apply_symm_apply])

end Disk

/-- Power series to Laurent series. Avoiding tower issues. -/
def toLaurent (k : Type*) [Field k] : k⟦X⟧ →ₐ[k] k⸨X⸩ where
  toRingHom := algebraMap _ _
  commutes' x := by
    change (algebraMap k k⟦X⟧ x : k⸨X⸩) = _
    rw [PowerSeries.algebraMap_apply,Algebra.algebraMap_self_apply, PowerSeries.coe_C,
      LaurentSeries.algebraMap_apply]

lemma toLaurent_injective (k : Type*) [Field k] : Function.Injective (toLaurent k) :=
  IsFractionRing.injective _ _

namespace DiskFrac

/-- Laurent expansion over Cp. -/
@[no_expose]
def laur : DiskFrac q →ₐ[Cp q] (Cp q)⸨X⸩ :=
  IsFractionRing.liftAlgHom (g := (toLaurent _).comp Disk.series)
    ((toLaurent_injective _).comp Disk.series_injective)

lemma laur_disk (x : Disk q) :
    laur (algebraMap _ (DiskFrac q) x) = Disk.series x := by
  rw [laur,IsFractionRing.liftAlgHom_apply,IsFractionRing.lift_algebraMap]
  rfl

/-- Laurent expansion over the complex numbers. -/
@[no_expose]
def complexLaur : DiskFrac q →ₐ[ℂ] ℂ⸨X⸩ :=
  IsFractionRing.liftAlgHom (g := (toLaurent _).comp (Disk.complexSeries (q := q)))
    ((toLaurent_injective _).comp Disk.complexSeries_injective)

lemma complexLaur_disk (x : Disk q) :
    complexLaur (algebraMap _ (DiskFrac q) x) = Disk.complexSeries x := by
  rw [complexLaur,IsFractionRing.liftAlgHom_apply,IsFractionRing.lift_algebraMap]; rfl

lemma map_complexLaur (z : DiskFrac q) :
    laurMap (atPlace q).toRingHom (complexLaur z) = laur z := by
  obtain ⟨x,y,_,rfl⟩ := IsFractionRing.div_surjective (Disk q) z
  simp only [map_div₀, complexLaur_disk, laur_disk, laurMap_powerSeries, Disk.map_complexSeries]

lemma map_laur (z : DiskFrac q) :
    laurMap (atPlace q).symm.toRingHom (laur z) = complexLaur z := by
  ext i
  rw [← map_complexLaur, laurMap_coeff, laurMap_coeff]
  exact (atPlace q).symm_apply_apply _

lemma laur_gq (σ : Gq q) (z : DiskFrac q) :
    laur (σ • z) = laurMap (MulSemiringAction.toRingHom _ _ σ) (laur z) := by
  obtain ⟨x,y,_,rfl⟩ := IsFractionRing.div_surjective (Disk q) z
  simp only [div_eq_mul_inv, smul_mul',smul_inv'',gq_disk,map_mul,map_inv₀,
    laur_disk,Disk.series_gq,laurMap_powerSeries]

lemma complexLaur_gq (σ : Gq q) (z : DiskFrac q) :
    complexLaur (σ • z) = laurMap (atGal q σ).toRingHom (complexLaur z) := by
  obtain ⟨x,y,_,rfl⟩ := IsFractionRing.div_surjective (Disk q) z
  simp only [div_eq_mul_inv, smul_mul',smul_inv'',gq_disk,map_mul,map_inv₀,
    complexLaur_disk,Disk.complexSeries_gq,laurMap_powerSeries]

/-! ### Residue -/

private def restr : DiskPos q →+* Res (DiskFrac q) :=
  (redHom _).comp ((algebraMap _ _).codRestrict _ norm_posDisk_le)

private lemma red_restr (x : DiskPos q) :
    Red (algebraMap _ (DiskFrac q) x) (restr x) := red_int ⟨_,norm_posDisk_le x⟩

private lemma restr_zero (x : DiskPos q) : restr x = 0 ↔ DiskPos.side x = 0 := by
  rw [← (red_restr x).lt,DiskPos.side_zero,norm_posDisk]

private def fromPs : (kq q)⟦X⟧ →+* Res (DiskFrac q) :=
  DiskPos.side.liftOfSurjective DiskPos.side_surjective ⟨restr,fun x hx => (restr_zero x).mpr hx⟩

private lemma fromPs_side (x : DiskPos q) :
    fromPs (DiskPos.side x) = restr x := by rw [fromPs,RingHom.liftOfSurjective_comp_apply]

private lemma fromPs_inj : Function.Injective (fromPs (q := q)) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro f h
  obtain ⟨x,rfl⟩ := DiskPos.side_surjective f
  exact (restr_zero x).mp ((fromPs_side x).symm.trans h)

private def fromLs : (kq q)⸨X⸩ →+* Res (DiskFrac q) :=
  IsFractionRing.lift fromPs_inj

private lemma fromLs_side (x : DiskPos q) :
    fromLs (DiskPos.side x) = restr x :=
  (IsFractionRing.lift_algebraMap fromPs_inj _).trans (fromPs_side x)

private lemma fromLs_surj : Function.Surjective (fromLs (q := q)) := by
  intro r
  obtain ⟨z,hz⟩ := red_lift r
  obtain ⟨x,y,rfl,hy⟩ := divide_pos hz.le
  refine ⟨(DiskPos.side x : (kq q)⸨X⸩) / DiskPos.side y, ?_⟩
  rw [map_div₀,fromLs_side,fromLs_side]
  exact ((red_restr x).div (red_restr y) ((red_restr y).norm_iff.mp hy)).same hz

private lemma fromLs_commutes (r : kq q) :
    fromLs (q := q) (algebraMap (kq q) _ r) = algebraMap (kq q) _ r := by
  obtain ⟨a,rfl⟩ := redHom_surjective (Cp q) r
  rw [LaurentSeries.algebraMap_apply,← PowerSeries.coe_C,← DiskPos.side_algebraMap,
    fromLs_side]
  exact (red_restr _).unique ((red_int a).map_alg (DiskFrac q))
    (IsScalarTower.algebraMap_apply (ballCp q) (DiskPos q) (DiskFrac q) a).symm

private def transfer (f : (kq q)⸨X⸩ →+* Res (DiskFrac q)) (hsurj : Function.Surjective f)
    (hc : ∀ r : kq q, f (algebraMap _ _ r) = algebraMap _ _ r)
    (h : ∀ x : DiskPos q, Red (algebraMap _ (DiskFrac q) x) (f (DiskPos.side x))) :
    {g : Res (DiskFrac q) ≃ₐ[kq q] (kq q)⸨X⸩ //
      ∀ x : DiskPos q, Red (algebraMap _ (DiskFrac q) x) (g.symm (DiskPos.side x))} :=
  let g : (kq q)⸨X⸩ →ₐ[kq q] Res (DiskFrac q) := { f with commutes' := hc }
  ⟨(AlgEquiv.ofBijective g ⟨g.injective,hsurj⟩).symm,h⟩

private opaque witness (q : Nat.Primes) :
    {f : Res (DiskFrac q) ≃ₐ[kq q] (kq q)⸨X⸩ //
      ∀ x : DiskPos q, Red (algebraMap _ (DiskFrac q) x) (f.symm (DiskPos.side x))} :=
  transfer fromLs fromLs_surj fromLs_commutes (fun x => by
    rw [fromLs_side]; exact red_restr x)

/-- Identification of the residue field. -/
@[no_expose]
def resLaur : Res (DiskFrac q) ≃ₐ[kq q] (kq q)⸨X⸩ := (witness q).val

lemma resLaur_red (x : DiskPos q) :
    Red (algebraMap _ (DiskFrac q) x) (resLaur.symm (DiskPos.side x)) :=
  (witness q).property x

lemma resLaur_sends (x : DiskPos q) :
    resLaur (red (algebraMap _ (DiskFrac q) x)) = DiskPos.side x := by
  rw [(resLaur_red x).eq, AlgEquiv.apply_symm_apply]

lemma resLaur_gq (σ : Gq q) (z : DiskFrac q) :
    resLaur (red (σ • z)) =
      laurMap (MulSemiringAction.toRingHom _ _ σ) (resLaur (red z)) := by
  by_cases hz : ‖z‖ ≤ 1
  · obtain ⟨x,y,rfl,hy⟩ := divide_pos hz
    have eq (a b : DiskPos q) (hb : ‖algebraMap _ (DiskFrac q) b‖ = 1) :
        resLaur (red (algebraMap _ (DiskFrac q) a / algebraMap _ _ b)) =
          (DiskPos.side a : (kq q)⸨X⸩) / (DiskPos.side b : (kq q)⸨X⸩) := by
      rw [((resLaur_red a).div (resLaur_red b) ((resLaur_red b).norm_iff.mp hb)).eq,
        ← map_div₀,AlgEquiv.apply_symm_apply]
    rw [eq x y hy,div_eq_mul_inv, smul_mul',smul_inv'',gq_pos,gq_pos,← div_eq_mul_inv,
      eq, map_div₀, laurMap_powerSeries, laurMap_powerSeries, DiskPos.side_gq, DiskPos.side_gq]
    rwa [← gq_pos,norm_gq]
  · rw [red_out hz,red_out (by rwa [norm_gq]),map_zero,map_zero]

lemma red_Iq {σ : Gq q} (h : σ ∈ Iq q) (z : DiskFrac q) : red (σ • z) = red z := by
  apply resLaur.injective
  rw [resLaur_gq]
  ext i
  rw [laurMap_coeff]
  exact kq.smul_Iq h _

end DiskFrac
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Geo
