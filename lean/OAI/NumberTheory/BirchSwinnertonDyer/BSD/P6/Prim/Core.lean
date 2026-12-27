module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Prim.Endo
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.ExpMap
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS.Torsion

/-!
# CM action
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Prim

open Common
open Nat (Primes)

open _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Star CategoryTheory
section
variable [Plate]

def gVal : Gauss ℤ →+* gField := gEmbed.codRestrict _ gEmbed_mem

@[simp] theorem val_gVal (a : Gauss ℤ) : (gVal a).val = gEmbed a := rfl

def gInc : gField →ₐ[ℚ] ℂ := qbarComplex.comp gField.val

@[simp] theorem gInc_gVal (a : Gauss ℤ) : gInc (gVal a) = gArch a := rfl
end

variable [Palette]

theorem waveVelocity_span (x : refE.LieOver ℂ) : ∃ z : ℂ, x = z • waveVelocity := by
  refine ⟨dtOver eqn ℂ x / Omega, ?_⟩
  apply (dtOver eqn ℂ).injective
  rw [map_smul, dt_waveVelocity, smul_eq_mul, div_mul_cancel₀ _ Omega_ne]

private theorem exists_end (a : Gauss ℤ) :
    ∃ u : Ends refE gField, u.lie = gVal a • LinearMap.id := by
  apply endo_of_lattice
  intro x hx
  obtain ⟨z, rfl⟩ := waveVelocity_span x
  rw [← wave_exp, wave_eq_zero] at hx
  obtain ⟨b,rfl⟩ := hx
  rw [val_gVal, qbarComplex_gEmbed, smul_smul, ← wave_exp, ← map_mul, wave_gArch]

private def impl (a : Gauss ℤ) := (exists_end a).choose

private theorem impl_lie (a : Gauss ℤ) : (impl a).lie = gVal a • LinearMap.id :=
  (exists_end a).choose_spec

@[no_expose] def cmEnd : Gauss ℤ →+* Ends refE gField where
  toFun := impl
  map_one' := ends_ext gInc (by rw [impl_lie, map_one, one_smul]; rfl)
  map_zero' := ends_ext gInc (by rw [impl_lie, map_zero, zero_smul]; rfl)
  map_add' _ _ := ends_ext gInc (by
    refine Eq.trans ?_ (GS.add_lie _ _).symm
    rw [impl_lie, map_add, add_smul, impl_lie, impl_lie])
  map_mul' _ _ := ends_ext gInc (by
    rw [End.mul_def, GS.comp_lie, impl_lie, impl_lie, impl_lie, map_mul]
    apply LinearMap.ext; intro x; simp [mul_smul])

theorem cmEnd_lie (a : Gauss ℤ) :
    (cmEnd a).lie = gVal a • LinearMap.id := impl_lie a

variable {K L : Type} [Field K] [Field L] [Algebra ℚ K] [Algebra ℚ L]

def cmHom (i : gField →ₐ[ℚ] K) : Gauss ℤ →+* Ends refE K where
  toFun a := (cmEnd a).mapOver i
  map_one' := by rw [map_one]; exact GS.NatHom.id_mapOver i
  map_zero' := by rw [map_zero]; exact GS.NatHom.zero_mapOver i
  map_add' _ _ := by rw [map_add]; exact GS.NatHom.add_mapOver i _ _
  map_mul' _ _ := by rw [map_mul]; exact GS.NatHom.comp_mapOver _ _ i

theorem cmHom_lie (i : gField →ₐ[ℚ] K) (a : Gauss ℤ) :
    (cmHom i a).lie = i (gVal a) • LinearMap.id :=
  (map_lie_scalar (cmEnd a) i _).mpr (cmEnd_lie a)

theorem map_cmHom (i : gField →ₐ[ℚ] K) (f : K →ₐ[ℚ] L) (a : Gauss ℤ) :
    (cmHom i a).mapOver f = cmHom (f.comp i) a :=
  GS.NatHom.mapOver_mapOver _ _ _

def cmLoc (i : gField →ₐ[ℚ] K) : Gauss ℤ →+* Module.End ℤ (refE.pts K) where
  toFun a := (cmHom i a).onBase.toIntLinearMap
  map_one' := by rw [map_one]; rfl
  map_zero' := by rw [map_zero]; rfl
  map_mul' _ _ := by rw [map_mul]; rfl
  map_add' _ _ := by rw [map_add]; rfl

theorem cmLoc_apply (i : gField →ₐ[ℚ] K) (a : Gauss ℤ) (P : refE.pts K) :
    cmLoc i a P = (cmHom i a).onBase P := rfl

theorem map_cmLoc (i : gField →ₐ[ℚ] K) (f : K →ₐ[ℚ] L) (a : Gauss ℤ) (P : refE.pts K) :
    refE.mapPts f (cmLoc i a P) = cmLoc (f.comp i) a (refE.mapPts f P) := by
  rw [cmLoc_apply, cmLoc_apply, ← map_cmHom, GS.NatHom.mapOver_naturality]

abbrev cmEt (j : Qa →ₐ[ℚ] K) := cmLoc (j.comp gField.val)

abbrev cm := cmLoc gField.val

abbrev cmC := cmEt qbarComplex

theorem map_cm (a : Gauss ℤ) (P : refE.pts Qa) :
    refE.mapPts qbarComplex (cm a P) = cmC a (refE.mapPts qbarComplex P) := map_cmLoc ..

theorem cmC_wave (a : Gauss ℤ) (z : ℂ) : cmC a (wave z) = wave (gArch a * z) := by
  rw [wave_exp, wave_exp, cmC, cmEt, cmLoc_apply]
  refine ((cmHom gInc a).app_exp _).trans ?_
  rw [cmHom_lie, gInc_gVal, LinearMap.smul_apply, LinearMap.id_apply, smul_smul]
  rfl

theorem gal_cmHom (g : GalAbs ℚ) (a : Gauss ℤ) :
    cmHom (g.toAlgHom.comp gField.val) a = cmHom gField.val (skew g a) := by
  apply ends_ext qbarComplex
  rw [cmHom_lie, cmHom_lie]
  change g (gEmbed a) • _ = gEmbed (skew g a) • _
  rw [gEmbed_skew]

theorem map_cmEt_gal (j : Qa →ₐ[ℚ] K) (f : K →ₐ[ℚ] L) (i : Qa →ₐ[ℚ] L)
    (g : GalAbs ℚ) (h : ∀ x, f (j x) = i (g x)) (a : Gauss ℤ) (P : refE.pts K) :
    refE.mapPts f (cmEt j a P) = cmEt i (skew g a) (refE.mapPts f P) := by
  have he : f.comp (j.comp gField.val) = i.comp (g.toAlgHom.comp gField.val) :=
    AlgHom.ext fun x => h x.val
  unfold cmEt
  rw [map_cmLoc, he, cmLoc_apply, cmLoc_apply, ← map_cmHom, gal_cmHom, map_cmHom]

theorem gal_cm (g : GalAbs ℚ) (a : Gauss ℤ) (P : refE.pts Qa) :
    g • cm a P = cm (skew g a) (g • P) :=
  map_cmEt_gal (.id _ _) g.toAlgHom (.id _ _) g (fun _ => rfl) _ _

section
variable (j : Qa →ₐ[ℚ] K)

theorem cmEt_pair (a : Gauss ℤ) (P : refE.pts K) :
    cmEt j a (cmEt j (star a) P) = gNorm a • P := by
  rw [← Module.End.mul_apply, ← map_mul, ← gNorm_in, map_natCast, Module.End.natCast_apply]

theorem finite_nsmul [IsAlgClosed K] {d : ℕ} (hd : d ≠ 0) (P : refE.pts K) :
    {Q | d • Q = P}.Finite := by
  have := Algebra.charZero_of_charZero ℚ K
  have : NeZero d := ⟨hd⟩
  obtain ⟨R,rfl⟩ := refE.surjective_nsmul (algebraMap ℚ K) d P
  have : Finite ↥(ntors (refE.pts K) d) := refE.finite_ntors _ _
  refine (Set.finite_range (fun T : ntors (refE.pts K) d => T.val + R)).subset ?_
  intro Q (h : d • Q = d • R)
  refine ⟨⟨Q - R, ?_⟩, sub_add_cancel _ _⟩
  show d • (Q - R) = 0
  rw [smul_sub, h, sub_self]

variable [IsAlgClosed K] {a : Gauss ℤ}

theorem finite_cmEt (ha : a ≠ 0) (P : refE.pts K) : {Q | cmEt j a Q = P}.Finite := by
  refine (finite_nsmul (gNorm_eq_zero.not.mpr ha) (cmEt j (star a) P)).subset ?_
  rintro Q (rfl : _ = _)
  simpa using (cmEt_pair j (star a) Q).symm

theorem cmEt_surjective (ha : a ≠ 0) : Function.Surjective (cmEt j a) := by
  have := Algebra.charZero_of_charZero ℚ K
  have : NeZero (gNorm a) := ⟨gNorm_eq_zero.not.mpr ha⟩
  intro Q
  obtain ⟨R,rfl⟩ := refE.surjective_nsmul (algebraMap ℚ K) (gNorm a) Q
  exact ⟨_, cmEt_pair j a R⟩
end

theorem cm_surjective {a : Gauss ℤ} (ha : a ≠ 0) : Function.Surjective (cm a) :=
  cmEt_surjective (.id _ _) ha

theorem cm_pair (a : Gauss ℤ) (P : refE.pts Qa) :
    cm a (cm (star a) P) = gNorm a • P := cmEt_pair (.id _ _) a P

theorem map_cmEt (j : Qa →ₐ[ℚ] K) (f : K →ₐ[ℚ] L) (a : Gauss ℤ)
    (P : refE.pts K) :
    refE.mapPts f (cmEt j a P) = cmEt (f.comp j) a (refE.mapPts f P) :=
  map_cmLoc (j.comp gField.val) _ _ _

theorem cmEt_mapPts (j : Qa →ₐ[ℚ] K) (a : Gauss ℤ) (P : refE.pts Qa) :
    cmEt j a (refE.mapPts j P) = refE.mapPts j (cm a P) := (map_cmLoc ..).symm

theorem finite_cm {a : Gauss ℤ} (ha : a ≠ 0) (P : refE.pts Qa) :
    {Q | cm a Q = P}.Finite := finite_cmEt (.id _ _) ha P

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Prim
