module

public import OAI.NumberTheory.Langlands.FiniteArtinTheory.FiniteArtinAPI
import OAI.NumberTheory.Langlands.FiniteArtin.ArtinInflation
import OAI.NumberTheory.Langlands.ExplicitRational
import OAI.NumberTheory.Langlands.Param.FiniteAverage
import OAI.NumberTheory.Langlands.ParamRoots
import OAI.NumberTheory.Langlands.FinPlace.FrobProjection
import OAI.NumberTheory.Langlands.MapBar
import OAI.NumberTheory.Langlands.PlacesRational
import OAI.NumberTheory.Langlands.ClosureHom.ClosureContinuous

/-!
# From local factors of the inflated representation to Artin coefficients
-/

public section

open NumberField

namespace OAI.NumberTheory.Langlands.FiniteArtin

variable {K : Type} [Field K] [NumberField K] [IsGalois ℚ K]
variable (P : Param Gal(K/ℚ)) (i : K →ₐ[ℚ] AlgClosure ℚ)

open WeilDegree LocalWeil

lemma _root_.OAI.NumberTheory.Langlands.EulerData.explicit_coeff_p (D : EulerData ℚ) (v : FinPlace ℚ) (j : ℕ+) :
    D.explicit.coeff (v.p,j) = D.coeff (v,j) := by
  have e (u : FinPlace ℚ) (n) : primeBelow (u,n) = (u.p,n) :=
    Prod.ext rfl (Subtype.ext (by simp [primeBelow]; rfl))
  have h : powersOver ℚ (v.p,j) = {(v,j)} := by
    ext ⟨_,_⟩
    simp [e, FinPlace.p_injective.eq_iff]
  simp [EulerData.explicit, rationalCoeffs, h]

omit [IsGalois ℚ K] in
private lemma exists_induces {w : FinPlace K} {v : FinPlace ℚ}
    (h : w.restrict (algebraMap ℚ K) = v) :
    ∃ k, w.Induces (algebraMap ℚ v.Comp) k := by
  have h' : w.toPlace.restrict (algebraMap ℚ K) = v.toPlace := congrArg Place.finite h
  let f := Place.mapBar _ h'
  have hc : Continuous f.base := (Place.mapBar_isometry _ h').continuous
  have hf : f.base.Finite := Place.mapBar_finite ..
  let k := (f.emb hf).comp (algebraMap K w.Comp)
  refine ⟨k, v.toPlace.denseRange, ?_, fun x ↦ ?_⟩
  · exact DFunLike.congr_fun (show k.comp (algebraMap ℚ K) =
      (algebraMap _ _).comp (algebraMap ℚ v.Comp) from Subsingleton.elim ..)
  · rw [← (f.isometry_bar hc).norm_map_of_map_zero (map_zero _) (k x)]
    dsimp [k]
    rw [f.bar_emb hf, norm_algebraMap'', Place.norm_algebraMap]

lemma coeff [ArtinTheory] (w : FinPlace K) (j : ℕ+) :
    (artinEuler (P.comp (AbsGal.res i)) 1).explicit.coeff (w.p,j) = artinCoeff P.char w j := by
  let v := w.restrict (algebraMap ℚ K)
  obtain ⟨k,hk⟩ := exists_induces (w := w) (v := v) rfl
  obtain ⟨r,hr,hr'⟩ := exists_reflects P i v.toPlace k
  let f := r.comp (toGalois v.Comp).toMonoidHom
  have hm : (inertia (LocalWeil v.Comp)).map f = w.inertia ℚ := by
    rw [← UpperRam.ram_zero, ← Subgroup.map_map, map_ram, AbsGal.upper_zero]
    exact hk.map_inertia r hr
  obtain ⟨φ,hd,hφ⟩ : ∃ φ, deg φ = 1 ∧ f φ = w.arFrob ℚ := by
    obtain ⟨x,hx⟩ := deg_surjective (W := LocalWeil v.Comp) 1
    have hd : AbsGal.degree _ (toGalois _ x) = .ofAdd 1 := Multiplicative.toAdd.injective (by
      rw [degree_toGalois, ← deg_eq, hx]; simp)
    have hy : w.arFrob ℚ * (f x)⁻¹ ∈ w.inertia ℚ :=
      (w.isArithFrobAt ℚ).mul_inv_mem_inertia (hk.isArithFrobAt (hr _) hd)
    rw [← hm] at hy
    obtain ⟨y,hy,hey⟩ := hy
    have dz : deg y = 0 := hy
    exact ⟨y * x, by rw [deg_mul, dz, zero_add, hx], by rw [map_mul, hey, inv_mul_cancel_right]⟩
  rw [← show v.p = w.p from w.p_restrict _, EulerData.explicit_coeff_p, EulerData.coeff,
    (artinLaws ..).roots v φ hd, ← Param.roots_pow, Param.sum_roots, artinInv,
    Param.char_fixed_image _ f P.char hr' _ _ hm, map_pow, hφ, artinCoeff]

end OAI.NumberTheory.Langlands.FiniteArtin
