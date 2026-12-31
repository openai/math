module

public import OAI.NumberTheory.Langlands.FinPlace.RelativeOf
public import OAI.NumberTheory.Langlands.PlacesGalois
public import OAI.NumberTheory.Langlands.ArchClosure
public import OAI.NumberTheory.Langlands.LocalFieldDegree
public import OAI.NumberTheory.Langlands.ClosureHom.Open
public import OAI.NumberTheory.Langlands.PadicLocalField
import OAI.NumberTheory.Langlands.InertiaIndex
import OAI.NumberTheory.Langlands.ClosureHom.ClosureContinuous
import OAI.NumberTheory.Langlands.IndexTower
import OAI.NumberTheory.Langlands.FinPlace.FrobProjection
import OAI.NumberTheory.Langlands.ClosureHom.Coset
import OAI.NumberTheory.Langlands.FinPlace.Indices

import OAI.NumberTheory.Langlands.FinPlace.Absolute

/-!
# Unramifiedness via local inertia

The absolute ramification index at a finite place equals one iff the
local embedding has inertia-fixed image. Likewise for a relative extension
(not necessarily Galois). In absolute Galois terms, for all places over v
to be unramified at once, the inertia subgroup at v must map into the
normal core of the open subgroup.
-/

public section
namespace OAI.NumberTheory.Langlands

open AbsGal

variable {K L k : Type} [Field K] [NumberField K] [Field L] [NumberField L]
  [NontriviallyNormedField k] [LocalFld k] [IsUltrametricDist k]

namespace FinPlace

open Analysis.Langlands Langlands

private lemma ramIndex_eq (g : K →+* k) (hg : DenseRange g) (v : FinPlace K)
    (hn : ∀ x, ‖g x‖ = v.toPlace.abv x)
    {l : Type} [NontriviallyNormedField l] [LocalFld l] [IsUltrametricDist l]
    [Algebra k l] [NormSMulClass k l] :
    ramIndex v.Comp l = ramIndex k l := by
  obtain ⟨r,hr,-⟩ := exists_extend_isometry g (algebraMap K v.Comp) hg
    fun x => by rw [Place.norm_algebraMap,hn]
  let := normedAlgebraOfIsometry r hr
  let := normedAlgebraOfIsometry _ (v.toPlace.isometry_extend g hn)

  have e : ramIndex v.Comp k = 1 := by
    apply Nat.eq_one_of_dvd_one
    rw [← ramIndex_self v.Comp, ← ramIndex_mul v.Comp k v.Comp]
    exact dvd_mul_right _ _
  rw [← ramIndex_mul v.Comp k, e, one_mul]

lemma ramIdxOf_eq_one_iff (w : FinPlace L) (f : K →+* L)
    (g : K →+* k) (hg : DenseRange g)
    (i : L →+* AlgClosure k) (hi : ∀ x, ‖i x‖ = w.toPlace.abv x)
    (h : ∀ x, i (f x) = algebraMap k _ (g x)) :
    w.ramIdxOf f = 1 ↔ ∀ σ ∈ AbsGal.inertia k, ∀ y, σ (i y) = i y := by
  let := f.toAlgebra
  have h' : w.Induces g i := ⟨hg,h,hi⟩
  obtain ⟨b,hb,e⟩ := h'.exists_locLift
  let := normedAlgebraOfIsometry _ (b.base.isometry_of_continuous_local hb)
  have hf := b.base.finite_of_continuous_local hb
  let v := w.restrict f
  have hv : w.restrict (algebraMap K L) = v := rfl
  change w.ramIdx K = 1 ↔ _
  rw [← ramIndex_comp hv, ramIndex_eq g hg v h'.norm_base, ← b.inertia_le_range hb]
  have eq (y) : b.emb hf (algebraMap L _ y) = i y :=
    b.bar.injective ((b.bar_emb hf _).trans (e y).symm)
  constructor
  · intro he σ hσ y
    rw [← eq]
    exact (b.mem_range_iff hf).mp (he hσ) _
  · intro ht σ hσ
    rw [b.mem_range_iff hf]
    have hb' : Continuous (b.emb hf) := by
      apply (b.isometry_bar hb).isEmbedding.continuous_iff.mpr
      simp only [Function.comp_def,b.bar_emb]
      exact (isometry_algebraMap _ _).continuous
    have hc : Continuous σ := (isometry_smul (AlgClosure k) σ).continuous
    intro x
    induction x using w.toPlace.denseRange.induction_on with
    | hp => exact isClosed_eq (hc.comp hb') hb'
    | ih y => rw [eq]; exact ht σ hσ y


lemma absRamIdx_eq_one_iff (w : FinPlace L) {p : ℕ} [Fact p.Prime]
    (i : L →+* AlgClosure ℚ_[p]) (hi : ∀ x, ‖i x‖ = w.toPlace.abv x) :
    w.absRamIdx = 1 ↔ ∀ σ ∈ AbsGal.inertia ℚ_[p], ∀ y, σ (i y) = i y := by
  rw [← ramIdx_rat, ← ramIdxOf_algebraMap]
  exact ramIdxOf_eq_one_iff w (algebraMap ℚ L) (algebraMap ℚ ℚ_[p])
    (Padic.denseRange_ratCast _)
    i hi (fun x => by simp)

private lemma coset_unram (f : ClosureHom K L) (g : ClosureHom K k)
    (hg : DenseRange g.base) (z : AbsGal K) (w : FinPlace L)
    (hw : f.locPlace g z = w.toPlace) :
    w.ramIdxOf f.base = 1 ↔
    ∀ σ ∈ AbsGal.inertia k, z⁻¹ * g.galMap σ * z ∈ f.range := by
  rw [ramIdxOf_eq_one_iff w f.base g.base hg (f.locEmb g z)
    (fun _ => by rw [← hw, f.abv_locPlace]) (f.locEmb_base g z)]
  refine forall₂_congr fun σ _ => ?_
  rw [f.mem_range_iff f.finite]
  refine forall_congr' fun y => ?_
  rw [f.locEmb_apply, ← g.bar_galMap, g.bar.injective.eq_iff,
    AlgEquiv.mul_apply,AlgEquiv.mul_apply]
  exact (z.symm_apply_eq).symm

lemma unramOf_iff (f : ClosureHom K L) (g : ClosureHom K k)
    (hg : DenseRange g.base) (v : FinPlace K)
    (hv : ∀ x, ‖g.base x‖ = v.toPlace.abv x) :
    v.UnramOf f.base ↔
    ∀ σ ∈ AbsGal.inertia k, g.galMap σ ∈ f.range.normalCore := by
  have h : Place.ofLocal g.base = v.toPlace :=
    Place.ext fun x => by rw [Place.abv_ofLocal,hv]
  constructor
  · intro u σ hs z
    have e := (f.restrict_locPlace g z⁻¹).trans h
    cases hw : f.locPlace g z⁻¹ with
    | infinite => rw [hw] at e; cases e
    | finite w =>
      rw [hw] at e
      have hs' := (coset_unram f g hg z⁻¹ w hw).mp (u w (Place.finite.inj e)) σ hs
      rwa [inv_inv] at hs'
  · intro u w ew
    obtain ⟨z,hz⟩ := f.exists_locPlace g hg w.toPlace (by rw [h]; exact congrArg Place.finite ew)
    rw [coset_unram f g hg z w hz]
    intro σ hs
    simpa only [inv_inv] using u σ hs z⁻¹

lemma unramOf_iff_loc (f : ClosureHom K L) (v : FinPlace K) :
    v.UnramOf f.base ↔
    ∀ σ ∈ AbsGal.inertia v.Comp, v.loc.galMap σ ∈ f.range.normalCore :=
  unramOf_iff f v.loc v.toPlace.denseRange v v.toPlace.norm_algebraMap

end FinPlace

end OAI.NumberTheory.Langlands
