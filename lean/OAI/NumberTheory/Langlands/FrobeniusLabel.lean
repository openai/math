module

public import OAI.NumberTheory.Langlands.LFieldFrobenius
public import OAI.NumberTheory.Langlands.LFieldLocal
public import OAI.NumberTheory.Langlands.PlacesRational

import OAI.NumberTheory.Langlands.FinPlace.Indices
import OAI.NumberTheory.Langlands.DegreeMap
import OAI.NumberTheory.Langlands.ClosureHom.ClosureContinuous

/-!
# Matching Frobenius labels

At an unramified prime, powers of arithmetic Frobenius upstairs
match projections of conjugates of Frobenius downstairs, with the
same possibilities.
-/

public noncomputable section

namespace OAI.NumberTheory.Langlands

variable {F : Type} [Field F] [NumberField F] {ι : ClosureHom ℚ F}

theorem ClosureHom.LocalSquare.abv
    {p : ℕ} [Fact p.Prime] {L : Type} [NontriviallyNormedField L] [LocalFld L]
    [IsUltrametricDist L]
    {a : ClosureHom F L} {α : ClosureHom ℚ ℚ_[p]} {b : ClosureHom ℚ_[p] L}
    (hs : LocalSquare ι a α b)
    {K : LField} (h : LField.of ι ≤ K) (x : F) :
    ((K.visible α).restrict (LField.map h).base).toPlace.abv x = ‖a.base x‖ := by
  rw [FinPlace.abv_restrict, ← K.norm_localEmb, LField.localEmb,
    RingHom.comp_apply, LField.emb_map,
    ← (b.isometry_bar hs.continuous).norm_map_of_map_zero (map_zero _)]
  change ‖(b.comp α).bar _‖ = _
  rw [hs.comp]
  change ‖a.bar (ι.bar _)‖ = _
  rw [ι.bar_emb, a.commutes, norm_algebraMap']

namespace FinPlace

variable {K : GField} (h : LField.of ι ≤ K.toLField) (v : FinPlace F)
variable (hu : (ratEquiv.symm v.p).Unram K)
include hu

private theorem match_visible (α : ClosureHom ℚ ℚ_[v.p.val])
    (b : ClosureHom ℚ_[v.p.val] v.Comp) (hb : Continuous b.base) :
    K.proj (α.galMap (b.galMap (AbsGal.aFrob v.Comp))) =
      (K.visible α).arFrob ℚ ^ v.resDeg := by
  have hi : (K.visible α).inertia ℚ = ⊥ :=
    (unram_iff_inertia (by
      apply p_injective
      rw [p_restrict, K.p_visible, p_ratEquiv_symm]; rfl)).mp hu
  have hd : AbsGal.degree ℚ_[v.p.val] (b.galMap (AbsGal.aFrob v.Comp)) =
      .ofAdd ((v.resDeg : ℤ) : ZHat) := by
    rw [AbsGal.degree_galMap b hb, AbsGal.degree_aFrob, resDegree_padic_comp]
    change v.resDeg • (1 : ZHat) = ((v.resDeg : ℤ) : ZHat)
    simp
  have he := K.isFrobPow_localProj α hd
  rw [IsFrobPow, row_eq, hi, Subgroup.mem_bot, mul_inv_eq_one, zpow_natCast] at he
  exact he

include h

theorem frobenius_label_iff (g : K.G) :
    (∃ w : FinPlace K, w.restrict (LField.map h).base = v ∧
      w.arFrob ℚ ^ v.resDeg = g) ↔
      ∃ σ : AbsGal F, K.proj (ι.galMap
        (σ * v.loc.galMap (AbsGal.aFrob v.Comp) * σ⁻¹)) = g := by
  constructor
  · rintro ⟨w, hw, rfl⟩
    obtain ⟨α, rfl⟩ := K.exists_visible w (show w.p.val = v.p.val by rw [← hw, p_restrict])
    obtain ⟨b, hb, σ, _, hs⟩ := LField.square_visible h α v hw
    exact ⟨σ, by rw [← hs, match_visible v hu α b hb]⟩
  · rintro ⟨σ, rfl⟩
    let b := ClosureHom.of (algebraMap ℚ_[v.p.val] v.Comp)
    obtain ⟨α, hs⟩ := ι.exists_localSquare (v.loc.comp (.auto σ⁻¹)) b (continuous_algebraMap ..)
    refine ⟨K.visible α, ?_, ?_⟩
    · apply Place.finite.inj
      exact Place.ext fun x => (hs.abv h x).trans (v.toPlace.norm_algebraMap x)
    · rw [← match_visible v hu α b hs.continuous, hs.galMap, ClosureHom.comp_galMap_apply,
        ClosureHom.auto_galMap_apply, inv_inv]

end FinPlace

end OAI.NumberTheory.Langlands
