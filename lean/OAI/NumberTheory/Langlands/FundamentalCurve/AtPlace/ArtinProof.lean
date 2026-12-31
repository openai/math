module

public import OAI.NumberTheory.Langlands.FundamentalCurve.AtPlace.Atoms
import OAI.NumberTheory.Langlands.LocalWeil.ProjectedAtom
import OAI.NumberTheory.Langlands.PointRestrict
import OAI.NumberTheory.Langlands.PlacesRational

/-!
# Atom computation for the reconstructed local intensity
-/

@[expose] public noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Langlands

namespace FundamentalCurve.AtPlace

open WeilDegree _root_.MeasureTheory Set _root_.Topology Function

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Stabilizers K]
  {v : FinPlace ℚ} (P : Prolong K (.id ℚ) v)

private lemma coeff {F : Type} [Field F] [NumberField F] (w : FinPlace F)
    (hv : w.restrict (algebraMap ℚ F) = v) (s : Gal(F/ℚ)) :
    ENNReal.ofReal (w.inertiaNum s) =
      (periodMass v)⁻¹ * ENNReal.ofReal (w.contact s) := by
  have h : logPrime w.p = step v := by
    rw [step,v.q_rat,← hv,FinPlace.p_restrict]
    rfl
  rw [FinPlace.contact_eq,h,ENNReal.ofReal_mul (step_pos v).le,
    ← mul_assoc,ENNReal.inv_mul_cancel (periodMass_ne_zero _) ENNReal.ofReal_ne_top,one_mul]

private lemma above (F : GField) :
    ∃ w : FinPlace F, P.pt.place F.base = w ∧ w.restrict (algebraMap ℚ F) = v := by
  have h := (P.pt.restrict_rational F.base).trans P.place
  cases he : P.pt.place F.base with
  | finite w =>
    rw [he,Place.restrict_finite] at h
    exact ⟨w,rfl,Place.finite.inj h⟩
  | infinite w =>
    rw [he, Place.restrict_infinite] at h
    cases h

theorem atoms : Atoms P := by
  intro F
  obtain ⟨w, hw, hv⟩ := above P F
  let i := P.loc.bar.comp F.emb
  have hi (x : F) : ‖i x‖ = w.toPlace.abv x := by
    have h := P.pt.abv_emb F.base x
    rw [F.base_emb, hw,P.abv] at h
    exact h
  let r := (⟨F.proj,F.continuous_proj⟩ : AbsGal ℚ →ₜ* F.G).comp P.loc.galMap
  have hr (g : AbsGal v.Comp) (x : F) : i (r g x) = g (i x) := by
    change P.loc.bar (F.emb (F.proj (P.loc.galMap g) x)) = _
    rw [F.emb_proj,P.loc.bar_galMap]
    rfl
  exact ⟨w,hw, fun s hs => (LocalWeil.projected_atom v w i hi r hr hv hs).trans (coeff w hv s)⟩

end OAI.NumberTheory.Langlands.FundamentalCurve.AtPlace
