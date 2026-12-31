module

public import OAI.NumberTheory.Langlands.Donor.Cyclo
public import OAI.NumberTheory.Langlands.MotionArtin

/-! Restriction of the cyclotomic character to an Artin field. -/

public section
namespace OAI.NumberTheory.Langlands.Donor

open ArithmeticGeometry ArithmeticGeometry.Langlands

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Evaluators K]
  (d : Donor K)

lemma chi_F : d.chi d.F.2 = 1 := by
  have h := cyclo_unique d.p (TimeGroup.gal K d.F) ((Langlands.cyclo ℚ d.p) 1).val
    (fun n ζ hζ => (d.cyclo ζ n hζ).trans (cyclo_spec d.p 1 ζ hζ))
  rw [map_one] at h
  exact Units.ext h

lemma artin_root (g : K) (E : GField) {n : ℕ} {ζ : E} (hζ : ζ ^ d.p.val ^ n = 1) :
    GalCompact.artin K E g ζ = ζ ^ (d.chip n g).val.val := by
  apply E.emb.injective
  rw [GalCompact.artin_apply, E.emb_proj, map_pow]
  exact cyclo_spec d.p _ _ (by rw [← map_pow, hζ, map_one])

lemma artin_root_fixed (g : K) (E : GField) {n : ℕ} {ζ : E} (hζ : ζ ^ d.p.val ^ n = 1)
    (hg : g ∈ d.rung n) :
    GalCompact.artin K E g ζ = ζ := by
  rw [d.artin_root g E hζ, show d.chip n g = 1 from hg.2, ← map_one (d.chip n),
    ← d.artin_root 1 E hζ, map_one]
  rfl

end OAI.NumberTheory.Langlands.Donor
