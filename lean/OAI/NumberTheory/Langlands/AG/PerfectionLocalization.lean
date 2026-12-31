module

public import OAI.NumberTheory.Langlands.AG.PerfectionBasic
public import Mathlib.RingTheory.Localization.Basic

/-! # Localizations of perfect rings -/

public section
namespace OAI.NumberTheory.Langlands.AG

variable {R : Type*} [CommRing R] (p : ℕ) [ZeroCast R p] (S : Submonoid R)

instance : ZeroCast (Localization S) p := ZeroCast.algebra R _ p

instance [Fact p.Prime] [PerfectRing R p] : PerfectRing (Localization S) p := by
  let j := algebraMap R (Localization S)
  let f := pfrob (Localization S) p
  let r := (pfrobEquiv R p).symm
  have hu (x : S) : IsUnit (j (r x)) := by
    apply (isUnit_pow_iff (Fact.out : p.Prime).ne_zero).mp
    rw [← map_pow, ← pfrob_apply, pfrob_pfrobEquiv_symm]
    exact IsLocalization.map_units _ x
  let g : Localization S →+* Localization S := IsLocalization.lift
    (g := j.comp r.toRingHom) hu
  have e (x) : g (j x) = j (r x) :=
    IsLocalization.lift_eq (g := j.comp r.toRingHom) hu x
  have e' : f.comp g = RingHom.id _ := by
    apply IsLocalization.ringHom_ext S
    ext x
    change g (j x) ^ p = j x
    rw [e, ← map_pow, ← pfrob_apply, pfrob_pfrobEquiv_symm]
  constructor
  apply Function.bijective_iff_has_inverse.mpr
  refine ⟨g, fun x ↦ ?_, DFunLike.congr_fun e'⟩
  change g (x ^ p) = x
  rw [map_pow]
  exact DFunLike.congr_fun e' x

end OAI.NumberTheory.Langlands.AG
