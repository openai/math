module
public import OAI.NumberTheory.BSD.RADCOM.EC.AG.Spec
public import OAI.NumberTheory.BSD.RADCOM.EC.AG.PointClosed
import OAI.NumberTheory.BSD.RADCOM.EC.AG.Affine

/-!
# Density criterion on an affine
-/

public section
namespace OAI.NumberTheory.BSD.RADCOM.AG.Spec

variable {A B : Type} [CommRing A] [CommRing B] [Algebra A B]

/-- If tests landing in a pointwise closed subfunctor jointly detect all
scalars, all points belong to the subfunctor. -/
theorem of_scalar {Z : (Spec A B).Sub} (h : Z.PointClosed)
    (hs : ∀ b : B, (∀ R (x : Spec A B R), Z x → x b = 0) → b = 0)
    {S} (x : Spec A B S) : Z x := by
  let p := (IsLocalRing.maximalIdeal S).comap x
  obtain ⟨g,e⟩ := exists_germ p x (fun d => IsLocalRing.notMem_maximalIdeal.mp d.property)
  suffices hz : Z (germ A p) by
    rw [← e]
    exact Z.map_mem _ fun _ => hz
  refine h.detect _ ?_
  intro r hr
  obtain ⟨⟨b,d⟩,e⟩ := IsLocalization.surj p.primeCompl (S := Localization.AtPrime p) r
  change r * germ A p d = germ A p b at e
  suffices hz : germ A p b = 0 from
    (show IsUnit (germ A p d) from IsLocalization.map_units (Localization.AtPrime p) d)
      |>.mul_left_eq_zero.mp (e.trans hz)
  apply (IsLocalization.map_eq_zero_iff p.primeCompl (Localization.AtPrime p) b).mpr
  by_contra! hn
  have : ∀ d : p.primeCompl, ∃ R, ∃ y : Spec A B R, Z y ∧ y d * y b ≠ 0 := by
    intro d
    by_contra! hy
    exact hn d (hs _ fun R x hx => by rw [map_mul]; exact hy R x hx)
  choose R y hy hn using this
  obtain ⟨w,hw⟩ := exists_mul_eq_zero (A := A)
    ((AlgHom.pi y).toMonoidHom.comp p.primeCompl.subtype) (AlgHom.pi y b)
    (by
      intro S k hu
      obtain ⟨l,hl⟩ := exists_germ p ((Spec A B).map k y) hu
      change ((Spec A B).map k y) b = 0
      rw [← hl]
      change l (germ A p b) = 0
      rw [← e, map_mul, hr S l (by rw [hl]; exact Z.map_mem _ hy), zero_mul])
  exact hn w (congrFun hw w)

end OAI.NumberTheory.BSD.RADCOM.AG.Spec
