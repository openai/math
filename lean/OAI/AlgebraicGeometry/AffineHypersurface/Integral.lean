module

public import OAI.AlgebraicGeometry.AffineHypersurface.BaseChange
import Mathlib.RingTheory.MvPolynomial.Tower

/-!
# Integral affine hypersurfaces and their basic opens

A prime polynomial gives a domain. A basic open inherits integrality as
soon as it has a point, even over an algebra different from the base.
-/

namespace OAI.AlgebraicGeometry.AffineHypersurface

public section

open _root_.MvPolynomial

variable {ι R S : Type*} [CommRing R] {q g : MvPolynomial ι R}

theorem isDomain_coordinateRing (h : Prime q) : IsDomain (CoordinateRing q) := by
  have := Ideal.isPrime_span_singleton_of_prime h
  infer_instance

theorem isDomain_basicOpenRing (h : Prime q) (hg : ¬ q ∣ g) :
    IsDomain (BasicOpenRing q g) := by
  have := isDomain_coordinateRing h
  apply Localization.Away.isDomain
  exact fun e => hg (Ideal.mem_span_singleton.mp (Ideal.Quotient.eq_zero_iff_mem.mp e))

theorem isDomain_basicOpenRing_of_point (h : Prime q) [CommRing S] [Algebra R S]
    {x : ι → S} (hq : aeval x q = 0) (hg : aeval x g ≠ 0) : IsDomain (BasicOpenRing q g) := by
  apply isDomain_basicOpenRing h
  rintro ⟨a, e⟩
  exact hg (by rw [e, map_mul, hq, zero_mul])

open scoped TensorProduct

variable (S) in
theorem isDomain_baseChange [CommRing S] [Algebra R S]
    (h : Prime (map (algebraMap R S) q)) {x : ι → S}
    (hq : aeval x q = 0) (hg : aeval x g ≠ 0) :
    IsDomain (S ⊗[R] BasicOpenRing q g) := by
  rw [(baseChangeEquiv q g S).toRingEquiv.isDomain_iff]
  exact isDomain_basicOpenRing_of_point h (x := x)
    ((aeval_map_algebraMap S x q).trans hq)
    (fun e => hg ((aeval_map_algebraMap S x g).symm.trans e))

end

end OAI.AlgebraicGeometry.AffineHypersurface
