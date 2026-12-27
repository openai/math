module

public import Mathlib.RingTheory.RegularLocalRing.Defs
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Regular.Impl.RegularImpl

/-!
# Regularity and factoriality

Used here especially for smooth schemes over DVRs (and fields).
-/

public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Regular

variable (R S : Type) [CommRing R] [CommRing S]

theorem domain [IsRegularLocalRing R] : IsDomain R := by
  exact Impl.domain R

theorem domain' [IsRegularRing R] [IsLocalRing R] : IsDomain R :=
  letI := IsRegularLocalRing.of_isRegularRing_of_isLocalRing (R := R)
  domain R

theorem factorial [IsRegularRing R] [IsLocalRing R] : UniqueFactorizationMonoid R := by
  exact Impl.factorial R

variable [IsRegularRing R]

theorem of_essSmooth [Algebra R S] [Algebra.EssFiniteType R S] [Algebra.FormallySmooth R S] :
    IsRegularRing S := by
  exact Impl.of_essSmooth R S

theorem of_smooth [Algebra R S] [Algebra.Smooth R S] : IsRegularRing S :=
  of_essSmooth R S

theorem of_localization [Algebra R S] (M : Submonoid R) [IsLocalization M S] :
    IsRegularRing S := by
  exact Impl.of_localization R S M

open CategoryTheory AlgebraicGeometry

theorem stalk {X : Scheme} (f : X ⟶ Spec (.of R)) [Smooth f] (x : X) :
    IsRegularRing (X.presheaf.stalk x) := by
  exact Impl.stalk R f x

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Regular
