module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.RealizeRelative
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.SNC.CacheBetti
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.QP.Gm
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Twist
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Fuse
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Rzn.Calibrated

/-!
# Lefschetz operations on realizations

Versions for total and homogeneous-piece cohomology. These are
morphisms of realizations (with Tate twists); the Galois assertion
holds on `seat b`, i.e. locally as well as on the whole fixer.
-/

public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate

open CategoryTheory Sing
open scoped Common.Analytic

variable {R : Type} [CommRing R]

namespace QP
namespace ClosedCodim

variable {Y X U : QP R} {i : Y ⟶ X} {j : U ⟶ X}
variable {d : ℕ} (h : ClosedCodim i d) (c : Complement i j) (b : R →+* Qbar)

theorem hom_purity_seat :
    ((Y.realize b).twist (-d)).Hom (j.realizeRel b)
      (h.purity c (arch b) ℚ).overQ (seat b) :=
  (Rzn.calibrated b).hom_twist_source (.of Y) (.pair j) d _ (@fun A _ _ _ _ _ _ g =>
    ⟨(h.purity_linear c (arch b) A A).map,
      h.coeff_purity c (arch b) (algebraMap ℚ A).toAddMonoidHom, g.purity h c⟩)

theorem hom_gysin_seat :
    ((Y.realize b).twist (-d)).Hom (X.realize b)
      (h.gysin (arch b) ℚ).overQ (seat b) :=
  (Rzn.calibrated b).hom_twist_source (.of Y) (.of X) d _ (@fun A _ _ _ _ _ _ g =>
    ⟨(h.gysin_linear (arch b) A A).map,
      h.coeff_gysin (arch b) (algebraMap ℚ A).toAddMonoidHom, g.gysin h⟩)

theorem hom_residue_seat :
    (U.realize b).Hom ((Y.realize b).twist (-d))
      (h.residue c (arch b) ℚ).overQ (seat b) :=
  (Rzn.calibrated b).hom_twist_target (.of U) (.of Y) d _ (@fun A _ _ _ _ _ _ g =>
    ⟨(h.residue_linear c (arch b) A A).map,
      h.coeff_residue c (arch b) (algebraMap ℚ A).toAddMonoidHom, g.residue h c⟩)

theorem hom_purity_seat_slice (m n : ℤ) (e : m + 2*d = n) :
    ((Y.realizeN b m).twist (-d)).Hom (j.realizeRelN b n)
      ((h.purity c (arch b) ℚ).sliceMapQ m n e) (seat b) := by
  apply (j.hom_rel_sliceIn b n).cancel_inj (DG.sliceIn_injective ..)
  exact (h.hom_purity_seat c b).comp ((Y.hom_sliceIn b m).twist (-d))

theorem hom_gysin_seat_slice (m n : ℤ) (e : m + 2*d = n) :
    ((Y.realizeN b m).twist (-d)).Hom (X.realizeN b n)
      ((h.gysin (arch b) ℚ).sliceMapQ m n e) (seat b) := by
  apply (X.hom_sliceIn b n).cancel_inj (DG.sliceIn_injective ..)
  exact (h.hom_gysin_seat b).comp ((Y.hom_sliceIn b m).twist (-d))

theorem hom_residue_seat_slice (m n : ℤ) (e : m + (1 - 2*d) = n) :
    (U.realizeN b m).Hom ((Y.realizeN b n).twist (-d))
      ((h.residue c (arch b) ℚ).sliceMapQ m n e) (seat b) := by
  apply ((Y.hom_sliceIn b n).twist (-d)).cancel_inj (DG.sliceIn_injective ..)
  exact (h.hom_residue_seat c b).comp (U.hom_sliceIn b m)

end ClosedCodim

section

variable (X : QP R) {d : ℕ} (p : X.Proj) (h : X.Dim d) (b : R →+* Qbar)
include h

theorem pair_pd_seat :
    (X.realize b).Pair (X.realize b) (Rzn.tate (-d))
      (X.pd p (arch b) ℚ) (seat b) :=
  (Rzn.calibrated b).pair_tate (.of X) (.of X) d _ (@fun A _ _ _ _ _ _ g =>
    ⟨X.pd p (arch b) A, X.pd_coeff p (arch b) (algebraMap ℚ A), g.pd p h⟩)

theorem pair_pd_seat_slice (m n : ℤ) :
    (X.realizeN b m).Pair (X.realizeN b n) (Rzn.tate (-d))
      (slicePair (X.pd p (arch b) ℚ) m n) (seat b) :=
  (X.pair_pd_seat p h b).compl₁₂ (X.hom_sliceIn b m) (X.hom_sliceIn b n)

theorem hom_trace_seat :
    (X.realize b).Hom (Rzn.tate (-d))
      (X.trace p (arch b) ℚ) (seat b) := by
  have a := (X.pair_pd_seat p h b).apply (X.hom_unit_seat b)
  rw [LinearMap.toSpanSingleton_apply, one_smul] at a
  have e : X.pd p (arch b) ℚ (bOne _ _) = X.trace p (arch b) ℚ :=
    LinearMap.ext fun x => by rw [pd_eq, bOne_bCup]
  rwa [e] at a

theorem hom_trace_seat_slice (m : ℤ) :
    (X.realizeN b m).Hom (Rzn.tate (-d))
      (X.trace p (arch b) ℚ ∘ₗ (X.B (arch b) ℚ).sliceIn ℚ m) (seat b) :=
  (X.hom_trace_seat p h b).comp (X.hom_sliceIn b m)

end

variable (b : R →+* Qbar)

theorem hom_gm_winding_seat :
    (Rzn.tate (-1)).Hom ((gm R).realize b)
      (LinearMap.toSpanSingleton ℚ _ ((gmMark (arch b)).winding ℚ)) (seat b) :=
  (Rzn.calibrated b).hom_from_tate (.of (gm R)) 1 _ (by
    intro A I _ _ l z m g
    change ∀ᶠ i in l, z.abs (gm R) i (bCoeff _ _ _) = _ • bCoeff _ _ _
    simpa only [CircleMark.bCoeff_winding, pow_one] using g.mark)

theorem hom_gm_winding_seat_slice :
    (Rzn.tate (-1)).Hom ((gm R).realizeN b 1)
      (LinearMap.toSpanSingleton ℚ _ ⟨_, (gmMark (arch b)).deg_winding⟩) (seat b) := by
  apply ((gm R).hom_sliceIn b 1).cancel_inj (DG.sliceIn_injective ..)
  exact hom_gm_winding_seat b

end QP

namespace SNC

variable (K : SNC R) [LinearOrder K.D.I]
variable {d : ℕ} (h : K.X.Dim d) (b : R →+* Qbar)
include h

theorem pair_pd_seat :
    (K.cache.realize b).Pair (K.U.realize b) (Rzn.tate (-d))
      (K.pd (arch b) ℚ) (seat b) :=
  (Rzn.calibrated b).pair_tate K.cache (.of K.U) d _ (@fun A _ _ _ _ _ _ g =>
    ⟨K.pd (arch b) A, K.pd_coeff (arch b) (algebraMap ℚ A), g.cachePD K h⟩)

theorem pair_pd_seat_slice (m n : ℤ) :
    (K.cache.realizeN b m).Pair (K.U.realizeN b n) (Rzn.tate (-d))
      (slicePair (K.pd (arch b) ℚ) m n) (seat b) :=
  (K.pair_pd_seat h b).compl₁₂ (K.cache.hom_sliceIn b m) (K.U.hom_sliceIn b n)

end SNC
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate
