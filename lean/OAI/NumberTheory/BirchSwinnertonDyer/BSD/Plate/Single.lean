module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Seam

/-!
# Singletons and rational base change

Convenience wrappers for the cohomology cord of a QP, and base change
from ℚ to any mesh (e.g. the algebraic mesh).
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate
open Mesh CategoryTheory

namespace Sing

variable {X Y : TopCat.{0}} (e : X ≅ Y)

theorem ribbon_inv (x) :
    bPull e.hom.hom.continuous ℚ (bPull e.inv.hom.continuous ℚ x) = x := by
  rw [← DG.Hom.comp_apply, ← bPull_comp,
    bPull_congr (e.inv.hom.continuous.comp e.hom.hom.continuous)
      continuous_id _ (fun y => e.hom_inv_id_apply y), bPull_id]
  rfl

/-- Rational cohomology contravariant action of a topological isomorphism. -/
@[instance_reducible] def ribbon : Betti Y ℚ ≃ₗ[ℚ] Betti X ℚ :=
  _root_.LinearEquiv.ofLinearMap (bPull e.hom.hom.continuous ℚ).overQ
    (bPull e.inv.hom.continuous ℚ).overQ
    (LinearMap.ext (ribbon_inv e)) (LinearMap.ext (ribbon_inv e.symm))

@[instance_reducible] def ribbonN (n : ℤ) :
    (Betti Y ℚ).slice n ≃ₗ[ℚ] (Betti X ℚ).slice n :=
  _root_.LinearEquiv.ofLinearMap ((bPull e.hom.hom.continuous ℚ).sliceQ n)
    ((bPull e.inv.hom.continuous ℚ).sliceQ n)
    (LinearMap.ext fun x => Subtype.ext (ribbon_inv e x.val))
    (LinearMap.ext fun x => Subtype.ext (ribbon_inv e.symm x.val))

theorem ribbon_apply (x) :
    ribbon e x = bPull e.hom.hom.continuous ℚ x := rfl

theorem ribbon_symm_apply (x) :
    (ribbon e).symm x = bPull e.inv.hom.continuous ℚ x := rfl

@[simp] theorem coe_ribbonN (n x) :
    (ribbonN e n x : Betti X ℚ) = ribbon e x := rfl

end Sing

open Sing

variable {R S V W : Type} [CommRing R] [CommRing S]

namespace QP

section Hodge
variable (X : QP R) (b : V → R →+* Qbar)

theorem cord_mh (v) :
    (X.cord b).MH v (X.realize (b v)).H :=
  (Dia.of X).cord_mh b v

theorem cordN_mh (n v) :
    (X.cordN b n).MH v (X.realizeN (b v) n).H :=
  (Dia.of X).cordN_mh b n v

end Hodge

variable (X : QP R) (φ : R →+* S)

abbrev seam {r s} (h : r.comp φ = s) :
    (X.bc φ).pt (arch r) ≅ X.pt (arch s) :=
  (ptTransport (congrArg arch h)).app X

variable (b : V → S →+* Qbar) (c : W → R →+* Qbar) (j : V → W)
  (h : ∀ v, (b v).comp φ = c (j v))

theorem cord_along :
    ((X.cord c).restrict (along b c φ j h)).Over ((X.bc φ).cord b)
      (fun v => ribbon (X.seam φ (h v))) :=
  (Dia.of X).cord_along φ b c j h

theorem cordN_along (n) :
    ((X.cordN c n).restrict (along b c φ j h)).Over ((X.bc φ).cordN b n)
      (fun v => ribbonN (X.seam φ (h v)) n) :=
  ((X.cordKit c).restrict (along b c φ j h)).sliceQ ((X.bc φ).cordKit b)
    (fun v => bPull (X.seam φ (h v)).hom.hom.continuous ℚ)
    (X.cord_along φ b c j h) n

end QP

variable (a : ℚ →+* R) (b : V → R →+* Qbar)

theorem toQ_label (v : V) :
    (b v).comp a = placeQ () :=
  Subsingleton.elim _ _

namespace QP

variable (X : QP ℚ)

abbrev seamQ (v : V) :
    (X.bc a).pt (arch (b v)) ≅ X.pt (arch (placeQ ())) :=
  X.seam a (toQ_label a b v)

theorem cord_toQ :
    (X.cordQ.restrict (toQ b)).Over ((X.bc a).cord b)
      (fun v => ribbon (X.seamQ a b v)) :=
  X.cord_along a b placeQ (fun _ => ()) (toQ_label a b)

theorem cordN_toQ (n) :
    ((X.cordNQ n).restrict (toQ b)).Over ((X.bc a).cordN b n)
      (fun v => ribbonN (X.seamQ a b v) n) :=
  X.cordN_along a b placeQ (fun _ => ()) (toQ_label a b) n

end QP

namespace Dia

variable (D : Dia (QP ℚ))

abbrev seamQ (v : V) :
    ((D.bc a).pt (arch (b v))).Iso (D.pt (arch (placeQ ()))) :=
  D.seam a (toQ_label a b v)

theorem cord_toQ :
    (D.cordQ.restrict (toQ b)).Over ((D.bc a).cord b)
      (fun v => (D.seamQ a b v).ribbon) :=
  D.cord_along a b placeQ (fun _ => ()) (toQ_label a b)

theorem cordN_toQ (n) :
    ((D.cordNQ n).restrict (toQ b)).Over ((D.bc a).cordN b n)
      (fun v => (D.seamQ a b v).ribbonN n) :=
  D.cordN_along a b placeQ (fun _ => ()) (toQ_label a b) n

end Dia

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate
