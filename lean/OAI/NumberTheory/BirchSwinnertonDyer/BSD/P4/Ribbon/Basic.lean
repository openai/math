module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Ribbon.Arrow
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Ribbon.Route
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Manifest

/-!
# Basic star moves

Availability with specified fee:

* `Restrict.link`, `Restrict.fits` (fee 1)
* `Reset.link`, `Reset.fits` (fee shift by resetFee)
* `Switch.link`, `Switch.fits` (fee `X.switchFee Y`)
* `primary_link`, `primary_fits` (`CanSwitch`)
* `scalar_link`, `scalar_fits` (change of root for scalars)

Use generic `Link` API (`Arrow` file): these moves all have name
`res C X Y`. Also vanishing for empty masks (`isZero_of_dead`).
-/

public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits
namespace BSD.P4.Ribbon

variable {C : Context} {X Y : Ribbon} {v : Place ℚ}

lemma isZero_of_dead (h : X.Valid C) (e : ¬ X.star.mask.Nonempty) :
    IsZero (X.wide C) := by
  rw [IsZero.iff_id_eq_zero]
  apply (Writes.id h).detect (Writes.zero h h le_rfl)
  intro _ t g p
  obtain ⟨z,hz,-⟩ := X.star.positive_iff.mp p
  exact (e ⟨z,hz⟩).elim


private lemma switch_impl (h : Switch X Y) (hx : X.Valid C) (hy : Y.Valid C) :
    Link C X Y ∧ (res C X Y).Fits (X.switchFee Y) := by
  exact h.basic_manifest hx hy

private lemma reset_impl (h : Reset X Y v) (hx : X.Valid C) (hy : Y.Valid C) :
    Link C X Y ∧ (res C X Y).Fits (X.resetShift Y v) := by
  exact h.manifest hx hy

lemma Switch.link (h : Switch X Y) (hx : X.Valid C) (hy : Y.Valid C) :
    Link C X Y :=
  (switch_impl h hx hy).1

lemma Switch.fits (h : Switch X Y) (hx : X.Valid C) (hy : Y.Valid C) :
    (res C X Y).Fits (X.switchFee Y) :=
  (switch_impl h hx hy).2

lemma Switch.fits_same (h : Switch X Y) (hx : X.Valid C) (hy : Y.Valid C)
    (e : X.star.root = Y.star.root) :
    (res C X Y).Fits 1 := by
  simpa only [switchFee_same e] using h.fits hx hy

lemma Restrict.link (h : Restrict X Y) (hx : X.Valid C) (hy : Y.Valid C) :
    Link C X Y :=
  h.switch.link hx hy

lemma Restrict.fits (h : Restrict X Y) (hx : X.Valid C) (hy : Y.Valid C) :
    (res C X Y).Fits 1 :=
  h.switch.fits_same hx hy h.root

lemma Reset.link (h : Reset X Y v) (hx : X.Valid C) (hy : Y.Valid C) :
    Link C X Y := (reset_impl h hx hy).1

lemma Reset.fits (h : Reset X Y v) (hx : X.Valid C) (hy : Y.Valid C) :
    (res C X Y).Fits (X.resetShift Y v) :=
  (reset_impl h hx hy).2

lemma Reset.isIso (h : Reset X Y v) (hx : X.Valid C) (hy : Y.Valid C) :
    IsIso (res C X Y) :=
  (h.link hx hy).isIso (h.symm.link hy hx)

lemma scalar_link (hx : X.Valid C) (hy : Y.Valid C)
    (le : X.star ≤ Y.star) (base : X.base ≤ Y.base) :
    Link C (X.tag 1) (Y.tag 1) :=
  (Switch.scalar le base).link (hx.tag _) (hy.tag _)

lemma scalar_fits (hx : X.Valid C) (hy : Y.Valid C)
    (le : X.star ≤ Y.star) (base : X.base ≤ Y.base) :
    (res C (X.tag 1) (Y.tag 1)).Fits (X.star.shiftFee Y.star) := by
  simpa only [switchFee_scalar] using (Switch.scalar le base).fits (hx.tag _) (hy.tag _)

lemma switch_link (hx : X.Valid C) (hy : Y.Valid C)
    (le : X.star ≤ Y.star) (base : X.base ≤ Y.base) {x y}
    (sw : X.star.Switch Y.star x y) :
    Link C (X.tag x) (Y.tag y) :=
  (Switch.tag le base sw).link (hx.tag _) (hy.tag _)

lemma switch_fits (hx : X.Valid C) (hy : Y.Valid C)
    (le : X.star ≤ Y.star) (base : X.base ≤ Y.base) {x y}
    (sw : X.star.Switch Y.star x y) :
    (res C (X.tag x) (Y.tag y)).Fits (X.star.switchFee Y.star x) :=
  (Switch.tag le base sw).fits (hx.tag _) (hy.tag _)

lemma primary_link (hx : X.Valid C) (hy : Y.Valid C)
    (le : X.star ≤ Y.star) (base : X.base ≤ Y.base)
    {a b} (c : X.star.CanSwitch Y.star a b) (A) :
    Link C (X.prim A a) (Y.prim A b) :=
  (Switch.primary le base c A).link (hx.tag _) (hy.tag _)

lemma primary_fits (hx : X.Valid C) (hy : Y.Valid C)
    (le : X.star ≤ Y.star) (base : X.base ≤ Y.base)
    {a b} (c : X.star.CanSwitch Y.star a b) (A) :
    (res C (X.prim A a) (Y.prim A b)).Fits (X.star.primaryFee Y.star A) :=
  (Switch.primary le base c A).fits (hx.tag _) (hy.tag _)

lemma rise_link (hx : X.Valid C) {x y} (r : Wrd.Rise x y) :
    Link C (X.tag x) (X.tag y) :=
  (Switch.rise X r).link (hx.tag _) (hx.tag _)

lemma rise_fits (hx : X.Valid C) {x y} (r : Wrd.Rise x y) :
    (res C (X.tag x) (X.tag y)).Fits 1 :=
  (Switch.rise X r).fits_same (hx.tag _) (hx.tag _) rfl

lemma primary_le_link (hx : X.Valid C) {a b} (le : a ≤ b) (A) :
    Link C (X.prim A a) (X.prim A b) :=
  (Switch.primary_le X le A).link (hx.tag _) (hx.tag _)

lemma primary_le_fits (hx : X.Valid C) {a b} (le : a ≤ b) (A) :
    (res C (X.prim A a) (X.prim A b)).Fits 1 :=
  (Switch.primary_le X le A).fits_same (hx.tag _) (hx.tag _) rfl

end BSD.P4.Ribbon

end OAI.NumberTheory.BirchSwinnertonDyer
