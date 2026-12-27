module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Probe.Stone.UpClass

import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Probe.StarCapacity

/-!
## Transferring subsets of classes

For possibly infinite coefficient group, a subset of the base label
classes transfers to a subset of the saturation label classes. This
preserves capacity. For bounded subsets it's exactly star, transported
along the embedding `intoUp`.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Filter

namespace BSD.Probe.Stone.Privacy
open RAb

universe u

variable {P : Probe.{u}} {B : P.Stone}
variable (q : B.Privacy) {M N : Type u} [AddCommGroup M] [AddCommGroup N]

def transfer (X : (q.W M).Part) : (q.up.W M).Part :=
  (Part.star (hyperfilter ℕ) (fun _ => 1) (fun _ => X)).preimage (q.intoUp M)

variable {S : B.Privacy} {A : Set M} {X Y : (q.W M).Part}

theorem transfer_mono (h : X ≤ Y) : q.transfer X ≤ q.transfer Y :=
  Part.preimage_mono _ (Part.star_mono fun _ => h)

theorem transfer_box (ha : A.Finite) :
    q.transfer (S.box q A) = S.up.box q.up A :=
  box_star_preimage _ _ _ _ ha

theorem transfer_group (hs : q ≤ S) (M : Type u) [AddCommGroup M] :
    q.transfer (S.group q M).part = (S.up.group q.up M).part :=
  group_star_preimage _ _ (Eventually.of_forall fun _ => hs) M

@[simp]
theorem transfer_bot : q.transfer (⊥ : (q.W M).Part) = ⊥ := by
  simpa using q.transfer_box (S := q) (A := (∅ : Set M)) Set.finite_empty

@[simp]
theorem transfer_top : q.transfer (⊤ : (q.W M).Part) = ⊤ := by
  simp [transfer]

theorem transfer_inf (X Y : (q.W M).Part) :
    q.transfer (X ⊓ Y) = q.transfer X ⊓ q.transfer Y := by
  simp only [transfer, Part.star_inf, Part.preimage_inf]

theorem transfer_sup (X Y : (q.W M).Part) :
    q.transfer (X ⊔ Y) = q.transfer X ⊔ q.transfer Y := by
  simp only [transfer, Part.star_sup, Part.preimage_sup]

theorem transfer_neg (X : (q.W M).Part) : q.transfer (-X) = -q.transfer X := by
  simp only [transfer, Part.star_neg, Part.preimage_neg]

theorem add_transfer_le (X Y : (q.W M).Part) :
    q.transfer X + q.transfer Y ≤ q.transfer (X + Y) := by
  simp only [transfer, Part.star_add]; exact Part.add_preimage_le ..

theorem transfer_preimage_push (φ : M →+ N) (X : (q.W N).Part) :
    q.transfer (X.preimage (q.push φ)) = (q.transfer X).preimage (q.up.push φ) := by
  simp only [transfer, intoUp, Part.star_preimage, ← Part.preimage_comp, intoStar_push]

theorem transfer_preimage_modulo (h : q ≤ S) (X : (S.W M).Part) :
    q.transfer (X.preimage (B.modulo h M)) =
      (S.transfer X).preimage (B.up.modulo (up_mono h) M) := by
  unfold transfer intoUp
  rw [Part.star_preimage, ← Part.preimage_comp, ← Part.preimage_comp,
      intoStar_modulo _ _ (fun _ => h)]

/-- Transfer agrees with the full star for bounded subsets. -/
theorem image_transfer (ha : A.Finite) (hx : X ≤ S.box q A) :
    (q.transfer X).image (q.intoUp M) = Part.star _ _ (fun _ => X) := by
  rw [transfer, Part.image_preimage, inf_eq_right]
  refine le_trans (Part.star_mono fun _ => hx) ?_
  rw [← box_image_intoStar _ _ _ _ ha]
  exact Part.image_mono _ le_top

theorem transfer_add (ha : A.Finite) (hx : X ≤ S.box q A) (Y : (q.W M).Part) :
    q.transfer (X + Y) = q.transfer X + q.transfer Y := by
  rw [transfer, Part.star_add, ← image_transfer q ha hx, Part.preimage_image_add]; rfl

theorem transfer_image_push (ha : A.Finite) (hx : X ≤ S.box q A) (φ : M →+ N) :
    q.transfer (X.image (q.push φ)) = (q.transfer X).image (q.up.push φ) := by
  rw [transfer, Part.star_image, ← image_transfer q ha hx,
      ← Part.image_comp, intoUp, intoStar_push, Part.image_comp,
      Part.preimage_image_of_mono]

theorem transfer_image_modulo {T : B.Privacy} (ha : A.Finite) (hx : X ≤ S.box q A)
    (ht : q ≤ T) :
    T.transfer (X.image (B.modulo ht M)) =
      (q.transfer X).image (B.up.modulo (up_mono ht) M) := by
  rw [transfer, Part.star_image, ← image_transfer q ha hx,
      ← Part.image_comp, intoUp, intoStar_modulo _ _ (fun _ => ht), Part.image_comp,
      Part.preimage_image_of_mono]

/-- Exhaust a subset by its parts lying in finite-alphabet boxes. -/
theorem iSup_inf_box (X : (q.W M).Part) :
    ⨆ A : {A : Set M // A.Finite}, X ⊓ (⊤ : B.Privacy).box q A = X := by
  refine le_antisymm (iSup_le fun _ => inf_le_left) (part_le_of_cls ?_)
  intro U x hx
  exact Part.mem_iSup ⟨_,x.range_finite⟩ ⟨hx,q.cls_box (read_top _) (fun _ => Set.mem_range_self _)⟩

theorem h_transfer (X Y : (q.W M).Part) : h (q.transfer X) (q.transfer Y) = h X Y := by
  let st (X : (q.W M).Part) := Part.star (hyperfilter ℕ) (fun _ => 1) (fun _ => X)
  have hh (Z : (q.W M).Part) : h (st Z) (st Y) = h Z Y := by
    unfold st
    rw [h_star, Up.scale_one]
    exact tendsto_const_nhds.limUnder_eq
  refine le_antisymm ((h_preimage_le ..).trans (hh X).le) ?_
  conv_lhs => rw [← iSup_inf_box q X, h_iSup]
  refine iSup_le fun A => ?_
  rw [← hh]
  unfold st
  rw [← q.image_transfer A.property inf_le_right, h_image]
  exact h_mono_left (q.transfer_mono inf_le_left) _

@[simp]
theorem transfer_le : q.transfer X ≤ q.transfer Y ↔ X ≤ Y := by
  rw [← h_eq_zero, h_transfer, h_eq_zero]

theorem transfer_injective : Function.Injective (q.transfer (M := M)) :=
  fun _ _ e => le_antisymm (q.transfer_le.mp e.le) (q.transfer_le.mp e.ge)

end BSD.Probe.Stone.Privacy

end OAI.NumberTheory.BirchSwinnertonDyer
