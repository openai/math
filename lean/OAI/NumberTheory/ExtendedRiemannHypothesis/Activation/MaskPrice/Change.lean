module

public import OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.MaskPrice.Defs
public import OAI.NumberTheory.ExtendedRiemannHypothesis.Pressure.Bose.Law
import OAI.NumberTheory.ExtendedRiemannHypothesis.Pressure.Bose.Coeff

/-!
# Changing ring or labels in a masked system
-/

public section

open OAI.NumberTheory.Transcendence.Tensor

namespace OAI.NumberTheory.ExtendedRiemannHypothesis

variable {R S L L' X α : Type} [CommRing R] [CommRing S]

namespace Mask

variable (M : Mask) (j : M.Y → X) (z : Signal R L X)

lemma map_tapSig (φ : R →+* S) (i : M.Tap) :
    Signal.map φ (M.tapSig j z i) = M.tapSig j (Signal.map φ z) i := by
  cases i <;> simp [tapSig]

lemma comap_tapSig (f : L' → L) (i : M.Tap) :
    Signal.comap f (M.tapSig j z i) = M.tapSig j (Signal.comap f z) i := by
  cases i <;> simp [tapSig]

end Mask

variable [Finite α]

namespace Bose

variable (T : Bose R L X) (M : α → Mask) (z : α → Signal R L X)

lemma map_masks (φ : R →+* S) :
    (T.masks M z).map φ = (T.map φ).masks M (fun i => Signal.map φ (z i)) := by
  dsimp [map, masks, addTaps, addRows]
  congr 1
  funext i
  cases i <;> simp [Mask.map_tapSig, Signal.map_rename]

lemma comap_masks (f : L' → L) :
    (T.masks M z).comap f = (T.comap f).masks M (fun i => Signal.comap f (z i)) := by
  dsimp [comap, masks, addTaps, addRows]
  congr 1
  funext i
  cases i <;> simp [Mask.comap_tapSig, Signal.comap_rename]

end Bose

namespace View

variable (V : View Plane L) (M : α → Mask) (x : α → L → R)

lemma map_maskBose (φ : R →+* S) :
    (V.maskBose M x).map φ = V.maskBose M (fun i => φ ∘ x i) := by
  have : (Bose.empty R V).map φ = Bose.empty S V := by
    dsimp [Bose.empty, Bose.map]
    congr 1
    exact Subsingleton.elim _ _
  simp [maskBose, Bose.map_masks, this]

lemma comap_maskBose (f : L' → L) :
    (V.maskBose M x).comap f = (V.comap f).maskBose M (fun i => x i ∘ f) := by
  have : (Bose.empty R V).comap f = Bose.empty R (V.comap f) := by
    dsimp [Bose.empty, Bose.comap]
    congr 1
    exact Subsingleton.elim _ _
  simp [maskBose, Bose.comap_masks, this]

end View

namespace Pricing

variable {K : Type} [Field K] [Finite L]

lemma maskPrice_eq (P : Pricing R K) (t : ℝ)
    (V : View Plane L) (M : α → Mask) (x : α → L → R) :
    P.maskPrice t V M x =
      ((V.maskBose M x).press P t - (∑ᶠ i, (M i).dummy t : ℝ)).toReal := by
  simp [maskPrice, Bose.normPress, View.maskBose]

lemma maskPrice_comap [Bose.Law] [Finite L']
    (P : Pricing R K) {t : ℝ} (ht : 0 < t)
    (V : View Plane L) (M : α → Mask) (x : α → L → R) (e : L' ≃ L) :
    P.maskPrice t (V.comap e) M (fun i => x i ∘ e) = P.maskPrice t V M x := by
  have h := (Bose.Law.at_scale P ht).press_comap (V.maskBose M x) e 1
  rw [map_one] at h
  rw [maskPrice_eq, maskPrice_eq, ← View.comap_maskBose, h]

lemma maskPrice_map (P : Pricing S K) (t : ℝ)
    (V : View Plane L) (M : α → Mask) (x : α → L → R) (φ : R →+* S) :
    P.maskPrice t V M (fun i => φ ∘ x i) = (P.comp φ).maskPrice t V M x := by
  rw [maskPrice_eq, maskPrice_eq, ← View.map_maskBose, Bose.press_map]

end Pricing

end OAI.NumberTheory.ExtendedRiemannHypothesis
