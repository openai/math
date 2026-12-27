module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Probe.RAb.Part.StarPart
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Probe.RAb.Sections

/-!
# Exactness of transfer
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits Filter
open scoped ENNReal NNReal

namespace BSD.Probe.RAb

open Up

universe u
variable {P : Probe.{u}} {F : Ultrafilter ℕ} {w : ℕ → ℝ≥0}
  {X Y Z : ℕ → P.RAb}

theorem exact_star {f : ∀ n, X n ⟶ Y n} {g : ∀ n, Y n ⟶ Z n}
    (h : ∀ᶠ n in F, Part.image ⊤ (f n) = Part.preimage ⊥ (g n)) :
    Part.image ⊤ (starMap F w f) = Part.preimage ⊥ (starMap F w g) := by
  have e := Part.star_congr (w := w) h
  rw [Part.star_image,Part.star_preimage,Part.star_top,Part.star_bot] at e
  exact e

def starComplex (F : Ultrafilter ℕ) (w : ℕ → ℝ≥0)
    (S : ℕ → ShortComplex P.RAb) :
    ShortComplex (P.upScale F w).RAb :=
  ShortComplex.mk (starMap F w (fun n => (S n).f)) (starMap F w (fun n => (S n).g))
    (by simp [←starMap_comp])

theorem starComplex_exact {S : ℕ → ShortComplex P.RAb} (h : ∀ᶠ n in F, (S n).Exact) :
    (starComplex F w S).Exact :=
  (exact_iff_part _).mpr (exact_star (h.mono fun _ hn => (exact_iff_part _).mp hn))


theorem mono_iff_preimage_bot {X Y : P.RAb} (f : X ⟶ Y) :
    Mono f ↔ Part.preimage ⊥ f = ⊥ := by
  constructor
  · intro
    simpa using Part.preimage_image_of_mono ⊥ f
  · intro e
    rw [mono_iff]
    intro U x y h
    suffices Part.preimage ⊥ f (x-y) from sub_eq_zero.mp ((e ▸ this) : (⊥ : X.Part) (x-y))
    simp [h]

theorem epi_iff_image_top {X Y : P.RAb} (f : X ⟶ Y) :
    Epi f ↔ Part.image ⊤ f = ⊤ := by
  rw [epi_iff, ←top_le_iff, Part.le_iff]
  simp [Part.image_apply]

theorem mono_starMap {f : ∀ n, X n ⟶ Y n} (h : ∀ᶠ n in F, Mono (f n)) :
    Mono (starMap F w f) := by
  simp only [mono_iff_preimage_bot] at h ⊢
  simpa only [Part.star_preimage,Part.star_bot] using Part.star_congr (w := w) h

theorem epi_starMap {f : ∀ n, X n ⟶ Y n} (h : ∀ᶠ n in F, Epi (f n)) :
    Epi (starMap F w f) := by
  simp only [epi_iff_image_top] at h ⊢
  simpa only [Part.star_image,Part.star_top] using Part.star_congr (w := w) h

theorem isIso_starMap {f : ∀ n, X n ⟶ Y n} (h : ∀ᶠ n in F, IsIso (f n)) :
    IsIso (starMap F w f) := by
  rw [isIso_iff_mono_and_epi]
  exact ⟨mono_starMap (h.mono fun _ _ => inferInstance), epi_starMap (h.mono fun _ _ => inferInstance)⟩

end BSD.Probe.RAb

end OAI.NumberTheory.BirchSwinnertonDyer
