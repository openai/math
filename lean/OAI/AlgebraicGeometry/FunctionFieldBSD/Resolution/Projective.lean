module
public import OAI.AlgebraicGeometry.FunctionFieldBSD.Resolution.Spec
public import OAI.AlgebraicGeometry.FunctionFieldBSD.CoherentSheaves.FlatMono
public import Mathlib.RingTheory.RegularLocalRing.Defs
import OAI.NumberTheory.Transcendence.Geo.Smooth.DimensionSmooth

/-!
# Resolution of projective varieties with control on smooth locus
-/

open _root_.AlgebraicGeometry CategoryTheory Limits

variable {k : Type} [Field k] {X Y Z : Scheme.{0}}

namespace AlgebraicGeometry.Scheme.Hom

/-- Isomorphism on an open is preserved on pairing with any scheme
landing therein. -/
public lemma lift_restrict_iso (f : Y ⟶ Z) (U : Z.Opens) (hf : IsIso (f ∣_ U))
    (j : X ⟶ Z) (h : ∀ x, j x ∈ U) :
    ∃ i : X ⟶ Y, IsPullback i (𝟙 X) f j := by
  have hsub : Set.range j ⊆ Set.range U.ι := Set.range_subset_iff.mpr fun x => ⟨⟨_, h x⟩, rfl⟩
  let j' := IsOpenImmersion.lift U.ι j hsub
  have e : j' ≫ U.ι = j := IsOpenImmersion.lift_fac ..
  have sq : IsPullback (j' ≫ inv (f ∣_ U)) (𝟙 X) (f ∣_ U) j' := .of_vert_isIso (by simp)
  rw [← e]
  exact ⟨_, sq.paste_horiz (isPullback_morphismRestrict f U).flip⟩

end AlgebraicGeometry.Scheme.Hom

namespace OAI.AlgebraicGeometry.FunctionFieldBSD.Resolution

variable [Available] [PerfectField k] (pos : 0 < ringChar k)
include pos

public lemma projective [IsIntegral X] (s : X ⟶ Sp k) [IsProjective s] :
    ∃ (Y : Scheme.{0}) (f : Y ⟶ X), IsIntegral Y ∧ IsProjective f ∧
      Smooth (f ≫ s) ∧ IsDominant f ∧ ∃ U : X.Opens,
        (U : Set X).Nonempty ∧ (∀ x, IsRegularLocalRing (X.Os x) → x ∈ U) ∧
          IsIso (f ∣_ U) := by
  have := IsProjective.isProper s
  have : LocallyOfFinitePresentation s := by infer_instance
  have ne : (s.smoothLocus : Set X).Nonempty :=
    ⟨_, s.genericPoint_mem_smoothLocus_of_perfectField⟩
  have sm : Smooth (s.smoothLocus.ι ≫ s) := by
    rw [← Scheme.Hom.smoothLocus_eq_top_iff, ← Scheme.Hom.preimage_smoothLocus_eq]
    simp
  obtain ⟨Y, f, hi, hp, hs, iso, dom⟩ := Available.resolve pos s s.smoothLocus ne sm
  refine ⟨Y, f, hi, hp, hs, dom, s.smoothLocus, ne, fun x r => ?_, iso⟩
  have : s.SmoothAt x := Scheme.Hom.smoothAt_iff_regular.mpr r
  exact this.formal

/-- Resolve a projective integral variety preserving any regular flat mono. -/
public lemma preserving [IsIntegral Z] (s : Z ⟶ Sp k) [IsProjective s]
    (j : X ⟶ Z) [Flat j] [Mono j] (reg : ∀ x, IsRegularLocalRing (X.Os x)) :
    ∃ (Y : Scheme.{0}) (f : Y ⟶ Z) (i : X ⟶ Y), IsIntegral Y ∧ IsProjective f ∧
      Smooth (f ≫ s) ∧ IsPullback i (𝟙 X) f j := by
  obtain ⟨Y, f, hi, hp, hs, _, U, _, h, iso⟩ := projective pos s
  obtain ⟨i, sq⟩ := f.lift_restrict_iso U iso j fun x => h _ (by
    have := j.isIso_stalkMap_of_flat_mono x
    exact IsRegularLocalRing.of_ringEquiv (R := X.Os x)
      (asIso (j.stalkMap x)).symm.commRingCatIsoToRingEquiv)
  exact ⟨Y, f, i, hi, hp, hs, sq⟩

end OAI.AlgebraicGeometry.FunctionFieldBSD.Resolution
