module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Shape
public import OAI.NumberTheory.Langlands.BlochKato.TP.Arithmetic
public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Stamp

/-!
# The envoy fee rule

A short seam with a fee on one end. The fee has an oriented lower bound
in terms of a dab height at that end.
-/

open OAI.NumberTheory.Langlands.BlochKato

variable {epochIndex : Unit} [epoch : TP.Epoch epochIndex]

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Studio

open Filter Scale
open scoped Studio.Slices

variable {I : ℕ → Type} {K : Type} [Group K] [TopologicalSpace K] [IsTopologicalGroup K]
  [CompactSpace K] [MeasurableSpace K] [BorelSpace K]

/-- A dab with a fee at its first end. -/
def Eastward (S : Finset (Place ℚ)) (x : ℕ) (E : HS I K) (f : HD I K) : Prop :=
  ∃ c r h d, E.Dab c r h ∧ HB.natScale ^ 2 * h ≤ d ∧ f = mark x (HP.stamp S d)

/-- Authorization premise, allowing either orientation of a seam. -/
def Envoy (S : Finset (Place ℚ)) (x y : ℕ) (E : HS I K) (f : HD I K) : Prop :=
  x ≠ y ∧ (Eastward S x E f ∨ Eastward S y (turn E) f)

variable {S : Finset (Place ℚ)} {x y : ℕ} {E F : HS I K} {f : HD I K}

namespace Eastward

lemma nonneg (h : Eastward S x E f) : 0 ≤ E := by
  obtain ⟨_,_,_,_,he,_⟩ := h
  exact he.nonneg

lemma short (h : Eastward S x E f) : E.Short := by
  obtain ⟨_,_,_,_,he,_⟩ := h
  exact he.short

lemma fee_nonneg (h : Eastward S x E f) : 0 ≤ f := by
  obtain ⟨_,_,_,_,he,hd,rfl⟩ := h
  rw [mark_nonneg]
  exact HP.stamp_nonneg _ ((mul_nonneg (pow_nonneg HB.natScale_nonneg _) he.thick).trans hd)

lemma fee_allShort (h : Eastward S x E f) : f.AllShort := by
  obtain ⟨_,_,_,_,_,_,rfl⟩ := h
  exact Twist.allShort_mark _ _

lemma mono (h : Eastward S x E f) (hf : 0 ≤ F) (hle : F ≤ E) : Eastward S x F f := by
  obtain ⟨_,_,_,_,he,hd,rfl⟩ := h
  exact ⟨_,_,_,_,he.mono hf hle,hd,rfl⟩

end Eastward

namespace Envoy

lemma ne (h : Envoy S x y E f) : x ≠ y := h.1

lemma nonneg (h : Envoy S x y E f) : 0 ≤ E :=
  h.2.elim Eastward.nonneg (fun h => turn_nonneg.mp h.nonneg)

lemma short (h : Envoy S x y E f) : E.Short :=
  h.2.elim Eastward.short (fun h => by simpa using h.short.turn)

lemma fee_nonneg (h : Envoy S x y E f) : 0 ≤ f :=
  h.2.elim Eastward.fee_nonneg Eastward.fee_nonneg

lemma fee_allShort (h : Envoy S x y E f) : f.AllShort :=
  h.2.elim Eastward.fee_allShort Eastward.fee_allShort

lemma mono (h : Envoy S x y E f) (hf : 0 ≤ F) (hle : F ≤ E) : Envoy S x y F f :=
  ⟨h.ne, h.2.imp (fun h => h.mono hf hle)
    (fun h => h.mono (turn_nonneg.mpr hf) (turn_mono hle))⟩

lemma turn (h : Envoy S x y E f) : Envoy S y x (turn E) f :=
  ⟨h.ne.symm, h.2.elim (fun h => .inr (by simpa using h)) .inl⟩

end Envoy

lemma HS.Dab.envoy {c : HT I} {r : ℝ} {h d : HB I} (he : E.Dab c r h) (hxy : x ≠ y)
    (hd : HB.natScale ^ 2 * h ≤ d) :
    Envoy S x y E (mark x (HP.stamp S d)) :=
  ⟨hxy, .inl ⟨_,_,_,_,he,hd,rfl⟩⟩

end OAI.NumberTheory.Langlands.BlochKato.TP.Studio
