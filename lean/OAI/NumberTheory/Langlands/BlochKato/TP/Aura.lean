module

public import OAI.NumberTheory.Langlands.BlochKato.TP.TriTransfer
import OAI.NumberTheory.Langlands.BlochKato.TP.Point.Tidy

/-!
# Submodule of a shape on a homogeneous band
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP

variable {R U : Type} [CommRing R] [AddCommGroup U] [Lattice U] [Module ℝ U]
variable {S : Type} [AddCommGroup S] [Lattice S] [Module ℝ S]

def Budget.aura (B : Budget R U) (E : Point) [Module E.R R] (I : Band) (d : U) :
    Submodule E.R R :=
  Submodule.span E.R (B.ray I d : Set R)

variable {B : Budget R U}

def Shape.aura (X : Shape B S) (E : Point) [Module E.R R] (I : Band) (d : U) (s : S) :
    Submodule E.R R :=
  Submodule.span E.R (X.cone I d s : Set R)

namespace Shape

variable (E : Point) [Module E.R R]
variable {X : Shape B S} {I : Band} {d a : U} {s t : S}

lemma flat_aura (I : Band) (d : U) (s : S) :
    (flat B S).aura E I d s = B.aura E I d := by
  rw [aura, cone, flat_family]
  rfl

variable [IsOrderedAddMonoid U] [PosSMulMono ℝ U]
variable [IsOrderedAddMonoid S] [PosSMulMono ℝ S]

lemma unary_aura (hc : B.Closed) (ha : 0 ≤ a) (I : Band) (d : U) (s : ℝ) :
    (unary B a).aura E I d s = B.aura E I (d - s⁺ • a) := by
  rw [aura, unary_cone hc ha]; rfl

lemma sharp_aura (hc : B.Closed) (hi : I.Pos) {t : ℝ} (ht : 0 < t) (d : U) :
    (sharp B).aura E I d t = ⊥ := by
  rw [aura, sharp_cone hc hi ht]
  exact (Submodule.span_eq (p := (⊥ : Submodule E.R R)))

lemma Regular.aura_zero (hx : X.Regular) (I : Band) (d : U) :
    X.aura E I d 0 = B.aura E I d := by
  rw [aura, hx.cone_nonpos le_rfl]
  rfl

lemma Regular.aura_le (hx : X.Regular) (I : Band) (d : U) (s : S) :
    X.aura E I d s ≤ B.aura E I d :=
  Submodule.span_mono (hx.family_le ..)

lemma Regular.aura_mono (hx : X.Regular) (h : a ≤ d) (hs : t ≤ s) :
    X.aura E I a s ≤ X.aura E I d t :=
  Submodule.span_mono (hx.cone_mono le_rfl h hs)

variable {E} [B.toSpectrum.Resonates E] [B.FiniteLength E]

lemma Sound.aura_add (hx : X.Sound E) (I : Band) (d : U) (s : S) :
    (X.aura E I d s).toAddSubgroup = X.cone I d s := by
  have hc : E.Compact (X.cone I d s : Set R) := hx.compact_family ..
  let L := hc.asSubmodule
  change (Submodule.span E.R (L : Set R)).toAddSubgroup = _
  rw [Submodule.span_eq]
  rfl

lemma Sound.mem_aura (hx : X.Sound E) {x : R} :
    x ∈ X.aura E I d s ↔ x ∈ X.cone I d s := by rw [← hx.aura_add]; rfl

lemma Sound.triangle_aura {X Y : Shape B ℝ} (hx : X.Sound E) (hy : Y.Sound E)
    (I : Band) (d : U) (t : ℝ) :
    (X.triangle Y).aura E I d t = tri (X.aura E I d) (Y.aura E I d) t := by
  let L := tri (X.aura E I d) (Y.aura E I d) t
  have h : L.toAddSubgroup = (X.triangle Y).cone I d t := by
    simp only [L, tri_toAddSubgroup, hx.triangle_cone hy, hx.aura_add, hy.aura_add]
  rw [aura, ← h]
  exact Submodule.span_eq (p := L)

end Shape

namespace Budget.Radial

variable [IsOrderedAddMonoid U] [PosSMulMono ℝ U]
variable {E : Point} [Module E.R R] [B.toSpectrum.Resonates E] [B.FiniteLength E]

lemma aura_add (hr : B.Radial E) (I : Band) (d : U) :
    (B.aura E I d).toAddSubgroup = B.ray I d := by
  rw [← Shape.flat_aura E I d (0 : ℝ), (Shape.flat_sound hr).aura_add]
  exact (Shape.flat_sound hr).cone_nonpos le_rfl ..

lemma mem_aura (hr : B.Radial E) {I : Band} {d : U} {x : R} :
    x ∈ B.aura E I d ↔ x ∈ B.ray I d := by rw [← hr.aura_add]; rfl

end Budget.Radial

end OAI.NumberTheory.Langlands.BlochKato.TP
