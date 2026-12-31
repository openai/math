module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Sharp
public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.FramePalette

/-!
# Signed-null sharp rectilinear systems

Only values at null twists are part of the structure; we expose ambient
`Paint` indexing for direct use in Frame.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Studio

open RR

variable {K : Type} [Group K] [TopologicalSpace K] [IsTopologicalGroup K] [CompactSpace K]
  [MeasurableSpace K] [BorelSpace K]

/-- An elementary test for a seam, using the pointwise full sum convention. -/
def Seam.Grip (p : Seam K) (x y : Pole K) : Prop :=
  ∃ a b : Anchor K, 0 ≤ a ∧ 0 ≤ b ∧ x = Pole.anchor a ∧ y = Pole.anchor b ∧
    ∀ z w : TimeGroup K, 0 < a z → 0 < b w →
      a z + Real.exp (-(z * w⁻¹).1.toAdd) * b w ≤ p (z * w⁻¹)

structure Signed (P : Packets K) (E : Point) where
  A : Type
  [add : AddCommGroup A]
  [module' : Module E.R A]
  W : Paint K → Submodule E.R A
  t : Weight

attribute [instance] Signed.add Signed.module'

namespace Signed

variable {P : Packets K} {E : Point} (S : Signed P E)

/-- Restriction to the domain. -/
def stage (d : {d // P.Null d}) := S.W d.1

abbrev bed := P.bed S.t.w

def weight (d : Paint K) : Weight := S.t.lift (S.bed.shift d)

theorem weight_w (d) : (S.weight d).w = S.bed.w d := rfl

theorem weight_zero : S.weight 0 = S.t := by unfold weight; rw [map_zero,Weight.lift_zero]

theorem weight_add (d e) : S.weight (d+e) = (S.weight d).lift (S.bed.shift e) := by
  unfold weight; rw [map_add,Weight.lift_lift]

def slice (d : Paint K) : Rectangular K E where
  A := S.A
  W b := S.W (d + rect b)
  t := S.weight d

theorem slice_weight (d b) : (S.slice d).weight b = S.weight (d + rect b) := by
  rw [weight_add,Bed.shift_rect]; rfl

/-- Zero slice, literally using `W` at rectangles. -/
def bare : Rectangular K E where
  A := S.A
  W b := S.W (rect b)
  t := S.t

theorem slice_zero : S.slice 0 = S.bare := by simp only [slice,bare,zero_add,weight_zero]

def J (i j : ℕ) (te : Pole K → Pole K → Prop) (d : Paint K) : Submodule E.R S.A :=
  S.W d ⊓ ⨅ x, ⨅ y, ⨅ (_ : te x y),
    (S.W (d - mark i x) ⊔ S.W (d - mark j y))

theorem le_J {i j te d} {a : Submodule E.R S.A} :
    a ≤ S.J i j te d ↔ a ≤ S.W d ∧ ∀ x y, te x y →
      a ≤ S.W (d - mark i x) ⊔ S.W (d - mark j y) := by
  simp only [J,le_inf_iff,le_iInf_iff]

theorem slice_J (d i j te b) :
    (S.slice d).J i j te b = S.J i j te (d + rect b) := by
  unfold Rectangular.J J slice
  simp only [map_sub, ← add_sub_assoc]
  rfl

structure OK (c : Catalog (Profile K) (Pole K)) : Prop where
  slice {d} : P.Null d → (S.slice d).OK c
  subtract {d} : P.Null d → ∀ {i j}, i ≠ j → ∀ {p : Seam K}, 0 ≤ p → p ∈ P.null →
    S.W (d - seam i j p) = S.J i j p.Grip d
  mono {d e} : P.Null d → P.Null e → d ≤ e → S.W d ≤ S.W e
  meet {d e k} : P.Null d → P.Null e → P.Null k → d.1 ⊓ e.1 ≤ k.1 →
    (∀ r z, min (d.2 r z) (e.2 r z) ≤ k.2 r z) → S.W d ⊓ S.W e ≤ S.W k
  through {d e} : P.Null d → P.Null e → ∀ {i j}, i ≠ j → ∀ {p : Seam K}, 0 ≤ p →
    d - seam i j p ≤ e → S.J i j p.Grip d ≤ S.W e

variable {S} {c : Catalog (Profile K) (Pole K)}

theorem OK.bare (h : S.OK c) : S.bare.OK c := by
  rw [← slice_zero]; exact h.slice P.null_zero

theorem OK.clear (h : S.OK c) : Clear E S.A := h.bare.clear

theorem OK.stone (h : S.OK c) {d} (hd : P.Null d) : E.Stone (S.W d) := by
  have h' : E.Stone (S.W (d + rect 0)) := (h.slice hd).stone _
  rwa [map_zero,add_zero] at h'

theorem OK.length (h : S.OK c) {d} (hd : P.Null d) :
    E.length (S.W d) = ENNReal.ofReal (S.weight d).vol := by
  have h' : E.length (S.W (d + rect 0)) = ENNReal.ofReal ((S.slice d).weight 0).vol :=
    (h.slice hd).length _
  rwa [slice_weight,map_zero,add_zero] at h'

end Signed

end OAI.NumberTheory.Langlands.BlochKato.TP.Studio
