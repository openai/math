module

public import OAI.AlgebraicGeometry.FunctionFieldBSD.Gerbes.Classes
public import OAI.NumberTheory.Transcendence.Geo.ModSh.Determinant

/-! # Twists and neutral factors -/

@[expose] public section
noncomputable section

open CategoryTheory OAI.NumberTheory.Transcendence

namespace AlgebraicGeometry.Scheme.TC

variable {X Y : Scheme.{0}} {A B : X.TC} {g : X.Gerb}

lemma Charge.mul_neutral (ha : A.Charge g) (hb : B.Neutral) : (A * B).Charge g := by
  simpa using ha.mul hb

lemma Charge.neutral_mul (ha : A.Charge g) (hb : B.Neutral) : (B * A).Charge g := by
  rw [mul_comm]
  exact ha.mul_neutral hb

lemma Charge.pair (ha : A.Charge g) (hb : B.Charge g⁻¹) : (A * B).Neutral := by
  simpa using ha.mul hb

lemma neutral_prod {α : Type*} {s : Finset α} {A : α → X.TC}
    (h : ∀ i ∈ s, (A i).Neutral) : (∏ i ∈ s, A i).Neutral := by
  simpa using charge_prod h

/-- Class twist in additive notation, using a chosen line. -/
def tag (L : X.Line) (t : ℤ) : X.TC := ofLine (L ^ t)

@[simp] lemma neutral_tag (L : X.Line) (t) : (tag L t).Neutral := neutral_ofLine _
@[simp] lemma rank_tag (L : X.Line) (t) : (tag L t).rank = 1 := rank_ofLine _
@[simp] lemma tag_zero (L : X.Line) : tag L 0 = 1 := by simp [tag]

lemma tag_add (L : X.Line) (s t) : tag L (s+t) = tag L s * tag L t := by
  simp [tag, zpow_add]

lemma tag_sum (L : X.Line) {α : Type*} (s : Finset α) (f : α → ℤ) :
    tag L (∑ i ∈ s, f i) = ∏ i ∈ s, tag L (f i) := by
  simp [tag, ModSh.zpow_sum]

lemma tag_natCast (L : X.Line) (t : ℕ) : tag L t = ofLine (L ^ t) := by simp [tag]

lemma tcMap_tag (f : Y ⟶ X) (L : X.Line) (t) :
    f.tcMap (tag L t) = tag (f.lineMap L) t := by simp [tag]

lemma tcMap_tag_pow {f : Y ⟶ X} {L : X.Line} {M : Y.Line} {r : ℕ}
    (h : f.lineMap L = M ^ r) (t) :
    f.tcMap (tag L t) = tag M (r*t) := by
  rw [tcMap_tag, h, tag, tag, zpow_mul, zpow_natCast]

lemma Charge.tag (h : A.Charge g) (L : X.Line) (t) :
    (A * tag L t).Charge g := h.mul_neutral (neutral_tag ..)

lemma Neutral.tag (h : A.Neutral) (L : X.Line) (t) :
    (A * tag L t).Neutral := h.mul (neutral_tag ..)

end AlgebraicGeometry.Scheme.TC
