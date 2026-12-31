module

import OAI.NumberTheory.Langlands.LFieldGroup
public import OAI.NumberTheory.Langlands.BlochKato.TP.Line
public import OAI.NumberTheory.Langlands.MotionArtin
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.Drop
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Torsion
public import OAI.NumberTheory.Langlands.Base.Prime
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Tape.Label.InterpolationLabel
public import OAI.NumberTheory.Langlands.Profile.Thin

/-!
# Knob: canonical pin at a finite tape stage

The definition via local shadows makes no auxiliary choices.
`KnobAPI` will guarantee well-posedness.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP

open ArithmeticIntersections Arith Filter
open scoped Ac

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K]

def Pin.Fits (q : LieQuotient K) (p : Pin) : Prop :=
  ∃ F : GField, LieQuotient.artin K F ≤ q ∧ p.Through F

variable {B : Base}

/-- Budget certificate for the image of one cut modulo another.
(Used for rational cuts.) -/
def PinShade (p : Pin) (T : B.R.Bundle) (X Y : T.Cut) : Prop :=
  let A := Bundle.of (T.sat X).obj
  let S := T.drop Y
  A.Budget S (A.map S ((T.sat X).incl ≫ₐ T.dropProj Y)) (-pinLine B p)


variable {r : ℝ} {t : Tape B.P r} (q : LieQuotient K) (l : t.Label q.G) (w : ℝ)

/-- Testing condition for containment in a pin cut. -/
def PinDark (p : Pin) (X : (t.T w).Cut) : Prop :=
  ∀ a : ℝ, 0 < a → a < 1 →
    ∀ᶠ f in Profile.thin q.G, (t.T w).Rational (l.kernel w f) →
      PinShade (a • p) (t.T w) X (l.kernel w f)

/-- Stage pin. Intended scope: valid tape at this Lie level,
nonnegative width, nonnegative pin fitting the level. -/
def kPin (p : Pin) : (t.T w).Cut :=
  open Classical in
  if h : ∃ x, IsGreatest {X | (t.T w).Clear X ∧ PinDark q l w p X} x then h.choose else ⊥


lemma artin_le_iff (F : GField) :
    LieQuotient.artin K F ≤ q ↔ ∀ x ∈ q.kernel, GalCompact.gal K x ∈ F.U := by
  rw [LieQuotient.le_iff,LieQuotient.kernel_artin]
  exact forall_congr' fun _ => imp_congr_right fun _ => F.proj_eq_one

lemma artin_bot_le : LieQuotient.artin K ⊥ ≤ q := by
  rw [artin_le_iff,GField.toLField_bot,LField.U_bot]
  exact fun _ _ => trivial

lemma artin_sup_le {F E : GField} (hF : LieQuotient.artin K F ≤ q)
    (hE : LieQuotient.artin K E ≤ q) : LieQuotient.artin K (F ⊔ E) ≤ q := by
  rw [artin_le_iff] at hF hE ⊢
  rw [GField.toLField_sup,LField.U_sup]
  exact fun x h => ⟨hF x h, hE x h⟩

namespace Pin

lemma fits_zero : Fits q 0 := ⟨⊥,artin_bot_le q,through_zero⟩

namespace Fits

variable {p e : Pin} {q}

lemma mono {q' : LieQuotient K} (h : p.Fits q) (le : q ≤ q') : p.Fits q' := by
  obtain ⟨F,a,b⟩ := h; exact ⟨F,a.trans le,b⟩


lemma pair (h : p.Fits q) (k : e.Fits q) :
    ∃ F : GField, LieQuotient.artin K F ≤ q ∧ p.Through F ∧ e.Through F := by
  obtain ⟨F,a,b⟩ := h; obtain ⟨E,c,d⟩ := k
  exact ⟨_,artin_sup_le q a c,b.mono (GField.toLField_le.mpr le_sup_left),
    d.mono (GField.toLField_le.mpr le_sup_right)⟩

lemma add (h : p.Fits q) (k : e.Fits q) : Fits q (p + e) := by
  obtain ⟨F,a,b,c⟩ := h.pair k; exact ⟨F,a,b.add c⟩

lemma sub (h : p.Fits q) (k : e.Fits q) : Fits q (p - e) := by
  obtain ⟨F,a,b,c⟩ := h.pair k; exact ⟨F,a,b.sub c⟩

lemma sup (h : p.Fits q) (k : e.Fits q) : Fits q (p ⊔ e) := by
  obtain ⟨F,a,b,c⟩ := h.pair k; exact ⟨F,a,b.sup c⟩

lemma inf (h : p.Fits q) (k : e.Fits q) : Fits q (p ⊓ e) := by
  obtain ⟨F,a,b,c⟩ := h.pair k; exact ⟨F,a,b.inf c⟩

lemma neg (h : p.Fits q) : Fits q (-p) := by
  obtain ⟨F,a,b⟩ := h; exact ⟨F,a,b.neg⟩

lemma smul (h : p.Fits q) (c : ℝ) : Fits q (c • p) := by
  obtain ⟨F,a,b⟩ := h; exact ⟨F,a,b.smul _⟩

end Fits
end Pin
end OAI.NumberTheory.Langlands.BlochKato.TP
