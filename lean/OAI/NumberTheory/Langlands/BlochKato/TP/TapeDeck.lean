module

public import OAI.NumberTheory.Langlands.Base.Coherent
public import OAI.NumberTheory.Langlands.LengthRanked
public import OAI.NumberTheory.Langlands.Sb.BoxPlus
public import OAI.NumberTheory.Langlands.Profile.Rectangle
public import OAI.NumberTheory.Langlands.BlochKato.TP.Pole.Basic
public import OAI.NumberTheory.Langlands.BlochKato.TP.Drop
public import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.IsTape
public import OAI.NumberTheory.Langlands.MotionArtin

/-!
# Finite tapes at Lie quotients
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP


open ArithmeticIntersections FundamentalCurve Filter

namespace Pole

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K]
  [MeasurableSpace K] [BorelSpace K]

/-- The pin component factors through some Artin quotient beneath this
level; the anchor component through this level. -/
structure Fits (q : LieQuotient K) (p : Pole K) : Prop where
  pin : ∃ F : GField, LieQuotient.artin K F ≤ q ∧ p.1.Through F
  anchor : OnLevel q p.2

variable {p : Pole K} {q r : LieQuotient K}

lemma Fits.of_le (h : Fits q p) (hle : q ≤ r) : Fits r p where
  pin := h.pin.imp fun _ ⟨hq, hp⟩ ↦ ⟨hq.trans hle,hp⟩
  anchor := h.anchor.mono hle

end Pole


variable {B : Base} {T : Tower B}

/-- A particular tape, carrying a particular width. Multiplicity one
so ranks measure widths directly. -/
structure Deck (q : LieQuotient T.K) where
  L : ℝ
  tape : Tape B.P L
  label : tape.Label q.G
  w : ℝ
  valid : (Tower.Level.lie q).IsTape label
  mult : tape.mult = 1
  uses : tape.uses = Set.univ

namespace Deck

variable {q : LieQuotient T.K} (X : Deck q)

abbrev source : B.R.Bundle := X.tape.T X.w
abbrev space := X.source.gen

/-- Same tape, different width. -/
def resize (w : ℝ) : Deck q := {X with w}

@[simp] lemma resize_w (w : ℝ) : (X.resize w).w = w := rfl
@[simp] lemma resize_tape (w : ℝ) : (X.resize w).tape = X.tape := rfl
@[simp] lemma resize_label (w : ℝ) : (X.resize w).label = X.label := rfl

/-- Profile kernel. -/
def ker (f : Profile T.K) : X.source.Cut :=
  X.label.kernel X.w (drop q f)

open scoped Ac

variable [B.Valid]
variable (Y : Deck q)

/-- The two tape seam, as the intersection of rectangle kernel tests. -/
def J (f : Profile T.K) : Sb (X.space ⊗ₒ Y.space) :=
  ⨅ a, ⨅ b, ⨅ (_ : (drop q f).Rect a b),
    Sb.boxPlus (X.label.kernel X.w a) (Y.label.kernel Y.w b)

lemma le_J {f : Profile T.K} {e : Sb (X.space ⊗ₒ Y.space)} :
    e ≤ X.J Y f ↔ ∀ a b, (drop q f).Rect a b →
      e ≤ Sb.boxPlus (X.label.kernel X.w a) (Y.label.kernel Y.w b) := by
  simp [J, le_iInf_iff]

lemma J_le {f : Profile T.K} {a b : Profile q.G} (h : (drop q f).Rect a b) :
    X.J Y f ≤ Sb.boxPlus (X.label.kernel X.w a) (Y.label.kernel Y.w b) :=
  (X.le_J Y).mp le_rfl _ _ h

lemma J_anti_drop {f g : Profile T.K} (h : drop q f ≤ drop q g) :
    X.J Y g ≤ X.J Y f :=
  (X.le_J Y).mpr fun _ _ hR ↦ X.J_le Y (hR.mono h le_rfl le_rfl)

variable [SecondCountableTopology T.K] {f g : Profile T.K}

lemma J_anti (hf : OnLevel q f) (hg : OnLevel q g) (h : f ≤ g) : X.J Y g ≤ X.J Y f :=
  X.J_anti_drop Y ((hf.drop_le_drop hg).mpr h)

lemma le_ker_box (hf : OnLevel q f) {a b : Profile T.K}
    (ha : OnLevel q a) (hb : OnLevel q b) (h : f.Rect a b) :
    X.J Y f ≤ Sb.boxPlus (X.ker a) (Y.ker b) := by
  refine X.J_le Y (a := drop q a) (b := drop q b) ?_
  rintro x y
  obtain ⟨x, rfl⟩ := proj_surj q x
  obtain ⟨y, rfl⟩ := proj_surj q y
  rw [ha.drop_apply, hb.drop_apply, ← map_inv, ← map_mul, hf.drop_apply]
  exact @h x y

end Deck

end OAI.NumberTheory.Langlands.BlochKato.TP
