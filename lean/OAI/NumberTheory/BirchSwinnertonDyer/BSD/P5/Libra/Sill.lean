module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rect.Backdrop.Tenor
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Ribbon.Basic
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Spec
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Spec.Sand
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Libra.Span

/-!
# Widths used in Libra

Internal span pair for a scene. Integral E, asc, inc of the Wide
system. For every n beyond threshold both pages are high; moreover,
read from arch depth zero through depth 2n detects them by low pole.
For n = 2k one can spend k at ∞ and stay high (arch taper test).
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Libra
open _root_.CategoryTheory CategoryTheory P4 Rect P4.Spec BSDSpec.Libra

/-- The punctured finite prime 2. -/
abbrev dyad : Place ℚ := .finite (⟨2, Nat.prime_two⟩ : Nat.Primes)

def width (n : ℕ) : Wide.Pole (Place ℚ) :=
  Finsupp.single dyad n

@[simp] lemma deg_width (n : ℕ) : Wide.deg (width n) = n :=
  Wide.deg_single _ _

lemma width_mono : Monotone width := by
  intro m n h
  exact Finsupp.single_le_single.mpr (by exact_mod_cast h)

lemma width_nonneg (n : ℕ) : 0 ≤ width n := by
  simp [width]

@[simp] lemma width_arch (n : ℕ) : width n (.infinite ()) = 0 := by
  simp [width,dyad]

section
variable {D : Type*} [Category* D] [Preadditive D]

/-- Width condition for both prefix approximation and arch detection. -/
structure Far (X : Wide (Place ℚ) D) (n : ℕ) : Prop where
  ceil : X.ceil ≤ n / 2
  floor : -(n:ℝ) ≤ X.floor

namespace Far
variable {X : Wide (Place ℚ) D} {n : ℕ}

lemma high (h : Far X n) : X.High (width n) := by
  rw [Wide.Data.High,deg_width]
  linarith [h.ceil]

lemma half {k : ℕ} (h : Far X (2*k)) :
    X.High ((width (2*k)).update (.infinite ()) (-(k:ℝ))) := by
  rw [Wide.Data.High, Wide.deg_update, width_arch,deg_width]
  have := h.ceil
  push_cast at *
  linarith

lemma low (h : Far X n) :
    X.Low ((width n).update (.infinite ()) (-(2*(n:ℝ)))) := by
  rw [Wide.Data.Low, Wide.deg_update, width_arch, deg_width]
  linarith [h.floor]

def start (X : Wide (Place ℚ) D) := ⌈max (2*X.ceil) (-X.floor)⌉₊

lemma of_le (h : start X ≤ n) : Far X n := by
  have ⟨a,b⟩ := max_le_iff.mp (Nat.ceil_le.mp h)
  constructor <;> linarith

end Far
end

structure Sill (C : Context) extends Bead.Spec where
  scene : Scene
  here : Here C scene.face

variable {C : Context}

abbrev sill (B : Bead C) : Sill C :=
  ⟨B.toSpec, P3.Stars.Aster.single B.x, by simp [Here,P3.Stars.Aster.single]⟩

namespace Sill

variable (t : Sill C) (V : Primary)
local notation "D" => Backdrop.nominal C

abbrev wide (c) := (D).wide V t.scene c

def start := max (Far.start (t.wide V t.lo)) (Far.start (t.wide V t.hi))

variable {n : ℕ}
lemma lo_far (h : t.start V ≤ n) : Far (t.wide V t.lo) n :=
  Far.of_le (le_trans (le_max_left ..) h)

lemma hi_far (h : t.start V ≤ n) : Far (t.wide V t.hi) n :=
  Far.of_le (le_trans (le_max_right ..) h)

abbrev rise :=
  Ribbon.res C ((D).deed V t.scene t.lo) ((D).deed V t.scene t.hi)

lemma allows (a) : (t.rise V).Allows a a :=
  (Ribbon.primary_le_fits ((D).ribbon_valid t.here) t.lt.le V).refl _

@[instance_reducible]
def span : Span (board C ℝ) where
  N := t.start V
  lo {k} _ := sand C ((t.wide V t.lo).E (width k))
  hi {k} _ := sand C ((t.wide V t.hi).E (width k))
  asc h := dust C ((t.rise V).onE (t.lo_far V h).high (t.hi_far V h).high (t.allows V _))
  inc h g := dust C ((t.wide V t.hi).inc (t.hi_far V h).high (width_mono g))

lemma high_lo (h : (t.span V).N ≤ n) : (t.wide V t.lo).High (width n) :=
  (t.lo_far V h).high

lemma high_hi (h : (t.span V).N ≤ n) : (t.wide V t.hi).High (width n) :=
  (t.hi_far V h).high

end Sill
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Libra
