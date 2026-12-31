module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy.Zoom.Margin
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy.Film.Params

/-!
# Zooming a frequency plot

Three planar spectra on a ring. Half-space tightness and shared axial cuts suffice.

-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy

inductive Film.Chart
| ab
| ac
| bc
deriving DecidableEq

namespace Zoom

open Set Filter
open scoped RealInnerProductSpace
open Film

structure Plot where
  R : Type 1
  [ring : CommRing R]
  cuts : Chart → CellCuts Plane R
  v : Plane
  h : Plane
  apart (t : ℝ) : h - t • v ≠ 0
  tight (i) : Tight (cuts i)
  shared (i) (a : Bar) : (cuts i).proj (low v a) = (cuts .ab).proj (low v a)

attribute [instance] Plot.ring

namespace Plot
variable (D : Plot)

abbrev ax := D.cuts .ab
def bandCut (a b : Bar) := D.ax.proj (band D.v a b)

/-- Horizontal minus slope times vertical. -/
def tilt (t : ℝ) : Plane := D.h - t • D.v

def Above (i : Chart) (t : ℝ) : D.R → Prop := Margin (D.cuts i) (-D.tilt t) 0
def Below (i : Chart) (t : ℝ) : D.R → Prop := Margin (D.cuts i) (D.tilt t) 0

/-- No negative frequencies. -/
def Up : D.R → Prop := Margin D.ax (-D.v) 0

lemma shared_high (i : Chart) (a : Bar) :
    (D.cuts i).proj (high D.v a) = D.ax.proj (high D.v a) := by
  ext x
  have := split (D.cuts i) D.v a x
  rw [D.shared] at this
  exact add_left_cancel (this.trans (split D.ax D.v a x).symm)


lemma shared_neg (i : Chart) (a : Bar) :
    (D.cuts i).proj (low (-D.v) a) = D.ax.proj (low (-D.v) a) := by
  rw [show low (-D.v) a = high D.v (-a) by ext; rw [mem_low,mem_high,inner_neg_left,Bar.neg_val]; constructor <;> intro <;> linarith]
  apply shared_high

lemma shared_band (i : Chart) (a b : Bar) :
    (D.cuts i).proj (band D.v a b) = D.ax.proj (band D.v a b) := by
  ext x; rw [band,← CellCuts.proj_proj,D.shared_high,D.shared,CellCuts.proj_proj]

lemma same (i) (b x) : Margin (D.cuts i) D.v b x ↔ Margin D.ax D.v b x := by
  unfold Margin CellCuts.On; rw [show (D.ax) = D.cuts .ab by rfl]
  exact forall_congr' (fun c => by rw [D.shared i])

lemma same_neg (i) (b x) : Margin (D.cuts i) (-D.v) b x ↔ Margin D.ax (-D.v) b x := by
  unfold Margin CellCuts.On
  exact forall_congr' (fun c => by rw [D.shared_neg i])

end Plot

/-- A plot grading. -/
structure Track (D : Plot) where
  layer : ℕ → AddSubgroup D.R
  init (x : D.R) : x ∈ layer 0
  anti : Antitone layer
  mul {m n x y} : x ∈ layer m → y ∈ layer n → x*y ∈ layer (m+n)
  cut {m x} : x ∈ layer m → ∀ i c, (D.cuts i).proj c x ∈ layer m


variable {D : Plot}

def Track.At (T : Track D) (n : ℕ) (x : D.R) : Prop :=
  ∀ a b : Bar, 0 < (a : ℝ) → (a : ℝ) < b → D.bandCut a b x ∈ T.layer n

def Track.Hush (T : Track D) (x : D.R) := ∀ n, T.At n x

def Track.Tag (T : Track D) (l h : ℝ) (n : ℕ) (x : D.R) : Prop :=
  ∀ a b : Bar, 0 < (a : ℝ) → l < a → (a : ℝ) < b → (b : ℝ) < h →
    D.bandCut a b x ∈ T.layer n

variable {O : Type} [CommRing O] {P : Params O} {Ω : Type}

structure Exhibit (D : Plot) (P : Params O) (Ω : Type) where
  ev : (Ω → O) →+* D.R
  positive (x) : D.Up (ev x)
  scalar (c) (s : O) (x) :
    D.ax.proj c (ev (fun _ => s) * x) = ev (fun _ => s) * D.ax.proj c x
  also_high {x} : D.Above .ab 1 (ev x) ↔ D.Above .ac 1 (ev x)
  bc_left {x r} : 0 ≤ r → D.Above .bc r (ev x) → D.Below .ab r (ev x)
  bc_right {x r} : D.Below .bc r (ev x) → D.Below .ac r (ev x)
  recode {i v x} : Margin (D.cuts i) v 0 (ev x) →
    ∀ f : O → O, Margin (D.cuts i) v 0 (ev (f ∘ x))
  tag : Track D
  level : Track D
  recode_quiet {x} : level.Hush (ev x) → ∀ f : O → O, level.Hush (ev (f ∘ x))
  digits (n : ℕ) {x} : (∀ w, P.box.InBox (P.p^n) (x w)) →
    level.At (P.e*n) (ev x) → level.Hush (ev x)
  uniformizer (x) (n : ℕ) :
    ev (fun _ => P.uu) * x ∈ level.layer (n+1) ↔ x ∈ level.layer n
  prime_level : (P.p : D.R) ∈ level.layer P.e
  root {x} (n : ℕ) : x ∈ level.layer n →
    x^P.p ∈ level.layer (P.p*n+1) → x ∈ level.layer (n+1)

end Zoom

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy
