module

public import OAI.NumberTheory.Langlands.BlochKato.SW.Channel
public import OAI.NumberTheory.Langlands.BlochKato.SW.Cut
public import Mathlib.Analysis.Matrix.PosDef

/-!
# Reading panel and monitor tests

At ordinary and ray spots. A marker panel is a stack, frame and inverse
frame. Wired columns/rows have their complex operation referred to
frame coordinates (the cuts in `Monitor`).

These tests are just the compression bounds of `Cal.Reaction`, stripped
of the concavity/differentiation statements and of any dependence on
the engine and chart.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.BlochKato.SW

open Probability.Langlands

open Cal _root_.Matrix Filter
open scoped ComplexOrder Norms.Frobenius _root_.OAI.NumberTheory.Langlands.Matrix.Norms.Frobenius

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K]
  {n : ℕ} {B : Movie K n 1}

/-- Hidden coordinate, in n columns. -/
abbrev FilmIx (n : ℕ) := Reel.HidIx n 1 × Fin n
abbrev Payload (B : Movie K n 1) (k : ℕ) := FilmIx n → B.D.W k

/-- True alphabet. -/
abbrev Packet (B : Movie K n 1) (m : Type) (k : ℕ) :=
  Payload B k × (m → B.D.W k)

variable [NeZero n] {I m : Type}

abbrev Link (B : Movie K n 1) (q : Filter I) (k : I → ℕ) :=
  Circuit q (fun i => B.D.W (k i)) (pattern B).shape

abbrev Spool (B : Movie K n 1) (m : Type) :=
  Stack (pattern B).shape m

structure Panel (B : Movie K n 1) (m : Type) where
  stack : Spool B m
  F : Matrix m m ℂ
  G : Matrix m m ℂ

/-- Family of physical matrices. -/
abbrev WordMat (B : Movie K n 1) (k : I → ℕ) (r s : Type) :=
  ∀ i, Matrix r s (B.D.W (k i))

abbrev Noise (B : Movie K n 1) (k : I → ℕ) (m : Type) :=
  ∀ i, Packet B m (k i) → Packet B m (k i) → ℝ

variable {k : I → ℕ} {r s : Type}

/-- Physical test on changes in the reading. -/
def Hot (q : Filter I) (t : Noise B k m) (b : ℝ)
    (f : ∀ i, Packet B m (k i) → (r → B.D.W (k i))) : Prop :=
  ∀ a < b, ∀ᶠ i in q, ∀ x y, f i x ≠ f i y → a ≤ t i x y

/-- Physical test on moving in the column. -/
def Cold (q : Filter I) (t : Noise B k m) (b : ℝ)
    [Fintype r] (v : WordMat B k m r) : Prop :=
  ∀ a > b, ∀ᶠ i in q, ∀ x y, t i x (x.1, x.2 + v i *ᵥ y) ≤ a

variable {q : Filter I} [Fintype m]

namespace Panel

variable (P : Panel B m) (C : Link B q k) [Fintype r] [Fintype s]

def Row (T : Spool B r) (v : WordMat B k r m) (U : Matrix r m ℂ) : Prop :=
  ∃ A, C P.stack T v A ∧ A * P.F = U

def Col (T : Spool B r) (v : WordMat B k m r) (U : Matrix m r ℂ) : Prop :=
  ∃ A, C T P.stack v A ∧ P.G * A = U

variable {P C} {S : Spool B s} {T : Spool B r}

namespace Row

variable {v w : WordMat B k r m} {U V : Matrix r m ℂ}

lemma congr (h : P.Row C T v U) (e : ∀ᶠ i in q, v i = w i) (a : U = V) :
    P.Row C T w V := by
  obtain ⟨x,h,rfl⟩ := h
  exact ⟨_, C.congr h e rfl,a⟩

lemma mul {w V} (h : P.Row C T v U) (j : C T S w V) :
    P.Row C S (fun i => w i * v i) (V * U) := by
  obtain ⟨x,h,rfl⟩ := h
  exact ⟨_, C.mul j h, by rw [Matrix.mul_assoc]⟩

lemma add (h : P.Row C T v U) (j : P.Row C T w V) :
    P.Row C T (fun i => v i + w i) (U + V) := by
  obtain ⟨x,h,rfl⟩ := h
  obtain ⟨y,j,rfl⟩ := j
  exact ⟨_, C.add h j, Matrix.add_mul ..⟩

lemma sub (h : P.Row C T v U) (j : P.Row C T w V) :
    P.Row C T (fun i => v i - w i) (U - V) := by
  obtain ⟨x,h,rfl⟩ := h
  obtain ⟨y,j,rfl⟩ := j
  exact ⟨_, C.sub h j, Matrix.sub_mul ..⟩

end Row

namespace Col

variable {v w : WordMat B k m r} {U V : Matrix m r ℂ}

lemma congr (h : P.Col C T v U) (e : ∀ᶠ i in q, v i = w i) (a : U = V) :
    P.Col C T w V := by
  obtain ⟨x,h,rfl⟩ := h
  exact ⟨_, C.congr h e rfl,a⟩

lemma mul {w V} (h : P.Col C T v U) (j : C S T w V) :
    P.Col C S (fun i => v i * w i) (U * V) := by
  obtain ⟨x,h,rfl⟩ := h
  exact ⟨_, C.mul h j, by rw [Matrix.mul_assoc]⟩

lemma add (h : P.Col C T v U) (j : P.Col C T w V) :
    P.Col C T (fun i => v i + w i) (U + V) := by
  obtain ⟨x,h,rfl⟩ := h
  obtain ⟨y,j,rfl⟩ := j
  exact ⟨_, C.add h j, Matrix.mul_add ..⟩

lemma sub (h : P.Col C T v U) (j : P.Col C T w V) :
    P.Col C T (fun i => v i - w i) (U - V) := by
  obtain ⟨x,h,rfl⟩ := h
  obtain ⟨y,j,rfl⟩ := j
  exact ⟨_, C.sub h j, Matrix.mul_sub ..⟩

end Col

lemma Col.cols {v U w V} (h : P.Col C T v U) (j : P.Col C S w V) :
    P.Col C (T.sum S) (fun i => fromCols (v i) (w i)) (fromCols U V) := by
  obtain ⟨x,h,rfl⟩ := h
  obtain ⟨y,j,rfl⟩ := j
  exact ⟨_, C.cols h j, mul_fromCols ..⟩

end Panel

/-- Monitor tests for a response to noise temperatures. -/
structure Monitor [DecidableEq m] (P : Panel B m) (C : Link B q k)
    (t : Noise B k m) (R : Herm m) : Prop where
  pos : R.val.PosSemidef
  hot {r : Type} [Fintype r] {T : Spool B r} {v U b}
    (h : P.Row C T v U)
    (g : Hot q t b (fun i x => v i *ᵥ x.2)) :
      (cut U (R.val - b • 1) U).PosSemidef
  cold {r : Type} [Fintype r] {T : Spool B r} {v U b}
    (h : P.Col C T v U) (g : Cold q t b v) :
      (cut Uᴴ (b • 1 - R.val) Uᴴ).PosSemidef

end OAI.NumberTheory.Langlands.BlochKato.SW
