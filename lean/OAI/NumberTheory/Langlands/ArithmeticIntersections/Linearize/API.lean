module

public import OAI.NumberTheory.Langlands.LMS.LMSHeightDefs
public import OAI.NumberTheory.Langlands.LMS.Section
public import OAI.NumberTheory.Langlands.LMSRegular
public import OAI.NumberTheory.Langlands.LMSPull
public import OAI.NumberTheory.Langlands.BTLamp
public import OAI.NumberTheory.Langlands.QLinear.QLinear
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Full
public import OAI.NumberTheory.Langlands.ArithGeneric
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.LocalSystem
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.LatWindow
public import OAI.NumberTheory.Langlands.Degree.LovaszDefs

/-!
# Linearization of metric systems: interface

Used to supply SP 5.29 in Paper 1.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Linearize

open Arith LMS

section
variable [LMS.CompletionTheory.{0}] {C : Ac.{0}} [Tensor C] [Rows C] {ι : Type}
  {G : LMS C} {n : ι → ℝ} {L : ι → LMS C} {R : ∀ i, G.Solar (L i)}

/-- Realization, dominating the given degree on **all** points.

Specialization compatibility given on finite-degree lamps; this extends by
density and flag operations.
-/
structure Forecast (H : Height G n L R) (E : Arith) [Full E] where
  F : RowFun C E.B
  v : ι → E.Place
  weight (i) : (v i).weight = n i
  coprime : Pairwise (fun i j => (v i).Coprime (v j))
  generic : G.Embedding (E.generic.pull F)
  loc (i) : (L i).Embedding ((v i).system.pull F)
  deg (A) : (F.row A).bdl.deg = A.dim * H.top A
  lower {A} (x : G A) :
    ↑A.dim * H.d x ≤ (F.row A).bdl.degree.lovasz ((F.row A).toScore (generic x))
  lamp_dense {A} {x : G A} (hx : IsLamp x) :
    x ∈ closure {u : G A | IsLamp u ∧ H.d u ≠ ⊥}
  calibration {A} {x : G A} (hx : IsLamp x) (hx' : H.d x ≠ ⊥) :
    ∃ p : (F.row A).bdl.Cut,
      (F.row A).toScore (generic x) = Score2.ind p ∧
      (F.row A).bdl.Rational p ∧
      ∀ (i) (t : ℝ), 0 ≤ t →
        loc i (R i (dilate t x)) =
          ((v i).grow 0 t (F.row A).bdl ((v i).spRat 0 t _ p)).pt

def Forecast.Profit {H : Height G n L R} {E : Arith} [Full E]
    (f : Forecast H E) (k : G.Section) : Prop :=
  ∀ (A) (t), (f.F.row A).bdl.degree.profit t ≤ A.dim * gap (k A) (shift 0 t)

end

class LinearizeAPI : Prop where
  positive [LMS.CompletionTheory.{0}]
    {C : Ac.{0}} [Tensor C] [Rows C] [Rows.Regular C] [QLinear C]
    {ι : Type} [Finite ι] {G : LMS C} [G.Cone] [G.Pure]
    {n : ι → ℝ} {L : ι → LMS C} {R : ∀ i, G.Solar (L i)}
    (hn : ∀ i, 0 < n i)
    (H : Height G n L R) (hex : H.Exact) (hreg : H.Regular)
    (hdense : ∀ A, Dense {x : G A | H.d x ≠ ⊥})
    (k : G.Section) (hbound : ∀ A, IsScalarBound 0 (k A))
    (hdom : ∀ {A} (x : G A), H.d x ≤ ↑(pairing x (k A)))
    (htop : ∀ A, H.top A = rk (k A)) :
    ∃ E : Arith, ∃ _ : Full E, Trimmed E ∧ ∃ f : Forecast H E, f.Profit k
  neutral [LMS.CompletionTheory.{0}]
    {C : Ac.{0}} [Tensor C] [Rows C] [Rows.Regular C] [QLinear C]
    {ι : Type} [Finite ι] {G : LMS C} [G.Cone] [G.Pure]
    {n : ι → ℝ} {L : ι → LMS C} {R : ∀ i, G.Solar (L i)}
    (hn : ∀ i, 0 < n i)
    (H : Height G n L R) (hex : H.Exact) (hreg : H.Regular)
    (hdense : ∀ A, Dense {x : G A | H.d x ≠ ⊥})
    (hz : H.Neutral) :
    ∃ E : Arith, ∃ _ : Full E, Trimmed E ∧
      ∃ f : Forecast H E, ∀ X : C, Bundle.Neutral (R := E) (f.F X)

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Linearize
