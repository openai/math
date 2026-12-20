module
public import OAI.NumberTheory.HeckeWeil.T.Compare
public import OAI.NumberTheory.Transcendence.Arith.Local.Basic

/-!
# API: cold bounding prices
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.HeckeWeil.T

open OAI.NumberTheory.Transcendence Arith
open OAI.NumberTheory.ExtendedRiemannHypothesis (View)
open scoped Classical

export OAI.NumberTheory.Transcendence.Arith.Local (integers)

/-- Residue field. -/
abbrev Residue (K : Type) [NormedField K] [IsUltrametricDist K] := Local.res K

section
variable {K : Type} [NormedField K] [IsUltrametricDist K]

/-- Reduction, extended by zero. -/
def red (x : K) : Residue K :=
  if h : ‖x‖ ≤ 1 then IsLocalRing.residue (integers K) ⟨x, h⟩ else 0

@[simp] lemma red_coe (x : integers K) :
    red (x : K) = IsLocalRing.residue (integers K) x := dite_eq_left (Local.norm_coe_le_one x)

@[simp] lemma red_zero : red (0 : K) = 0 := by simpa using red_coe (0 : integers K)

@[simp] lemma red_one : red (1 : K) = 1 := by simpa using red_coe (1 : integers K)

lemma red_eq {x y : K} (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 1) :
    red x = red y ↔ ‖x - y‖ < 1 := by
  rw [red, red, dite_eq_left hx, dite_eq_left hy]
  exact Local.residue_eq_iff_norm

/-- Exact lower-bound prices (on integral tensors reduced to residue field). -/
structure Lower (C : Tariff K) where
  price : Price Site C → ExactPrice Site (Residue K)
  price_score_le (P : Price Site C) {X : Type} [Finite X] {V : View Site X}
      (hV : V.Separates) {s} (hs : V.Score s)
      (T : X → K) (hi : ∀ x, ‖T x‖ ≤ 1) :
    (price P).score V s (red ∘ T) ≤ P.score V s T
  law : Law Site C → Law Site (Tariff.cold (Residue K))
  law_exact (L : Law Site C) : (law L).Exact
  law_avg (L : Law Site C) (f) :
    (law L).avg f = L.avg (fun P => f (price P).toPrice)
  law_vol_le (L : Law Site C) (r : ℝ) {R : Type} [Finite R]
      {g : Gen K R} (hg : g.Full) (hg' : (g.map red).Full)
      (hi : ∀ i x, ‖g.T i x‖ ≤ 1) :
    (law L).vol r (g.map red) ≤ L.vol r g

end

/-- Exact upper-bound prices on integral tensors. -/
structure Upper {K : Type} [Field K] (C : Tariff K) where
  price : Price Site C → ExactPrice Site K
  price_score_ge (P : Price Site C) {X : Type} [Finite X] {V : View Site X}
      (hV : V.Separates) {s} (hs : V.Score s)
      (T : X → K) (hi : ∀ x, C.abv (T x) ≤ 1) :
    P.score V s T ≤ (price P).score V s T
  law : Law Site C → Law Site (Tariff.cold K)
  law_exact (L : Law Site C) : (law L).Exact
  law_avg (L : Law Site C) (f) :
    (law L).avg f = L.avg (fun P => f (price P).toPrice)
  law_vol_ge (L : Law Site C) (r : ℝ) {R : Type} [Finite R]
      {g : Gen K R} (hg : g.Full) (hi : ∀ i x, C.abv (g.T i x) ≤ 1) :
    L.vol r g ≤ (law L).vol r g

/-- Lower and upper prices exist in the nonarchimedean case. -/
class ReductionAPI : Prop where
  exists_lower {K : Type} [NormedField K] [IsUltrametricDist K]
      (C : Tariff K) (h : ¬ C.arch) (hn : ∀ x, C.abv x = ‖x‖) :
    Nonempty (Lower C)
  exists_upper {K : Type} [Field K] (C : Tariff K) (h : ¬ C.arch) :
    Nonempty (Upper C)

/-- Lower (choice). -/
def lower [ReductionAPI] {K : Type} [NormedField K] [IsUltrametricDist K]
    (C : Tariff K) (h : ¬ C.arch) (hn : ∀ x, C.abv x = ‖x‖) : Lower C :=
  Classical.choice (ReductionAPI.exists_lower C h hn)

/-- Upper (choice). -/
def upper [ReductionAPI] {K : Type} [Field K] (C : Tariff K) (h : ¬ C.arch) : Upper C :=
  Classical.choice (ReductionAPI.exists_upper C h)

end OAI.NumberTheory.HeckeWeil.T
