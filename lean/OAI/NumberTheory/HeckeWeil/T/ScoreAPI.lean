module
public import OAI.NumberTheory.HeckeWeil.T.Compare

/-!
# API: scored prices
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.HeckeWeil.T

open OAI.NumberTheory.Transcendence Tensor
open OAI.NumberTheory.ExtendedRiemannHypothesis (View soft scaleBot)
open scoped Classical

namespace Price

/-- Scored-price rules. In particular, scores really shift prices (`score_shift`),
direct sum rule still holds, and operations charge operator norm with
exponential weights from scores. In nonarchimedean case, even joint
convexity in placements and scores. -/
class ScoreRules : Prop where
  score_eq_bot {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
      [FiniteDimensional ℝ E] {K : Type} [Field K] {C : Tariff K} [C.Full]
      {X : Type} [Finite X]
      (P : Price E C) {V : View E X} (hV : V.Separates)
      {s : X → ℝ} {T : X → K} :
    P.score V s T = ⊥ ↔ T = 0
  scoreReal_mk {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
      [FiniteDimensional ℝ E] {K : Type} [Field K] {C : Tariff K} [C.Full]
      {X : Type} [Finite X]
      (P : Price E C) {V : View E X} (hV : V.Separates)
      (s : X → ℝ) {T : X → K} (ht : T ≠ 0) :
    ↑(P.scoreReal V s T) = P.score V s T
  score_const {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
      [FiniteDimensional ℝ E] {K : Type} [Field K] {C : Tariff K} [C.Full]
      {X : Type} [Finite X]
      (P : Price E C) {V : View E X} (hV : V.Separates)
      (c : ℝ) (T : X → K) :
    P.score V (fun _ => c) T = P.vval V T + ↑c
  score_const_layout {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
      [FiniteDimensional ℝ E] {K : Type} [Field K] {C : Tariff K} [C.Full]
      {X : Type} [Finite X]
      (P : Price E C) (L : Layout E X) (c : ℝ) (T : X → K) :
    P.score L.view (fun _ => c) T = P.val L T + ↑c
  score_atom {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
      [FiniteDimensional ℝ E] {K : Type} [Field K] {C : Tariff K} [C.Full]
      {X : Type} [Finite X]
      (P : Price E C) (e : E) (s : X → ℝ) (T : X → K) :
    P.score (View.atom e X) s T = C.charge (C.Fs s T)
  score_delta {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
      [FiniteDimensional ℝ E] {K : Type} [Field K] {C : Tariff K} [C.Full]
      {X : Type} [Finite X]
      (P : Price E C) {V : View E X} (hV : V.Separates) {s} (hs : V.Score s)
      (T : X → K) (x : X) (ht : ∀ y, y ≠ x → T y = 0) :
    P.score V s T = C.scalar (T x) + ↑(s x)
  score_congr {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
      [FiniteDimensional ℝ E] {K : Type} [Field K] {C : Tariff K} [C.Full]
      {X : Type} [Finite X]
      (P : Price E C) {Y : Type} [Finite Y] {V : View E X} {W : View E Y}
      (hV : V.Separates) (hW : W.Separates) {s} (hs : V.Score s) {t} (ht : W.Score t)
      {T : X → K} {U : Y → K} {Z : Type} (x : Z → X) (y : Z → Y)
      (rel : ∀ a i j, V.rel a (x i) (x j) ↔ W.rel a (y i) (y j))
      (coverL : ∀ i, T i ≠ 0 → i ∈ Set.range x)
      (coverR : ∀ i, U i ≠ 0 → i ∈ Set.range y)
      (score : ∀ i, s (x i) = t (y i)) (tensor : ∀ i, T (x i) = U (y i)) :
    P.score V s T = P.score W t U
  score_face {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
      [FiniteDimensional ℝ E] {K : Type} [Field K] {C : Tariff K} [C.Full]
      {X : Type} [Finite X]
      (P : Price E C) {V : View E X} (hV : V.Separates) {s} (hs : V.Score s)
      {T U : X → K} {w} (hw : V.Score w) (nn : ∀ x, T x ≠ 0 → 0 ≤ w x)
      (face : ∀ x, U x = if w x = 0 then T x else 0) :
    P.score V s U ≤ P.score V s T
  score_box {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
      [FiniteDimensional ℝ E] {K : Type} [Field K] {C : Tariff K} [C.Full]
      {X : Type} [Finite X]
      (P : Price E C) {V : View E X} (hV : V.Separates) {s} (hs : V.Score s)
      (T : X → K) {B} (hb : Box V B) :
    P.score V s (B.indicator T) ≤ P.score V s T
  score_tmul {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
      [FiniteDimensional ℝ E] {K : Type} [Field K] {C : Tariff K} [C.Full]
      {X : Type} [Finite X]
      (P : Price E C) {V : View E X} (hV : V.Separates) {s} (hs : V.Score s)
      {Y : Type} [Finite Y] {W : View E Y} (hW : W.Separates) {t} (ht : W.Score t)
      (T : X → K) (U : Y → K) :
    P.score (V.prod W) (fun i => s i.1 + t i.2) (tmul T U) =
      P.score V s T + P.score W t U
  score_smul {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
      [FiniteDimensional ℝ E] {K : Type} [Field K] {C : Tariff K} [C.Full]
      {X : Type} [Finite X]
      (P : Price E C) {V : View E X} (hV : V.Separates) {s} (hs : V.Score s)
      (a : K) (T : X → K) :
    P.score V s (a • T) = C.scalar a + P.score V s T
  score_shift {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
      [FiniteDimensional ℝ E] {K : Type} [Field K] {C : Tariff K} [C.Full]
      {X : Type} [Finite X]
      (P : Price E C) {V : View E X} (hV : V.Separates) {s} (hs : V.Score s)
      (c : ℝ) (T : X → K) :
    P.score V (fun x => s x + c) T = P.score V s T + ↑c
  score_le {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
      [FiniteDimensional ℝ E] {K : Type} [Field K] {C : Tariff K} [C.Full]
      {X : Type} [Finite X]
      (P : Price E C) {V : View E X} (hV : V.Separates) {s} (hs : V.Score s)
      {t} (ht : V.Score t) (T : X → K) {c : ℝ} (le : ∀ x, T x ≠ 0 → s x ≤ t x + c) :
    P.score V s T ≤ P.score V t T + ↑c
  score_direct {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
      [FiniteDimensional ℝ E] {K : Type} [Field K] {C : Tariff K} [C.Full]
      {X : Type} [Finite X]
      (P : Price E C) {V : View E X} (hV : V.Separates) {s} (hs : V.Score s)
      {I : Type} [Fintype I] {u : Finset E} (hu : u.Nonempty) (supp : V.supp ⊆ (u : Set E))
      (T : I → X → K)
      (h : ∀ a ∈ u, ∀ i j x y, V.rel a x y → T i x ≠ 0 → T j y ≠ 0 → i = j) :
    P.score V s (∑ i, T i) = soft (width u + C.c) (fun i => P.score V s (T i))
  score_sum_le {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
      [FiniteDimensional ℝ E] {K : Type} [Field K] {C : Tariff K} [C.Full]
      {X : Type} [Finite X]
      (P : Price E C) {V : View E X} (hV : V.Separates) {s} (hs : V.Score s)
      {I : Type} [Fintype I] {u : Finset E} (hu : u.Nonempty) (supp : V.supp ⊆ (u : Set E))
      (T : I → X → K) :
    P.score V s (∑ i, T i) ≤
      soft (width u + C.c) (fun i => P.score V s (T i)) +
        ↑(u.card * C.c * Real.log (Nat.card I))
  score_ghz {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
      [FiniteDimensional ℝ E] {K : Type} [Field K] {C : Tariff K} [C.Full]
      {X : Type} [Finite X]
      (P : Price E C) {u : Finset E} (hu : u.Nonempty) (s : X → ℝ) (T : X → K) :
    letI := Fintype.ofFinite X
    P.score (View.copies u id) s T =
      soft (width u + C.c) (fun x => C.scalar (T x) + ↑(s x))
  score_move {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
      [FiniteDimensional ℝ E] {K : Type} [Field K] {C : Tariff K} [C.Full]
      {X : Type} [Finite X]
      (P : Price E C) {S : Type} {V : View S X} (hV : V.Separates)
      {s} (hs : V.Score s) (f g : S → E) (T : X → K) :
    P.score (V.map g) s T ≤ P.score (V.map f) s T +
      ↑(∑ᶠ a, dist (f a) (g a) * Real.log (Nat.card (Quotient (V.setoid a))))
  score_convex {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
      [FiniteDimensional ℝ E] {K : Type} [Field K] {C : Tariff K} [C.Full]
      {X : Type} [Finite X]
      (P : Price E C) {V : View E X} (hV : V.Separates)
      {s} (hs : V.Score s) {t} (ht : V.Score t) (T : X → K)
      {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    P.scoreReal V (a • s + b • t) T ≤
      a * P.scoreReal V s T + b * P.scoreReal V t T
  score_joint {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
      [FiniteDimensional ℝ E] {K : Type} [Field K] {C : Tariff K} [C.Full]
      {X : Type} [Finite X]
      (P : Price E C) (h : ¬ C.arch) {S : Type} {V : View S X} (hV : V.Separates)
      {s} (hs : V.Score s) {t} (ht : V.Score t)
      (f g : S → E) (T : X → K) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    P.scoreReal (V.map (a • f + b • g)) (a • s + b • t) T ≤
      a * P.scoreReal (V.map f) s T + b * P.scoreReal (V.map g) t T
  score_transl {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
      [FiniteDimensional ℝ E] {K : Type} [Field K] {C : Tariff K} [C.Full]
      {X : Type} [Finite X]
      (P : Price E C) (h : ¬ C.arch) {V : View E X} (hV : V.Separates)
      {s} (hs : V.Score s) (T : X → K) (e : E) :
    P.score (V.map (· + e)) s T = P.score V s T
  score_bound {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
      [FiniteDimensional ℝ E] {K : Type} [Field K] {C : Tariff K} [C.Full]
      {X : Type} [Finite X]
      {V : View E X} (hV : V.Separates) {s} (hs : V.Score s) (T : X → K) :
    Bounded (fun P : Price E C => P.scoreReal V s T)
  score_mv {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
      [FiniteDimensional ℝ E] {K : Type} [Field K] {C : Tariff K} [C.Full]
      {X : Type} [Finite X]
      (P : Price E C) {Y : Type} [Finite Y]
      {L : Layout E X} {s} (hs : L.view.Score s)
      {M : Layout E Y} {t} (ht : M.view.Score t)
      {A : Matrix Y X K} (h : IsLocal L M A) (T : X → K) :
    P.score M.view t (mv A T) ≤ P.score L.view s T + C.toll s t A
  score_expand {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
      [FiniteDimensional ℝ E] {K : Type} [Field K] {C : Tariff K} [C.Full]
      {X : Type} [Finite X]
      (P : Price E C) {V : View E X} (hV : V.Separates)
      {s} (hs : V.layout.view.Score s) (T : X → K) :
    P.score V.layout.view s (V.expand T) = P.score V (s ∘ V.encode) T

export ScoreRules (score_eq_bot scoreReal_mk score_const score_const_layout score_atom
  score_delta score_congr score_face score_box score_tmul score_smul score_shift score_le
  score_direct score_sum_le score_ghz score_move score_convex score_joint score_transl
  score_bound score_mv score_expand)
end Price

/-- Scored-price interface; homogeneity for exact prices. -/
class ScoreAPI : Prop where
  scores : Price.ScoreRules
  score_hom {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
      [FiniteDimensional ℝ E] {K : Type} [Field K] {X : Type} [Finite X]
      (H : ExactPrice E K) {V : View E X} (hV : V.Separates) {s} (hs : V.Score s)
      (T : X → K) {a : ℝ} (ha : 0 ≤ a) :
    H.score (V.map (a • ·)) (a • s) T = scaleBot a (H.score V s T)

attribute [instance] ScoreAPI.scores

namespace ExactPrice
export ScoreAPI (score_hom)
end ExactPrice

end OAI.NumberTheory.HeckeWeil.T
