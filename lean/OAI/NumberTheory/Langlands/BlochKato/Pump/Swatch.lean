module

public import OAI.NumberTheory.Langlands.BlochKato.Pump.Samples
public import OAI.NumberTheory.Langlands.BlochKato.Pump.Air
public import OAI.NumberTheory.Langlands.CAT0Defs
public import OAI.NumberTheory.Langlands.FinLaw.Map
import OAI.NumberTheory.Langlands.CAT0FourPointComparison
import Mathlib.Tactic.LinearCombination
import OAI.NumberTheory.Langlands.RankedMoments

/-!
# Local swatches of geometry

A `Swatch` records the overlap kernel on cuts. It might be coming
from a completely different lattice, or even a mixture, and we
needn't retain any of that structure to compute pairing and distance
on finite positive bounded scores. When it does come from any
monotone function into a ranked lattice preserving both endpoints,
it gives good distance geometry. Here pairs come simply from overlap;
distance also computes from gaps, by a layer identity.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.Pump

open FinLaw

structure Swatch (L : Type*) where
  over : L → L → ℝ

variable {L : Type*} [CompleteLattice L] {p q : FinLaw ℝ} {K : ℝ} {X Y : Score L}

def survey (K : ℝ) (X : Score L) : FinLaw ℝ := Classical.epsilon fun p => Samples p K X

/-- Has threshold quadrature at K. -/
def Brief (K : ℝ) (X : Score L) := Samples (survey K X) K X

lemma Samples.brief (h : Samples p K X) : Brief K X :=
  Classical.epsilon_spec (p := fun p => Samples p K X) ⟨p,h⟩

lemma brief (hK : 0 < K) (h : X.FiniteStep) (hr : X.InRange 0 K) : Brief K X := by
  obtain ⟨_,t⟩ := exists_samples hK h hr
  exact t.brief

lemma Samples.expect_survey (h : Samples p K X) (f : L → ℝ) :
    (survey K X).expect (fun i => f (X.ge i)) = p.expect (fun i => f (X.ge i)) :=
  mul_left_cancel₀ h.pos.ne' ((h.brief.sample f).symm.trans (h.sample f))

namespace Swatch

variable (S : Swatch L)

def pair (K : ℝ) (X Y : Score L) : ℝ :=
  K^2 * (survey K X).expect (fun i => (survey K Y).expect
    (fun j => S.over (X.ge i) (Y.ge j)))

def sq (K : ℝ) (X Y : Score L) : ℝ :=
  S.pair K X X + S.pair K Y Y - 2 * S.pair K X Y

def lack (x y : L) := S.over x x - S.over x y

def total := S.over ⊤ ⊤

lemma pair_at (hx : Samples p K X) (hy : Samples q K Y) :
    S.pair K X Y = K^2 * p.expect (fun i => q.expect
      (fun j => S.over (X.ge i) (Y.ge j))) := by
  unfold pair
  rw [hx.expect_survey (fun x => (survey K Y).expect (fun j => S.over x (Y.ge j)))]
  simp_rw [hy.expect_survey]

structure Geometry : Prop where
  pair {K : ℝ} {X Y : Score L} : Brief K X → Brief K Y → S.pair K X Y ∈ Set.Icc 0 (K^2 * S.total)
  symm {K : ℝ} {X Y : Score L} : Brief K X → Brief K Y → S.pair K X Y = S.pair K Y X
  nn {K : ℝ} {X Y : Score L} : Brief K X → Brief K Y → 0 ≤ S.sq K X Y
  tri {K : ℝ} {X Y Z : Score L} : Brief K X → Brief K Y → Brief K Z →
    √(S.sq K X Z) ≤ √(S.sq K X Y) + √(S.sq K Y Z)
  four {K : ℝ} {X Y Z W : Score L} : Brief K X → Brief K Y → Brief K Z → Brief K W →
    S.pair K X Z - S.pair K X W - S.pair K Y Z + S.pair K Y W ≤
      √(S.sq K X Y) * √(S.sq K Z W)
  gaps {K : ℝ} {X Y : Score L} {p : FinLaw ℝ} : Samples p K X → Samples p K Y →
    S.sq K X Y = K^2 * p.expect (fun i => p.expect (fun j =>
      S.lack (X.ge (max i j)) (Y.ge (min i j)) +
      S.lack (Y.ge (max i j)) (X.ge (min i j))))

variable {M : Type*} [CompleteLattice M] [Ranked M] [CutOK M]

structure Witness (φ : L → M) (c : ℝ) : Prop where
  nn : 0 ≤ c
  mono : Monotone φ
  bot : φ ⊥ = ⊥
  top : φ ⊤ = ⊤
  eq (x y) : S.over x y = c * rk (φ x ⊓ φ y)

namespace Witness

variable [Ranked L] [CutOK L] {S} {φ : L → M} {c : ℝ} (h : S.Witness φ c)

include h

lemma spec (hx : Brief K X) (i) : (mapCuts φ X).ge i = φ (X.ge i) :=
  mapCuts_ge hx.step h.mono h.bot h.top _

lemma push (hx : Samples p K X) : Samples p K (mapCuts φ X).toScore :=
  hx.push φ (h.spec hx.brief)

lemma pair (hx : Brief K X) (hy : Brief K Y) :
    S.pair K X Y = c * (mapCuts φ X).pair (mapCuts φ Y) := by
  rw [(h.push hx).pair (h.push hy)]
  simp only [Swatch.pair,h.eq,h.spec hx,h.spec hy, expect_const_mul]
  ring

lemma sq (hx : Brief K X) (hy : Brief K Y) :
    S.sq K X Y = c * dist (mapCuts φ X) (mapCuts φ Y) ^ 2 := by
  rw [Swatch.sq,h.pair hx hx,h.pair hy hy,h.pair hx hy,Score2.dist_eq,
    Score.d2_sq (mapCuts φ X).l2 (mapCuts φ Y).l2]
  ring

lemma dist_eq (hx : Brief K X) (hy : Brief K Y) :
    √(S.sq K X Y) = √c * dist (mapCuts φ X) (mapCuts φ Y) := by
  rw [h.sq hx hy,Real.sqrt_mul h.nn,Real.sqrt_sq dist_nonneg]

omit [Ranked L] [CutOK L] [CutOK M] in
lemma lack (x y) : S.lack x y = c * gap (φ x) (φ y) := by
  rw [Swatch.lack,h.eq,h.eq,inf_idem,gap,mul_sub]

lemma geometry [CAT0 (Score2 M)] : S.Geometry where
  pair _ _ := by
    rw [Swatch.pair]
    constructor
    · refine mul_nonneg (sq_nonneg _) (expect_nonneg _ fun i _ => expect_nonneg _ fun j _ => ?_)
      rw [h.eq]; exact mul_nonneg h.nn (rk_nonneg _)
    · refine mul_le_mul_of_nonneg_left (expect_le _ fun i _ => expect_le _ fun j _ => ?_)
        (sq_nonneg _)
      rw [total,h.eq,h.eq,h.top,inf_idem]
      exact mul_le_mul_of_nonneg_left (rk_mono le_top) h.nn
  symm hx hy := by rw [h.pair hx hy,h.pair hy hx,Score.pair_comm]
  nn hx hy := by rw [h.sq hx hy]; exact mul_nonneg h.nn (sq_nonneg _)

  tri hx hy hz := by
    rw [h.dist_eq hx hz,h.dist_eq hx hy,h.dist_eq hy hz,← mul_add]
    exact mul_le_mul_of_nonneg_left (dist_triangle ..) (Real.sqrt_nonneg _)
  four {k x y z w} hx hy hz hw := by
    rw [h.dist_eq hx hy,h.dist_eq hz hw,mul_mul_mul_comm,Real.mul_self_sqrt h.nn]
    have xw := h.sq hx hw
    have yz := h.sq hy hz
    have xz := h.sq hx hz
    have yw := h.sq hy hw
    unfold Swatch.sq at xw yz xz yw
    have d := mul_le_mul_of_nonneg_left
      (CAT0.quadrilateral (mapCuts φ x) (mapCuts φ y) (mapCuts φ z) (mapCuts φ w)) h.nn
    linear_combination (d + xw + yz - xz - yw)/2
  gaps hx hy := by
    rw [h.sq hx.brief hy.brief,Score2.dist_eq,(h.push hx).d2_sq (h.push hy)]
    simp only [h.spec hx.brief,h.spec hy.brief,h.lack,← mul_add,expect_const_mul]
    ring

end Witness
end Swatch

/-! ## Air geometry -/

open _root_.Filter

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [MeasurableSpace G] [BorelSpace G] {B : Surface G}
  {b a : Band B}

/-- A color patch at each phase, to be aggregated. -/
structure Patch (w : Belt b a) (L : Type*) where
  color : Sky G → Swatch L

namespace Patch

variable {w : Belt b a} (P : Patch w L)

def pair (K : ℝ) (x y : Sky G → Score L) :=
  w.air fun k => (P.color k).pair K (x k) (y k)

def sq (K : ℝ) (x y : Sky G → Score L) :=
  w.air fun k => (P.color k).sq K (x k) (y k)

structure Good : Prop where
  geom : ∀ᶠ k in w.weather, (P.color k).Geometry
  fair : w.Fair fun k => (P.color k).total

namespace Good

variable {P} (h : P.Good) {x y z t : Sky G → Score L}

include h

lemma pair_fair (hx : ∀ k, Brief K (x k)) (hy : ∀ k, Brief K (y k)) :
    w.Fair fun k => (P.color k).pair K (x k) (y k) :=
  (h.fair.mul (K^2)).below (h.geom.mono fun k g => g.pair (hx k) (hy k))

lemma sq_fair (hx : ∀ k, Brief K (x k)) (hy : ∀ k, Brief K (y k)) :
    w.Fair fun k => (P.color k).sq K (x k) (y k) :=
  ((h.pair_fair hx hx).add (h.pair_fair hy hy)).sub ((h.pair_fair hx hy).mul 2)

lemma nn (hx : ∀ k, Brief K (x k)) (hy : ∀ k, Brief K (y k)) : 0 ≤ P.sq K x y :=
  w.air_nonneg (h.sq_fair hx hy) (h.geom.mono fun k g => g.nn (hx k) (hy k))

lemma symm (hx : ∀ k, Brief K (x k)) (hy : ∀ k, Brief K (y k)) :
    P.sq K x y = P.sq K y x :=
  w.air_congr (h.geom.mono fun k g => by
    dsimp only
    rw [Swatch.sq,Swatch.sq,add_comm,g.symm (hx k) (hy k)])

lemma tri (hx : ∀ k, Brief K (x k)) (hy : ∀ k, Brief K (y k))
    (hz : ∀ k, Brief K (z k)) :
    √(P.sq K x z) ≤ √(P.sq K x y) + √(P.sq K y z) :=
  w.air_triangle (h.sq_fair hx hy) (h.sq_fair hy hz) (h.sq_fair hx hz)
    (h.geom.mono fun k g => ⟨g.nn (hx k) (hy k), g.nn (hy k) (hz k), g.tri (hx k) (hy k) (hz k)⟩)

lemma four (hx : ∀ k, Brief K (x k)) (hy : ∀ k, Brief K (y k))
    (hz : ∀ k, Brief K (z k)) (ht : ∀ k, Brief K (t k)) :
    P.pair K x z - P.pair K x t - P.pair K y z + P.pair K y t ≤
      √(P.sq K x y) * √(P.sq K z t) := by
  simp only [pair,← Belt.air_sub, ← Belt.air_add]
  exact w.air_cs (h.sq_fair hx hy) (h.sq_fair hz ht)
    ((((h.pair_fair hx hz).sub (h.pair_fair hx ht)).sub (h.pair_fair hy hz)).add (h.pair_fair hy ht))
    (h.geom.mono fun k g => ⟨g.nn (hx k) (hy k),g.nn (hz k) (ht k),g.four (hx k) (hy k) (hz k) (ht k)⟩)

end Good

variable {x y : Sky G → Score L}

lemma pair_at (hx : ∀ k, Samples p K (x k)) (hy : ∀ k, Samples q K (y k)) :
    P.pair K x y = K^2 * p.expect (fun i => q.expect (fun j =>
      w.air fun k => (P.color k).over ((x k).ge i) ((y k).ge j))) := by
  simp only [pair,Swatch.pair_at _ (hx _) (hy _),Belt.air_mul,Belt.air_expect]

lemma Good.gaps {P : Patch w L} (h : P.Good)
    (hx : ∀ k, Samples p K (x k)) (hy : ∀ k, Samples p K (y k)) :
    P.sq K x y = K^2 * p.expect (fun i => p.expect (fun j =>
      w.air (fun k => (P.color k).lack ((x k).ge (max i j)) ((y k).ge (min i j))) +
      w.air (fun k => (P.color k).lack ((y k).ge (max i j)) ((x k).ge (min i j))))) := by
  simp only [← Belt.air_add, ← Belt.air_expect, ← Belt.air_mul]
  exact w.air_congr (h.geom.mono fun k g => g.gaps (hx k) (hy k))

end Patch
end OAI.NumberTheory.Langlands.BlochKato.Pump
