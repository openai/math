module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Torch.Turn.TestBasic
public import OAI.NumberTheory.Langlands.BlochKato.TP.Torch.Lit

/-!
# Pricing tests

Common tests read each twist box at an explicit threshold:
* credit depending on the input box;
* linear charge per twist.

Pricing axioms encode compatibility with arch/marker fees.
`Reversal` says these tests suffice: finitely many read off
the literal twist box up to small entropy error.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Torch

namespace Turn

open Filter MPoly Twist
open scoped Topology

variable {μ : Type}

/-- Linear cost for fees (widening the upper marker endpoints,
softening archimedean bounds). -/
abbrev Price (μ : Type) := (ℝ × (μ → ℝ)) →ₗ[ℝ] ℝ

/-- A toll on Base and twists. -/
structure Toll (μ : Type) where
  dial : Dial μ
  credit : Base μ → ℝ
  price : Price μ
  charge : Poly μ → ℝ
  mono : Monotone price
  shift (p : Base μ) (s : ℝ) (w : μ → ℝ) :
    credit (p + fee s w) = credit p - price (s,w)
  bound {f} : Good f → charge f ≤ price (h f, width f)

namespace Toll

variable (S : Toll μ) (u : Ultrafilter ℕ) (m : Pin) (a : μ → ℝ)

def level (p : Base μ) (t : Tw μ) : ℝ := S.credit p - bill S.charge t

def Sound : Prop :=
  ∀ {p : Base μ} {t}, Fit m a p t → ∀ᶠ F in atTop,
    parcel u p t F ≤ S.dial.lit u F m a (S.level p t)

end Toll

abbrev Booth (u : Ultrafilter ℕ) (m : Pin) (a : μ → ℝ) :=
  {S : Toll μ // S.Sound u m a}

variable {u : Ultrafilter ℕ} {m : Pin} {a : μ → ℝ}

def screen (B : Finset (Booth u m a)) (p : Base μ) (t : Tw μ) (F : GField) : Word μ u :=
  deck u F m a ⊓ B.inf fun S => S.1.dial.lit u F m a (S.1.level p t)

/-- Test recovery criterion for literal boxes. -/
def Reversal (u : Ultrafilter ℕ) (m : Pin) (a : μ → ℝ) : Prop :=
  ∀ {p : Base μ} {t}, Fit m a p t → ∀ ε : ℝ, 0 < ε →
    ∃ B : Finset (Booth u m a), ∀ᶠ F in atTop, gapW F (screen B p t F) (parcel u p t F) ≤ ε

namespace Toll

/-! ### How test levels move -/

variable (S : Toll μ)
  (p : Base μ) (t : Tw μ)
  {f g : Poly μ} (hf : Good f) (hg : Good g)

def bridge (f g : Poly μ) : ℝ :=
  S.price (max (h f) (h g), width f ⊔ width g)

omit hf hg in
lemma bridge_nonneg : 0 ≤ S.bridge f g :=
  (map_zero S.price).symm.trans_le <| S.mono
    ⟨le_max_of_le_left (h_nonneg _), le_sup_of_le_left (width_nonneg _)⟩

def priceL (f g : Poly μ) : ℝ := S.bridge f g - S.charge f
def priceR (w : Weights) (f g : Poly μ) : ℝ :=
  S.price (w.k, 0) + S.bridge f g - S.charge g

include hf in
lemma priceL_nonneg : 0 ≤ S.priceL f g :=
  sub_nonneg.mpr <| (S.bound hf).trans <| S.mono ⟨le_max_left .., le_sup_left⟩

include hg in
lemma priceR_nonneg (w : Weights) : 0 ≤ S.priceR w f g := by
  apply sub_nonneg.mpr
  have hk : 0 ≤ S.price (w.k, 0) :=
    (map_zero S.price).symm.trans_le <| S.mono ⟨w.k_nonneg, le_rfl⟩
  exact (S.bound hg).trans <|
    (S.mono ⟨le_max_right .., le_sup_right⟩).trans (le_add_of_nonneg_left hk)

def origin (p : Base μ) (t : Tw μ) (w : Weights) (g : Poly μ) (r : ℚ) : ℝ :=
  S.level p t - (r : ℝ) * (S.price (w.l, 0) + S.charge g)

variable (w : Weights) {r x y : ℚ}
include hf hg

lemma levelCell (hx : 0 ≤ x) (hy : y ≤ r) :
    S.level (p + chargeCell w f g r x y) (t + marks f g r x y) =
      S.origin p t w g r + x * S.priceL f g - y * S.priceR w f g := by
  unfold origin level chargeCell marks
  rw [S.shift, bill_add,bill_add, bill_atom _ hf hx, bill_atom _ hg (sub_nonneg.mpr hy)]
  set H := max (h f) (h g)
  set J := width f ⊔ width g
  have eq :
      ((r : ℝ) * w.l + (y : ℝ) * w.k + ((y : ℝ) - x) * H, ((y : ℝ) - x) • J) =
      (r : ℝ) • (w.l, 0) + (y : ℝ) • (w.k, 0) + ((y : ℝ) - x) • (H,J) := by
    apply Prod.ext
    · rfl
    · simp
  rw [eq,map_add,map_add,map_smul,map_smul,map_smul,Rat.cast_sub]
  unfold priceL priceR bridge
  simp only [smul_eq_mul, H, J]
  ring

lemma levelCell_le (hx : 0 ≤ x) (hy : y ≤ r) (hxy : x ≤ y) :
    let c := S.origin p t w g r
    let d := S.priceL f g - S.priceR w f g
    S.level (p + chargeCell w f g r x y) (t + marks f g r x y) ≤ min (c + x * d) (c + y * d) := by
  have h : (x : ℝ) ≤ y := by exact_mod_cast hxy
  dsimp only
  rw [S.levelCell p t hf hg w hx hy]
  refine le_min ?_ ?_
  · rw [mul_sub, ← add_sub_assoc]
    exact sub_le_sub_left (mul_le_mul_of_nonneg_right h (S.priceR_nonneg hg w)) _
  · rw [mul_sub, ← add_sub_assoc]
    exact sub_le_sub_right (add_le_add le_rfl (mul_le_mul_of_nonneg_right h (S.priceL_nonneg hf))) _

lemma le_levelCell (hx : 0 ≤ x) (hy : y ≤ r) {ε : ℝ} (hε : ((y : ℝ)-x) * S.priceR w f g ≤ ε) :
    S.origin p t w g r + x * (S.priceL f g - S.priceR w f g) - ε ≤
      S.level (p + chargeCell w f g r x y) (t + marks f g r x y) := by
  rw [S.levelCell p t hf hg w hx hy]
  linarith only [hε]

lemma ribLevel {d : ℚ} (hd : 0 ≤ d) {n i : ℕ} (hi : i ≤ n) :
    S.level p (t + (atom f (i*d) + atom g (((n : ℚ)-i)*d))) =
      S.level p t - n * d * S.charge g + i * (S.charge g - S.charge f) * d := by
  have h : (i : ℚ) ≤ n := by exact_mod_cast hi
  unfold level
  rw [bill_add,bill_add,bill_atom _ hf (by positivity),
    bill_atom _ hg (mul_nonneg (sub_nonneg.mpr h) hd)]
  push_cast
  ring

end Toll

/-- Twist laws entirely on the literal side. -/
structure Sources (μ : Type) (u : Ultrafilter ℕ) : Prop where
  reversal (m : Pin) (a : μ → ℝ) : Reversal u m a
  paid (p : Base μ) (t : Tw μ) : ∀ᶠ F in atTop, parcel u p t F ≤ bare u (p + cost t) F
  add {f : Poly μ} {r s : ℚ} (hf : Good f) (hr : 0 ≤ r) (hs : 0 ≤ s) :
    twist u (atom f (r+s)) = twist u (atom f r + atom f s)
  mul {f g : Poly μ} {r : ℚ} (hf : Good f) (hg : Good g) (hr : 0 ≤ r) :
    twist u (atom (f*g) r) = twist u (atom f r + atom g r)
  scalar (p : Base μ) {x : K} {r : ℚ} (hx : IsIntegral ℤ x) (hn : x ≠ 0) (hr : 0 ≤ r) :
    ∀ᶠ F in atTop, parcel u p (atom (MvPolynomial.C x) r) F ≤
      bare u (p + spot ((r:ℝ) • Pin.log x)) F
  marker (p : Base μ) (i : μ) {r : ℚ} (hr : 0 ≤ r) :
    ∀ᶠ F in atTop, parcel u p (atom (MvPolynomial.X i) r) F ≤ bare u (p + point i r) F
  edge (i : μ) {c : K} (hc : c = 0 ∨ c = 1)
      {f : Poly μ} (hf : Good f) (hn : plug i c f ≠ 0)
      {r d : ℚ} (hr : 0 ≤ r) (hd : 0 ≤ d)
      {p q : Base μ} (hp : 0 ≤ lo p) (len : (p.2 i).1 + (p.2 i).2 = d)
      (same : (q.2 i).2 = (p.2 i).2) :
    ∀ᶠ F in atTop, parcel u p (atom f r) F ⊓
      parcel u q (atom (MvPolynomial.X i - MvPolynomial.C c) d) F = ⊥
  mesh (p : Base μ) (t : Tw μ) (w : Weights)
      {f g : Poly μ} (hf : Good f) (hg : Good g) (hn : f+g ≠ 0)
      {r : ℚ} (hr : 0 ≤ r) (s : Partition r) :
    ∀ᶠ F in atTop, parcel u p (t + atom (f+g) r) F ≤
      ⨆ j : Fin s.n, let x := s.time j; let y := s.time (j+1 : ℕ)
        parcel u (p + chargeCell w f g r x y) (t + marks f g r x y) F

class SourcesAPI : Prop where
  get {μ : Type} [Finite μ] [Nonempty μ] {u : Ultrafilter ℕ}
    (hu : (u : Filter ℕ) ≤ atTop) : Sources μ u

end Turn
end OAI.NumberTheory.Langlands.BlochKato.TP.Torch
