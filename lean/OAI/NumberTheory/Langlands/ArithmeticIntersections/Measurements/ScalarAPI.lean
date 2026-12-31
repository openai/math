module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.Bill
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.Price.Ordinary
public import OAI.NumberTheory.Langlands.Bose.ScalarAPI
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.BookLemmas

/-!
# Scalar increment principles (component kits)

These interfaces cover:
* Y:increment: the intercept-scaled formula; ties on *old* requests are
  allowed. The wave sequence is the same at all sites.
* P:pen: transferring a pressure loss estimate from the scalar case to kit
  powers requests.
* X:scalar: the centered step price difference (after exhausting full center);
  for absolute oscillator renormalization this combines with bare
  solo-wire pricing.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.LocalScene

variable {p : ℕ} [Fact p.Prime] {N : Type} (c : LocalScene p N)

/-- The rational scalar price. -/
abbrev ordinary : Tensor.Price (Book N) ℚ :=
  c.D.toPrice.ordinary

theorem ordinary_law : c.ordinary.Law .trivial :=
  c.bookLaw.toLaw.ordinary_law c.cheap

theorem ordinary_gap (a : Apt N) (x y : Plane) :
    c.ordinary.gap .trivial (a.site x) (a.site y) = dist x y := by
  rw [Tensor.Price.gap, ordinary, c.bookLaw.toLaw.ordinary_width]
  refine Eq.trans ?_ ((c.bookLaw.width_pair (a.site x) (a.site y)).trans (a.distE_site _ _))
  congr 3
  exact Subsingleton.elim ..

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.LocalScene

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical

open Oscillator _root_.MeasureTheory Bose

namespace Offer

variable {s : OC.Scale} {p : ℕ} [Fact p.Prime] {N L : Type}

/-- Offer for a scaled intercept. -/
abbrev affine (a : Apt N) (u : Waves s p L) (b : ℝ) (d : AffineEnd Plane) :
    Offer s p N L :=
  ⟨a.site d.1, d.2 / b, u⟩

/-- Through a finite cap, like `powers`, with a penalty on exponent. -/
abbrev penal (a : Offer s p N L) (φ : ℕ → ℝ) (k : ℕ) : Stamp s p N L :=
  .single a.site (fun j : Fin (k+1) => (j.val : ℝ) * a.score - φ j.val)
    (fun l j => a.val l ^ j.val)

end Offer

/-- Excess of a new affine over old requests, positive part integrated against ν. -/
def incrementPrice {ι : Type} [Fintype ι] (b : ℝ) (r : AffineEnd Plane)
    (v : ι → AffineEnd Plane) (d : AffineEnd Plane) : ℝ :=
  ∫ z, max (aff d z - Scalar.peak r v z) 0 ∂(nu Plane b)

class IncrementAPI : Prop where
  increment {p : ℕ} [Fact p.Prime] {N L : Type} [Finite L] {c : LocalScene p N}
    {P : Probe c.D.data L} {K : Kit c.s p N L} {ι : Type} [Fintype ι]
    (a : Apt N) (u : Waves c.s p L) {b : ℝ} (hb : 0 < b)
    (r : AffineEnd Plane) (v : ι → AffineEnd Plane) (d : AffineEnd Plane)
    (hv : ∀ i, (v i).2 ≤ r.2) (hd : d.2 < r.2)
    (hr : Available c P K (.affine a u b r))
    (h : ∀ i, Available c P K (.affine a u b (v i))) :
    Charge c P K {.affine a u b d} (incrementPrice b r v d)
  penalty {p : ℕ} [Fact p.Prime] {N L : Type} [Finite L] {c : LocalScene p N}
    {P : Probe c.D.data L} {K : Kit c.s p N L} {ι : Type} [Fintype ι]
    (a : Apt N) (u : Waves c.s p L) {b : ℝ} (hb : 0 < b)
    (r : AffineEnd Plane) (v : ι → AffineEnd Plane) (d : AffineEnd Plane)
    (hv : ∀ i, (v i).2 < r.2) (hd : d.2 < r.2)
    (hr : Available c P K (.affine a u b r))
    (h : ∀ i, Available c P K (.affine a u b (v i)))
    {T : Stamp c.s p N L} (hT : T.Legal K.osc)
    {φ : ℕ → ℝ} (mono : Monotone φ) (B : ℝ)
    (loss :
      (⨆ n, Scalar.model c.ordinary a.site b r v d 0 n n) ≤
        (⨆ n, Scalar.model c.ordinary a.site b r v d φ n n) + ↑B) :
    let D := Offer.affine a u b d
    total c P (K.add {D}) T ≤ (⨆ k, total c P K ((D.penal φ k).pair T)).shift B

def centerIncrement (r : Port) (t B : ℝ) : ℝ :=
  ∫ z, max (t * z.im + B -
    max (r.row * z.im + r.bRow) (r.power * z.im + r.bPower)) 0 ∂(Λ Plane)

class StripAPI : Prop where
  center {p : ℕ} [Fact p.Prime] {N : Type} [Nontrivial N] (c : LocalScene p N)
    (o : Var) (r : Port) (h : r.Good) {t : ℝ} (times : r.Active t)
    (gap : r.bPower < r.bRow) :
    ∀ d : ℝ, d < r.bRow →
      bill c (L := Unit) ⟨.single o r 0, full c.frame (0,t) (fun _ => .X o) d⟩ .one =
        (c.frame.quote c.reader (.single o r 0) .one).shift (centerIncrement r t d)

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical
