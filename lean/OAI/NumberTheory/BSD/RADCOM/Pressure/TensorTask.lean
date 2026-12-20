module
public import OAI.NumberTheory.BSD.RADCOM.C03.Slope.TiltDefs
public import OAI.NumberTheory.BSD.RADCOM.Pressure.Defs
public import OAI.NumberTheory.BSD.RADCOM.Pressure.CapDefs
import OAI.NumberTheory.BSD.RADCOM.Pressure.Reindex

public section
namespace OAI.NumberTheory.BSD.RADCOM
open Sheet MeasureTheory

namespace Coh

/-- Tensor pressure formula for penalties on the `A` factor,
in product `B` with spectator `S`. -/
structure PFormula (W : Coh) (S A B : W.C.Ob) (f : W.G.Cut → W.G.Cut)
    {ι : Type*} [Fintype ι] (p : Pens ι W.G.Cut) : Prop where
  slope :
    ((W.D B).penalize (p.map f)).slope = W.slope S * ((W.D A).penalize p).slope
  whole (t : ℝ) :
    (W.D B).P (p.map f) t = ∫ z, (W.D A).P p (t + z) ∂(W.slope S).μ
  neutral (h : W.Neutral S) (t : ℝ) :
    (W.D B).P (p.map f) t = W.r S * (W.D A).P p t
  le (t u : ℝ) :
    (W.D B).P (p.map f) (t + u) ≤ W.r S * (W.D A).P p u + W.r A * (W.D S).H (-t)
  dev (t x : ℝ) :
    |(W.D B).P (p.map f) t - W.r S * (W.D A).P p (t + x)| ≤ W.r A * (W.slope S).dev x
  hard {X} (hx : X ≤ (W.η.ob A).full) (t : ℝ) :
    ((W.D B).restrict (· ≤ f X)).P (p.map f) t =
      ∫ z, ((W.D A).restrict (· ≤ X)).P p (t + z) ∂(W.slope S).μ
  hard_neutral (h : W.Neutral S) {X} (hx : X ≤ (W.η.ob A).full) (t : ℝ) :
    ((W.D B).restrict (· ≤ f X)).P (p.map f) t =
      W.r S * ((W.D A).restrict (· ≤ X)).P p t

/-- Properties following from tensor pressure. -/
structure CylinderFacts (W : Coh) (S A B : W.C.Ob) (f : W.G.Cut → W.G.Cut)
    (X : W.G.Cut) : Prop where
  pinCost (h : W.Neutral S) {t s : ℝ} (hts : 0 ≤ t + s) :
    (W.D B).pinCost (f X) t s = W.r S * (W.D A).pinCost X t s
  reg_iff (h : 0 < W.r S) : W.Reg B (f X) ↔ W.Reg A X
  cap (t : ℝ) :
    W.cap B (f X) t = ∫ z, W.cap A X (t + z) ∂(W.slope S).μ
  cap_neutral (h : W.Neutral S) (t : ℝ) :
    W.cap B (f X) t = W.r S * W.cap A X t

/-- Tensor pressure statements for a product presentation. -/
structure PCylinder (W : Coh) (S A B : W.C.Ob) (f : W.G.Cut → W.G.Cut) : Prop where
  formula_fin {n : ℕ} {p : Pens (Fin n) W.G.Cut} (hp : p.Nonneg)
    (hle : ∀ i, p.tgt i ≤ (W.η.ob A).full) : W.PFormula S A B f p
  facts {X} (hx : X ≤ (W.η.ob A).full) : W.CylinderFacts S A B f X

end Coh

class TensorPressureTheory : Prop where
  full_mul {W : Coh} [W.Strict] [W.Metric] [W.TiltCompat] {S A : W.C.Ob}
    (hS : W.Bundle S) (hA : W.Bundle A) :
    W.PCylinder S A (S * A) ((W.η.ob S).full * ·)
  mul_full {W : Coh} [W.Strict] [W.Metric] [W.TiltCompat] {A S : W.C.Ob}
    (hA : W.Bundle A) (hS : W.Bundle S) :
    W.PCylinder S A (A * S) (· * (W.η.ob S).full)

namespace Coh

variable {W : Coh} {S A B : W.C.Ob} {ι : Type*} [Fintype ι] {p : Pens ι W.G.Cut}

theorem PCylinder.formula {f} (c : W.PCylinder S A B f) (hp : p.Nonneg)
    (hle : ∀ i, p.tgt i ≤ (W.η.ob A).full) : W.PFormula S A B f p := by
  have := c.formula_fin (hp.reindex (Fintype.equivFin ι).symm) (fun _ => hle _)
  rcases this with ⟨s, w, n, l, d, h, hn⟩
  simp only [Pens.map_reindex, Deg.penalize_reindex_equiv, Deg.P_reindex_equiv] at s w n l d h hn
  exact ⟨s, w, n, l, d, h, hn⟩

namespace Bundle
variable [TensorPressureTheory] [W.Strict] [W.Metric] [W.TiltCompat] {X : W.G.Cut}

theorem P_full_mul (hS : W.Bundle S) (hA : W.Bundle A) (hp : p.Nonneg)
    (hle : ∀ i, p.tgt i ≤ (W.η.ob A).full) :
    W.PFormula S A (S * A) ((W.η.ob S).full * ·) p :=
  (TensorPressureTheory.full_mul hS hA).formula hp hle

theorem P_mul_full (hA : W.Bundle A) (hS : W.Bundle S) (hp : p.Nonneg)
    (hle : ∀ i, p.tgt i ≤ (W.η.ob A).full) :
    W.PFormula S A (A * S) (· * (W.η.ob S).full) p :=
  (TensorPressureTheory.mul_full hA hS).formula hp hle

theorem facts_full_mul (hS : W.Bundle S) (hA : W.Bundle A) (hx : X ≤ (W.η.ob A).full) :
    W.CylinderFacts S A (S * A) ((W.η.ob S).full * ·) X :=
  (TensorPressureTheory.full_mul hS hA).facts hx

theorem facts_mul_full (hA : W.Bundle A) (hS : W.Bundle S) (hx : X ≤ (W.η.ob A).full) :
    W.CylinderFacts S A (A * S) (· * (W.η.ob S).full) X :=
  (TensorPressureTheory.mul_full hA hS).facts hx

end Bundle
end Coh
end OAI.NumberTheory.BSD.RADCOM
