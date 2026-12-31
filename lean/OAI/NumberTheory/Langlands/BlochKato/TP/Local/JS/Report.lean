module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Local.JS.Pair
public import OAI.NumberTheory.Langlands.BlochKato.TP.Local.Gap
public import OAI.NumberTheory.Langlands.BlochKato.TP.Local.Badge
public import OAI.NumberTheory.Langlands.BlochKato.TP.Local.Clock
public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Badge
public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Tack
public import OAI.NumberTheory.Langlands.BlochKato.TP.Point.Rank
public import OAI.NumberTheory.Langlands.Cyclo

/-!
# JS and JO output

At p-killed contact windows, two lit actions on sections.
If bands have no compatible lag the joint piece vanishes.
If only i is compatible, on matching tags, a Teichmüller
test is transported through that lag up to low rank.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Local.JS

open Studio _root_.NumberField

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K]
  [MeasurableSpace K] [BorelSpace K]
  {E : Point} {p : ℕ} [Fact p.Prime]

/-- JS inequalities for one contact slot, constant C. -/
structure Verdict (e : Seam K) (l h C t : ℝ) {V : DC E.R}
    (x y : Light p →+* DC.End V) : Prop where
  /-- Phase support if there is no compatible lag. -/
  jo {I J : Gap p} (no : ∀ i, ¬Could l h I J i) :
    (x I.zone.ind * y J.zone.ind).cycles 0 = 0
  /-- Quantitative rank estimate. -/
  adj {I J : Gap p} {i : ℤ} (aligned : Aligned l h I J i)
    {F : GField} (r s : F.G) (g : Gp p) (hue : e.MonoHue F (label p F r s g))
    {f : ℕ} (q : 4 ≤ p^f) (cy : GField.cyclo (p^f - 1) ≤ F)
    {j n : ℕ} (large : C * (t + 1) ≤ (p:ℝ)^j) (small : p^n ≤ p^f)
    {c : TiltO p} (lift : ∃ a : 𝓞 F, F.localCp (base p) a = c.val.sharp) :
    let mask := x I.zone.ind * y J.zone.ind *
      (x (badge p F r).ind * y (badge p F s).ind)
    E.rk (((x (Light.teich (castBy g c)) ^ (p^j*p^n*ex p i) -
      y (Light.teich c) ^ (p^j*p^n*ey p i)) * mask).cycles 0)
      ≤ C * (p:ℝ)^i.natAbs / p^n * E.rk (mask.cycles 0)

def Report {F : Fabric E.R (Paint K)} (wrap : Set ℕ → Paint K → Prop)
    (clock : Clock p F (tack K)) : Prop :=
  ∀ ⦃x y : ℕ⦄, x ≠ y → ∀ (l h b : ℝ), ∃ C : ℝ, 0 < C ∧
    ∀ ⦃e : Seam K⦄, e.Sash l h b → ∀ ⦃t : ℝ⦄, 0 ≤ t →
    ∀ ⦃d⦄, wrap {x, y} d →
    ∀ (sx : F.Seen (timer p (tack K x)) {timer p (tack K x) t, seam x y e} d) (sy),
    Verdict e l h C t ((clock.lit x).act sx) ((clock.lit y).act sy)

end OAI.NumberTheory.Langlands.BlochKato.TP.Local.JS
