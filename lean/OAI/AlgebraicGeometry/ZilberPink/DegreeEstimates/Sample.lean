module

public import OAI.AlgebraicGeometry.ZilberPink.DegreeEstimates.GraphHeight

/-!
# Sampling the period graph
-/

public section

noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.DegreeEstimates

open Period OAI.NumberTheory.Transcendence
open Groups PeriodBounds MarkedSystems Matrix

open Nonstandard ReturnEstimates
open scoped Matrix.Norms.Elementwise

open MumfordTate

lemma ready_voice : ∀ᵂ M, ∀ {X : InternalSystem}, ReadyArea X →
    ∀ {e : ★TensorExpr}, Standard ☆(stock e) → ReadyArea (X.tensorSystem e) := by
  eventually M =>
  rintro X ⟨g,sm,c,hc,safe⟩ e he
  refine ⟨?_, ‡limitedSize_voice sm g e he,c,hc,?_⟩
  · transfer [g]; exact g.tensorSystem e
  · transfer [safe]; exact safe

lemma sample (l : Bridges) : ∀ᵂ M, ∀ {X : InternalSystem}, ReadyArea X → HodgeEstimates X →
    ∀ {e : ★TensorExpr}, Standard ☆(stock e) →
    ∀ {u}, Huge u →
    ∀ {v : ShearRoutes X e}, Poly u ☆‖v‖ →
    ∀ {i : Ix}, StdArity i →
    ∀ {π : Map X i} {j : Patch X} {x : Space i} {r : Chart i},
      ☆(InArea X.X π j r x) → RootPay (.poly u) r →
      ☆(FixesTensor (sym X.X π j r x) e v) →
    ∀ {S : ★(Set (i.α → ℂ))} {b : SpaceMap i (i.sum (X.track e))},
      ☆(S = area X.X π j r x) → ☆(b = horizontal (X.tensorSystem e).X π j (column v)) →
      ∃ y p, IsSample u S b y p := by
  eventually M =>
  intro X a rich e he u hu v poly i hi π j x r area pay keeps S b dom hb

  obtain ⟨f,k,ef,ek⟩ : ∃ (f : Map (X.tensorSystem e) i) (k : Patch (X.tensorSystem e)),
      ☆(f = π) ∧ ☆(k = j) := by transfer; exact ⟨_,_,rfl,rfl⟩
  refine ‡(l.sample) hi hu (‡ready_voice a he)
    (π := f) (j := k) (x := x) ?_ pay ?_ ✧(column v) ?_ ?_ ?_
  · transfer [area,ef,ek]; rw [ef,ek]; exact {area with}
  · transfer [dom,ef,ek]; rw [ef,ek]; exact dom
  · apply poly.of_le
    transfer
    refine (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr (fun a => ?_)
    change ‖(v a : ℂ)‖ ≤ ‖v‖
    simpa only [Complex.norm_intCast, ← Int.norm_eq_abs]
      using norm_le_pi_norm v a
  · transfer [hb,ef,ek]; rw [ef,ek]; exact hb
  intro w le y hy py
  have hw := hu.of_le le
  refine ‡graph_price a.good rich he hw (poly.trans (Poly.self.of_le le) hu.nonneg hw)
    (π := π) (j := j) py ?_ ?_
  · transfer [dom,hy,keeps]
    rw [dom] at hy
    exact ⟨area_sector hy,fun g hg => keeps g (le_sym hy hg)⟩
  · transfer [hb]; rw [hb]

end OAI.AlgebraicGeometry.ZilberPink.DegreeEstimates
