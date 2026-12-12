module

public import OAI.AlgebraicGeometry.ZilberPink.DegreeEstimates.ComparisonProblem

/-!
# Entering the second area
-/

public section

noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.DegreeEstimates

open Period OAI.NumberTheory.Transcendence
open Groups PeriodBounds MarkedSystems Matrix

open Nonstandard ReturnEstimates
open scoped Matrix.Norms.Elementwise

namespace Query

structure PairedData [M : World] [Arith M]
    (q : Query) (b : ★ ℕ) (σ : Chart q.A) (τ θ : Chart q.B) (p : Space q.B)
    (v : q.Notes) (u : ★ ℝ) : Prop extends q.Profile b where
  loopData : ☆(q.PairedAreas b σ τ θ p v)
  huge : Huge u
  priceV : Poly u (vnorm v)
  pays : Pays (.poly u) p
  low : Captures (.low u) τ p
  tiny : Captures (.tiny u) θ p

lemma enter (l : Bridges) : ∀ᵂ M, ∀ {q : Query} {b}, q.Profile b →
    ∀ {σ : Chart q.A} {x : Space q.A} {v : q.Notes}, ☆(q.First σ x v) →
      ∀ {u}, Huge u → Poly u (vnorm v) → RootPay (.poly u) σ →
        ∃ τ θ p, q.PairedData b σ τ θ p v u := by
  eventually M =>
  intro q b a σ x v first u hu vp pay
  obtain ⟨π,j,w,ep,ej,ew⟩ : ∃ (π : Map q.X q.A) (j : Patch q.X) (w : ShearRoutes q.X q.e),
      ☆(q.π = π) ∧ ☆(q.j = j) ∧ ☆(w = v) := by transfer; exact ⟨_,_,_,rfl,rfl,rfl⟩
  obtain ⟨y,p,k⟩ := ‡(sample l) a.ready a.fin.mt a.exp hu (v := w)
    (vp.of_le (by transfer [ew]; rw [ew]; exact le_rfl)) a.size
    (π := π) (j := j) (x := x)
    (by transfer [first,ep,ej]; rw [← ep,← ej]; exact first.area) pay
    (by transfer [first,ep,ej,ew]; rw [← ep,← ej,ew]; exact first.tensorDetector.keeps)
    (S := ✧(q.Zq σ x)) (b := ✧(q.graph v))
    (by transfer [ep,ej]; rw [← ep,← ej])
    (by transfer [ep,ej,ew]; rw [← ep,← ej,ew]; rfl)
  obtain ⟨τ,low⟩ := ‡(l.captures) a.sizeB (strongLow hu) p
  obtain ⟨θ,tiny⟩ := ‡(l.captures) a.sizeB (strongTiny hu) p
  have sub := ‡(l.inclusion) a.sizeB hu low tiny
  have r := ‡(l.records) a.sizeB (strongTiny hu) tiny (a.std.add standard_one)
  refine ⟨τ,θ,p,a,?_,hu,vp,k.poly,low,tiny⟩
  have req := a.req
  have m := k.maps τ low
  have hy := k.mem
  have e := k.val
  have hl := low.mem
  have ht := tiny.mem
  transfer [req,first,m,hy,e,hl,ht,sub,r]
  subst p
  refine ⟨req,first.toInitialEstimate.repoint hy,rfl,?_,hl,ht,sub,r⟩
  change Set.MapsTo _ (q.Zq σ y) _
  rw [OptimizationInput.Zq, area_eq hy]
  exact m

end Query
end OAI.AlgebraicGeometry.ZilberPink.DegreeEstimates
