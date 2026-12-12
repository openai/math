module

public import OAI.AlgebraicGeometry.ZilberPink.DegreeEstimates.Match

/-!
# Confluence at the level set
-/

public section

noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.DegreeEstimates

open Period OAI.NumberTheory.Transcendence
open Groups PeriodBounds MarkedSystems Matrix

open Nonstandard ReturnEstimates
open scoped Matrix.Norms.Elementwise

namespace Query

lemma confluence (l : Bridges) : ∀ᵂ M, ∀ {q : Query} {b σ τ θ p v u},
    q.PairedData b σ τ θ p v u → ☆(AG.zcl (q.basin τ p) = q.Z) := by
  eventually M =>
  intro q b σ τ θ p v u d
  obtain ⟨C,cp,gate⟩ := ‡(match_gate l) d
  have a := d.loopData
  have := ‡finite_track d.ready.size d.ready.good d.exp
  have := ‡finite_rank d.ready.size
  obtain ⟨π,j,π',f,ep,ej,ep',ef⟩ :
      ∃ (π : Map q.X q.B) (j : Patch q.X)
        (π' : Selector (q.X.tensorSystem q.e).index q.B) (f : Selector q.N q.B),
        ☆(q.ρ = π) ∧ ☆(q.j = j) ∧ ☆(q.ρ = π') ∧ ☆(Sum.inr = f) := by
    transfer; exact ⟨_,_,_,_,rfl,rfl,rfl,rfl⟩

  have steady := ‡(regular l) (‡ready_voice d.ready d.exp).size d.sizeB d.huge
    d.tiny d.pays cp π' f
  have swing := ‡(moves l) q.X d.exp d.sizeB d.huge d.tiny d.priceV (s := f)
    (by
      transfer [a,ef]
      rw [←ef]
      refine ⟨(q.X.P q.j (p ∘ q.ρ))⁻¹, ?_⟩
      erw [map_inv, ←q.P_eq]
      exact congrArg q.right a.graph_left.symm)

  have w := ‡(forte l) q.X d.ready d.fin.mt d.fin.jet d.sizeB d.huge (π := π) (j := j)
    (by transfer [a,ep,ej]; rw [← ep,← ej]; exact a.seat)
    d.pays d.low d.tiny d.exp (f := f) d.priceV cp
    (by
      transfer [a,ep,ej,ef]
      rw [← ep,← ej,← ef]
      erw [← q.P_eq]
      exact a.periodValue)
    (by transfer [gate]; exact gate.intertwines)
    (by transfer [gate,ep,ej]; rw [← ep,← ej]; exact gate.cuts.keeps)

  transfer [a,gate,ep,ej,ep',ef,steady,swing,w]
  rw [← ep,← ej,← ef] at w
  rw [← ep',← ef] at steady
  rw [← ef] at swing
  exact a.basin_eq gate steady swing w

end Query
end OAI.AlgebraicGeometry.ZilberPink.DegreeEstimates
