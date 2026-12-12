module

public import OAI.AlgebraicGeometry.ZilberPink.DegreeEstimates.Descent

/-!
# TileBounds
-/

public section

noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.DegreeEstimates

open Period OAI.NumberTheory.Transcendence
open Groups PeriodBounds MarkedSystems Matrix

open Nonstandard ReturnEstimates
open scoped Matrix.Norms.Elementwise

namespace Query

lemma answer (l : Bridges) : ∀ᵂ M, ∀ {q : Query} {b}, q.Profile b →
    ∀ m, ¬ Standard m → ☆(q.Answer m) := by
  eventually M =>
  intro q b a m hm
  have req := a.req
  obtain ⟨σ,x,v,h⟩ : ∃ (σ : Chart q.A) (x : Space q.A) (v : q.Notes),
      ☆(q.First σ x v) := by transfer [req]; exact req.first
  obtain ⟨price,vp⟩ := ‡(limited l) a h
  have hu : Huge (m : ★ ℝ) :=
    (huge_iff (by transfer; positivity)).mpr fun k => hm k.standard
  have away : ☆(q.Z.Finite) → ☆(q.Away m (q.mark x)) := by
    intro fin
    have pay := ‡(l.small_point) a.size (x := x) (‡first_bill h price.limited price.limited)
      (by transfer [h]; exact h.area.mem) (by transfer [h,fin]; rwa [h.models])
    obtain ⟨π,j,ep,ej⟩ : ∃ (π : Map q.X q.A) (j : Patch q.X),
        ☆(q.π = π) ∧ ☆(q.j = j) := by transfer; exact ⟨_,_,rfl,rfl⟩
    have k := ‡gap a.ready.good a.fin.mt a.exp a.cost hu (π := π) (j := j) pay
      (by transfer [ep,ej,h]; rw [← ep,← ej]; exact h.area.sector)
    transfer [ep,ej,k]; rw [← ep,← ej] at k; exact k
  have bill := (‡standard_pow (standard_ofNat 3) price).lt_of_not hm
  have note := vp.lt hu
  transfer [req,h,bill,note,away]
  exact req.answer h bill.le note.le away

end Query

theorem finale (l : Bridges) : TileBounds := by
  unfold TileBounds Individual
  eventually M =>
  intro q b hb req fin
  exact ‡(Query.answer l) (‡Query.profile q hb req fin)

end OAI.AlgebraicGeometry.ZilberPink.DegreeEstimates
