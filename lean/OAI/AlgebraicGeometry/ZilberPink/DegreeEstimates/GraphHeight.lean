module

public import OAI.AlgebraicGeometry.ZilberPink.DegreeEstimates.AreaReturn
public import OAI.AlgebraicGeometry.ZilberPink.DegreeEstimates.Intertwiner
import OAI.AlgebraicGeometry.ZilberPink.Period.Place

/-!
# Horizontal graph prices
-/

public section

noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.DegreeEstimates

open Period OAI.NumberTheory.Transcendence
open Groups PeriodBounds MarkedSystems Matrix

open Nonstandard ReturnEstimates
open scoped Matrix.Norms.Elementwise

open MumfordTate

abbrev Patch [M : World] (X : InternalSystem) := ★X.X.patch
abbrev Map [M : World] (X : InternalSystem) (i : Ix) := ★(X.i → i.α)
abbrev ShearRoutes [M : World] (X : InternalSystem) (e : ★TensorExpr) := ★(e.idx X.X.n → ℤ)

lemma to_mark : ∀ᵂ M, ∀ {X : InternalSystem}, ☆(X.X.Good) →
    ∀ {i} {π : Map X i} {j : Patch X} {x : Space i} {l}, Pays l x →
      ☆(x ∘ π ∈ X.X.U j) →
      ∃ s : ★X.X.H.Mark, ☆(s = X.X.lift j (x ∘ π)) ∧ ☆(X.X.Here s) ∧
        Pays (i := X.index) l ☆(X.X.place s) := by
  eventually M =>
  intro X g i π j x l pay mem
  obtain ⟨p,ep⟩ : ∃ p : ★((⬡X.index).α → i.α), ☆(p = π) := by
    transfer; exact ⟨_,rfl⟩
  obtain ⟨s,e,k⟩ : ∃ s : ★X.X.H.Mark, ☆(s = X.X.lift j (x ∘ π)) ∧ ☆(X.X.Here s) := by
    transfer [mem,g]; exact ⟨_, rfl, g.here_lift mem⟩
  refine ⟨s,e,k,‡Pays.proj p pay ?_⟩
  transfer [g,e,ep,mem]
  rw [e,ep]
  exact g.section_lift _ _ mem

lemma graph_price : ∀ᵂ M, ∀ {X : InternalSystem}, ☆(X.X.Good) → HodgeEstimates X →
    ∀ {e : ★TensorExpr}, Standard ☆(stock e) →
    ∀ {u}, Huge u →
    ∀ {v : ShearRoutes X e}, Poly u ☆‖v‖ →
    ∀ {i} {π : Map X i} {j : Patch X} {x : Space i}, Pays (.poly u) x →
      ☆(x ∘ π ∈ X.X.U j ∧ FixesTensor (piece X.X π j x).mt e v) →
      ∀ {p : Space (i.sum (X.track e))},
        ☆(p = horizontal (X.tensorSystem e).X π j (column v) x) → Pays (.poly u) p := by
  eventually M =>
  intro X g rich e he u hu v poly i π j x pay h p ep
  obtain ⟨s,eq,here,ps⟩ := ‡to_mark g (π := π) (j := j) pay (by transfer [h]; exact h.1)
  have right := rich.comparison hu he here ps poly
    (by transfer [h,eq]; rw [eq]; exact h.2)
  apply ‡pays_join
  · exact (congrArg (Pays _) (by transfer [ep]; rw [ep]; rfl)).mp pay
  · refine (congrArg (Pays _) ?_).mp right
    transfer [ep,eq]
    rw [ep,eq]
    change _ = (((X.tensorSystem e).X.P j _)⁻¹.val *ᵥ column v)
    exact congrArg (fun z : GL _ ℂ => z⁻¹.val *ᵥ column v) (pan_P X.X.V e _).symm

end OAI.AlgebraicGeometry.ZilberPink.DegreeEstimates
