module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Mikado.Descends

/-!
# Thermal descent at saturation of blade ranks
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Mikado

open Function Tower
open scoped ENNReal

variable {E : Point} {Ω : Type} {U : Ultrafilter Ω} {α : Ω → ℝ≥0∞} {μ : Ω → Cardinal.{0}}

variable (P : Point.Transfer (fun _ => E) U α μ) (k : Ω → ℕ)
  {X : Tower E.R} {p : ℕ}

/-- Test submodule on scanned vertices. -/
abbrev test (D : Blades E.R) : Submodule P.target.R (scan P k D.T) :=
  (P.grindstone D k).K

lemma test_range (D : Blades E.R) : test P k D = (scanned P k D.result).range := by
  unfold test Point.Transfer.grindstone
  rw [P.hilt_K]
  simp only [← D.range_result, P.submodule_range]

variable {P k} (d : Optic p P k) {D : Blades E.R} (h : D.Valid p)

include h

lemma result_thin : D.relation.ker.obj.Thin p :=
  let af := h.A.prod h.F
  let epi := h.A_epi.prod h.F_epi
  af.ker h.B_stone _ (D.relation.ker_budget ⟨af.budget, epi⟩ h.B_budget)

include d

lemma test_compact : P.target.Compact (test P k D : Set (scan P k D.T)) := by
  rw [test_range]
  exact (d.stone (result_thin h)).linear_range _

variable [Fact p.Prime] (hx : X.Thin p) (f : X.L p →ₗ[E.R] D.T.L p)
include hx

theorem test_equiv (cover : (D.L p).K ≤ f.range)
    (sat : P.target.length (test P k D) = P.target.length (scan P k X)) :
    ∃ e : scan P k X ≃ₗ[P.target.R] (test P k D),
      Descends P k f ((test P k D).subtype ∘ₗ e.toLinearMap) := by
  obtain ⟨g,dg⟩ := Descends.exists_descent d hx h.T f
  have c : test P k D ≤ g.range := by
    rw [test_range]
    exact dg.cover d h.T (result_thin h) _ ((D.range_result_L p).trans_le cover)
  obtain ⟨rg,inj⟩ := range_eq_of_cover (d.stone hx) g (d.finite hx) (d.stone h.T)
    _ (test_compact d h) c sat
  let a := g.codRestrict (test P k D) (fun x => rg ▸ LinearMap.mem_range_self g x)
  have b : Bijective a := by
    refine ⟨fun _ _ e => inj (congrArg Subtype.val e), fun y => ?_⟩
    obtain ⟨x,hx⟩ := c y.prop
    exact ⟨x,Subtype.ext hx⟩
  exact ⟨LinearEquiv.ofBijective a b, dg⟩

lemma test_equiv_unique {e e' : scan P k X ≃ₗ[P.target.R] (test P k D)}
    (he : Descends P k f ((test P k D).subtype ∘ₗ e.toLinearMap))
    (he' : Descends P k f ((test P k D).subtype ∘ₗ e'.toLinearMap)) : e = e' :=
  LinearEquiv.ext fun x => Subtype.ext (DFunLike.congr_fun (he.unique d hx h.T he') x)

end OAI.NumberTheory.Langlands.BlochKato.TP.Mikado
