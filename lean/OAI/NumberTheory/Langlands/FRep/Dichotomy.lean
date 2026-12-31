module

public import OAI.NumberTheory.Langlands.WeightsTheory
public import OAI.NumberTheory.Langlands.FRep.FactorsBase
import OAI.NumberTheory.Langlands.FRep.WeightsBasic

/-!
# Mixed weight dichotomy
-/

public section

namespace OAI.NumberTheory.Langlands.FRep

open Filter

variable {F : Type} [Field F] [NumberField F] {p : ℕ} [Fact p.Prime]
  {X : FRep (QpBar p) (AbsGal F)} {ι : QpBar p ≃+* ℂ}

theorem HasWeightFiltration.pure_or_cut (h : X.HasWeightFiltration ι) :
    (∃ j, X.HasWeight ι j) ∨ ∃ j, X.weightFil ι j ≠ ⊥ ∧ X.weightFil ι j ≠ ⊤ := by
  obtain ⟨a, ha⟩ := h.lower.exists
  obtain ⟨b, hb, hab⟩ := (h.upper.and (eventually_ge_atTop a)).exists
  obtain ⟨j, ⟨hj, htop⟩, least⟩ := Int.exists_least_of_bdd
    (P := fun w => a ≤ w ∧ X.weightFil ι w = ⊤)
    ⟨a, fun _ hw => hw.1⟩ ⟨b, hab, hb⟩
  by_cases hbot : X.weightFil ι (j - 1) = ⊥
  · have hw := (h.cut j).low
    have hw' := (h.cut (j - 1)).high
    rw [htop, X.sub_top.weightsIn_iff] at hw
    rw [hbot, X.quot_bot.weightsIn_iff] at hw'
    exact Or.inl ⟨j, weightsIn_singleton.mp ((hw.inter hw').mono
      (fun k ⟨(hk : k ≤ j), (hk' : j - 1 < k)⟩ => show k = j by omega))⟩
  have : a ≤ j - 1 := by
    by_contra! hn
    exact hbot (bot_unique ((X.weightFil_mono ι hn.le).trans ha.le))
  exact Or.inr ⟨j - 1, hbot, fun e => by have := least _ ⟨this, e⟩; omega⟩

/-- Either the coefficient is semisimple or it has a nontrivial subobject
with no common simple constituent with the quotient. -/
theorem Geometric.dichotomy [PeriodRings] [WeightFiltrationTheory] (hX : X.Geometric)
    (ι : QpBar p ≃+* ℂ) :
    X.Semisimple ∨ ∃ U V : FRep (QpBar p) (AbsGal F),
      U.SES X V ∧ 0 < U.dim ∧ 0 < V.dim ∧ ∀ i ∈ U.factors, i ∉ V.factors := by
  rcases (hX.mixed ι).pure_or_cut with ⟨w, hw⟩ | ⟨j, h₁, h₂⟩
  · exact .inl (hX.pure_semisimple hw)
  refine Or.inr ⟨_, _, X.ses_sub_quot (X.weightFil ι j), ?_, ?_, ?_⟩
  · rwa [Nat.pos_iff_ne_zero, Ne, dim_sub_eq_zero]
  · rwa [Nat.pos_iff_ne_zero, Ne, dim_quot_eq_zero]
  · intro i ha hb
    have c := (hX.mixed ι).cut j
    rw [mem_factors] at ha hb
    have hh := (c.low.of_isSubquotient ha).inter (c.high.of_isSubquotient hb)
    obtain ⟨w, (hle : w ≤ j), hgt⟩ := hh.nonempty i.simple_out.dim_pos
    exact not_lt_of_ge hle hgt

end OAI.NumberTheory.Langlands.FRep
