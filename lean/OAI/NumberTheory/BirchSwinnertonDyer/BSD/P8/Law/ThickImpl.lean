module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.AV.ThickDefs
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.Law.Line
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.Law.RuleMaker
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.Law.Mail
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.Law.Often
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Kills
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS.Residual

/-!
# Simultaneous stability at large ℓ
-/

public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.Law

open Common BSDSpec BSDSpec.Abelian BSDSpec.P8.Law BSDSpec.Conductor
open _root_.CategoryTheory CategoryTheory Filter _root_.Function Function Set


theorem often_residual {F : Type} [Field F] [NumberField F] (A : AV F) :
    ∀ᶠ p in cofinite, SS A p ∧ Lifts A p := by
  filter_upwards [A.residual_faltings] with p hp
  refine ⟨ss_of_projectors A p ?_, hp.2⟩
  intro H h
  obtain ⟨u,e⟩ := hp.1 H h
  exact ⟨_, GS.short_ρₙ p.val u, e⟩

theorem Ground.thick {A : AV ℚ} {P : Biext A.toGS A.toGS} {p : Nat.Primes}
    (h : Ground P p) (hs : SS A p) (hl : Lifts A p)
    (hd : A.Direction P p) : A.Thick p := by
  obtain ⟨b,hb,s,e⟩ := hd
  let B : symmetricForms p (A.ShortMW p.val) := ⟨b,s⟩
  obtain ⟨t,ht⟩ := h.rules
  refine ⟨special t, clopen_special t, special_conj t,
    fun _ hf => (mem_split ..).mp hf.1, ?_, ?_⟩
  · intro q hg hq hf
    have hq := (eligible_iff ..).mpr ⟨hg,hq⟩
    exact h.tower hq ((ht.minimal _ hq).mpr hf.2.2)
  · intro _ _ μ _ _
    exact special_bound t μ B hb (h.shift hs t B (hl.paired P B e)) h.rank

theorem often_thick (A : AV ℚ) (P : Biext A.toGS A.toGS)
    (hd : P.IsDuality) (hs : P.IsAdjoint P.flip (𝟙 _) (𝟙 _)) :
    ∀ᶠ p in cofinite, Scalar A p → A.Direction P p → A.Thick p := by
  filter_upwards [often_odd, A.eventually_componentUnit, often_clean A, often_residual A]
    with _ hp hc ha hr h
  exact Ground.thick ⟨hp,hd,hs,hc,ha,h⟩ hr.1 hr.2

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.Law
