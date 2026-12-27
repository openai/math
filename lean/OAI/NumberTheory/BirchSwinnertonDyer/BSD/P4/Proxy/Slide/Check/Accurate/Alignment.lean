module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Proxy.Slide.Check.Check
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Interp.Low

/-!
# Calibrated probes through all source marks
-/

public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Proxy.Slide.Check
open Masks Interp Interp.Propagation BSD.Common Filter


open CategoryTheory
open scoped BSD.Common.Analytic
variable {T : Tower} {S : DivTable T} {ι : Type} {U : ι → DivTable T} {Y : Sch ℚ}
  {u : T.O ⟶ Y.bc (algebraMap ℚ (AlgebraicClosure ℚ))}
  {p : Param} {P : Package S U u} {σ : Emb} {n : ℕ+}
  {bad : Set (S.Index n)} {c : S.Index n → (P.back σ).scene.D → ℂ}


lemma Accurate.sources {i : ι} {z : (U i).Index n → ℂ} (h : Accurate p P σ bad c z)
    (a : S.Index n) :
    ∃ g f, Calibrated p P σ bad c g f ∧ (P.back σ).source.Touches g a := by
  obtain ⟨g,hg,ha⟩ := Tower.thru (P.visits_src σ) a
  obtain ⟨b⟩ : Nonempty (U i).I := inferInstance
  have e : (T.p n).app σ (g (((P.back σ).dest i).d b 0)) = (U i).here σ b := by
    rw [hg.2,(U i).here_eq,P.visits σ i b]
  obtain ⟨b,rfl,hb⟩ := (U i).fiber_index b e
  obtain ⟨g',f,hf,hb',_⟩ := h b
  obtain rfl := Tower.unique hg hf.lift (hb.trans (Eq.symm hb'))
  exact ⟨_,_,hf,ha⟩

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Proxy.Slide.Check
