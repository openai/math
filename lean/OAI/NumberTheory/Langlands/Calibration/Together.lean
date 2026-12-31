module

public import OAI.NumberTheory.Langlands.Calibration.Optimal
import OAI.NumberTheory.Langlands.AFExact

/-!
# Realizing probes together with optimal map

Separate here so that module can
reexport it along with proving global wedge via buffered wedge
(the latter using the lemma).
-/

public section
noncomputable section

namespace OAI.NumberTheory.Langlands.Calibration

open ActionA Law

variable {C : TriCat.{0}}
variable {A : Ac.{0}} [Tensor A] [Abel A] [Measured A] [TensorMeasured A]
  {S : ActionA C.ac A} [EnvelopeAPI]

lemma together (join : JoinPrinciple A) {u v : C → ℝ}
    (h : Probe S u) (k : Probe S v) :
    ∃ (D : Ac.{0}) (_ : Abel D) (_ : Measured D) (T : ActionA D A)
      (F G : ModFun S T) (t : ModTrans F G),
      T.IsRealizable ∧ Optimal t ∧ F.toAF.Cohom ∧ G.toAF.Cohom ∧
      (∀ X, len D (F.toAF.sample X) = u X) ∧
      ∀ X, len D (G.toAF.sample X) = v X := by
  obtain ⟨_, _, _, _, F, f, _, hf, l⟩ := h.model
  obtain ⟨_, _, _, _, G, g, _, hg, m⟩ := k.model
  obtain ⟨_, _, _, _, i, j, t, r, _, a, b, opt⟩ := exists_optimal join f g F G
  refine ⟨_, _, _, _, _, _, t, r, opt, fun _ _ _ _ _ h => ?_, fun _ _ _ _ _ h => ?_,
    fun X => (a.len_eq _).trans (l X), fun X => (b.len_eq _).trans (m X)⟩
  · exact a.exact.map_exact (hf h)
  · exact b.exact.map_exact (hg h)

end OAI.NumberTheory.Langlands.Calibration
