module

public import OAI.NumberTheory.BSD.RADCOM.C02.TPM.Defs
import OAI.NumberTheory.BSD.RADCOM.C02.TPM.Fixed

/-! Speed of width convergence (for Dusk.Fast) -/

noncomputable section
open OAI.NumberTheory.RankCircuits OAI.NumberTheory.Transcendence.Tensor Filter Topology

namespace OAI.NumberTheory.BSD.RADCOM.TPM

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {D : Deck E}

variable {K : Type} [Field K]

lemma share {F I : Type} [Field F] (e : K →+* F) :
    e ∘ shared I Bool K = shared I Bool F := by
  ext
  simp [shared]

variable [NumberField K] {B : Board D K} {u : Ultrafilter ℕ+} {q : FinPlace K}

lemma Sample.cost_log (s : Sample B u (.fin q))
    {X : Type} [Finite X] (L : Layout D.S.Site X) (T : X → K) :
    Tendsto (fun i : B.Packet (.fin q) =>
      Real.log i.1 * (i.2.cost L T - B.cost L T)) s.f (𝓝 0) := by
  have hu : Tendsto (fun t : ℕ+ => (t : ℝ)) u atTop := by
    rw [← s.fst]
    exact tendsto_map'_iff.mpr s.tendsto_real
  exact s.rate _ (fun t => Real.log_nonneg (by exact_mod_cast t.2))
    (Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp hu) L T

public lemma Sample.width_rate (s : Sample B u (.fin q)) (A : Finset D.S.Site) :
    Tendsto (fun i => i.price.width A) s.rep.f (𝓝 (B.cold.width A)) ∧
    Tendsto (fun i => (i.price.width A - B.cold.width A) * Real.log i.t) s.rep.f (𝓝 0) := by
  let L := Layout.shared (Subtype.val : A → D.S.Site) Bool
  let T := shared A Bool K
  constructor
  · refine tendsto_map'_iff.mpr ?_
    have h := (s.tendsto_cost L T).div_const (Real.log 2)
    simp only [Panel.cost, Primer.cost, T, share] at h
    exact h
  · refine tendsto_map'_iff.mpr ?_
    have h := (s.cost_log L T).div_const (Real.log 2)
    simp only [Panel.cost, Primer.cost, T, share, zero_div] at h
    refine h.congr fun i => ?_
    rw [Function.comp_apply, QPrice.width, QPrice.width, ← sub_div, mul_comm _ (Real.log _),
      ← mul_div_assoc]
    rfl

end OAI.NumberTheory.BSD.RADCOM.TPM
