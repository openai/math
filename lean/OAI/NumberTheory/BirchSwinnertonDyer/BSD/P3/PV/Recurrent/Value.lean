module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.PV.Fold
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Dyad.Wide
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Potential.Density
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.PV.Local
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Potential.Subharmonic.API

/-! # Torsion and approximate values -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.PV

open _root_.CategoryTheory CategoryTheory Limits
open TopologicalSpace Filter
open Vol ArcCat Germ

variable {S : Probe} [S.Saturated] {U : Opens ℂ}

open Dyad Paired Potential P4.Fold
open scoped ENNReal Topology

namespace Recurrent

variable {F : plane S} (h : Recurrent F) {z : ℂ}

include h in
private lemma key (hb : Regularity F) :
    Key (ensemble F).fold (fun w => ((ensemble F).d w).p) z := by
  apply (h.concert z).key
  obtain ⟨_,hg,ex,ok⟩ := hb.polar
  obtain ⟨w,h₁,h₂⟩ := (Eventually.and ((hg.ae_ne_bot ex).filter_mono (ap_le_ae z))
    (ap_le_nhds z (Metric.ball_mem_nhds z zero_lt_one))).exists
  exact ⟨w,h₂,(ok _ h₁).1⟩

variable (hb : Regularity F) (hac : Acyclic (h.fiber z)) {s : Set ℂ} (hs : s ∈ 𝓝 z)
  (hw : WidePair (fun w : s => h.fiber w))
include hb hac hs hw

/-- Supply sequence also for intrinsic characterization of torsion. -/
theorem approximations :
    ∃ a : ℕ → ℂ, WidePair (h.fiber ∘ a) ∧ TightFill (h.fiber ∘ a) ∧
      (∀ n i, IsIso ((h.fiber (a n)).blocks.p i)) ∧
      (∀ n i, Det.Pivot ((h.fiber (a n)).blocks.p i)) ∧
      (∀ t i, Tendsto (β := parity (lanes F.R) i ⟶ parity (lanes F.R) (Tag.dst t i))
          (fun n => (h.fiber (a n)).blocks.get t i) atTop (𝓝 ((h.fiber z).blocks.get t i))) := by
  have k := h.key (z := z) hb
  obtain ⟨a,ha,hf,mem,ball,fin,_⟩ := k.select hac hs (fun _ => True)
    (Eventually.of_forall (fun _ => trivial)).frequently
  exact ⟨a, hw.reindex (fun n => ⟨_,mem n⟩), hf,
    fun n => (k.diagonal (ball n)).regular_iff.mpr (fin n),
    fun n => (k.diagonal (ball n)).nuclear,
    fun t i => (k.tuned.continuousAt t i).tendsto.comp ha⟩

/-- Approximate limit. Exponential means and absence of curvature
atom then follow from the scalar `HasCurvature.exp_mean`. -/
theorem value : Tendsto (Φ F) (ap z) (𝓝 (τ (h.fiber z))) := by
  apply (h.key hb).value hac hs
  exact fun a ha mem => WidePair.tame_of_conv (h.fiber z) (fun n => (h.fiber (a n)).blocks)
    (fun n => (h.fiber (a n)).isDiff) (hw.reindex (fun n => ⟨_,mem n⟩))
    (fun t i => ((h.concert z).tuned.continuousAt t i).tendsto.comp ha)

end Recurrent
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.PV
