module

public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.FrequencyGraph
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Goal
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.ReadingJetsThroughBore


open OAI.Analysis.AsymptoticField.AnalyticDisc
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace HarmonicTransfer

open Analysis.AsymptoticField Cap Set HarmonicTransfer.Frame
open scoped FastPack

variable [Scale]

/-- Data for a predetermined contribution: auxiliary partners, varying with
time and space (axial dependence), and a time-dependent 'gap' for an axial
contribution. Along with the primary lines this backdrop will give a jet bias. -/
class Backdrop [Capacity] where
  aux : trios.Idx → TrigonometricField slab
  aux_root (i) : i.2 = 0 → aux i = 0
  aux_short (i) : ∀ x ∈ slab.dom, ‖W‖ < ‖x.2‖ → aux i x = 0
  aux_size (i) : ‖aux i‖ ≤ Real.exp (0.8 * Ex.g)
  aux_rateT (i) : (aux i).Rate et (fun _ => ‖sig‖)
  aux_rateZ (i) : (aux i).Rate ez (fun _ => ‖rho‖)
  gap : TrigonometricField timeTile
  gap_size : ‖gap‖ ≤ Real.exp (2 * Ex.g)
  gap_slow : Slow .narrow gap
  gap_real : star gap = gap

/-- Adjustable partner signals. -/
abbrev Partner (r : FrequencyGraph) := r.Idx → TrigonometricField timeTile

namespace FrequencyGraph
variable (r : FrequencyGraph)

/-- Admissibility: small, slow, only using root slots. -/
def partnerBox (w : Width) : Set (Partner r) :=
  {b | ‖b‖ ≤ Real.exp (-0.499 * Ex.g) ∧ (∀ i, Slow w (b i)) ∧
    (∀ i, i.2 ≠ 0 → b i = 0)}

theorem partnerBox_narrow (w) : r.partnerBox .narrow ⊆ r.partnerBox w :=
  fun _ h => ⟨h.1, fun i => (h.2.1 i).of_narrow w, h.2.2⟩

theorem partner_box (w) : IsBox (r.partnerBox w) := by
  let s := {b : Partner r | ‖b‖ ≤ Real.exp (-0.499 * Ex.g) ∧ ∀ i, Slow w (b i)}
  have eq : r.partnerBox w = s ∩ {b | ∀ i, i.2 ≠ 0 → b i = 0} :=
    Set.ext fun _ => and_assoc.symm
  rw [eq]
  refine (signal_box _ (Real.exp_pos _).le).inter_closed ?_ ?_
  · exact ⟨fun _ _ => rfl,
      fun _ _ hf hg i hi => by rw [Pi.add_apply, hf i hi, hg i hi, add_zero],
      fun _ _ _ hf i hi => by rw [Pi.smul_apply, hf i hi, smul_zero]⟩
  · simp only [Set.ofPred_forall]
    exact isClosed_iInter fun i => isClosed_iInter fun _ =>
      isClosed_eq (continuous_apply i) continuous_const

end FrequencyGraph

variable [Meters]

/-- Primary/partner cross-wave beat response (linear in the partner). -/
def FrequencyGraph.cross {d : ℕ} (r : FrequencyGraph) (l : ObsKey d) (b : r.Idx → 𝓒) : 𝓡 :=
  ∑ i, let beat := r.primary i - r.partner i
       let m := Label.m beat
       let k := fixed (Label.h beat)
       2 / |fixed (TL.a (r.line i))| * cpowN (Ex.g / 2) * 2 *
         cre (star (b i) * ((if m = 0 then 1 else cI * k) * probeSym l m k))

variable [Capacity]

/-- Pointwise size control for the returned partner, also useful e.g. before
time zero when a goal is tiny. -/
def PartnerSmall (b : Partner trios) (p : Goal) : Prop :=
  ∀ t ∈ timeTile.dom, ∀ r, Real.exp (-0.7 * Ex.g) ≤ r →
    (∀ l, ‖emissionTimescale * cre (p l t)‖ ≤ r) →
    ∀ i, ‖b i t‖ ≤ Real.exp (-(Ex.g / 2)) * r

end HarmonicTransfer

end

end OAI.MathematicalPhysics.NavierStokes
