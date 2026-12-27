module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.PaddingCut
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Seam.Nulls
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Profile.Decay
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Profile.Bounds

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2

/-!
# Cutoff convergence and controlled growth of seam energy
-/

open _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound Filter Topology

namespace Seam

lemma tendsto_energy_sub_cut (p : Seam) :
    Tendsto (fun T => (p - p.cut T).energy) atTop (𝓝 0) := by
  obtain ⟨F, hF⟩ := p.level
  exact Profile.tendsto_energy_zero_of_decayNorm (F := F) (by norm_num : 0 < (1:ℝ)/2)
    (.of_forall (fun T => hF.sub (cut_atLevel hF T)))
    (.of_forall (fun T => (p - p.cut T).smooth.hasDecay le_rfl))
    (p.tendsto_cut_tail_norm le_rfl 1)

lemma tendsto_energy_cut_sub (p : Seam) :
    Tendsto (fun T => (p.cut T - p).energy) atTop (𝓝 0) :=
  p.tendsto_energy_sub_cut.congr (fun T => by
    rw [← neg_sub (p.cut T), toProfile_neg, Profile.energy_neg])

lemma tendsto_energy_cut (p : Seam) :
    Tendsto (fun T => (p.cut T).energy) atTop (𝓝 p.energy) :=
  Profile.tendsto_energy_of_sub p.bv (.of_forall (fun T => (p.cut T).bv))
    p.tendsto_energy_cut_sub

lemma tendsto_energy_add_cut (p q : Seam) :
    Tendsto (fun T => (p + q.cut T).energy) atTop (𝓝 (p+q).energy) := by
  refine Profile.tendsto_energy_of_sub (p+q).bv (.of_forall (fun T => (p+q.cut T).bv)) ?_
  simpa using q.tendsto_energy_cut_sub

variable {I : Type} {u : I → ℝ} {p q : I → Seam} {a : ℝ}

lemma CtrlDecay.energy (hp : CtrlDecay u p a) (ha : 0 < a)
    (hl : ∃ F, ∀ i, (p i).AtLevel F) :
    ExpLin u (fun i => (p i).energy) := by
  obtain ⟨F,hF⟩ := hl
  obtain ⟨C,_,h⟩ := Profile.energy_le_decayNorm F ha
  refine ((ExpLin.const u C).mul ((hp.norm 1).pow 2)).of_le' (fun i => ?_)
  rw [abs_of_nonneg (p i).energy_nonneg]
  exact h _ (hF i) (hp.decay i)

lemma _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Controlled.energy (hp : Controlled u p) :
    ExpLin u (fun i => (p i).energy) :=
  (hp.seam_decay_of_le le_rfl).energy (by norm_num) hp.seam_level

lemma _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Controlled.seam_cross (hp : Controlled u p) (hq : Controlled u q) :
    ExpLin u (fun i => (p i).cross (q i)) :=
  ((hp.add hq).energy.sub hp.energy).sub hq.energy

end Seam

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2
