module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.PaddingControl
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Profile.Mass
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.PaddingBasic

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2

/-!
# Twist geometry masses for seams

`mass p` is definitionally `p.mu`, and `mass (rev p) = p.nu`. We do not rewrite
with `mass_eq` by default (to facilitate use of abstract twist APIs).
-/

namespace Profile.HasDecay

variable {a : ℝ} {p : Profile}

lemma abs_mu_le (h : p.HasDecay a) (ha : 1 / 2 < a) :
    |p.mu| ≤ p.decayNorm a 0 * (2 / (a - 1 / 2)) :=
  p.abs_mu_le.trans (h.bound.mu_abs_le ha)

lemma abs_nu_le (h : p.HasDecay a) (ha : 1 / 2 < a) :
    |p.nu| ≤ p.decayNorm a 0 * (2 / (a - 1 / 2)) :=
  p.abs_nu_le.trans (h.bound.nu_abs_le ha)

end Profile.HasDecay

namespace Seam

instance : Mass Seam ℝ where
  mass :=
    { toFun := fun p => p.mu
      map_zero' := Profile.mu_zero
      map_add' := fun _ _ => Profile.mu_add ..
      monotone' := fun _ _ h => Profile.mu_mono h }

variable (p : Seam)

lemma mass_eq : mass p = p.mu := rfl
lemma mass_rev : mass (rev p) = p.nu := p.mu_transpose

lemma mass_smul (c : ℝ) : mass (c • p) = c * mass p := p.mu_smul c

lemma mu_pos {p : Seam} (hp : 0 < p) : 0 < p.mu :=
  Profile.mu_pos hp p.continuous

lemma nu_pos {p : Seam} (hp : 0 < p) : 0 < p.nu :=
  Profile.nu_pos hp p.continuous

end Seam

open _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound

variable {I : Type} {u : I → ℝ} {p : I → Seam}

lemma Controlled.seam_mu (hp : Controlled u p) : ExpLin u (fun i => (p i).mu) := by
  obtain ⟨a, ha, h⟩ := hp.seam_decay
  exact ((h.norm 0).mul (ExpLin.const u _)).of_le' (fun i => (h.decay i).abs_mu_le ha)

lemma Controlled.seam_nu (hp : Controlled u p) : ExpLin u (fun i => (p i).nu) := by
  obtain ⟨a, ha, h⟩ := hp.seam_decay
  exact ((h.norm 0).mul (ExpLin.const u _)).of_le' (fun i => (h.decay i).abs_nu_le ha)

instance : ControlsMass Seam where
  mass_control := Controlled.seam_mu

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2
