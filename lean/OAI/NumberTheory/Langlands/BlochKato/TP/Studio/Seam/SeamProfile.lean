module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Seam.SeamTools
public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Seam.SeamMass
public import OAI.NumberTheory.Langlands.Profile.Zoom

/-!
# Compact effective seams as profiles
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Studio

open Real (exp)
open scoped ContDiff

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G]

namespace Seam

open Analysis.Langlands

def profile (p : Seam G) (hp : 0 ≤ p) (hb : ∃ T, p.InBox T) : Profile G where
  toFun := p
  nonneg := hp
  isSignal := IsSignal.of_continuous p.continuous hb.choose_spec.compact

variable (p : Seam G) (hp : 0 ≤ p) (hb : ∃ T, p.InBox T)

@[simp] theorem profile_apply (z : TimeGroup G) : p.profile hp hb z = p z := rfl

@[simp] theorem profile_mass : (p.profile hp hb).mass = p.mass := rfl

theorem profile_signal (z : TimeGroup G) : (p.profile hp hb).signal z = p.bal z := by
  rw [Profile.signal_apply]; rfl

theorem profile_dual_apply (z : TimeGroup G) :
    (p.profile hp hb).dual z = p.flip z := by
  rw [Profile.dual_apply, flip_apply, div_eq_inv_mul, Real.exp_neg]; rfl

theorem profile_dual : (p.profile hp hb).dual =
    p.flip.profile (flip_nonneg.mpr hp) ⟨_, hb.choose_spec.flip⟩ := by
  ext; exact p.profile_dual_apply ..

@[simp] theorem profile_dual_mass : (p.profile hp hb).dual.mass = p.flip.mass := by
  rw [profile_dual, profile_mass]

end Seam

end OAI.NumberTheory.Langlands.BlochKato.TP.Studio
