module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Behavior.Loud
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.ProjDefs
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Affine
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Interpolation.Gaussian
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Behavior.Pack.Local
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Tori
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Windows.Estimates
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Harmonicity
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.GaussHigh
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.TateEuler

/-!
# Disk estimates for L-functions

Use the long window at one sufficiently large horizon, and restore.
-/

public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Behavior.Pack

open Filter _root_.CategoryTheory CategoryTheory
open Common P3.Potential P4 Relative P6.Interpolation
open scoped TensorProduct

private lemma cubic {f : ℂ → ℝ} (h : P6.Sparse (Function.support (residue f))) :
    DiscsCubic f := by
  obtain ⟨d,C,hC,H⟩ := h.translated
  refine ⟨d,C,hC,fun y R hr => ?_⟩
  rw [mul_comm Complex.I]
  exact H y R hr

private lemma seed {φ : Finset Nat.Primes → ℂ → ℝ} (hw : Windows.Decay φ)
    {E : Euler Nat.Primes} {σ τ : ℝ}
    (hE : E.Good σ) (ht : τ ≤ 1/2)
    (h : ∀ᶠ S in atTop, Integrated E φ τ S ∧
      P6.Sparse (Function.support (residue (φ S)))) :
    Seed E.L := by
  obtain ⟨S,w,e,s⟩ := (hw.loud.and_eventually h).exists
  refine ⟨_,?_,(e.restored.mono ht).matches_log⟩
  rw [restore_eq]
  have a := e.raw_growth.atomic
  exact full_sub (full_smul ⟨a,w a,cubic s⟩ _) (full_euler hE S)

local notation "B" => Basin.chosen

lemma seed_proj (A : AV ℚ) (b : ℂ ⊗[ℤ] End A.toGS)
    (hb : IsIdempotentElem b) : Seed (A.projEuler b).L := by
  refine seed (Windows.primary_decay B hb) (A.eulerCompatible.proj_good hb) le_rfl ?_
  filter_upwards [eventually_guarded, eventually_entry A.toGS.primary] with S hs hy
  exact ⟨euler_projected B A b hb hs hy,(P6.primary_sparse B S hs hy hb).2⟩

lemma seed_split : Seed (GS.Gm ℚ).euler.L := by
  refine seed (Windows.primary_decay (Y := GS.Gm ℚ) B .one)
    GS.eulerCompatible_Gm.good (τ := 0) (by norm_num) ?_
  filter_upwards [eventually_guarded] with S hs
  exact ⟨euler_torus B hs,(P6.primary_sparse B S hs (Entry.gm _) .one).2⟩

lemma seed_circle : Seed gaussian.L := by
  have hw := Windows.estimates_one B Primary.low_tate.gauss
    (Eventually.of_forall (fun _ hs hy => raw_plots B hs hy))
  refine seed hw gaussian_good (τ := 0) (by norm_num) ?_
  filter_upwards [eventually_guarded, eventually_entry Primary.tate.gauss] with S hs hy
  refine ⟨euler_gaussian B hs, ?_⟩
  rw [raw_eq B hs hy]
  exact (P6.sectionPotential_sparse B S hs _ hy).2

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Behavior.Pack
