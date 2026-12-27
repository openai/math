module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.Index
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.LCFinite.Primary

import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.InfBasic
import Mathlib.Algebra.Homology.ShortComplex.ExactFunctor


public section
noncomputable section

universe u

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits
open scoped ENNReal

namespace BSD.P3.Vol

open Probe Probe.RAb

open SharedCat

variable {P : Probe.{u}} [P.Saturated]


namespace Form

variable (p : Nat.Primes)

lemma finite_hat_reductions (L : Form P) (n : ℕ) :
    LCFinite (Adic.Red (p.val ^ n) L.src) :=
  L.isForm.finite_cokernel_nat _ (pow_pos p.2.pos _)

omit [P.Saturated] in
lemma torsion_bound (L : Form P) (n : ℕ) (hn : 0 < n) :
    (kernel (n • 𝟙 L.src)).entropy ≤ (kernel L.hom).entropy := by
  have := L.isForm.tgt.isIso_nat n hn
  have h : kernel.ι (n • 𝟙 L.src) ≫ L.hom = 0 := by
    rw [← cancel_mono (n • 𝟙 L.tgt)]
    rw [Category.assoc, show L.hom ≫ (n • 𝟙 L.tgt) = (n • 𝟙 L.src) ≫ L.hom from by simp,
      kernel.condition_assoc,zero_comp,zero_comp]
  let k := kernel.lift _ _ h
  have : Mono k := mono_of_mono_fac (kernel.lift_ι _ _ h)
  exact elen_le_of_mono k

lemma frac_completion_zero_impl {L : Form P} (h : IsZero L.tgt) :
    IsZero (Frac.obj (some p.val) (Adic.Hat p L.src)) :=
  (L.finite_src_iff.mpr h).frac_hat_zero p

lemma completion_exact_impl :
    PreservesFiniteLimits (srcFunctor P ⋙ Adic.Hat.functor p) ∧
    PreservesFiniteColimits (srcFunctor P ⋙ Adic.Hat.functor p) := by
  apply ((Functor.exact_tfae _).out 1 4).mp
  intro S h
  have hker : (⨆ n : ℕ, (kernel (p.val ^ n • 𝟙 S.X₃.src)).entropy) ≠ ⊤ :=
    ne_top_of_le_ne_top S.X₃.isForm.ker (iSup_le fun _ =>
      torsion_bound S.X₃ _ (pow_pos p.2.pos _))
  exact (Completion.ses_hat p (h.ses.map (srcFunctor P))
    (finite_hat_reductions p S.X₁)
    (finite_hat_reductions p S.X₂)
    (finite_hat_reductions p S.X₃) hker).shortExact

end Form
end BSD.P3.Vol

end OAI.NumberTheory.BirchSwinnertonDyer
