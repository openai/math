module

import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Regularize
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Transfer
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Tori
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Behavior.Base.API
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.TateEuler
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Euler.Analytic


@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5

open _root_.CategoryTheory CategoryTheory Set Filter Real MeasureTheory InnerProductSpace
open Common P3.Potential P4 Relative P6.Interpolation
open scoped TensorProduct Topology
open Behavior

variable (B : Basin) {S : Finset Nat.Primes}

theorem germ_projected (A : AV ℚ) [A.BlochSetup] {b : ℂ ⊗[ℤ] End A.toGS}
    (hb : IsIdempotentElem b) (hs : Guarded S)
    (ha : Entry S A.toGS.primary) :
    CentralGerm (restored B A b S) (A.projRank b) (central B A b S) :=
  germ_of_expansion hb hs ha (gamma_of_zeta (euler_torus B hs).restored)
    (expansion B A hb hs ha)

variable (A : AV ℚ) [A.BlochSetup] (b : ℂ ⊗[ℤ] End A.toGS)

def Endgame.modulus (S : Finset Nat.Primes) : ℝ :=
  exp (torsion B A b S / 2) /
    (‖(A.projEuler b).DS S 0‖ * ‖(GS.Gm ℚ).euler.DS S 0‖ ^ A.projRank b)

lemma exp_central (hb : IsIdempotentElem b) :
    exp (central B A b S) = Endgame.modulus B A b S := by
  have ha : 0 < ‖(A.projEuler b).DS S 0‖ :=
    norm_pos_iff.mpr ((A.eulerCompatible.proj_good hb).DS_ne_zero (by norm_num) S)
  have hg : 0 < ‖(GS.Gm ℚ).euler.DS S 0‖ :=
    norm_pos_iff.mpr ((GS.eulerCompatible_Gm (K := ℚ)).good.DS_ne_zero (by norm_num) S)
  rw [central, Endgame.modulus, sub_sub, exp_sub, exp_add, exp_nat_mul,
    exp_log ha, exp_log hg]

theorem central_projected (hb : IsIdempotentElem b) (hs : Guarded S)
    (ha : Entry S A.toGS.primary) :
    Base (restored B A b S) (A.projEuler b).L (1/2) (A.projRank b) (Endgame.modulus B A b S) := by
  rw [← exp_central B A b hb]
  have h := (euler_projected B A b hb hs ha).restored
  have hg := germ_projected B A hb hs ha
  exact ⟨h.atomic, h.analytic, h.nonzero, h.matches_log, hg.order,
    by rw [log_exp,hg.value], exp_pos _⟩

theorem global_projected (hb : IsIdempotentElem b) (hs : Guarded S)
    (ha : Entry S A.toGS.primary) :
    Global (restored B A b S) (A.projEuler b).L (1/2) (A.projRank b) (Endgame.modulus B A b S) :=
  (central_projected B A b hb hs ha).global (euler_projected B A b hb hs ha).growth

theorem projected_modulus_entry (hb : IsIdempotentElem b) (hs : Guarded S)
    (ha : Entry S A.toGS.primary) {c}
    (hc : HasLead (A.projEuler b).L (A.projRank b) c) :
    ‖c‖ = Endgame.modulus B A b S :=
  let ⟨_,hd,he⟩ := Endgame.hasLead (central_projected B A b hb hs ha)
    (ZeroFree.of_hasLead hc)
  (congrArg _ (hc.unique hd).2).trans he

theorem projected_modulus (hb : IsIdempotentElem b)
    (hz : ZeroFree (A.projEuler b).L) :
    ∃ c, HasLead (A.projEuler b).L (A.projRank b) c ∧
      ∀ᶠ S in atTop, ‖c‖ = Endgame.modulus B A b S := by
  obtain ⟨_,hs,ha⟩ := entry_exists A
  obtain ⟨c,hc,_⟩ := Endgame.hasLead (central_projected B A b hb hs ha) hz
  refine ⟨c,hc,?_⟩
  filter_upwards [eventually_guarded,eventually_entry A.toGS.primary] with S hs ha
  exact projected_modulus_entry B A b hb hs ha hc

omit [A.BlochSetup] in
theorem projected (hb : IsIdempotentElem b) :
    (ZeroFree (A.projEuler b).L → ∃ c, HasLead (A.projEuler b).L (A.projRank b) c) ∧
      ∃ q, MeromorphicOn q Set.univ ∧
        Set.EqOn q (logDeriv (A.projEuler b).L) {z | 1/2 < z.re} := by
  obtain ⟨_,hs,ha⟩ := entry_exists A
  refine ⟨fun hz => ?_, Endgame.mero (euler_projected Basin.chosen A b hb hs ha).restored⟩
  obtain ⟨c,hc,_⟩ := Endgame.hasLead (central_projected Basin.chosen A b hb hs ha) hz
  exact ⟨c,hc⟩

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5
