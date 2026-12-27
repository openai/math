module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Probe.Entropy
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.API
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Relay
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Central
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Refinement.Kappa
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Realization.Defs
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Hodge.Residue
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Refinement.ResultsImpl

/-!
# Properties of phase actions (light interface)
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Refinement

open P2 SharedCat _root_.CategoryTheory CategoryTheory Common.Hodge
variable {R : Realization} [R.World] {z : ℝ}
variable {p : Nat.Primes} (M : Refinement R z p p) (n : ℕ)
variable {I : Type} [Finite I] [LinearOrder I]
variable (B : AxBlock (Axis z) I)


theorem phase_measured :
    (M.phaseActions n B).toPhaseEvents.Measured
      (R.apply (p.val ^ n) (M.palettePlus n B.s)) := by
  exact phase_measured_aux M n B

theorem phase_wk0 (i : I) (x : Wk0 p) :
    (M.phaseActions n B).scalar i (algebraMap _ _ x) =
      CatCenter.tower _ _ (M.kappa n B (algebraMap _ _ x)) := by
  exact phase_wk0_aux M n B i x

theorem phase_red {m n : ℕ} (h : m ≤ n) (B : AxBlock (Axis z) I) :
    (M.phaseActions n B).Relay (M.phaseActions m B) (Function.Embedding.refl _)
      (M.redTxn h B) := by
  exact phase_red_aux M h B

variable {J K : Type} [Finite J] [LinearOrder J] [Finite K] [LinearOrder K]
variable {B} {C : AxBlock (Axis z) J} {D : AxBlock (Axis z) K}

theorem phase_grow (a : I ↪ J) (h : B.Sub a C) :
    (M.phaseActions n B).Relay (M.phaseActions n C) a ((M.fplus n).grow a h) := by
  exact phase_grow_aux M n a h

variable (a : I ↪ K) (b : J ↪ K) (h : B.Sub a D) (k : C.Sub b D) (hd : Disjoint B.s C.s)

theorem phase_stack_left {t} (c : Concentrated ((M.fplus n).mat B) t) :
    (M.phaseActions n C).Relay (M.phaseActions n D) b
      (((M.fplus n).stack a b h k hd).left c) := by
  exact phase_stack_left_aux M n a b h k hd c

theorem phase_stack_right {t} (c : Concentrated ((M.fplus n).mat C) t) :
    (M.phaseActions n B).Relay (M.phaseActions n D) a
      (((M.fplus n).stack a b h k hd).right c) := by
  exact phase_stack_right_aux M n a b h k hd c

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Refinement
