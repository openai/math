module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Refinement.Accessor
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.RelayMeasured

/-!
# Properties of phase actions
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Refinement

open P2 SharedCat _root_.CategoryTheory CategoryTheory Common.Hodge
variable {R : Realization} [R.World] {z : ℝ}
variable {p : Nat.Primes} (M : Refinement R z p p) (n : ℕ)
variable {I : Type} [Finite I] [LinearOrder I]
variable (B : AxBlock (Axis z) I)


theorem phase_fits :
    (M.phaseActions n B).Fits (M.windowActs n B) := by
  rw [M.phaseActions_choice]
  exact (M.exists_phaseActions n B).choose_spec.2.1

theorem phase_rephased :
    (M.phaseActions n B).Rephased (M.windowActs n B) := by
  rw [M.phaseActions_choice]
  exact (M.exists_phaseActions n B).choose_spec.2.2.1

theorem phase_measured_aux :
    (M.phaseActions n B).toPhaseEvents.Measured
      (R.apply (p.val ^ n) (M.palettePlus n B.s)) := by
  rw [M.phaseActions_choice]
  exact (M.exists_phaseActions n B).choose_spec.1

theorem phase_wk0_aux (i : I) (x : Wk0 p) :
    (M.phaseActions n B).scalar i (algebraMap _ _ x) =
      CatCenter.tower _ _ (M.kappa n B (algebraMap _ _ x)) := by
  rw [M.phaseActions_choice]
  exact (M.exists_phaseActions n B).choose_spec.2.2.2 i x

theorem phase_red_aux {m n : ℕ} (h : m ≤ n) (B : AxBlock (Axis z) I) :
    (M.phaseActions n B).Relay (M.phaseActions m B) (Function.Embedding.refl _)
      (M.redTxn h B) := by
  exact (M.phase_rephased n B).relay (M.phase_rephased m B)
    (M.phase_measured_aux n B) (M.phase_measured_aux m B)
    h (M.sound_red h B) _ (fun _ _ => rfl)
    (fun i => (M.window_red h B i).t)

variable {J K : Type} [Finite J] [LinearOrder J] [Finite K] [LinearOrder K]
variable {B} {C : AxBlock (Axis z) J} {D : AxBlock (Axis z) K}

theorem phase_grow_aux (a : I ↪ J) (h : B.Sub a C) :
    (M.phaseActions n B).Relay (M.phaseActions n C) a ((M.fplus n).grow a h) := by
  exact (M.phase_rephased n B).relay (M.phase_rephased n C)
    (M.phase_measured_aux n B) (M.phase_measured_aux n C)
    le_rfl (M.sound_grow n a h) a
    (fun i d => Subtype.ext (Twist.extend_unary a i (RefinedPole.ofDuration d.val)))
    (fun i => (M.window_grow n a h i).t)

variable (a : I ↪ K) (b : J ↪ K) (h : B.Sub a D) (k : C.Sub b D) (hd : Disjoint B.s C.s)

theorem phase_stack_left_aux {t} (c : Concentrated ((M.fplus n).mat B) t) :
    (M.phaseActions n C).Relay (M.phaseActions n D) b
      (((M.fplus n).stack a b h k hd).left c) := by
  exact (M.phase_rephased n C).relay (M.phase_rephased n D)
    (M.phase_measured_aux n C) (M.phase_measured_aux n D)
    le_rfl (M.sound_stack_left n a b h k hd c) b
    (fun i d => Subtype.ext (Twist.extend_unary b i (RefinedPole.ofDuration d.val)))
    (fun i => (M.window_stack_left n a b h k hd c i).t)

theorem phase_stack_right_aux {t} (c : Concentrated ((M.fplus n).mat C) t) :
    (M.phaseActions n B).Relay (M.phaseActions n D) a
      (((M.fplus n).stack a b h k hd).right c) := by
  exact (M.phase_rephased n B).relay (M.phase_rephased n D)
    (M.phase_measured_aux n B) (M.phase_measured_aux n D)
    le_rfl (M.sound_stack_right n a b h k hd c) a
    (fun i d => Subtype.ext (Twist.extend_unary a i (RefinedPole.ofDuration d.val)))
    (fun i => (M.window_stack_right n a b h k hd c i).t)

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Refinement
