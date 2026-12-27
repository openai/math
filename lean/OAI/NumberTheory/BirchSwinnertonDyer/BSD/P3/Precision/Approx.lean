module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.Ban.SpaceDefs


@[expose] public section
noncomputable section

universe u

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits Filter
open scoped ENNReal NNReal Topology

namespace BSD.P3.Precision
open Probe Probe.RAb Vol

variable {P : Probe.{u}} {𝕜 : Type} [RCLike 𝕜]

variable {X : Ban 𝕜 P} {A : Type*}

/-- Padded body of a subspace at precision n. -/
def pad (S : X.Space) (n : ℕ) : X.obj.Part :=
  (S.part ⊓ X.ball 1) + X.ball (Real.exp (-(n:ℝ)))

/-- Approximation by F at the given two-stage filter. In the application,
first choose an enlargement of the disk, then let precision grow. -/
def Approx (S : X.Space) (l : Filter A) (F : A → ℕ → X.obj.Part) : Prop :=
  ∀ ε > 0, ∀ᶠ a in l, ∀ᶠ n in atTop,
    h (pad S n) (F a n) / n ≤ ε ∧ h (F a n) (pad S n) / n ≤ ε

theorem pad_bot (n : ℕ) :
    pad (⊥ : X.Space) n = X.ball (Real.exp (-(n:ℝ))) := by simp [pad]

theorem pad_mono {S T : X.Space} (g : S ≤ T) (n : ℕ) :
    pad S n ≤ pad T n := by
  unfold pad
  exact add_le_add (inf_le_inf (Subobject.part_mono g) le_rfl) le_rfl

theorem ball_le_pad (S : X.Space) (n : ℕ) :
    X.ball (Real.exp (-(n:ℝ))) ≤ pad S n := Part.le_add_r _ _

theorem pad_le_ball (S : X.Space) (n : ℕ) :
    pad S n ≤ X.ball 2 := by
  rw [show (2:ℝ) = 1+1 by norm_num]
  refine le_trans ?_ (X.gauge.add_ball zero_le_one zero_le_one)
  exact add_le_add inf_le_right
    (X.gauge.ball_mono (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (Nat.cast_nonneg _))))

theorem Approx.comp {S : X.Space} {l : Filter A} {F : A → ℕ → X.obj.Part}
    (g : Approx S l F) {B : Type*} {u : Filter B} {f : B → A}
    (hf : Tendsto f u l) :
    Approx S u (fun b => F (f b)) :=
  fun ε hε => hf.eventually (g ε hε)

end BSD.P3.Precision

end OAI.NumberTheory.BirchSwinnertonDyer
