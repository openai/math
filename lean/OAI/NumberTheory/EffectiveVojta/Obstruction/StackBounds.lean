module

public import OAI.NumberTheory.EffectiveVojta.Obstruction.HelperAndTargetStacks
import all OAI.NumberTheory.ABC.Cost.StackBoundApply
import OAI.NumberTheory.ABC.Cost.ProbeRank
import OAI.NumberTheory.ABC.ScaleBounds

-- reuse numerical loss, balanced_pi, etc.



/-!
# Stack bounds

The helper stack needs only the upper bound; some or even all of its blocks
might a priori vanish. For the target stack we obtain the lower bound as in
the many-target obstruction. The decoded identity for a single residue gives
full column rank of the first probe.
-/

namespace OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeCost.Stage

open OAI.NumberTheory.ABC Cost StackBound OAI.NumberTheory.ExtendedRiemannHypothesis
open OAI.NumberTheory.Transcendence.MatrixApprox

variable {P : ProbeParameters} {T : ℕ} (d : Stage P T)
variable {K : Type} [Field K]

local notation "up" => Int.castRingHom K

private lemma copied_stack (z : d.Blocks) :
    Copied (up ∘ d.stack z) (fun x : d.DN => d.minus ∘ x) := by
  rintro a x ⟨i, u, y, c⟩ b r
  rw [cast_stack_apply]
  split
  · rename_i h; exact fun _ => h.1
  · exact fun h => (h rfl).elim

/-- Cost just the benchmark for the helper stack. -/
public theorem U_upper (H : ColdPrice K) :
    H.val d.layout (up ∘ d.U) ≤ ↑d.referencePrice :=
  (stackBound H.toPrice P.σ.scene.A P.σ.scene.L P.σ.scene.M P.σ.scene.T _ _
    (d.copied_stack d.helpers)).1

variable [CharZero K]

private lemma probe_inv (hd : d.Decodable) :
    HasLeftInv ((d.probe P.star false).map up) := by
  obtain ⟨_, hf⟩ := hd
  obtain ⟨p, hp, r, -⟩ := hf.exists
  -- Decode at target on packet sections, no errors.
  obtain ⟨m⟩ := (inferInstance : Nonempty d.PlusN)
  obtain ⟨D, hD⟩ := r.decode m
  have hsmall : ((∅ : Finset (Fin P.σ.n)).card : ℝ) ≤ P.σ.beta * P.σ.n := by
    simpa using mul_nonneg P.σ.beta_pos.le (Nat.cast_nonneg P.σ.n)
  have h := (hD P.star (fun j => r.Fplus P.star j (m j)) ∅ hsmall (by intros; rfl)).2 rfl
  simp only [r.proj_plus, piKronecker_one, Matrix.one_kronecker_one] at h
  obtain ⟨_, hinv⟩ := leftInverse_of_kronecker h
  -- Lift full rank from residue.
  exact drop_dec (leftInverse_detect
    (ZMod.ringHom_surjective (Int.castRingHom (ZMod p))) Int.cast_injective hinv)

private lemma target_block (hd : d.Decodable) :
    Block (up ∘ d.C)
      (fun x : d.DN => d.minus ∘ x) (fun y : d.DN => d.plus ∘ y)
      (piKronecker (fun j => (d.R P.star j).map up))
      ((d.probe P.star false).map up)
      (fun y c => (P.star, (), y, c)) where
  entry _ _ _ _ _ _ := by
    rw [C, cast_stack_apply, spike, ite_eq_left rfl]
    split <;> rfl
  bal_in := balanced_pi d.even_minus
  bal_out := balanced_pi d.even_plus
  card_eq := rfl
  full_transport := by
    refine drop_dec (IsUnit.exists_left_inv (isUnit_piKronecker fun j => ?_))
    rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero]
    change ((up).mapMatrix _).det ≠ 0
    rw [← RingHom.map_det, Int.coe_castRingHom]
    exact Int.cast_ne_zero.mpr (d.det_ne j)
  full_probe := d.probe_inv hd

/-- The singleton stack costs nearly the benchmark. -/
public theorem C_lower (H : ColdPrice K) (hd : d.Decodable) :
    ↑(d.referencePrice - 3 * P.σ.n * P.σ.S ^ 120 : ℝ) ≤ H.val d.layout (up ∘ d.C) := by
  refine le_trans ?_ ((stackBound H.toPrice
    P.σ.scene.A P.σ.scene.L P.σ.scene.M P.σ.scene.T _ _
    (d.copied_stack (d.spike (d.probe P.star false)))).2
      (mirror P.σ.scene) (d.target_block hd))
  refine WithBot.coe_le_coe.mpr (sub_le_sub_left ?_ _)
  apply loss P.σ.hS P.σ.S_gt_one.le P.σ.scene rfl
  · positivity
  · exact log_card d.size_minus
  · exact log_card d.size_plus
  · simp only [Nat.card_eq_fintype_card]
    exact sub_le_iff_le_add.mpr d.aspect

end OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeCost.Stage
