module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FirstRadialJointEst
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcMoves

/-!
# A cone removability lemma

`Ratio.joint` handles apparent singularities from division by a
scalar function. For sufficiently regular a, b, g, we have

    a(x)^(k+1) g(x, b(x) / a(x))

of class C^k, provided that on its support the ratio lies in a fixed
compact set (when defined). Continuity across a=0 uses compactness.
A derivative has this same form with k down by one, again with ratio
control.

We include parameters: `Joint k` (C^k with derivatives jointly
continuous, including parameter dependence). This is used at the
horizon generator in `Light`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Radial.Ratio

set_option autoImplicit false
open scoped Accelerate FastAdditive
@[expose] public section
noncomputable section

open scoped Est

open Function Filter Topology

variable {P E F : Type} [TopologicalSpace P]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

variable (a : P → E → ℝ) (b : P → E → F) (g : P → E × F → ℝ)

def slope (p) (x) := (a p x)⁻¹ • b p x

def down (k : ℕ) (p) (x) := (a p x)^(k+1) * g p (x, slope a b p x)

/-- Pointwise assumptions, to hold on a neighborhood. -/
structure At (k : ℕ) (K : Set F) (p : P) (x : E) : Prop where
  first : Joint k a p x
  second : Joint k b p x
  lifted (y) : Joint k g p (x, y)
  support : down a b g k p x ≠ 0 → slope a b p x ∈ K

/-- Lift the derivative along v (at index k+1, so producing level k).
Multiplying variation by a clears the single denominator;
the slope coordinate itself remains as a variable. -/
private def raise (k : ℕ) (v : E) (p) (z : E × F) :=
  (k+2 : ℝ) * fderiv ℝ (a p) z.1 v * g p z +
    fderiv ℝ (g p) z (a p z.1 • v, fderiv ℝ (b p) z.1 v - fderiv ℝ (a p) z.1 v • z.2)

variable {a b g} {k : ℕ} {K : Set F} {p : P} {x : E}

/-- Test on a basis. -/
private lemma of_eval [FiniteDimensional ℝ E] {f : P → E → E →L[ℝ] ℝ}
    (hf : ∀ v, Joint k (fun p x => f p x v) p x) : Joint k f p x := by
  let B := Module.finBasis ℝ E
  let L := ((B.constr (M' := ℝ) ℝ).trans LinearMap.toContinuousLinearMap).toContinuousLinearEquiv
  have d : Joint k (fun p x => L.symm (f p x)) p x :=
    joint_pi.mpr fun i => hf (B i)
  simpa only [L.apply_symm_apply] using d.post' L.contDiff

private lemma At.ratio (h : At a b g k K p x) (hne : a p x ≠ 0) : Joint k (slope a b) p x :=
  (JointEst.inv h.first hne).smul h.second

private lemma cont (hc : IsCompact K)
    (h : ∀ᶠ z in 𝓝 (p, x), At a b g k K z.1 z.2) (j : ℕ) :
    ContinuousAt (uncurry (down a b g j)) (p, x) := by
  have h₀ := h.self_of_nhds
  let G (p) (z : E × F) := (a p z.1)^(j+1) * g p z
  have d (y) : Joint k G p (x, y) := by unfold G; est [h₀.first, h₀.lifted y]
  by_cases hn : a p x = 0
  · intro S hS
    have n : S ∈ 𝓝 0 := by simpa [down, hn] using hS
    have ev : ∀ᶠ z in 𝓝 (p, x), ∀ y ∈ K, G z.1 (z.2, y) ∈ S := by
      apply hc.eventually_forall_of_forall_eventually
      intro y _
      have c : ContinuousAt (fun z => G z.1.1 (z.1.2, z.2)) ((p, x), y) :=
        (d y).continuousAt.comp (f := Homeomorph.prodAssoc P E F)
          (x := ((p, x), y)) (Homeomorph.prodAssoc P E F).continuous.continuousAt
      apply c.eventually
      simpa [G, hn] using n
    change ∀ᶠ z in 𝓝 (p, x), down a b g j z.1 z.2 ∈ S
    filter_upwards [ev, h] with z e hz
    by_cases zero : down a b g j z.1 z.2 = 0
    · exact zero.symm ▸ mem_of_mem_nhds n
    · exact e _ (hz.support (by simpa [down] using zero))
  · exact ((d _).comp (joint_id.prodMk (h₀.ratio hn))).continuousAt

section
variable (hc : IsCompact K)
include hc

/-- Variation formula, including across the singular set. -/
private lemma move (h : ∀ᶠ z in 𝓝 (p, x), At a b g (k+1) K z.1 z.2) (v : E) :
    Moves (down a b g (k+1) p) x v (down a b g (k+1) p x)
      (down a b (raise a b g k v) k p x) := by
  have hk : (((k+1 : ℕ) : ℕ∞) : WithTop ℕ∞) ≠ 0 := by simp
  have h₀ : At a b g (k+1) K p x := h.self_of_nhds
  have da := h₀.first.contDiffAt.differentiableAt hk
  by_cases hn : a p x = 0
  · -- At a = 0: down(k+1) = a * down(k) = O(h) * o(1).
    have c : ContinuousAt (down a b g k p) x :=
      (cont hc h k).comp (continuousAt_const.prodMk continuousAt_id)
    rw [ContinuousAt, show down a b g k p x = 0 by simp [down, hn]] at c
    have w := ((Asymptotics.isLittleO_one_iff ℝ).mpr c).smul_isBigO da.isBigO_sub
    have d : HasFDerivAt (down a b g (k+1) p) (0 : E →L[ℝ] ℝ) x := by
      refine .of_isLittleO (w.congr (fun y => ?_) (fun _ => one_smul ..))
      rw [zero_apply, hn, sub_zero, sub_zero, smul_eq_mul,
        show down a b g (k+1) p x = 0 by simp [down, hn], sub_zero]
      rw [down, down, pow_succ _ (k+1), mul_right_comm]
    exact (Moves.of_has d).change rfl (by simp [down, hn])
  -- Elsewhere differentiate the expression; in particular a • slope = b.
  have m := Moves.of_diff (v := v) da
  have s := Moves.of_diff (v := v) ((h₀.ratio hn).contDiffAt.differentiableAt hk)
  have db := (m.smul s).eq (Moves.of_diff (h₀.second.contDiffAt.differentiableAt hk))
    ((da.continuousAt.eventually_ne hn).mono fun _ hz => smul_inv_smul₀ hz _)
  refine ((m.pow _).mul (((Moves.id x v).pair s).trans
    (Moves.of_diff ((h₀.lifted _).contDiffAt.differentiableAt hk)))).change rfl ?_
  rw [down, raise, ← db, add_sub_cancel_right, Nat.add_sub_cancel]
  dsimp only
  rw [← Prod.smul_mk, map_smul, smul_eq_mul]
  push_cast
  ring

private lemma step (h : ∀ᶠ z in 𝓝 (p, x), At a b g (k+1) K z.1 z.2) (v : E) :
    At a b (raise a b g k v) k K p x := by
  have h₀ : At a b g (k+1) K p x := h.self_of_nhds
  refine ⟨h₀.first.of_le (by simp), h₀.second.of_le (by simp), ?_, ?_⟩
  · intro y
    unfold raise
    est [h₀.first, h₀.second, h₀.lifted y] <;> simp
  · contrapose!
    intro far
    by_cases hn : a p x = 0
    · simp [down, hn]
    -- Ratio control propagates: off K (and a ≠ 0), we vanish locally.
    have e : down a b g (k+1) p =ᶠ[𝓝 x] fun _ => 0 := by
      have t : ContinuousAt (fun y => (p, y)) x := continuousAt_const.prodMk continuousAt_id
      filter_upwards [t.eventually h,
        (h₀.ratio hn).contDiffAt.continuousAt.eventually
          (hc.isClosed.isOpen_compl.mem_nhds far)] with _ ha f
      exact not_ne_iff.mp (mt ha.support f)
    exact (move hc h v).eq (Moves.const ..) e

/-- Cone lemma. Compactness and ratio control secure regularity even at zeros of a. -/
theorem joint [FiniteDimensional ℝ E]
    (h : ∀ᶠ z in 𝓝 (p, x), At a b g k K z.1 z.2) :
    Joint k (down a b g k) p x := by
  induction k generalizing g with
  | zero => exact joint_zero_iff.mpr (h.eventually_nhds.mono fun _ hz => cont hc hz _)
  | succ k ih =>
    rw [Nat.cast_succ, joint_succ_iff]
    have ev := h.eventually_nhds
    exact ⟨joint_zero_iff.mpr (ev.mono fun _ hz => cont hc hz _),
      ev.mono fun _ hz => (move hc hz 0).diff,
      of_eval fun v => (ih (ev.mono fun _ hz => step hc hz v)).congr
        (ev.mono fun _ hz => (move hc hz v).velocity)⟩

end

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Radial.Ratio
