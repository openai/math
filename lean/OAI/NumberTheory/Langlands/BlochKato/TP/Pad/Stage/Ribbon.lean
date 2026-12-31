module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Pad.PadAPI
public import OAI.NumberTheory.Langlands.BlochKato.TP.Pad.Chart.Fiber
import OAI.NumberTheory.Langlands.BlochKato.TP.Band.LipBound.Short
import OAI.NumberTheory.Langlands.BlochKato.TP.MeasuredOps

/-!
# Length and negativity of affine stage profiles
-/

@[expose] public section
noncomputable section

open Filter
open scoped Topology
namespace OAI.NumberTheory.Langlands.BlochKato.TP.Pad

variable {P : Type} [AddCommGroup P] [Lattice P] [Module ℝ P]
variable [IsOrderedAddMonoid P] [PosSMulMono ℝ P]
variable {A : Chart P} {l : Script P} {n : ℕ}

namespace Stage
variable (X : Stage A l n) {I : Band}

private theorem bracketing (hi : I.Pos) {s d e : Local P n}
    (he : I.LipBound (fun r => r • s + d) e) {ε : ℝ} (hε : 0 < ε) :
    I.integral (A.rateFn s (d + (-ε) • e)) ≤ X.E.dime (X.B.ribbon I s d) ∧
    X.E.dime (X.B.ribbon I s d) ≤ I.integral (A.rateFn s (d + ε • e)) := by
  refine I.induction_small (fun J =>
    J.integral (A.rateFn s (d + (-ε) • e)) ≤ X.E.dime (X.B.ribbon J s d) ∧
    X.E.dime (X.B.ribbon J s d) ≤ J.integral (A.rateFn s (d + ε • e))) (half_pos hε) ?_ ?_
  · intro J h sp
    have hj := hi.mono h
    constructor
    · obtain ⟨c, hl, hr⟩ := (he.mono h).lower sp
      refine le_trans ?_ ((X.B.ribbon_tidy X.E hj s d).dime_le
        (show X.B.wire J c ≤ X.B.ribbon J s d from X.B.layer.level_le_family hr))
      rw [X.volume.wire_dime hj, ← A.integral_fiber]
      exact Band.integral_mono (A.continuousOn_rateFn hj _ _) (A.continuousOn_fiber hj _)
        (fun r h => A.fiber_mono (hj.pos h) (by rw [← add_assoc]; exact hl r h))
    · obtain ⟨c, hl, hr⟩ := (he.mono h).upper sp
      refine le_trans ((X.B.wire_tidy X.E hj c).dime_le (X.B.layer.family_le_level hl)) ?_
      rw [X.volume.wire_dime hj, ← A.integral_fiber]
      exact Band.integral_mono (A.continuousOn_fiber hj _) (A.continuousOn_rateFn hj _ _)
        (fun r h => A.fiber_mono (hj.pos h) (by rw [← add_assoc]; exact hr r h))
  · intro J h L H spl hL hH
    have hj := hi.mono h
    have eq : X.E.dime (X.B.ribbon J s d) =
        X.E.dime (X.B.ribbon L s d) + X.E.dime (X.B.ribbon H s d) :=
      (X.B.measured X.E).dime_family_split hj (J.lip_affine s d) spl
    rw [eq, spl.integral (A.continuousOn_rateFn hj _ _),
      spl.integral (A.continuousOn_rateFn hj _ _)]
    exact ⟨add_le_add hL.1 hH.1, add_le_add hL.2 hH.2⟩

theorem ribbon_mass (hi : I.Pos) (s d : Local P n) :
    X.E.dime (X.B.ribbon I s d) = I.integral (A.rateFn s d) := by
  obtain ⟨e, he⟩ := I.lip_affine s d
  have h := (A.continuous_integral_rateFn hi s d e)
  have hp : ∀ᶠ ε : ℝ in 𝓝[>] 0, 0 < ε := self_mem_nhdsWithin
  apply le_antisymm
  · simpa using ge_of_tendsto (h.continuousWithinAt)
      (hp.mono fun _ hε => (X.bracketing hi he hε).2)
  · simpa using le_of_tendsto ((h.comp continuous_neg).continuousWithinAt)
      (hp.mono fun _ hε => (X.bracketing hi he hε).1)

theorem ribbon_negative {s d : Local P n} {i : Axes n}
    (h : ∀ r ∈ I.range, A.lw i (r • s + d) < 0) :
    X.B.ribbon I s d = ⊥ := by
  obtain ⟨e, he⟩ := I.lip_affine s d
  have hc : ContinuousOn (fun r => A.lw i (r • s + d)) I.range := by
    simp only [map_add, map_smul, smul_eq_mul]
    fun_prop
  obtain ⟨ε, hε, hw⟩ := negative_slack hc h (A.lw i e)
  refine I.induction_small (fun J => X.B.ribbon J s d = ⊥) (half_pos hε) ?_ ?_
  · intro J hj sp
    obtain ⟨c, hl, hr⟩ := (he.mono hj).upper sp
    have hc' : A.lw i c < 0 := by
      apply lt_of_le_of_lt (A.lw_mono i (hr _ J.lo_mem))
      rw [map_add, map_smul, smul_eq_mul]
      exact hw _ (Band.range_mono hj J.lo_mem)
    exact le_bot_iff.mp ((X.B.layer.family_le_level hl).trans_eq (X.negative hc' J))
  · intro J _ L H spl hL hH
    calc X.B.ribbon J s d
      _ = X.B.ribbon L s d ⊔ X.B.ribbon H s d := X.B.layer.family_split spl _
      _ = ⊥ := by rw [hL, hH, sup_idem]

end Stage

end OAI.NumberTheory.Langlands.BlochKato.TP.Pad
