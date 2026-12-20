module
public import OAI.NumberTheory.BSD.RADCOM.C04.First.Weak
import OAI.NumberTheory.BSD.RADCOM.C04.First.WorldProjection
import OAI.NumberTheory.BSD.RADCOM.C04.First.Reduction
import OAI.NumberTheory.BSD.RADCOM.C04.Lift.DeltaAPI

/-!
# First world sector data after projection
-/

noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.First
open Filter Tape OAI.NumberTheory.HeckeWeil.AR C04

variable [AngleAPI.{1,0}] {F : NF} {p : Nat.Primes} (v : Sector F (some p)) {t : ℝ}

private lemma delta_comap_unit {K : NF} {A B : Arith.{1} (tapeWeight K)}
    (hF : F ≤ K) (ht : 0 ≤ t) (r : Arrow A B) (y z : B.L) :
    |A.delta p F v t (r.comap y) (r.comap z) -
      (t * len r.ker + B.delta p F v t y z)| ≤
      2 * (t * gap ⊤ (r.map ⊤)) := by
  rw [Arith.delta, Arith.delta, ← Finset.expect_const (v.fiber_nonempty hF) (t * len r.ker),
    ← Finset.expect_add_distrib, ← Finset.expect_sub_distrib]
  refine (Finset.abs_expect_le ..).trans
    (Finset.expect_le (v.fiber_nonempty hF) fun i _ => ?_)
  exact r.intersection_comap i (inv_pos.mpr (OAI.NumberTheory.HeckeWeil.absDeg_pos _)) ht y z

public theorem projectionAPI : ProjectionAPI where
  projection := by
    intro _ _ _ _ _ _ _ X Y _ _ _ hu hx hw hT hs hn hA hf
    exact World.projection X Y hT hu hx hw hs hn hA hf
  delta_comap := by
    intro _ _ T d e w u X Y A he F hF p v t ht y z
    obtain ⟨y,rfl⟩ := Y.surj y
    obtain ⟨z,rfl⟩ := Y.surj z
    let r := fun i => (T i).mat (A i) w u
    have hker : (X.mat Y A).ker = X.cone.lim (fun i => (r i).ker) := by
      rw [Pull.ker, ← Y.cone.lim_bot, X.comap_lim]; rfl
    rw [X.comap_lim, X.comap_lim, hker]
    have htop : Y.cone.lim (fun i => (r i).map ⊤) = ⊤ := by
      simpa only [← X.cone.lim_top, X.map_lim] using he.top
    have hgap := Y.cone.tendsto_gap' (fun _ => ⊤) (fun i => (r i).map ⊤)
    rw [htop, Y.cone.lim_top, gap_self] at hgap
    have hr := (hgap.const_mul t).const_mul 2
    rw [mul_zero, mul_zero] at hr
    apply sub_eq_zero.mp
    apply abs_nonpos_iff.mp
    refine le_of_tendsto_of_tendsto
      (((X.cone.tendsto_delta_arith' v hF ht _ _).sub
        (((X.cone.tendsto_len' _).const_mul t).add (Y.cone.tendsto_delta_arith' v hF ht y z))).abs)
      hr ?_
    filter_upwards [hF] with i hi
    exact delta_comap_unit v hi ht (r i) (y i) (z i)

end OAI.NumberTheory.BSD.RADCOM.First
