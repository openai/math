module
import OAI.NumberTheory.BSD.RADCOM.Pencil.Diag.Basic
public import OAI.NumberTheory.BSD.RADCOM.C13.Cube.Grade.Scene
public import OAI.NumberTheory.BSD.RADCOM.C08.Diagonal.PhaseTask
public import OAI.NumberTheory.BSD.RADCOM.C08.Diagonal.PriceTask
import OAI.NumberTheory.BSD.RADCOM.C08.Profile.Price
public import OAI.NumberTheory.BSD.RADCOM.C07.E.Push
public import OAI.NumberTheory.BSD.RADCOM.C07.E.Kernel

/-!
# Uniform profile chains for grading, using the common price
-/

noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.C13.Cube.Grading

open Mix Translation Conservation

open scoped Quaternion

private lemma quat_dense : DenseRange quat := by
  let f (x : Fin 4 → ℝ) := ∑ i, x i • qb i
  have hf : Function.Surjective f := fun x =>
    ⟨_, qb.sum_repr x⟩
  exact hf.denseRange.comp (DenseRange.piMap fun _ => Rat.denseRange_cast)
    (by unfold f; fun_prop)

private lemma center {G : QGroup} (B : Box) {z : Z G} (hz : z ∈ B.profile.support)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ q, dist z.s (quat q) ≤ ε ∧ B.nuLo ≤ ‖quat q‖ ^ 2 := by
  have hz' : B.nuLo < ‖z.s‖ ^ 2 := by
    rw [Z.norm_s_sq]
    exact Real.exp_lt_exp.mpr (B.support_profile_subset hz).1
  obtain ⟨q,hq⟩ := quat_dense.mem_nhds (Filter.inter_mem
    (Metric.ball_mem_nhds z.s hε)
    ((isOpen_lt continuous_const (continuous_norm.pow 2)).mem_nhds hz'))
  exact ⟨q, (dist_comm _ _).trans_le (Metric.mem_ball.mp hq.1).le, le_of_lt hq.2⟩

public theorem tilingTheory [EvalTheory] [C08.PriceTheory] [C08.PhasePriceTheory]
    [PhaseRF.KernelTheory] [PhaseRF.PushThm] : TilingTheory where
  tiles s {ε} hε := by
    have := Rotation.rotor_law s.axis.haar
    have hr := s.axis.before.ready (.diagId _)
    have := hr.hasTapes
    obtain ⟨n,f,h0,hn,hmono,hb,ht,hclose⟩ :=
      s.R.rotor.price.layerable.chain s.R.rotor.price.regular_zero
        (hr.test_iff.mp (hr.k.test_box s.B)) (Profile.nonneg _) (half_pos hε)
    have h (k : ℕ) : ∃ q, Close (f k) (f (k+1)) ε (quat q) ∧
        (k < n → s.B.nuLo ≤ ‖quat q‖ ^ 2) := by
      by_cases hk : k < n
      · obtain ⟨z,hz,-,hz'⟩ := hclose k hk
        obtain ⟨q,hq,hq'⟩ := center s.B hz (half_pos hε)
        refine ⟨q, ⟨hε.le, fun x hx => ?_⟩, fun _ => hq'⟩
        rw [← dist_eq_norm]
        exact (dist_triangle _ z.s _).trans
          (add_halves ε ▸ add_le_add (hz' x (by rwa [Profile.support_sub])) hq)
      · refine ⟨0, ⟨hε.le, fun x hx => ?_⟩, fun hk' => (hk hk').elim⟩
        have he := hmono (le_of_not_gt hk)
        rw [hn] at he
        exact (hx.not_ge (((hb _).trans he) x)).elim

    choose q hq hq' using h
    exact ⟨{
      n := n
      f := f
      q := q
      test k := {
        lsc := (ht k).lsc
        le := hb k
        old ha := (s.axis.before.ready ha).test_iff.mpr (ht k)
        new ha := by
          have hv := s.axis.before.ready ha
          rw [s.axis.phase ha, (hv.pushLaw s.i).test]
          exact hv.test_iff.mpr (ht k)
      }
      mono := hmono
      initial := h0
      final := hn
      lower := hq'
      close := hq
    }⟩

end OAI.NumberTheory.BSD.RADCOM.C13.Cube.Grading
