module

public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Core.Segment.Plan
import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Core.Segment.Pressure

/-!
# One cycle of evolution, with differences

Alongside the existence proof for one cycle we obtain estimates for
differences. We absorb the error in the estimate for full energy via
short stability. Since the scalar register is also kept tiny, its
difference update is a small perturbation of multiplication by a number
bounded by `rate`.

Main result: `twins`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Core.Segment

set_option autoImplicit false

noncomputable section

open Filter Set SmoothBranching.PDE SmoothBranching.Interior SmoothBranching.Interior.Nonlinear
open scoped ContDiff Topology Matrix.Norms.Elementwise
open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Elementwise

/-- `D` is the comparison budget and `F` the full norm of the difference. -/
lemma absorb {D F δ ε : ℝ} (ep : 0 < ε) (eq : δ = D + emb * F)
    (yp : 0 ≤ δ+F) (tiny : ε^4 + (emb+1) * (2*ε^2 + ε^5) ≤ 1)
    (short : ε * F ≤ 2 * D / ε + ε^6 * (δ+F)) :
    ε^4 * (δ+F) ≤ D := by
  set Y := δ+F
  by_contra! small
  have b : 2 * D / ε ≤ ε * (2 * ε^2 * Y) := by
    apply (div_le_iff₀ ep).mpr
    exact (mul_le_mul_of_nonneg_left small.le (by norm_num)).trans (le_of_eq (by ring))
  have f : F ≤ (2 * ε^2 + ε^5) * Y :=
    le_of_mul_le_mul_left (short.trans
      ((add_le_add b le_rfl).trans (le_of_eq (by ring)))) ep
  apply lt_irrefl Y
  calc
    Y = D + (emb+1) * F := by unfold Y; rw [eq]; ring
    _ < ε^4 * Y + (emb+1) * ((2*ε^2 + ε^5) * Y) :=
      add_lt_add_of_lt_of_le small (mul_le_mul_of_nonneg_left f
        (add_nonneg emb_pos.le zero_le_one))
    _ ≤ Y := by
      rw [← mul_assoc (emb+1), ← add_mul]
      exact mul_le_of_le_one_left yp tiny

lemma scalar {l m a b ε q δ D C : ℝ} (ep : 0 < ε) (cp : 0 < C)
    (tiny : C * ε^8 ≤ (1-q)/4)
    (g : |a| ≤ q) (diff : |a-b| ≤ C*δ) (hm : |m| ≤ ε^20)
    (dp : 0 ≤ D) (paid : ε^4*δ ≤ D) :
    weight ε (l*a) (m*b) ≤ q * weight ε l m + (1-q)*(D/4) := by
  have le : |l*a - m*b| ≤ |l-m| * q + ε^8*((1-q)*(D/4)) := by
    apply (abs_sub_le _ (m*a) _).trans
    rw [← sub_mul, ← mul_sub, abs_mul, abs_mul]
    refine add_le_add (mul_le_mul_of_nonneg_left g (abs_nonneg _)) ?_
    calc
      _ ≤ ε^20 * (C*δ) := mul_le_mul hm diff (abs_nonneg _) (by positivity)
      _ = ε^8 * ((C * ε^8) * (ε^4*δ)) := by ring
      _ ≤ ε^8 * (((1-q)/4) * D) :=
        mul_le_mul_of_nonneg_left
          ((mul_le_mul_of_nonneg_left paid (by positivity)).trans
            (mul_le_mul_of_nonneg_right tiny dp)) (by positivity)
      _ = _ := by ring
  have e8 := pow_pos ep 8
  unfold weight
  apply (mul_le_mul_of_nonneg_left le (inv_pos.mpr e8).le).trans
  rw [mul_add, inv_mul_cancel_left₀ e8.ne', ← mul_assoc, mul_comm _ q]

public theorem twins {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
    [FiniteDimensional ℝ P] [WaveAPI] [FinitePropagation]
    {H : Hardware P} {k j : ℕ} {K : Set P} {r C N : ℝ} (ok : Batch H j K r C)
    (M : ℝ) (hk : 10 ≤ k) (gap : k + 20 ≤ j) (np : 0 < N) :
    Uniform H j K M r C fun s i => Feedback s i r N → Slot s k (s.ε i) i := by
  have pos : 0 < H.T := (mul_pos (by norm_num) ok.margin).trans ok.period
  have slack : Real.exp (-H.T) < 1 := Real.exp_lt_one_iff.mpr (neg_neg_of_pos pos)
  unfold Uniform
  filter_upwards [cycle_uniform ok M, pressure ok M hk gap np,
    self_mem_nhdsWithin,
    tiny (f := fun e => e^4 + (emb+1) * (2*e^2 + e^5)) (r := 1)
      (by fun_prop) (by simp),
    tiny (f := fun e => C * e^8) (r := (1-Real.exp (-H.T))/4) (by fun_prop)
      (by simpa using div_pos (sub_pos.mpr slack) (by norm_num : (0:ℝ) < 4))]
    with ε solve p (ep : 0 < ε) tiny₁ tiny₂ s i hH hj hε test feed
  subst H j
  have est := p s i rfl rfl hε test feed
  refine ⟨solve s i rfl rfl hε test _ _, est.gain, ?_⟩
  subst ε
  let ε := s.ε i
  intro l w m v D hw hv input wt
  let F := full s.J k (w-v)
  have ran := s.range ok.margin ok.period
  have kj : k ≤ s.j := by omega
  have hz := hw.sol.regular.sub hv.sol.regular
  have fp : 0 ≤ F := full_nonneg ..
  have e8 := pow_pos ep 8
  have dp : 0 ≤ D :=
    (mul_nonneg (inv_pos.mpr e8).le (abs_nonneg _)).trans wt
  let δ := D + emb*F
  have dl : D ≤ δ := le_add_of_nonneg_right (mul_nonneg emb_pos.le fp)
  have fl : emb * F ≤ δ := le_add_of_nonneg_left dp
  obtain ⟨diff, err⟩ := est.compare hw hv (dp.trans dl)
    (fun _ hx => (hz.jnorm_le ran hx (by omega : 1+2 ≤ k)).trans fl)
    ((inv_mul_le_iff₀ e8).mp (wt.trans dl))

  have short := test.short k ⟨hk, kj⟩ _ _ hw.reg hz
    ((hw.reg.full_mono ran (Nat.sub_le_sub_right kj 1)).trans hw.perturbation)
    hw.symm
  have paid : ε^4 * (δ+F) ≤ D :=
    absorb ep rfl (add_nonneg (dp.trans dl) fp) tiny₁
      (short.trans (add_le_add input err))
  have e4 := pow_pos ep 4
  have paidδ := (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right fp) e4.le).trans paid

  refine ⟨err.trans ?_,
    scalar ep ok.cost tiny₂ (est.gain hw) diff hv.lam dp paidδ, fun x hx => ?_⟩
  · rw [show 6 = 2 + 4 from rfl, pow_add, mul_assoc]
    exact mul_le_mul_of_nonneg_left paid (sq_nonneg _)
  · exact ((hz.jnorm_le ran hx (by omega : k-3+2 ≤ k)).trans fl).trans
      ((le_inv_mul_iff₀ e4).mpr paidδ)

end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Core.Segment
