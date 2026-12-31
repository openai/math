module

public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.AP.Sch.RocketEpoch
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.Block.Valid
import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.AP.Sch.RocketSchTrace
import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.Block.Cue

/-! # Stationary blocks solve the quiet cue -/

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.AP.Sch

set_option autoImplicit false
public section
noncomputable section
open SmoothBranching

open Set Filter Topology Block
open scoped ContDiff SmoothBranching.FastInstances SmoothBranching.FastInstances.Normed

variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
  {K : Set P} {a : V 3} {k : ℕ}

theorem face_proper (ha : Pos a) (m : ℝ) : (face a m).Proper where
  cash := cash a m ha
  spin := by
    intro v d u hd hu
    exact (mul_zero _).symm

private theorem solvesAt (ha : Pos a) (m : ℝ) (B : Box) (hb : B.bot = 0)
    {p : Pt} (hp : p.u ≠ 0) :
    ((face a m).problem 1 (tilt a) 0).SolvesAt B (state a m) p where
  full := fullAt ha m hp
  left _ := rfl
  bot hw := by
    change _ = Scri.broadcast 1 (tilt a) 0 0 (bill a m) (p.v, p.u)
    rw [broadcast m ha hp]
    rw [hb, Pi.zero_apply] at hw
    exact congrArg (state a m) (Prod.ext (Prod.ext rfl hw) rfl)

theorem solves (ha : Pos a) (m : ℝ) (B : Box) (hb : B.bot = 0) (j : ℕ∞ω) :
    ((face a m).problem 1 (tilt a) 0).Solves j B (state a m) where
  equiv := isEquiv a m
  cd _ hp := cd_state contDiffAt_const contDiffAt_const contDiffAt_id ha hp.2.2
  onSet _ hp := solvesAt ha m B hb hp.2.2

theorem corner (ha : Pos a) (m : ℝ) (B : Box) (hb : B.bot = 0) (j : ℕ∞ω) :
    ((face a m).problem 1 (tilt a) 0).Corner j B := by
  refine ⟨state a m, fun p hp => ?_⟩
  have hp' : p.2 ≠ 0 := hp.1.1.2.2
  filter_upwards [continuousAt_snd.eventually_ne hp'] with z hz
  exact ⟨cd_state contDiffAt_const contDiffAt_const contDiffAt_id ha hz,
    fun _ => solvesAt ha m B hb hz⟩

theorem ready (ha : Pos a) (m : ℝ) : (face a m).Ready k 1 (shift a) where
  toProper := face_proper ha m
  corner := corner ha m _ rfl _

theorem face_cd (ha : Pos a) {m : P → ℝ} (hm : ∀ p ∈ K, ContDiffAt ℝ k m p)
    (W : ℝ) : Face.CD k K W (fun p => face a (m p)) := by
  intro p hp z _ hz
  change ContDiffAt ℝ k (fun y => (mass a (m y.1) y.2.2, (0 : ℂ), (0 : ℂ))) (p, z)
  exact (cd_mass contDiffAt_const ((hm p hp).comp (p, z) contDiffAt_fst)
    contDiffAt_snd.snd ha hz).prodMk contDiffAt_const

/-- Quiet interval, top at depth W which must be strictly outflow,
expressed by negativity of the radial speed. -/
theorem valid (ha : Pos a) {m : P → ℝ} (hm : ∀ p ∈ K, ContDiffAt ℝ k m p)
    {T W : ℝ} (hT : 0 < T) (hW : 0 < W)
    (htop : ∀ p ∈ K, ∀ u : Q, u ≠ 0 → rate a (m p) (n u) W < 0) :
    (cell a m W).Valid k K (cue a T)
      (fun p => face a (m p)) (fun p => face a (m p)) where
  good := Cue.good_const hT (fun u hu => ha.lapse (p := ((0, 0), u)) hu)
  box := ⟨hT, fun _ _ => hW, fun _ _ => .of_forall fun _ => contDiffAt_const,
    fun _ _ => .of_forall fun _ => contDiffAt_const⟩
  out := by
    intro p hp v _ u hu
    let z : Pt := ((v, W), u)
    change deriv (fun _ => W) v < (state a (m p) z).speed z.w (lapse a z)
    rw [deriv_const, speed a (m p) z (ha.lapse hu).ne']
    exact mul_pos_of_neg_of_neg (neg_neg_of_pos (pow_pos hW 2)) (htop _ hp _ hu)
  cd z hz := cd_state contDiffAt_const ((hm _ hz.1).comp z contDiffAt_fst)
    contDiffAt_snd ha hz.2.2.2
  margin := ⟨1, one_pos, .of_forall fun p =>
    ⟨solves ha (m p) _ rfl _, face_proper ha (m p), face_proper ha (m p),
      fun _ hu => pay (m p) ha hu 0 T, fun _ _ _ _ => rfl⟩⟩

theorem valid_rest (m : ℝ) {T W : ℝ} (hT : 0 < T) (hW : 0 < W)
    (htop : 1 / 2 < W * m) :
    (cell 0 (fun _ => m) W).Valid k K (cue 0 T)
      (fun _ => faceRest m) (fun _ => faceRest m) := by
  apply valid pos_zero (fun _ _ => contDiffAt_const) hT hW
  intro p _ u _
  simp only [rate, ell_zero, one_pow, div_one]
  rw [show 1 - (1 : ℝ) / 2 = 1 / 2 by norm_num]
  exact sub_neg.mpr htop

end
end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.AP.Sch
