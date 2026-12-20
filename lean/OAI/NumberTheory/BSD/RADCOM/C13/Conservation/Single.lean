module
public import OAI.NumberTheory.BSD.RADCOM.C13.Conservation.SingleService
public import OAI.NumberTheory.BSD.RADCOM.C13.Conservation.TensorDefs
public import OAI.NumberTheory.BSD.RADCOM.C13.Conservation.RuleDefs
public import OAI.NumberTheory.BSD.RADCOM.C13.Conservation.ExpansionDefs
import OAI.NumberTheory.BSD.RADCOM.C13.Conservation.Energy
import OAI.NumberTheory.BSD.RADCOM.C13.Conservation.Layer
import OAI.NumberTheory.BSD.RADCOM.Pencil.Cut.Basic

/-!
# Calibration implies conservation of a single cut
-/

noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.C13.Conservation

open Sheet OAI.NumberTheory.HeckeWeil.AR Filter Function
open scoped RealInnerProductSpace Topology
open QMat (unitRow)

variable {T : Tower} {W : Coh} [W.Linear KB] {d : ℕ} {M : Marks d}
  {A H B : Pen T W.C} {L X Y : HMat ℕ → W.G.Cut}
  {ta tw : ℚ} {a w t : Fin d → ℚ} {i : Fin d} {b Q x y : HMat ℕ}
  {ν : ℝ} {P : ℕ → Partition W}

variable {G : (HMat ℕ → W.G.Cut) → HMat ℕ → HMat ℕ}
  {p : ℕ → ℕ → HMat ℕ → W.G.Cut}

open scoped Quaternion

/-- Score difference calibrated by the deficit. -/
theorem score_le {s : ℍ} {r t : ℚ} {y z : ℕ} {u v ε : ℝ} {f g : HMat ℕ}
    (h : CellCal y z ε s r t (u-v) (f-g) f)
    (hr : 0 < r) (ht : 0 < t) :
    score r t y z s u f - score r t y z s v g ≤
      (r:ℝ) * t * (ε^2 * f.diagonal z) := by
  have hrank := h.rank
  have hi := mul_le_mul_of_nonneg_left h.bound
    (show 0 ≤ (r:ℝ) * t by positivity)
  simp only [deficit,HMat.diagonal_sub,HMat.mat_sub,QMat.sub_apply,inner_sub_right] at hi hrank
  rw [score,score]
  linear_combination hi + ((r:ℝ) * ‖s‖^2 + t) * hrank


namespace Scene
variable (s : Scene M A H B ta tw Q ν G P a w)
  (g : ∀ n, Good M A H B ta tw ν (rate n) (P n))
include s g

theorem full :
    Layer M A H B ta tw Q ν G P a w B.gen.full (fun n => (P n).p) where
  toScene := s
  flat := s.engine.rule.full
  lift n k := by
    have l := (g n).lift k
    have he : Set.EqOn ((P n).p' k) (cap (P n).p' B.gen.full k) B.dom :=
      fun _ hb => (inf_eq_left.mpr (l.both.lex.le hb)).symm
    exact {
      left := l.left
      both := {
        flat := l.both.flat.congr he
        reg := fun _ hb => by rw [← he hb]; exact l.both.reg hb
      }
      split hx hy := by rw [← he (s.base.joint.mem hx hy)]; exact l.split hx hy
    }

theorem restricted (l : Lift A H B X Y)
    (c : ∀ n, Cal M A ta tw G X (rate n) (P n)) :
    Layer M A H B ta tw Q ν G P a w Y (fun n => cap (P n).p X) where
  toScene := s
  flat := l.both
  lift n k := s.tensor.meet ((g n).lift k) l ((c n).meet k)


theorem nonneg (l : Lift A H B X Y)
    (c : ∀ n, Cal M A ta tw G X (rate n) (P n)) (i) :
    0 ≤ lead M (B.cutDeg Y) (M.diag a w) i (a i) (w i) := by
  have f := s.full g
  have e := s.restricted g l c
  let R := q (B.cutDeg B.gen.full) (M.diag a w) (horiz M i) (horiz M i)
  have z : Tendsto (fun n => (a i : ℝ) * w i * (rate n ^ 2 * R)) atTop (𝓝 0) := by
    simpa using ((rate_limit.pow 2).mul_const R).const_mul ((a i:ℝ) * w i)
  apply (s.full_lead_nonneg s.ha s.hw i).trans
  refine sub_nonpos.mp (le_of_tendsto_of_tendsto ((f.limit i).sub (e.limit i)) z
    (Eventually.of_forall fun n => ?_))
  unfold R
  beta_reduce
  rw [← f.sum_zz n i, Finset.mul_sum,Finset.mul_sum, ← Finset.sum_sub_distrib]
  exact Finset.sum_le_sum fun k hk =>
    score_le ((c n).cell s.ha s.hw i k (Finset.mem_range.mp hk))
      (s.ta_nonneg.trans_lt (s.ha i)) (s.tw_nonneg.trans_lt (s.hw i))

end Scene


theorem primary [RuleService] [ExpansionService] [EnergyService] [TensorService]
    [T.Laws] [W.Strict] [W.Metric] [W.TensorCompat]
    (h : Base M A H B ta tw Q) (p : Pairing M A H B ta tw G)
    (k : Calibrated M A H B ta tw G ν X Y) :
    Amp.Primary M B ta tw Y := by
  choose P g c using (fun n => k.calibrated (rate n) (rate_pos n))
  have t := TensorService.tensor h
  have raw : RawSeq M B ta tw Q ν P := ⟨h.toAmbient,h.entry,fun n => t.raw (g n)⟩
  have out := EnergyService.of_seq raw
  have run := out.run h.toAmbient
  refine run.primary k.lift.both ?_
  intro a w ha hw
  have s : Scene M A H B ta tw Q ν G P a w := ⟨run,h,t,p,raw,out,ha,hw⟩
  exact s.nonneg g k.lift c

public theorem singleService [RuleService] [ExpansionService]
    [EnergyService] [TensorService] : SingleService where
  primary := primary

end OAI.NumberTheory.BSD.RADCOM.C13.Conservation
