module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Delta.Radio
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Mooring
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Sense.Flex
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Away
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.GuardCalc
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX.Solid

/-!
# Sensor pin geometry

Flooding bounds uniform in platforms, with invertibility of away caps.
-/

@[expose] public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Delta
noncomputable section
open _root_.CategoryTheory CategoryTheory P2 P4 SharedCat
open Platform

namespace Radio
variable {s : Setting} (r : Radio s)
variable {v w : r.P.Word} {ps qs : r.P.Cuts}
variable {J : Finset ℝ} {x : ℝ}
open P3 LegTwist

lemma tw_eq (d) : r.tw d = STw.ofTT s.p (d.eval r.P.i) := rfl

lemma cut_eq (q : Cut r.P.W.T) : (r.tw.cut q).val = r.tw q.val := rfl

lemma tw_leg {d : r.P.W.T} (h : d.leg = 0) : (r.tw d).leg = 0 := by
  rw [r.tw_eq, STw.leg_ofTT]
  funext x
  change d.leg x _ = 0
  rw [h]; rfl

lemma t_leg : r.t.leg = 0 := r.tw_leg rfl

lemma pin (x l : ℝ) :
    r.tw.cut (r.P.pin x l) = STw.width s.p (r.P.a x) l.toNNReal := by
  apply Subtype.ext
  rw [r.cut_eq,r.tw_eq,STw.coe_width_ofTT]
  simp [Platform.pin,Platform.v,Platform.num,WX.pole_apply]

abbrev bar (x l : ℝ) : Cut r.Tz :=
  STw.width s.p (r.P.a x) l.toNNReal

/-- Precision sufficient to see a pin of duration d. -/
def voltage (s : Setting) (d : ℝ) : ℕ :=
  ⌈(d.toNNReal : ℝ) / Phase.period s.p * s.p⌉₊

lemma voltage_bound (s : Setting) (d : ℝ) :
    (d.toNNReal : ℝ) ≤ (voltage s d : ℝ) / s.p * Phase.period s.p :=
  (div_le_iff₀ (Phase.period_pos s.p)).mp
    ((le_div_iff₀ (Nat.cast_pos.mpr s.p.prop.pos : (0:ℝ) < s.p)).mpr (Nat.le_ceil _))

abbrev Flood (ps) (x : ℝ) (N : ℕ) :=
  r.y.Flood (r.cuts ps) (r.P.a x) N

variable {d : ℝ → ℝ}

lemma regular (h : r.P.Safe J ps d) (w) :
    QSlot.Regular (r.y.X w) (r.cuts ps) :=
  (h.solid w).regSense r.p

lemma bare (h : r.P.Safe J ps d) (q) (m : q ∈ r.cuts ps) :
    q.val.leg = 0 := by
  obtain ⟨p,k,rfl⟩ := List.mem_map.mp m
  exact r.tw_leg (h.bare p k)

lemma bar_killed (h : r.P.Safe J ps d) (m : x ∈ J) :
    r.y.Killed (r.cuts ps) (r.bar x (d x)) := by
  rw [bar,← r.pin]
  exact h.kills x m r.p

lemma floods (h : r.P.Safe J ps d) (m : x ∈ J) :
    r.Flood ps x (voltage s (d x)) :=
  (r.bar_killed h m).flood_width (voltage_bound ..)

/-- An away-from-p pole cap. -/
structure Away (b : r.P.W.Cap) : Prop where
  nn : 0 ≤ b
  get : r.P.v.get b = 0

/-- Single-place cap, actually zero. -/
abbrev shore := r.P.v.single (-r.P.lo)

lemma shore_zero : r.shore = 0 := by simp [shore,r.P.lo_zero]

lemma away_shore : r.Away r.shore := by rw [r.shore_zero]; exact ⟨le_rfl,by simp⟩

/-- Sensor twist with cap. -/
abbrev z (x : ℝ) (b : r.P.W.Cap) :=
  r.tw (r.P.d + r.P.W.pole (r.P.a x) b)

lemma z_leg (x b) : (r.z x b).leg = 0 := by
  apply r.tw_leg
  change (0 : r.P.W.I → r.P.W.L) + 0 = 0
  rw [zero_add]

lemma z_shore (x) : r.z x r.shore = r.t := by rw [z,r.shore_zero,map_zero,add_zero]

lemma z_mono (x) : Monotone (r.z x) :=
  fun _ _ e => r.tw.monotone (add_le_add le_rfl ((r.P.W.pole _).monotone' e))

variable {r} {b : r.P.W.Cap}

lemma Away.shore (h : r.Away b) : r.shore ≤ b := by rw [r.shore_zero]; exact h.nn

lemma Away.le (h : r.Away b) (x) : r.t ≤ r.z x b := by
  rw [← r.z_shore x]; exact r.z_mono _ h.shore

lemma Away.val (h : r.Away b) : r.P.v.get b = -r.P.lo := by simp [h.get,r.P.lo_zero]

variable (r)

/-- Ordinary pole of a cap. -/
private def funCap (b : r.P.W.Cap) : RefinedPole s.p :=
  ordinary _ (b.uniform r.P.i)

private lemma cap_nn {c : r.P.W.Cap} (h : 0 ≤ c) : 0 ≤ r.funCap c := by
  have e : 0 ≤ c.uniform := by rw [← Ctrl.uniform_zero,Ctrl.uniform_le_uniform]; exact h
  exact map_nonneg _ (e r.P.i)

private lemma tw_pole (x c) :
    r.tw (r.P.W.pole x c) = unary x (r.funCap c) := by
  rw [r.tw_eq, WX.pole_apply, eval_unary, STw.ofTT_unary]
  rfl

private lemma z_sub (x c) :
    r.t = r.z x c - unary (r.P.a x) (r.funCap c) := by
  rw [eq_sub_iff_add_eq,z,t,← r.tw_pole]
  exact (map_add (STw.ofTT s.p |>.comp (r.P.W.dial.eval r.P.i)) _ _).symm

/-- Rewriting increase puzzles, avoiding dependent motives. -/
private lemma inc_eq_of {a e : r.Tz} (l : a ≤ e)
    (q : Cut r.Tz) (f : a = e - q.val)
    (iso : IsIso (QSlot.inc (r.slot w ps) q e)) :
    IsIso (r.inc w ps l) := by subst a; exact iso

variable {r}

lemma Away.iso (h : r.Away b) (u : r.P.Safe J ps d) (m : x ∈ J) (w) :
    IsIso (r.inc w ps (h.le x)) := by
  let a := r.P.v.single (max (r.P.num (d x)) 0)
  let p : Cut (RefinedPole s.p) := ⟨r.funCap a,r.cap_nn (by simp [a])⟩
  let q : Cut (RefinedPole s.p) := ⟨_,r.cap_nn h.nn⟩
  have e : r.tw.cut (r.P.pin x (d x)) = pinCut (r.P.a x) p :=
    Subtype.ext (r.tw_pole (r.P.a x) a)
  have ap : apart p.val q.val :=
    RefinesPole.apart_ordinary (Apart.symm (r.P.v.apart_single h.get _ r.P.i))
  have ki : r.y.Killed (r.cuts ps) (pinCut (r.P.a x) p) := by
    rw [← e,r.pin]; exact r.bar_killed u m
  have ac : SlotAcyclic (RΓ (r.y.X w)) [pinCut (r.P.a x) p,pinCut (r.P.a x) q] :=
    (r.y.sliceFrame w).sliced.cr _ ap
  apply r.inc_eq_of _ (pinCut (r.P.a x) q) (r.z_sub x b)
  exact ((r.regular u w).crt (r.y.isPMat w).toIsSheaf ac).1.iso_of_killed_left (ki w) _

end Radio

end
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Delta
