module

public import OAI.NumberTheory.Langlands.BlochKato.World.Atmos
public import OAI.NumberTheory.Langlands.BlochKato.Hinge.HingeCenter
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.PrizeLaw
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Mega.Ray
import OAI.Geometry.Langlands.BTDilations
import OAI.NumberTheory.Langlands.BTIntervalCompleteness

/-!
# Gleam of the arithmetic side
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.World

open ArithmeticIntersections Packet

open Mega

attribute [local instance] World.good

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K]
  {C : Reel K} {k : ℕ} {B E : Base} {r : Arith.Reversal B.R E.R}
  {s : Stock E.R} {W : World C k B E r s}

variable (W) in
/-- Dualizing the score of fresh external cuts into the arithmetic hub. -/
structure SmokeMirror where
  read : Score2 W.Ext → Score2 W.mega.hub.Cut
  inverts (x) : W.Inverts x (read x)
  iso : Isometry read
  anti : Antitone read
  zero : read 0 = 0
  const (x t) : read (x.addConst t) = (read x).addConst (-t)
  ind (u : W.Ext) (t) (ht : 0 ≤ t) :
    read ((Score2.ind u).scale t) =
      ((Score2.ind (W.mega.repCut (W.fresh.emb (OrderDual.ofDual u)))).scale t).addConst (-t)

abbrev Bulk (W : World C k B E r s) [LMS.CompletionTheory.{0}] (p : Nat.Primes) :=
  (W.mega.m.place (E.prime p)).system W.mega.hubRow

namespace SmokeMirror

open Geometry.Langlands

variable (m : W.SmokeMirror) (p : Nat.Primes)

def incident (x : Score2 W.Ext) :=
  W.mega.hubRow.ofScore (m.read (dilate (logPrime p) x))

private theorem incident_dist (x y) :
    dist (m.incident p x) (m.incident p y) = logPrime p * dist x y := by
  have d := W.mega.hubRow.dist_toScore (m.incident p x) (m.incident p y)
  rw [dim_hub, Real.sqrt_one, one_mul] at d
  rw [← d, incident, incident, Row.toScore_ofScore, Row.toScore_ofScore, m.iso.dist_eq,
    dist_dilate _ _ (logPrime_pos _).le]

private theorem incident_anti : Antitone (m.incident p) := by
  intro x y h
  exact W.mega.hubRow.ofScore.monotone (m.anti ((dilate_le_dilate_iff (logPrime_pos _)).mpr h))

private theorem incident_const (x t) :
    m.incident p (x.addConst t) = shift (m.incident p x) (-(logPrime p*t)) := by
  apply W.mega.hubRow.toScore.injective
  rw [incident, incident, Row.toScore_ofScore, Row.toScore_shift, Row.toScore_ofScore]
  rw [show x.addConst t = shift x t from rfl, dilate_shift _ (logPrime_pos _).le]
  exact m.const _ _

private theorem incident_zero : m.incident p 0 = 0 := by
  apply W.mega.hubRow.toScore.injective
  rw [incident, Row.toScore_ofScore, Row.toScore_zero, dilate_zero, m.zero]

variable [LMS.CompletionTheory.{0}]

def raw (x : Score2 W.Ext) : W.Bulk p :=
  (W.spec p).app (m.incident p x)

def echo (x : Score2 W.Ext) := Hinge.center (m.raw p x)

private theorem mass : BT.mass (W.Bulk p) = 1 := LMS.mass _ _

theorem gleam_echo [BT.AptAPI.{0}] : Hinge.Gleam (m.echo p) := by
  have : RankCC (W.Bulk p) := BTMetric.rankCC _
  let := BT.AptAPI.flat (W.Bulk p)
  refine Hinge.gleam (mass p) (-(logPrime p)) _ (Or.inr ?_) ?_ ?_ ?_
  · exact (W.spec p).app_mono.comp_antitone (m.incident_anti p)
  · intro x
    rw [abs_neg, abs_of_pos (logPrime_pos _), ← incident_dist m p x (0 : Score2 W.Ext)]
    unfold raw
    rw [incident_zero, (W.spec p).app_zero, (W.spec p).dist_app_zero]
  · intro x y
    rw [abs_neg, abs_of_pos (logPrime_pos _), ← incident_dist m p x y]
    exact (W.spec p).dist_app _ _
  · intro x t
    rw [raw, raw, incident_const, (W.spec p).app_shift, neg_mul]

theorem echo_zero : m.echo p 0 = 0 := by
  rw [echo, raw, incident_zero, (W.spec p).app_zero, Hinge.center, LMS.rk_zero, neg_zero, shift_zero]

omit [LMS.CompletionTheory.{0}] in
private theorem incident_ind (u : W.Ext) {t} (ht : 0 ≤ t) :
    m.incident p ((Score2.ind u).scale t) =
      shift (dilate (t*logPrime p)
        (W.mega.sunBase (W.fresh.emb (OrderDual.ofDual u)))) (-(t*logPrime p)) := by
  apply W.mega.hubRow.toScore.injective
  rw [incident, Row.toScore_ofScore, ← Score2.dilate_eq,
    dilate_dilate _ (logPrime_pos _).le ht, mul_comm (logPrime p), Score2.dilate_eq,
    m.ind _ _ (mul_nonneg ht (logPrime_pos _).le), Row.toScore_shift, Row.toScore_dilate,
    sunBase, Row.toScore_ofScore, Score2.dilate_eq]

theorem echo_ind (u : W.Ext) {t} (ht : 0 ≤ t) :
    m.echo p ((Score2.ind u).scale t) =
      let x := W.mega.sun (W.spec p) (W.fresh.emb (OrderDual.ofDual u)) (t * logPrime p)
      (shift x (-rk x)).pt := by
  dsimp only
  rw [echo, raw, incident_ind _ _ _ ht, (W.spec p).app_shift, Cell.pt_shift,
    ← Cell.rk_pt, pt_sun, sunPt_app]
  exact Hinge.center_shift (mass p) _ _

open Mark
variable [HaveMarker]

omit [LMS.CompletionTheory.{0}] in
private theorem line_mul {h : Heat W.Ext} (lh : h.Law)
    {s : Set Wire} (hs : IsReg s) (t : ℝ) :
    h.line s (t * logPrime p) = dilate (logPrime p) (h.line s t) := by
  apply IsRadialPoint.eq _ (logPrime_pos _).le
  constructor
  · rw [← lh.line_zero hs, lh.dist_line _ _ hs, lh.dist_line _ _ hs,
      sub_zero, sub_zero, abs_mul, abs_of_pos (logPrime_pos _)]
    ring
  · rw [← lh.line_zero hs, lh.dist_line _ _ hs, lh.dist_line _ _ hs, sub_zero,
      show t * logPrime p - t = t * (logPrime p - 1) by ring, abs_mul]
    ring

theorem echo_line {h : Heat W.Ext} (lh : h.Law) (air : W.AtmosphereOK h p)
    {s : Set Wire} (hs : IsReg s) (t : ℝ) :
    m.echo p (h.line s t).val = ((W.atmosphere h p).line s t).ref.pt := by
  have reads := air.reads s hs t
  rw [line_mul p lh hs, Centered.val_dilate] at reads
  rw [echo, raw, incident, ← reads.pt W p (m.inverts _), Hinge.center,
    LMS.Centered.rk_eq (MarkerBridge.Yard.centered _), neg_zero, shift_zero]

end SmokeMirror

end OAI.NumberTheory.Langlands.BlochKato.World
