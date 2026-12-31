module

public import OAI.MathematicalPhysics.NewtonianGravity.Three.CD.World
public import OAI.MathematicalPhysics.NewtonianGravity.Three.JobNC
public import OAI.MathematicalPhysics.NewtonianGravity.Three.CE.StripSpec
import OAI.MathematicalPhysics.NewtonianGravity.Three.Macro.Expand
import OAI.MathematicalPhysics.NewtonianGravity.Three.KnobTac

/-!
# Expanding maneuvers into calibration strips

The world for a family of calibration strips. Here is also where we cross
the header interface, turning `Can` into `HasStrip`:

* `strip` without a gateway;
* `send` / `recv` adjoining one gateway prescription.

First build chunks of indexed paths, either from an ordinary macro or
for an individual gateway. In both cases we can compute the chart of predicted states
even without the deck condition (that condition is for correctness). Transfer
to the context restricted by deck only at the end.
-/

@[expose] public section
noncomputable section
namespace OAI.MathematicalPhysics.NewtonianGravity.Three.CD
open CE CB Macro Filter NC

variable {D : Dim} {A : Alphabet D.d} (S : Setup D) (K : Knobs) (a : Loop)
variable {α : Type} {C : Ctx α}

/-- Job world without extra loop. -/
def jobWorld : World (Job D) (Priv D) :=
  ⟨Job.ctx D, Priv.ctx S K, Priv.job, Priv.ext_job S K, Job.tendsto D⟩

/-- Strip family world. -/
def loopWorld : World (PubIndex D) (PrivIndex D) :=
  ⟨a.pub D, a.priv S K, CE.drop, a.ext_drop S K, a.tends_pub D⟩

namespace World.View

variable {S K a}

lemma recoverJob {i} (v : (jobWorld S K).View C i)
    (hs : Runs .nc C (fun x => (i x).s)) :
    Ext (Priv.ctx S K) C i :=
  let hj : Runs .nc C (fun x => (i x).job) := v.ext.inp
  ⟨v.ext.n, v.tendsto, Priv.runs_mk (Job.runs_n hj) (Job.runs_rom hj) hs⟩

lemma recoverLoop {i} (v : (loopWorld S K a).View C i)
    (hs : Runs .nc C (fun x => (i x).1.s)) :
    Ext (a.priv S K) C i := by
  change ((jobWorld S K).over (l := fun j => a.count j.n)
    (a.small.pull (Job.tendsto D))).View C i at v
  exact v.of_over (v.parent.recoverJob hs)

end World.View

/-- Test ball for strict paths at strip boundaries. -/
def stripBall (y : PrivIndex D) : Set (Pairs D.d ℂ) :=
  Metric.closedBall 0 (scaleL y.1.n ^ (-0.902 * K.A))

lemma stripBall_zero (y : PrivIndex D) : 0 ∈ stripBall K y :=
  Metric.mem_closedBall_self (by unfold scaleL; positivity)

/-- Width accessible for strip indexing. -/
lemma runs_stripWidth : Runs .nc (a.pub D) (fun x => K.stripLen x.1.n) := by
  have h : Large (a.pub D) (fun x => x.1.n) := ⟨fun _ => rfl, a.tends_pub D⟩
  nc

structure StripBudget (E : Engine A) (K : Knobs) : Prop where
  spec : E.Spec
  length : K.lo 32950 < K.lo 32400
  expansion : K.lo 32800 + (E.K : ℝ) * K.ν ≤ K.lo 31600

lemma eventually_stripBudget {E : Engine A} (H : E.Spec) : ∀ᶠ K in hierarchy, StripBudget E K := by
  have h : ∀ᶠ K in hierarchy,
      K.lo 32950 < K.lo 32400 ∧ K.lo 32800 + (E.K : ℝ) * K.ν ≤ K.lo 31600 := by knobs
  exact h.mono fun _ h => ⟨H, h.1, h.2⟩

variable {S K a}
variable {E : Engine A} {lane : Bool}

namespace Strict

private abbrev boot (K : Knobs) (y : PrivIndex D) := y.1.job.boot K

private lemma runs_boot (K : Knobs) : Runs .nc (a.priv S K) (boot K) :=
  Job.runs_boot K (Priv.runs_job (a.runs_priv S K).fst)

private def Chunk (E : Engine A) (K : Knobs) (S : Setup D) (a : Loop) (lane : Bool)
    (off len : PubIndex D → ℕ) (left right : PrivIndex D → Lift D.d ℂ) : Prop :=
  ∃ (ops : PubIndex D → List (Op A)) (p : PrivIndex D → StrictPath E),
    Index .nc (a.pub D) ops ∧ (∀ x, (ops x).length = len x) ∧
    RunsPath (middle K) (a.priv S K) p ∧
    ∀ᶠ y in (a.priv S K).l,
      Deck E (boot K y) lane (off (CE.drop y)) (ops (CE.drop y)) →
      (p y).On (stripBall K y) (len (CE.drop y) * E.time (K.width y.1.n)) (left y) (right y)

variable {off len n : PubIndex D → ℕ} {l m r : PrivIndex D → Lift D.d ℂ}

private lemma Chunk.append (h : Chunk E K S a lane off len l m)
    (h' : Chunk E K S a lane (fun x => off x + len x) n m r) :
    Chunk E K S a lane off (fun x => len x + n x) l r := by
  obtain ⟨_, _, i, u, p, e⟩ := h
  obtain ⟨_, _, j, v, q, f⟩ := h'
  refine ⟨_, _, i.append j, fun x => by rw [List.length_append, u, v], p.append q, ?_⟩
  filter_upwards [e, f] with y he hf
  intro d
  rw [add_mul]
  have hr := d.right
  rw [u] at hr
  exact (he d.left).append (hf hr)

private lemma Chunk.strip (h : Chunk E K S a lane off len l r)
    {left right : PrivIndex D → Lift D.d ℂ}
    (hl : ∀ x, len x = K.stripLen x.1.n)
    (ends : ∀ᶠ y in (a.priv S K).l, l y = left y ∧ r y = right y) :
    HasStrip E K S a lane off left right := by
  obtain ⟨ops, p, i, u, hp, e⟩ := h
  refine ⟨_, i, .of_forall fun x => (u x).trans (hl x), p, hp.on _, ?_⟩
  refine (Ctx.eventually_on _).mpr ((ends.and e).mono ?_)
  rintro y ⟨⟨hl', hr⟩, he⟩
  rw [hl, hl', hr] at he
  exact he

private lemma of_can (B : StripBudget E K) {s t}
    (h : (loopWorld S K a).Can E K (stripBall K) s t)
    (ho : Runs .nc (a.pub D) off)
    (hl : Runs .nc (a.pub D) len)
    (bound : ∀ x, K.stripLen x.1.n - 1 ≤ len x) :
    Chunk E K S a lane off len
      (fun y => seam E (boot K y) lane (off (CE.drop y)) (s y))
      (fun y => seam E (boot K y) lane (off (CE.drop y) + len (CE.drop y)) (t y)) := by
  obtain ⟨plan, i, l, tape, e⟩ := h.pad B.length hl (.of_forall bound)
  have hp := runs_expand B.spec (K.lo_pos 32800).le (K.lo_pos 32000).le
    (runs_boot (a := a) (S := S) K) K.rate_width (.const lane)
    (ho.lift (a.ext_drop S K)).up (i.lift (a.ext_drop S K)).up e
  refine ⟨_, _, index_block i, fun x => (length_block _).trans (l x), hp.mono B.expansion, ?_⟩
  refine e.valid.mono fun y v d => ?_
  dsimp only
  rw [← l]
  exact expand_on B.spec.toValid ⟨_, stripBall_zero K y⟩ d v

end Strict

/-- Gateway applicability conditions. Memory bound and smallness
will already follow from the ordinary maneuver. -/
structure GateOK (E : Engine A) (K : Knobs) (y : PrivIndex D)
    (out : Bool) (g : Gateway A) (s : State D.d) : Prop where
  label : A.out g.label = out
  fits : g.Fits (fmt E K y.1.n)
  momentum (z) : z ∈ stripBall K y → ∀ i,
    2 ^ g.mag * ‖s.pose.f z (.inr i)‖ ≤ 1 / 64

namespace Strict

variable {off : PubIndex D → ℕ}

private lemma of_gate (B : StripBudget E K) {s t out} {g : PubIndex D → Gateway A}
    (h : (loopWorld S K a).Can E K (stripBall K) s t)
    (ho : Runs .nc (a.pub D) off) (hg : Runs .nc (a.pub D) g)
    (ok : ∀ᶠ y in (a.priv S K).l, GateOK E K y out (g (CE.drop y)) (s y)) :
    Chunk E K S a lane off (fun _ => 1)
      (fun y =>
        bif out then seam E (boot K y) lane (off (CE.drop y)) (s y)
        else mouth E (boot K y) lane (off (CE.drop y)) (g (CE.drop y)) (s y))
      (fun y =>
        bif out then mouth E (boot K y) lane (off (CE.drop y)) (g (CE.drop y)) (s y)
        else seam E (boot K y) lane (off (CE.drop y) + 1) (s y)) := by
  obtain ⟨_, _, _, _, _, e⟩ := h
  have hp := runs_gateway B.spec (K.lo_pos 32800).le (K.lo_pos 32000).le
    (runs_boot (a := a) (S := S) K) K.rate_width (.const lane)
    (ho.lift (a.ext_drop S K)).up (hg.lift (a.ext_drop S K)).up e.src_runs
  refine ⟨fun x => [.inr (g x)], _, by nc, fun _ => rfl, hp.mono B.expansion, ?_⟩
  refine (ok.and e.src_in).mono ?_
  rintro y ⟨ok, in_⟩ d
  rw [one_mul, ← ok.label]
  exact gateway_on B.spec.toValid ⟨_, stripBall_zero K y⟩ d ok.fits in_.1
    (fun z hz => ⟨in_.2 z hz, ok.momentum z hz⟩)

end Strict

namespace World.Can

open Strict

variable {off : PubIndex D → ℕ} {s t : PrivIndex D → State D.d}
  {left right : PrivIndex D → Lift D.d ℂ}

theorem strip (h : (loopWorld S K a).Can E K (stripBall K) s t)
    (B : StripBudget E K) (ho : Runs .nc (a.pub D) off)
    (ends : ∀ᶠ y in (a.priv S K).l,
      seam E (y.1.job.boot K) lane (off (CE.drop y)) (s y) = left y ∧
      seam E (y.1.job.boot K) lane (off (CE.drop y) + K.stripLen y.1.n) (t y) = right y) :
    HasStrip E K S a lane off left right :=
  (of_can B h ho (runs_stripWidth K a) (fun _ => Nat.sub_le ..)).strip (fun _ => rfl) ends

variable {g : PubIndex D → Gateway A}

/-- Attach outgoing gateway to a recovery maneuver (used in reverse). -/
theorem send (h : (loopWorld S K a).Can E K (stripBall K) s t)
    (B : StripBudget E K) (ho : Runs .nc (a.pub D) off) (hg : Runs .nc (a.pub D) g)
    (ok : ∀ᶠ y in (a.priv S K).l, GateOK E K y true (g (CE.drop y)) (s y))
    (ends : ∀ᶠ y in (a.priv S K).l,
      seam E (y.1.job.boot K) lane (off (CE.drop y)) (t y) = left y ∧
      mouth E (y.1.job.boot K) lane (off (CE.drop y) + (K.stripLen y.1.n - 1))
        (g (CE.drop y)) (s y) = right y) :
    HasStrip E K S a lane off left right := by
  have l := (runs_stripWidth (D := D) K a).sub (.const 1)
  have h₀ := of_can (lane := lane) B h.rev ho l (fun _ => le_rfl)
  have h₁ := of_gate (lane := lane) B h (ho.add l) hg ok
  simp only [Bool.cond_true] at h₁
  exact (h₀.append h₁).strip (fun _ => Nat.sub_add_cancel (Nat.two_pow_pos _)) ends

/-- Incoming gateway followed by recovery. -/
theorem recv (h : (loopWorld S K a).Can E K (stripBall K) s t)
    (B : StripBudget E K) (ho : Runs .nc (a.pub D) off) (hg : Runs .nc (a.pub D) g)
    (ok : ∀ᶠ y in (a.priv S K).l, GateOK E K y false (g (CE.drop y)) (s y))
    (ends : ∀ᶠ y in (a.priv S K).l,
      mouth E (y.1.job.boot K) lane (off (CE.drop y)) (g (CE.drop y)) (s y) = left y ∧
      seam E (y.1.job.boot K) lane (off (CE.drop y) + K.stripLen y.1.n) (t y) = right y) :
    HasStrip E K S a lane off left right := by
  have l := (runs_stripWidth (D := D) K a).sub (.const 1)
  have h₀ := of_gate (lane := lane) B h ho hg ok
  simp only [Bool.cond_false] at h₀
  have h₁ := of_can (lane := lane) B h (ho.add (.const 1)) l (fun _ => le_rfl)
  have w n : 1 + (K.stripLen n - 1) = K.stripLen n :=
    Nat.add_sub_of_le (Nat.two_pow_pos _)
  refine (h₀.append h₁).strip (fun _ => w _) ?_
  simp only [add_assoc, w]
  exact ends

end World.Can
end OAI.MathematicalPhysics.NewtonianGravity.Three.CD
