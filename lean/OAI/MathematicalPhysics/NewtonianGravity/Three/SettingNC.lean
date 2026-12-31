module

public import OAI.MathematicalPhysics.NewtonianGravity.Three.CLSpec
public import OAI.MathematicalPhysics.NewtonianGravity.NC.RunsQ
public import OAI.MathematicalPhysics.NewtonianGravity.NC.Bridges
import OAI.MathematicalPhysics.NewtonianGravity.NC.CommonArith

/-!
# Basic computational rules for settings (§CL)

`nc` support for operations on settings, lengths, and for exact rational computation with
fixed knobs. For real computations on these values, first use `RunsQ.runsR`.
-/

public section
namespace OAI.MathematicalPhysics.NewtonianGravity.Three
open Filter NC

variable {α : Type*} {C : Ctx α} {m : Mode}

namespace Knobs
variable (k : Knobs)

@[nc] lemma runsQ_hi (i : ℕ) : RunsQ m C (fun _ => k.hi i) :=
  RunsQ.ratCast _

@[nc] lemma runsQ_lo (i : ℕ) : RunsQ m C (fun _ => k.lo i) :=
  RunsQ.ratCast _

@[nc] lemma runsQ_A : RunsQ m C (fun _ => k.A) := RunsQ.ratCast _
@[nc] lemma runsQ_η : RunsQ m C (fun _ => k.η) := RunsQ.ratCast _
@[nc] lemma runsQ_PT : RunsQ m C (fun _ => k.PT) := RunsQ.ratCast _
@[nc] lemma runsQ_PTin : RunsQ m C (fun _ => k.PTin) := RunsQ.ratCast _
@[nc] lemma runsQ_PM : RunsQ m C (fun _ => k.PM) := RunsQ.ratCast _
@[nc] lemma runsQ_bin : RunsQ m C (fun _ => k.bin) := RunsQ.ratCast _
@[nc] lemma runsQ_grid : RunsQ m C (fun _ => k.grid) := RunsQ.ratCast _
@[nc] lemma runsQ_PI : RunsQ m C (fun _ => k.PI) := RunsQ.ratCast _
@[nc] lemma runsQ_gate : RunsQ m C (fun _ => k.gate) := RunsQ.ratCast _
@[nc] lemma runsQ_letter : RunsQ m C (fun _ => k.letter) := RunsQ.ratCast _
@[nc] lemma runsQ_tick : RunsQ m C (fun _ => k.tick) := RunsQ.ratCast _
@[nc] lemma runsQ_mem : RunsQ m C (fun _ => k.mem) := RunsQ.ratCast _
@[nc] lemma runsQ_sch : RunsQ m C (fun _ => k.sch) := RunsQ.ratCast _
@[nc] lemma runsQ_pad : RunsQ m C (fun _ => k.pad) := RunsQ.ratCast _
@[nc] lemma runsQ_symRate : RunsQ m C (fun _ => k.symRate) := RunsQ.ratCast _
@[nc] lemma runsQ_prog : RunsQ m C (fun _ => k.prog) := RunsQ.ratCast _
@[nc] lemma runsQ_req : RunsQ m C (fun _ => k.req) := RunsQ.ratCast _
@[nc] lemma runsQ_syn : RunsQ m C (fun _ => k.syn) := RunsQ.ratCast _
@[nc] lemma runsQ_tiny : RunsQ m C (fun _ => k.tiny) := RunsQ.ratCast _
@[nc] lemma runsQ_ρ : RunsQ m C (fun _ => k.ρ) := RunsQ.ratCast _
@[nc] lemma runsQ_ν : RunsQ m C (fun _ => k.ν) := RunsQ.ratCast _
@[nc] lemma runsQ_ey : RunsQ m C (fun _ => k.ey) := RunsQ.ratCast _
@[nc] lemma runsQ_b : RunsQ m C (fun _ => k.b) := RunsQ.ratCast _
@[nc] lemma runsQ_thru : RunsQ m C (fun _ => k.thru) := RunsQ.ratCast _
@[nc] lemma runsQ_s : RunsQ m C (fun _ => k.s) := by unfold s; nc

end Knobs

variable {l : Filter α} {n x : α → ℕ}

@[nc] lemma poly_ceil (r : ℝ) (h : IsPoly l n x) :
    IsPoly l n (fun a => ⌈r * x a⌉₊) := by
  apply h.trans
  exact (RateBound.ceil_mul (le_max_left 0 r)).poly.mono
    (Eventually.of_forall fun _ => Nat.ceil_mono
      (mul_le_mul_of_nonneg_right (le_max_right ..) (Nat.cast_nonneg _)))

@[nc] lemma poly_floor (r : ℝ) (h : IsPoly l n x) :
    IsPoly l n (fun a => ⌊r * x a⌋₊) :=
  (poly_ceil r h).mono (Eventually.of_forall fun _ => Nat.floor_le_ceil _)

@[nc] lemma runsQ_ofScientific (b : ℕ) (s : Bool) (e : ℕ) :
    RunsQ m C (fun _ => OfScientific.ofScientific b s e) := by
  rw [← Rat.cast_ofScientific]
  exact RunsQ.ratCast _

namespace Knobs

variable (k : Knobs)

@[nc] lemma runs_massBits (h : Runs m C x) :
    Runs m C (fun a => k.massBits (x a)) := by
  unfold massBits
  nc

@[nc] lemma runs_yawBits (h : Runs m C x) :
    Runs m C (fun a => k.yawBits (x a)) := by
  unfold yawBits
  nc

@[nc] lemma poly_massBits (h : IsPoly l n x) :
    IsPoly l n (fun a => k.massBits (x a)) :=
  h.trans k.rate_massBits.poly

@[nc] lemma poly_yawBits (h : IsPoly l n x) :
    IsPoly l n (fun a => k.yawBits (x a)) :=
  h.trans k.rate_yawBits.poly

@[nc] lemma runs_width (h : Runs m C x) :
    Runs m C (fun a => k.width (x a)) := by
  unfold width
  nc

@[nc] lemma poly_width (h : IsPoly l n x) :
    IsPoly l n (fun a => k.width (x a)) :=
  h.trans k.rate_width.poly

@[nc] lemma runs_stripLen (h : Runs m C x) (hp : C.Poly x) :
    Runs m C (fun a => k.stripLen (x a)) := by
  unfold stripLen
  nc

@[nc] lemma runs_virtualLen (h : Runs m C x) (hp : C.Poly x) :
    Runs m C (fun a => k.virtualLen (x a)) := by
  unfold virtualLen
  nc

@[nc] lemma runs_pulses (h : Runs m C x) (hp : C.Poly x) :
    Runs m C (fun a => k.pulses (x a)) := by
  unfold pulses
  nc

@[nc] lemma runs_letters (h : Runs m C x) (hp : C.Poly x) :
    Runs m C (fun a => k.letters (x a)) := by
  unfold letters
  nc [show C.Poly (fun a => (x a + 2).size) from (hp.add (.const _)).size]

@[nc] lemma runs_slots (h : Runs m C x) (hp : C.Poly x) :
    Runs m C (fun a => k.slots (x a)) := by
  unfold slots
  nc

@[nc] lemma runs_flank (h : Runs m C x) (hp : C.Poly x) :
    Runs m C (fun a => k.flank (x a)) := by
  unfold flank
  nc

@[nc] lemma runs_frameLen (h : Runs m C x) (hp : C.Poly x) :
    Runs m C (fun a => k.frameLen (x a)) := by
  unfold frameLen
  nc

end Knobs

variable {D : Dim}

namespace Header

@[nc] lemma runs_width (h : Runs m C x) :
    Runs m C (fun a => Header.width (x a)) := by
  unfold width
  nc

@[nc] lemma poly_width (h : IsPoly l n x) :
    IsPoly l n (fun a => Header.width (x a)) :=
  h.trans Header.polylog_width.poly

@[nc] lemma runs_mk {i o : α → Fin D.d} {p μ t : α → ℕ}
    (hi : Runs m C i) (ho : Runs m C o)
    (hp : Runs m C p) (hμ : Runs m C μ) (ht : Runs m C t) :
    Runs m C (fun a => (⟨i a, o a, p a, μ a, t a⟩ : Header D)) :=
  (hi.pair ho).pair (hp.pair (hμ.pair ht))

variable {h : α → Header D}

@[nc] lemma runs_data (hh : Runs m C h) :
    Runs m C (fun a => (h a).data) := hh

@[nc] lemma runs_inAxis (hh : Runs m C h) :
    Runs m C (fun a => (h a).inAxis) := (runs_data hh).fst.fst

@[nc] lemma runs_outAxis (hh : Runs m C h) :
    Runs m C (fun a => (h a).outAxis) := (runs_data hh).fst.snd

@[nc] lemma runs_axis (hh : Runs m C h) {s : α → Side} (hs : Runs m C s) :
    Runs m C (fun a => (h a).axis (s a)) := by
  unfold axis
  nc

@[nc] lemma runs_prog (hh : Runs m C h) :
    Runs m C (fun a => (h a).prog) := (runs_data hh).snd.fst

@[nc] lemma runs_microcode (hh : Runs m C h) :
    Runs m C (fun a => (h a).microcode) := (runs_data hh).snd.snd.fst

@[nc] lemma runs_tag (hh : Runs m C h) :
    Runs m C (fun a => (h a).tag) := (runs_data hh).snd.snd.snd

@[nc] lemma runs_fits (hh : Runs m C h) (hx : Runs m C x) :
    Runs m C (fun a => (h a).Fits (x a)) := by
  have hiff (h : Header D) (x : ℕ) :
      h.Fits x ↔ h.prog.size ≤ width x ∧ h.microcode.size ≤ width x ∧ h.tag.size ≤ width x :=
    ⟨fun ⟨p, m, t⟩ => ⟨p, m, t⟩, fun ⟨p, m, t⟩ => ⟨p, m, t⟩⟩
  simp only [hiff]
  nc

end Header

namespace Setting

@[nc] lemma runs_mk {h : α → Header D} {x y z : α → ℕ}
    (hh : Runs m C h) (hx : Runs m C x) (hy : Runs m C y) (hz : Runs m C z) :
    Runs m C (fun a => (⟨h a, x a, y a, z a⟩ : Setting D)) :=
  hh.pair (hx.pair (hy.pair hz))

variable {s : α → Setting D}

@[nc] lemma runs_data (hs : Runs m C s) :
    Runs m C (fun a => (s a).data) := hs

@[nc] lemma runs_head (hs : Runs m C s) :
    Runs m C (fun a => (s a).head) := (runs_data hs).fst

@[nc] lemma runs_m0 (hs : Runs m C s) :
    Runs m C (fun a => (s a).m0) := (runs_data hs).snd.fst

@[nc] lemma runs_m1 (hs : Runs m C s) :
    Runs m C (fun a => (s a).m1) := (runs_data hs).snd.snd.fst

@[nc] lemma runs_yaw (hs : Runs m C s) :
    Runs m C (fun a => (s a).yaw) := (runs_data hs).snd.snd.snd

variable (k : Knobs)

@[nc] lemma runs_fits (hs : Runs m C s) (hx : Runs m C x) :
    Runs m C (fun a => (s a).Fits k (x a)) := by
  have hiff (s : Setting D) (x : ℕ) : s.Fits k x ↔ s.head.Fits x ∧
      s.m0.size ≤ k.massBits x ∧ s.m1.size ≤ k.massBits x ∧ s.yaw.size ≤ k.yawBits x :=
    ⟨fun ⟨p, h, j, y⟩ => ⟨p, h, j, y⟩, fun ⟨p, h, j, y⟩ => ⟨p, h, j, y⟩⟩
  simp only [hiff]
  nc

@[nc] lemma runsQ_mass_fst (hs : Runs m C s) (hx : Runs m C x) (hp : C.Poly x) :
    RunsQ m C (fun a => ((s a).mass k (x a)).1) := by
  simp only [mass]
  nc

@[nc] lemma runsQ_mass_snd (hs : Runs m C s) (hx : Runs m C x) (hp : C.Poly x) :
    RunsQ m C (fun a => ((s a).mass k (x a)).2) := by
  simp only [mass]
  nc

@[nc] lemma runsQ_turns (hs : Runs m C s) (hx : Runs m C x) (hp : C.Poly x) :
    RunsQ m C (fun a => (s a).turns k (x a)) := by
  unfold turns
  nc

end Setting
end OAI.MathematicalPhysics.NewtonianGravity.Three
