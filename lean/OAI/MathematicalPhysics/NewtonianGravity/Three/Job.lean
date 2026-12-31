module

public import OAI.MathematicalPhysics.NewtonianGravity.Three.MacroCore
public import OAI.MathematicalPhysics.NewtonianGravity.Three.Range

/-!
# Compiler contexts and boot record (§CC–CE)

Before specializing the header ROM code, we have master contexts for emitting
public schedules (`Job`) and for private computations with the permanent
operands (`Priv`). The ROM code is an operand in both; this allows prediction and
use of placements depending on **all** boot fields.

The `microcode` field of the logical header is *not* this ROM code. The ROM delivers
header token schedules and can thus get fixed early, before the code for emitting
the schedule of symbols in the protected machine.
-/

@[expose] public section

noncomputable section

namespace OAI.MathematicalPhysics.NewtonianGravity.Three

open Filter NC

/-- Public header programming instance. -/
@[ext] structure Job (D : Dim) where
  n : ℕ
  rom : ℕ
  head : Header D
  deriving DecidableEq, Inhabited

/-- Scheduling instance extended by private operands. -/
@[ext] structure Priv (D : Dim) where
  n : ℕ
  rom : ℕ
  s : Setting D
  deriving DecidableEq, Inhabited

variable {D : Dim}

def Priv.job (p : Priv D) : Job D := ⟨p.n, p.rom, p.s.head⟩

def Job.boot (j : Job D) (k : Knobs) : CB.Boot :=
  ⟨j.n, k.width j.n, code j.head, j.rom⟩

def Job.data (j : Job D) := (j.n, j.rom, j.head)

def Priv.data (p : Priv D) := (p.n, p.rom, p.s)

instance : Encode (Job D) := .via Job.data

instance : Encode (Priv D) := .via Priv.data

structure Job.Fits (j : Job D) : Prop where
  head : j.head.Fits j.n
  rom : j.rom.size ≤ Header.width j.n

structure Priv.Good (p : Priv D) (S : Setup D) (k : Knobs) : Prop where
  setting : p.s.Good S k p.n
  rom : p.rom.size ≤ Header.width p.n

theorem Priv.Good.job {p : Priv D} {S : Setup D} {k : Knobs} (h : p.Good S k) :
    p.job.Fits := ⟨h.setting.fits.head, h.rom⟩

/-- Public context, valid for all headers in the size limit. -/
def Job.ctx (D : Dim) : Ctx (Job D) where
  n := n
  l := comap n atTop ⊓ principal {j | j.Fits}
  inp := code
  small := by
    let l : Filter (Job D) := comap n atTop ⊓ principal {j | j.Fits}
    have hf : ∀ᶠ j in l, j.Fits :=
      eventually_inf_principal.mpr (Eventually.of_forall fun _ => id)
    have hr : Polylog l n (fun j => j.rom.size) :=
      Header.polylog_width.mono (hf.mono fun _ h => h.rom)
    have hh : Polylog l n (fun j => (code j.head).size) :=
      Header.poly (hf.mono fun _ h => h.head)
    exact IsPoly.self.size.weave (hr.poly.weave hh.poly)

/-- Private context, good permanent settings (before any further conditions,
such as on the deck). -/
def Priv.ctx (S : Setup D) (k : Knobs) : Ctx (Priv D) where
  n := n
  l := comap n atTop ⊓ principal {p | p.Good S k}
  inp := code
  small := by
    let l : Filter (Priv D) := comap n atTop ⊓ principal {p | p.Good S k}
    have hf : ∀ᶠ p in l, p.Good S k :=
      eventually_inf_principal.mpr (Eventually.of_forall fun _ => id)
    have hr : Polylog l n (fun p => p.rom.size) :=
      Header.polylog_width.mono (hf.mono fun _ h => h.rom)
    have hs : IsPoly l n (fun p => (code p.s).size) :=
      Setting.poly (hf.mono fun _ h => h.setting.fits)
    exact IsPoly.self.size.weave (hr.poly.weave hs)

theorem Job.tendsto (D : Dim) : Tendsto n (ctx D).l atTop :=
  tendsto_comap.mono_left inf_le_left

theorem Job.fits (D : Dim) : ∀ᶠ j in (ctx D).l, j.Fits :=
  eventually_inf_principal.mpr (Eventually.of_forall fun _ => id)

theorem Job.eventually_iff {P : Job D → Prop} :
    (∀ᶠ j in (ctx D).l, P j) ↔ ∀ᶠ n in atTop, ∀ r h, (mk n r h).Fits → P ⟨n, r, h⟩ :=
  eventually_inf_principal.trans <| eventually_comap.trans
    ⟨fun h => h.mono fun _ h _ _ => h _ rfl,
     fun h => h.mono (by rintro n h ⟨_, _, _⟩ rfl; apply h)⟩

theorem Priv.tendsto (S : Setup D) (k : Knobs) : Tendsto n (ctx S k).l atTop :=
  tendsto_comap.mono_left inf_le_left

theorem Priv.good (S : Setup D) (k : Knobs) : ∀ᶠ p in (ctx S k).l, p.Good S k :=
  eventually_inf_principal.mpr (Eventually.of_forall fun _ => id)

theorem Priv.eventually_iff {S : Setup D} {k : Knobs} {P : Priv D → Prop} :
    (∀ᶠ p in (ctx S k).l, P p) ↔ ∀ᶠ n in atTop, ∀ r s, (mk n r s).Good S k → P ⟨n, r, s⟩ :=
  eventually_inf_principal.trans <| eventually_comap.trans
    ⟨fun h => h.mono fun _ h _ _ => h _ rfl,
     fun h => h.mono (by rintro n h ⟨_, _, _⟩ rfl; apply h)⟩

/-- Condition on a fixed ROM code. Used to separate scheduling the two lanes
from their assembly. -/
def Macro.Loads {A : CB.Alphabet D.d} (E : CB.Engine A) (k : Knobs) (lane : Bool)
    (plan : Job D → List (CB.Op A)) (rom : ℕ) : Prop :=
  ∀ᶠ j in (Job.ctx D).l, j.rom = rom → (plan j).length ≤ 2 ^ k.width j.n →
    Deck E (j.boot k) lane 0 (plan j)

namespace CE

/-- Common index range. -/
structure Loop where
  count : ℕ → ℕ
  small : NC.IsPoly atTop id (fun n => (count n).size)

abbrev PubIndex (D : Dim) := Job D × ℕ
abbrev PrivIndex (D : Dim) := Priv D × ℕ

/-- Forget the permanent words. -/
def drop (y : PrivIndex D) : PubIndex D := (y.1.job, y.2)

/-- Public context (for indexing). -/
def Loop.pub (a : Loop) (D : Dim) : Ctx (PubIndex D) :=
  (Job.ctx D).over (fun j => a.count j.n) (a.small.pull (Job.tendsto D))

/-- Private context (for computing settings and predicting motion). -/
def Loop.priv (a : Loop) (S : Setup D) (k : Knobs) : Ctx (PrivIndex D) :=
  (Priv.ctx S k).over (fun p => a.count p.n) (a.small.pull (Priv.tendsto S k))

end CE

end OAI.MathematicalPhysics.NewtonianGravity.Three
