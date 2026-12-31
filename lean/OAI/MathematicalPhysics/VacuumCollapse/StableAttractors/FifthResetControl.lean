module
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fifth.Bus.BusBeat
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fifth.Bus.BusHardware
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.FifthBusDetAddr
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FifthResetImprint

-- internal

/-!
# Bus resets and detector-head transfer

Reset transfers are on the selected
steps of the bus (not the full field recursion). We give one payload
per Beat; only nonsignal leaves of that beat are required to get these
values.

Absolute indices on reset streams. `4` at reset entry, `last` at
exit. For a detector head we also have the first four beats;
`0` is the detector beat itself. A strong geometric condition is
required on each aligned triple of beats starting at residue 1 modulo 4
(unchirped, transverse event paths). The resulting smoother is used
both at detector and internally in the reset.

`Reset.Good` is what is needed downstream of placement. See
`Interface` for conclusions and the detector payload `Ep.detPay`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors

set_option autoImplicit false

public section
noncomputable section

section
namespace Fifth.Bus

open Ep (K)

@[expose] section

/-- Bundle beats for one reset; can prepend the detector beats as well
to make a detector-head. -/
structure Reset where
  beat : ℕ → Beat
  slot : ℕ → Socket

def Beat.step (b : Beat) : Far.Step :=
  ⟨b.collision.leaf 2, b.collision.out⟩

def Reset.triple (r : Reset) (n : ℕ) : Far.Triple :=
  ⟨(r.beat n).step, (r.beat (n+1)).step, (r.beat (n+2)).step,
    (r.beat n).tx, (r.beat (n+1)).tx⟩

end

/-- Mask payload (uses the following triple): unit payloads, with one
modulated by a real-valued aperture. -/
def mask [Epoch] [Cur] (b : Beat) (t : Far.Triple) : Payload := /-impl-/
  fun j y =>
    if j = b.leaf 0 then
      Imprint.factor b.collision b.tx (X.cons 1 0) t Imprint.mask y • b.unitPay j y
    else b.unitPay j y

/-- Calibration input: positive mode profile with central value one. -/
def seed [Epoch] [Cur] (s : Socket) : Profile := /-impl-/
  s.liftPos (fun y => K.window 0 y)

@[expose] section

namespace Reset

variable [Epoch]

/-- Geometric/wiring requirements. The beats are good, use slot (leaf)
two as signal, have exactly the indicated input and output sockets on
the signal path, and form transverse triples at the designated indices. -/
structure PathGood (r : ℋ Reset) (lo hi : ℕ) : Prop where
  good (n : ℕ) (h : lo ≤ n ∧ n < hi) :
    Beat.Good (r.beat n) (some 2) (n%4 == 0)
  step (n : ℕ) (h : lo ≤ n ∧ n < hi) :
    Ev ((r.beat n).input 2 = r.slot n ∧ (r.beat n).output = r.slot (n+1))
  det (n : ℕ) (h : lo ≤ n ∧ n < hi) (hn : n%4 = 1) :
    K.Lo 0 (r.triple n).det

/-- All requirements to apply reset law (beats 4 through last−1). -/
abbrev Good (r : ℋ Reset) : Prop :=
  PathGood r 4 last

structure HeadGood (r : ℋ Reset) : Prop where
  reset : Good r
  first : PathGood r 1 4
  detector : Beat.Good (r.beat 0) none false
  step : Ev ((r.beat 0).output = r.slot 1)

variable [Cur] (r : Reset)

/-- Step payload for all beats from `1` through `last-1`. -/
def pay (n : ℕ) : Payload :=
  if n%4 = 0 then mask (r.beat n) (r.triple (n+1)) else (r.beat n).unitPay

/-- Running up to index `n` at nominal geometry (epoch 0). -/
def via (v : Profile) : ℕ → Profile
  | 0 => v
  | n+1 => if n < 4 then v else
      (r.beat n).single 0 0 (r.pay n) (via v n)

/-- Transport through an entire reset. -/
def send (v : Profile) : Profile :=
  r.via v last

/-- Read off central positive-mode amplitude at reset exit. -/
def read (v : Profile) : ℂ :=
  (r.slot last).pos (r.send v) 0

/-- Normalized outgoing template. -/
def tpl : Profile :=
  let v := seed (r.slot 4)
  (r.read v)⁻¹ • r.send v

/-- Detector signal to socket `4` (actual LF, actual epochs,
detector first step supplied with payload `F`). -/
def source (f : LF) (i : ℤ) (F : Payload) : Profile :=
  let next (n : ℕ) := (r.beat n).single f (i + n*Ep.beatShift) (r.pay n)
  next 3 (next 2 (next 1 ((r.beat 0).detect f i F)))

end Reset
end
end Fifth.Bus
end

@[expose] section

section
namespace Fifth.Bus

variable [Epoch] [Cur]

/-- Beat of a given computing node, by key. -/
def Calc.beat (c : Calc) (k : Addr) : Beat :=
  ⟨c.shape, c.gate, k, c.token⟩

def Route.fanBeat (r : Route) : Beat := (Calc.fan r.src).beat r.key

def Route.sumBeat (r : Route) : Beat := (Calc.collect r.dst).beat r.key

def detBeat (P : Probe) (b : Bool) : Beat := (Calc.detect P).beat (Soft.key b)

/-- Reset data read off the bus. When a detector is attached (head case
from the right), the reset also captures the detector and its brush. -/
def Stream.reset (s : Stream) : Reset where
  beat n :=
    match n, s with
    | 0, .head (.inr (P, b)) => detBeat P b
    | _, _ => (Calc.one s n).beat []
  slot := s.slot

end Fifth.Bus
end

namespace Ep

open Fifth Fifth.Bus

def detReset [Epoch] [Cur] (P : Probe) (b : Bool) : Reset :=
  (Stream.head (.inr (P, b))).reset

/-- Installation requirement on detector records. -/
class DetectorRecords [Epoch] : Prop where
  valid (P : ℋ Probe) (b : ℋ Bool) : Reset.HeadGood (detReset P b)
  addr (P : ℋ Probe) (b : ℋ Bool) :
    Ev (((detReset P b).beat 0).gate.addr = detAddr P)
  pole (P : ℋ Probe) :
    ∃ p : Bool → Fin 4 → X 4, Soft.Good p ∧
      Ev (∀ b, Soft.rays ((detReset P b).beat 0).collision = p b)

end Ep

end
end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors
