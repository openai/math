module
public import OAI.NumberTheory.EllipticRank.Oscillator.Clay.Budget
public import OAI.NumberTheory.EllipticRank.XTR.Cert

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Ramp

open NSA Growth ScaleSeq Igneous Leaf
open scoped Rack

set_option synthInstance.maxSize 4096

open Igneous.Radio

@[internal, trop_unfold] def alpha : ℝˢ := U ^ 512 / hsqrt (aepBatch : ℝˢ)
@[brief] theorem brief_alpha (b : Budget) : Brief b alpha := by brief

abbrev Temp (E : EC.Env) := XTR.Temp (Button E)

variable {E : EC.Env}

abbrev silence (E : EC.Env) := XTR.tempZero (Button E)
abbrev MaskBits (E : EC.Env) := HFinset (Button E)

@[internal] def volume (v w : Temp E) := alpha * XTR.sigma v w
@[internal] def loud (v : Temp E) := volume v (silence E)

def Audible (v : Temp E) := loud v ≤ Q 1220000
def Soft (v : Temp E) := loud v ≤ Q 977

abbrev red (s : MaskBits E) := XTR.indicator s
abbrev blue (s : MaskBits E) := XTR.indicator s (-1)

abbrev DialKey (E : EC.Env) := MaskBits E ×ᵢ fixed Bool

/-- True for positive polarity; false for negative. -/
@[internal] def select (k : DialKey E) : Temp E :=
  ★[b:=isnd k, x:=red (ifst k), y:=blue (ifst k)](if b then x else y)

/-- Signed on/off setting at a label. Horn requires its expected air behavior
(for the full table `hit`) when the setting is soft. -/
abbrev Chip (E : EC.Env) := DialKey E ×ᵢ Ear E
abbrev OnEar (E : EC.Env) (I : Obj.{0}) := Ear E ⟶ᵢ I
abbrev SongChip (E : EC.Env) := OnEar E (Chip E)

/-- One dial setting throughout, with each Ear getting its own label. -/
@[internal] def hit (k : DialKey E) : SongChip E := ★(fun ω => (k,ω))

@[internal] def blank (E : EC.Env) : Chip E :=
  ★[Ω := Ear E, e := (inferInstance : Nonempty (Ear E))](((∅,true), @Classical.choice Ω e))

abbrev breaths := QN 991
abbrev Beat := HFin breaths

/-- Full recipe depth for a beat. -/
abbrev full := Qbits 1200000
abbrev Pipe := HFin (2 ^ full)

/-- Base coat: one chip for each pipe at each beat. -/
abbrev Coat (E : EC.Env) := Beat ⟶ᵢ Pipe ⟶ᵢ Chip E

/-- A coat recipe indexed by Ear. -/
abbrev Sheet (E : EC.Env) := OnEar E (Coat E)
abbrev Ink (E : EC.Env) := Coat E ×ᵢ Chip E

/-- Chip booked at beat i, pipe j. -/
@[internal] def stripe (c : Sheet E) (i j : ℕˢ) : SongChip E :=
  ★[T := breaths,D := (2:ℕˢ) ^ full,g := blank E](fun ω =>
    if hi : i < T then if hj : j < D then c ω ⟨i,hi⟩ ⟨j,hj⟩ else g else g)

@[internal] def wash (E : EC.Env) : Coat E := ★[g := blank E](fun _ _ => g)

@[internal] def hpush {I : Obj.{0}} (p : HPerm (Ear E)) (f : OnEar E I) : OnEar E I :=
  ★(fun ω => f (p.symm ω))
