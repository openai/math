module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.Low.Defs
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPULowWordComp
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.CodeWireExec

/-!
# Low servo: execution contracts

Execution of row programs uses local printing information. It needs
the projected table columns only on very particular field inputs,
coming from the station response. It suffices even to give the column
on the response to a *single page*, since the station and column have
linearity properties and a polynomial runtime window will contain all
the needed pages.

Absolute times over such a window are not provided to us during
printing and need not even be moderate. We use differences of times
from a reference time (normally the start of the write cycle). Around it
we can do queries, in particular on a field used as a column input.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.Low

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section

noncomputable section

open Ultra Param Cal Weyl Feas
open scoped Matrix.Norms.Elementwise

/-! ## Sampling -/

section

variable [Session]

structure ValidTime (W : Work) (c t : Var ℝ) : Prop where
  near : ∀ [Point], Active W → NearTime c t
  comp : Comp (plan .low) W (t - c)

structure ValidPoint (W : Work) (c : Var ℝ) (x : Var (V 4)) : Prop where
  near : ∀ [Point], Active W → NearTime c (x 0)
  rad : Here W (SmoothBranching.rad (sp x) ≤ 0.1316)
  comp : Comp (plan .low) W (x - tx c 0)

variable [Device]

structure FieldExec (W : Work) (c : Var ℝ) (m : Var Fld) : Prop where
  read : ∀ [Point], Active W → ∀ t : Hy ℝ, NearTime c t → FldRead t 0 m
  comp : ∀ {U : Work}, U ⊒[model] W → ∀ x : Var (V 4), ValidPoint U c x →
    Comp (plan .low) U (m x)

structure PairExec [Playback] (W : Work) (c : Var ℝ) (z : Var Plate) (v : Var Pair) : Prop where
  field : FieldExec W c v.1
  read : ∀ [Point], Active W → ∀ t : Hy ℝ, NearTime c t → PairRead t 0 v
  comp : ∀ {U : Work}, U ⊒[model] W → ∀ t : Var ℝ, ValidTime U c t →
    CompW (plan .low) U (v.2 t)
  on : ∀ [Point], Active W → ∀ t : Hy ℝ, NearTime c t →
    Ev ((v.2 t).On (fun u => -1 ≤ u.gain (rates z).weight))

/-- Eligibility of a single-page query at a write. -/
structure QueryOk (W : Work) (i p : Var ℤ) (Z : Var EndW) : Prop where
  valid : ValidTime W (start i) (cal.time p)
  depth : Here W (Z.depth ≤ senseDepth)
  cost : ∀ [Point], Active W → ‖Z‖ ≲[sub] 1
  comp : CompW (plan .low) W Z

end

/-! ## Station -/

class RatesExec [Device] [Playback] : Prop where
  run [Session] {W : Work} {z : Var Plate} :
    PlateHere W z → Comp (plan .low) W (rates z)

class KickExec [Device] [Playback] : Prop where
  run [Session] {W : Work} {i : Var ℤ} {b : Hy Bool} {s : Hy ℕ} :
    WriteHere W i b s → ∀ (p : Var ℤ) (Z : Var EndW), QueryOk W i p Z →
      PairExec W (start i) (cal.labelStack i) (kick (cal.labelStack i) p Z)

/-! ## Tables and programs -/

structure TablesReady [Device] [Tables] [Playback] [Session] (W : Work) (i : Var ℤ) : Prop where
  nom_send (l : Hy Lane) : Ev (l ∈ active) → CompW (plan .low) W (send0 i l)
  nom_recv : CompW (plan .low) W (recv0 i)
  send (l : Hy Lane) : Ev (l ∈ active) →
    ∀ m : Var Fld, FieldExec W (start i) m → CompW (plan .low) W (send1 i l m)
  recv (v : Var Pair) : PairExec W (start i) (cal.labelStack i) v →
    CompW (plan .low) W (recv1 i v)

class TablesExec [Device] [Tables] [Playback] : Prop where
  ready [Session] {W : Work} {i : Var ℤ} {b : Hy Bool} {s : Hy ℕ} :
    WriteHere W i b s → TablesReady W i

class ProgramExec [Device] [Program] : Prop where
  run [Session] {W : Work} {i : Var ℤ} {b : Hy Bool} {s : Hy ℕ} :
    WriteHere W i b s → ∀ l : Hy Lane, Ev (l ∈ active) → CompW (plan .low) W (row i l)

/-! ## Computations of calendar offsets from printing inputs -/

structure DatesReady [Device] [Session] (W : Work) (i : Var ℤ) : Prop where
  to_edge : Comp (plan .low) W (edge i - start i)
  to_stop : Comp (plan .low) W (stop i - start i)
  to_origin : Comp (plan .low) W (origin i - start i)
  to_ear (l : Hy Lane) : Ev (l ∈ active) → Comp (plan .low) W (ear i l - start i)
  to_lo : Comp (plan .low) W ((lo (dest i) : ℝ) - (cal.write i : ℝ))
  to_hi : Comp (plan .low) W ((hi (dest i + 1) : ℝ) - (cal.write i : ℝ))

class DatesExec [Device] : Prop where
  ready [Session] {W : Work} {i : Var ℤ} :
    PrintHere W i → DatesReady W i

class FlightExec [Device] [Playback] : Prop where
  run [Session] {W : Work} {i : Var ℤ} :
    PrintHere W i →
    ∀ p : Var ℤ, Here W (p ∈ pages (dest i)) →
      Comp (plan .low) W (cal.time p - start i) →
      CompW (plan .low) W (assign (cal.labelStack i) (dest i) p)

/-! ## Monotonicity -/

section

variable [Session] {W U : Work} {c t : Var ℝ} {x : Var (V 4)}

lemma ValidTime.mono (h : ValidTime W c t) (e : U ⊒[model] W) : ValidTime U c t :=
  ⟨fun a => h.near (a.up e), h.comp.mono e⟩

lemma ValidPoint.mono (h : ValidPoint W c x) (e : U ⊒[model] W) : ValidPoint U c x :=
  ⟨fun a => h.near (a.up e), h.rad.mono e, h.comp.mono e⟩

variable [Device]

lemma FieldExec.mono {m : Var Fld} (h : FieldExec W c m) (e : U ⊒[model] W) : FieldExec U c m :=
  ⟨fun a => h.read (a.up e), fun e' => h.comp (e'.trans e)⟩

lemma PairExec.mono [Playback] {z : Var Plate} {v : Var Pair}
    (h : PairExec W c z v) (e : U ⊒[model] W) : PairExec U c z v :=
  ⟨h.field.mono e, fun a => h.read (a.up e), fun e' => h.comp (e'.trans e),
    fun a => h.on (a.up e)⟩

lemma QueryOk.mono {i p : Var ℤ} {Z : Var EndW}
    (h : QueryOk W i p Z) (e : U ⊒[model] W) : QueryOk U i p Z :=
  ⟨h.valid.mono e, h.depth.mono e, fun a => h.cost (a.up e), h.comp.mono e⟩

end

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.Low
