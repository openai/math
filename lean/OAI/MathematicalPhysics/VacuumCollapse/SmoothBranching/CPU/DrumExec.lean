module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.DrumCleanAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.ReaderExec
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Req.Feasible
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Feas.ExecArithmetic
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.UPar

/-!
# Computing clean drum coefficients

On a feasible request, we can evaluate at events computable modulo
time period. The directional field must be available around that
event and around potential sensors; it needs only be computable at
computable displacements from the event. This is for example available
with `ReadExec` and computable coordinates relative to its origin.
-/

@[expose] public section

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU

set_option autoImplicit false
noncomputable section

open scoped VacuumCollapse.Extensions.Matrix

open Stab Ultra Param Feas
open scoped Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise

sb_fix_matrix

/-- Around the event and around potential sensors. -/
def DrumArea [Scale] (x y : Hy (V 4)) : Prop :=
  Mic 0 x y ∨ ∃ z : Hy (V 4), InEar x z ∧ Mic 0 z y

namespace DrumArea
variable [Scale] {x y z : Hy (V 4)}

lemma refl (x : Hy (V 4)) : DrumArea x x :=
  .inl (.refl _)

lemma ear (h : InEar x y) : DrumArea x y :=
  .inr ⟨y, h, .refl _⟩

lemma mic (h : DrumArea x y) (m : Mic 0 y z) : DrumArea x z :=
  h.imp (fun e => e.trans m) (fun ⟨u, a, b⟩ => ⟨u, a, b.trans m⟩)

lemma time (h : DrumArea x y) : Lim (y 0 - x 0) := by
  rcases h with e | ⟨u, a, b⟩
  · exact e.time.lim
  · simpa only [sub_add_sub_cancel] using b.time.lim.add a.time

lemma radius (h : DrumArea x y) {a b : ℝ} (e₁ : a < b) (e₂ : 0.121 < b)
    (hx : Ev (rad (sp x) ≤ a)) : Ev (rad (sp y) ≤ b) :=
  h.elim (fun m => m.rad_le_of_lt e₁ hx) (fun ⟨_, g, m⟩ => m.rad_le_of_lt e₂ g.radius)

end DrumArea

section
open scoped Ultra.UPar
variable [Session]

/-- Sample access to a direction, near an event. -/
structure VoiceExec (p : Precision) (W : Work) (x : Var (V 4)) (m : Var Fld) : Prop where
  bound [Point] : Active W → ∀ y : Hy (V 4), DrumArea x y →
    JetAt (plan p).poly 3 1 m y
  sample : ∀ ⦃U : Work⦄, U ⊒[model] W → ∀ y : Var (V 4),
    (∀ [Point], Active U → DrumArea x y) →
    Comp (plan p) U (y - x) → Comp (plan p) U (m y)

variable {p : Precision} {W U : Work} {x : Var (V 4)} {m : Var Fld}

lemma VoiceExec.mono (h : VoiceExec p W x m) (e : U ⊒[model] W) :
    VoiceExec p U x m :=
  ⟨fun a => h.bound (a.up e), fun _ e' => h.sample (e'.trans e)⟩

lemma ReadExec.voice {o : Var ℝ} (h : ReadExec p W o m)
    (cx : Comp (plan p) W (x - tx o 0)) : VoiceExec p W x m where
  bound a y _ := by
    let := session_ok.fact
    have j : Jet 3 0 0 m y := (h.unit a y).of_le (by upar)
    simpa only [Real.rpow_zero] using (Jet.zero_iff.mp j).mono_budget p.sub_le
  sample _ e y _ c := h.comp e y (by simpa only [sub_add_sub_cancel] using c.add (cx.mono e))

variable [Cal.Device]

/-- Visiting an event known modulo time period. -/
structure DrumVisit (p : Precision) (W : Work) (x : Var (V 4)) : Prop where
  radius : Here W (rad (sp x) ≤ 0.13294)
  coord : ∃ i : Var ℤ, Comp (plan p) W (x - tx (cal.time i) 0)

lemma DrumVisit.mono (h : DrumVisit p W x) (e : U ⊒[model] W) : DrumVisit p U x :=
  let ⟨i, c⟩ := h.coord
  ⟨h.radius.mono e, i, c.mono e⟩

lemma DrumVisit.absolute (hx : Here W (rad (sp x) ≤ 0.13294)) (cx : Comp (plan p) W x) :
    DrumVisit p W x := by
  refine ⟨hx, 0, ?_⟩
  have h : (tx 0 0 : V 4) = 0 := map_zero (txCLE 3)
  simpa only [Calendar.time, Int.cast_zero, zero_mul, h, sub_zero]

end

variable [Cal.Device] [Cal.Program] [Bench] [Stock] [Scope]

-- For synthesizing `[UIdx] → Coords State`.

set_option synthInstance.maxSize 192

class DrumExec : Prop where
  state [Session] {p : Precision} {W : Work} {x : Var (V 4)} {q : Var Req} :
    DrumVisit p W x → Req.Feasible p W q → Comp (plan p) W (stateT (factory q) x)
  accel [Session] {p : Precision} {W : Work} {x : Var (V 4)} {q : Var Req} :
    DrumVisit p W x → Req.Feasible p W q → Comp (plan p) W (accelT (factory q) x)
  lin [Session] {p : Precision} {W : Work} {x : Var (V 4)} {q : Var Req} :
    DrumVisit p W x → Req.Feasible p W q → Comp (plan p) W (linT (factory q) x)
  dstate [Session] {p : Precision} {W : Work} {x : Var (V 4)} {q : Var Req} {m : Var Fld} :
    DrumVisit p W x → Req.Feasible p W q → VoiceExec p W x m →
    Comp (plan p) W (dstateT (factory q) m x)
  daccel [Session] {p : Precision} {W : Work} {x : Var (V 4)} {q : Var Req} {m : Var Fld} :
    DrumVisit p W x → Req.Feasible p W q → VoiceExec p W x m →
    Comp (plan p) W (daccelT (factory q) m x)
  dlin [Session] {p : Precision} {W : Work} {x : Var (V 4)} {q : Var Req} {m : Var Fld} :
    DrumVisit p W x → Req.Feasible p W q → VoiceExec p W x m →
    Comp (plan p) W (dlinT (factory q) m x)

namespace DrumVisit

export DrumExec (state accel lin dstate daccel dlin)

lemma field [DrumExec] [Session] {p : Precision} {W : Work} {x : Var (V 4)} {q : Var Req}
    (v : DrumVisit p W x) (h : Req.Feasible p W q) :
    Comp (plan p) W (uT (factory q) x) :=
  (v.state h).snd.fst.fst

end DrumVisit

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU
