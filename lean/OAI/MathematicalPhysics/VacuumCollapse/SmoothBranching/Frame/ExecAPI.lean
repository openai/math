module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Frame.ReadingAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ExecRay

/-!
# Computing red alignments and coordinates

FEAS near a fixed reference setup (at level YY). One can use this
with a MarkKit source, for example, having checked persistence of
the source geometrically.

Use `RedRequest.compute`: from metric access and period, compute
the phase and rates, frames, and **values** of coordinates near
the ray (including the exact optical phase). Works also in low precision.
The frame degree a should be Reader-level standard. Seam normalizations
for frames/coords can be prescribed as well.

Also includes instantaneous slot operations.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Frame

set_option autoImplicit false

@[expose] public section

noncomputable section
open scoped VacuumCollapse.Extensions.Matrix

open Set Filter Bichar
open scoped ContDiff Topology Matrix Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise
open scoped FastInstances.Normed
sb_fix_matrix

open Ultra Feas CPU
open Param (YY ReaderLvl)
open Ultra.Budget (level)

/-- Hypotheses to compute the recurrent phase, alignment and coordinates near
a standard reference. Fixed period; `e` is the near recurrent phase (do not
assume it computable). -/
structure RedRequest [Session] (p : Precision) (W : Work)
    (a : Hy ℕ) (P : Hy ℝ) (g₀ : Hy Met) (U : Hy (Set (V 4))) (e₀ : Hy Phase)
    (g : Var Met) (e : Var Phase) : Prop where
  degree : Std ReaderLvl a
  period₀ : Std YY P
  metric₀ : Std YY g₀
  region : Std YY U
  phase₀ : Std YY e₀
  present : Ev (Present a P g₀ e₀)
  through : Ev (Through g₀ U 0 e₀ P)
  scenery : ∀ [Point], Active W → Scenery (a + 8) g₀ U g
  periodic : Here W (Function.Periodic g (tx P 0))
  fixed : Here W (Fixed P g e)
  close : ∀ [Point], Active W → NearStd YY e₀ e
  period : Comp (plan p) W P
  metric : MetricOracle p W g U

lemma RedRequest.mono [Session] {p : Precision} {W W' : Work}
    {a : Hy ℕ} {P : Hy ℝ} {g₀ : Hy Met} {U : Hy (Set (V 4))} {e₀ : Hy Phase}
    {g : Var Met} {e : Var Phase}
    (h : RedRequest p W a P g₀ U e₀ g e) (r : W' ⊒[model] W) :
    RedRequest p W' a P g₀ U e₀ g e :=
  { h with
    scenery := fun a => h.scenery (a.up r)
    periodic := h.periodic.mono r
    fixed := h.fixed.mono r
    close := fun a => h.close (a.up r)
    period := h.period.mono r
    metric := h.metric.mono r }

/-- Seam normalizations. -/
structure DilationRequest [Session] (p : Precision) (W : Work) (d : Var Rates) : Prop where
  comp : Comp (plan p) W d
  close : ∀ [Point], Active W → ∃ d₀ : Hy Rates, Ev d₀.normsOK ∧ NearStd YY d₀ d

lemma DilationRequest.mono [Session] {p : Precision} {W W' : Work} {d : Var Rates}
    (h : DilationRequest p W d) (r : W' ⊒[model] W) : DilationRequest p W' d :=
  ⟨h.comp.mono r, fun a => h.close (a.up r)⟩

/-- Computed results. Repeat on any refinement via `RedRequest.mono`. -/
structure RedAccess [Session] (p : Precision) (W : Work)
    (a : Hy ℕ) (P : Hy ℝ) (g₀ : Hy Met) (e₀ : Hy Phase)
    (g : Var Met) (e : Var Phase) : Prop where
  phase : Comp (plan p) W e
  rates : Comp (plan p) W (read a P g e)
  slots {d : Var Rates} (hd : DilationRequest p W d)
      {t : Var ℝ} (ht : Comp (plan p) W t) :
    Comp (plan p) W (readSlots a P g e d t)
  fields {d : Var Rates} (hd : DilationRequest p W d)
      {t : Var ℝ} (ht : Comp (plan p) W t) :
    Comp (plan p) W (Frame.field g (read a P g e) t (readSlots a P g e d t))
  coords {d : Var Rates} (hd : DilationRequest p W d)
      {z : Var (V 4)} (hz : Comp (plan p) W z)
      (hclose : ∀ [Point], Active W → ∃ t : Hy ℝ, Std YY t ∧ NearStd YY (point g₀ e₀ t) z) :
    Comp (plan p) W (Frame.coords g (read a P g e) (readSlots a P g e d) z)

class RedExecAPI : Prop where
  dilation_unit [Session] (p : Precision) (W : Work) :
    DilationRequest p W unitNorms
  compute [Session] {p : Precision} {W : Work}
      {a : Hy ℕ} {P : Hy ℝ} {g₀ : Hy Met} {U : Hy (Set (V 4))} {e₀ : Hy Phase}
      {g : Var Met} {e : Var Phase}
      (h : RedRequest p W a P g₀ U e₀ g e) :
    RedAccess p W a P g₀ e₀ g e

export RedExecAPI (dilation_unit)
namespace RedRequest
export RedExecAPI (compute)
end RedRequest

/-! ## Instantaneous computations -/

/-- Slot calculations available given slot access. -/
structure CompSlot [Session] (p : Precision) (W : Work)
    (a : Hy ℕ) (s : Vars (Slot a)) : Prop where
  P {θ : Var (V 2)} (hθ : Comp (plan p) W θ) : Comp (plan p) W (s.P θ)
  A : Comp (plan p) W s.A
  B : Comp (plan p) W s.B
  norms : Comp (plan p) W s.norms
  X {x : Var (V 3)} (hx : Comp (plan p) W x) : Comp (plan p) W (s.X x)
  DX {x : Var (V 3)} (hx : Comp (plan p) W x) : Comp (plan p) W (s.DX x)
  Xjet {u : Vars (Slot a)} (hu : Comp (plan p) W u)
      {x : Var (V 3)} (hx : Comp (plan p) W x) :
    Comp (plan p) W (s.Xjet u x)
  q {θ : Var (V 2)} (hθ : Comp (plan p) W θ)
      (hA : ∀ [Point], Active W → 1 ≲[(plan p).poly] s.A.det) :
    Comp (plan p) W (s.q θ)
  ray (hc : ∀ [Point], Active W → 1 ≲[(plan p).poly] s.c)
      (hA : ∀ [Point], Active W → 1 ≲[(plan p).poly] s.A.det) :
    Comp (plan p) W s.ray
  inv {x : Var (V 3)} (hx : Comp (plan p) W x)
      (hc : ∀ [Point], Active W → 1 ≲[(plan p).poly] s.c)
      (hA : ∀ [Point], Active W → 1 ≲[(plan p).poly] s.A.det) :
    Comp (plan p) W (s.inv x)
  dilate {d : Var Rates} (hd : Comp (plan p) W d) :
    Comp (plan p) W (s.dilate d)

class SlotExecAPI : Prop where
  comp_slot [Session] {p : Precision} {W : Work} {a : Hy ℕ} {s : Vars (Slot a)}
      (ha : Std ReaderLvl a) (hs : Comp (plan p) W s) :
    CompSlot p W a s
  comp_factory [Session] {p : Precision} {W : Work}
      {a : Hy ℕ} {T : Vars (Tape a)} {r : Var Rates} {s : Vars (Slot a)}
      (ha : Std ReaderLvl a) (ha' : Ev (2 ≤ a))
      (hT : Comp (plan p) W T) (hr : Comp (plan p) W r) (hs : Comp (plan p) W s)
      (h : ∀ [Point], Active W → SafeSlice (fake T 0) ∧ ‖T‖ ≲[level YY] 1 ∧
        ‖r‖ ≲[level YY] 1 ∧ ‖s‖ ≲[level YY] 1 ∧ 1 ≲[level YY] s.A.det) :
    Comp (plan p) W (factory (T, r, s))

export SlotExecAPI (comp_slot comp_factory)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Frame
