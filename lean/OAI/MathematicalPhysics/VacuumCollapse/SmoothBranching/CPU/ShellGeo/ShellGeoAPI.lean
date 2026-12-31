module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.Annual
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Take.TakeAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.StationDisplay
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.Bridge.ShellAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.Low.ExecAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.DrumTuned
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.VJet

/-!
# Annual cusp geometry (V.F, Cl)

For the red station packet argument: the range where we do aligned
Taylor expansions, regularity there, and coefficient evaluation.
All times are absolute calendar times, even within the trajectory on
a single ticket.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.ShellGeo

set_option autoImplicit false

@[expose] public section
noncomputable section

open scoped VacuumCollapse.Extensions.Matrix

open Ultra Param Stab Feas EAlg WJ Cal Low Bridge
open scoped Matrix.Norms.Elementwise Topology
open scoped FastInstances FastInstances.Elementwise

sb_fix_matrix

variable [Bench] [Scope] [Venue] [Display] [Stock] [Annual]

def take : Family (Plate → Take turf) :=
  fun s => (view (ticket s) turf).toTake

abbrev inp : Family (Plate → Cusp.Input turf) := fun s => (take s).tip

/-- Closed footprint in aligned coordinates. -/
def dome : Hy (Plate → V 4 → Prop) :=
  fun s x => ‖sp x‖ ≤ (take s).cut

/-- Nominal LC in aligned coordinates. -/
def act : Hy (Plate → V 4 → LC SymIx ℝ) :=
  fun s => (inp s).al (linT (ticket s))

/-- Eulerian variation recomposed in the *fixed* chart. -/
def dab : Hy (Plate → (Fld →ₗ[ℝ] (V 4 → LC SymIx ℝ))) :=
  fun s =>
    { toFun := fun m => (inp s).al (dlinExtT (ticket s) m)
      map_add' := by
        intros
        funext
        simp [Cusp.Input.al]
      map_smul' := by
        intros
        funext
        simp [Cusp.Input.al] }

@[upar_def] def kfield : Hy ℕ := giant 1600

/-- First jet of the wave field along the ray. -/
def tipField : Hy (Plate → ℝ → WJ.Jet1 (Ten ℝ)) :=
  fun s t => WJ.j1 (inp s).u.uncurry ((inp s).tip t)

/-- Normalizing factor on the operator (V.F). -/
def mixer : Hy (Plate → ℝ → ℝ) :=
  fun s t => -2 * (act s (tx t 0)).w

variable [Device]

section
variable [Scale]

structure FrameCase [Cusp.Engine] (s : Hy Plate) : Prop where
  live : Ev ((take s).Live ⊤)
  same_cut : Ev ((take s).cut = Display.cut generic)
  cut : (take s).cut ≐[Budget.level YY] 1
  slots (t : Hy ℝ) : VJet (Budget.level YY) kfield 1 (inp s).q t
  chart {x : Hy (V 4)} : Lim ‖sp x‖ →
    JetAt (Budget.level YY) kfield 1 (fun z => sp (Frame.chart (inp s).frame z)) x
  u (t : Hy ℝ) : JetAt (Budget.level YY) kfield 1 (tipField s) t
  tip (t : Hy ℝ) : JetAt (Budget.level YY) kfield 1 (fun r => (inp s).tip r - (inp s).tip t) t
  warm (t : Hy ℝ) :
    VWarm YY (fun z => Cusp.Bright turf z.1 ∧ z.2.1.frame.OK ∧ Reduced.Good z.2.2)
      ((inp s).r, (inp s).q t, (inp s).u.uncurry ((inp s).tip t))
  agree : Ev (∀ x, dome s x → act s =ᶠ[𝓝 x] (inp s).alc)
  act {x : Hy (V 4)} : Ev (dome s x) →
    JetAt (Budget.level YY) kfield 1 (act s) x
  mixed (t : Hy ℝ) : mixer s t ≐[Budget.level YY] 1
  mix (t : Hy ℝ) : JetAt (Budget.level YY) kfield 1 (mixer s) t
  mix_inv (t : Hy ℝ) : JetAt (Budget.level YY) kfield 1 (fun r => (mixer s r)⁻¹) t
  dab {m : Hy Fld} {a : Hy ℝ} {x : Hy (V 4)} :
    SlopeInput m a (x 0) → Ev (dome s x) →
      Ev (dab s m =ᶠ[𝓝 x] (inp s).al (dlinT (ticket s) m)) ∧
      Jet (kReader - 100) 0 a (dab s m) x

structure FrameTwin (s z : Hy Plate) : Prop where
  rates : ‖(inp s).r - (inp z).r‖ ≺[powb] 1
  slots (t : Hy ℝ) : ‖(inp s).q t - (inp z).q t‖ ≺[powb] 1
  u (t : Hy ℝ) : ‖tipField s t - tipField z t‖ ≺[powb] 1
  tip (t : Hy ℝ) : ‖(inp s).tip t - (inp z).tip t‖ ≺[powb] 1
  act {x : Hy (V 4)} : Ev (dome s x) → ‖act s x - act z x‖ ≺[powb] 1
  dab {m : Hy Fld} {a : Hy ℝ} {x : Hy (V 4)} : SlopeInput m a (x 0) → Ev (dome s x) →
    ‖dab s m x - dab z m x‖ ≺[powb] 1

end

structure FrameExec [Session] (W : Work) (c : Var ℝ) (s : Var Plate) : Prop where
  rates : Comp (plan .low) W (inp s).r
  slots {t : Var ℝ} : ValidTime W c t → Comp (plan .low) W ((inp s).q t)
  tip {t : Var ℝ} : ValidTime W c t → Comp (plan .low) W (sp ((inp s).tip t))
  u {t : Var ℝ} : ValidTime W c t → Comp (plan .low) W (tipField s t)
  act {x : Var (V 4)} : ValidTime W c (x 0) → Comp (plan .low) W (sp x) →
    Here W (dome s x) → Comp (plan .low) W (act s x)
  dab {m : Var Fld} {x : Var (V 4)} : ValidTime W c (x 0) → Comp (plan .low) W (sp x) →
    Here W (dome s x) → FieldExec W c m → Comp (plan .low) W (dab s m x)

class Geo [Cusp.Engine] : Prop where
  get [Scale] {s : Hy Plate} : AlivePlate s → FrameCase s
  twin [Scale] {s z : Hy Plate} :
    AlivePlate s → AlivePlate z → Ev (cal.Adj s z) → FrameTwin s z
  comp [Session] {W : Work} {i : Var ℤ} {b : Hy Bool} {j : Hy ℕ} :
    WriteHere W i b j → FrameExec W (start i) (cal.labelStack i)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.ShellGeo
