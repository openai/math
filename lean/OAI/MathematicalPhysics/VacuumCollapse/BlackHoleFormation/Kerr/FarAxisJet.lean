module
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.KerrAxis
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.Far.FarRep
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.Drum.TubeDrum
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.Jet.Cap
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.JetCalculus
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.Jet.Ops

/-!
# Conormal derivatives of fields
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr

set_option autoImplicit false
@[expose] public section
noncomputable section

open SmoothBranching

open SmoothBranching.Ultra
open scoped ContDiff Matrix SmoothBranching.FastInstances SmoothBranching.FastInstances.Normed

variable {d : Drum}
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

namespace Drum

def vec (d : Drum) (a : Axis) : Jet d.zone (V 4) :=
  .of d.zone a.vec fun z => a.cd_vec (d.good.x_lt z.property)

variable (d) [UIdx]

@[simp] theorem vec_apply (a : Axis) (z : d.zone.Loc) :
    d.vec a z = a.vec z.val := rfl

theorem represents_vec (a : Axis) :
    Zone.Represents (d.vec a).run a.vec :=
  Jet.represents_of _

end Drum

namespace Jet

protected abbrev Z (a : Axis) (f : Jet d.zone E) : Jet d.zone E :=
  D (d.vec a) f

protected abbrev Zs (w : Word) (f : Jet d.zone E) : Jet d.zone E :=
  Ds d.vec w f

abbrev ZCap (z : ∀ [UIdx], d.zone.Loc) (k : ℕ) (b : Bool) (f : Jet d.zone E) (s : Hy ℝ) :=
  Cap d.vec z k b f s

end Jet

namespace Zone.Represents

variable [UIdx] {f : Jet d.zone E} {g : V 4 → E} (h : Zone.Represents f.run g)
include h

theorem kerrZ (a : Axis) :
    Zone.Represents (f.Z a).run (Z a g) :=
  h.D (d.represents_vec a)

theorem kerrZs (w : Word) :
    Zone.Represents (f.Zs w).run (Zs w g) := by
  induction w with
  | nil => exact h
  | cons a _ ih => exact ih.kerrZ a

end Zone.Represents

namespace Far.Rep

/-- Conormal derivative, rotating the components too. -/
def Y (σ : Rep E) (a : Axis) (f : Jet d.zone E) : Jet d.zone E :=
  f.Z a - (Jet.const d.zone (σ.op a)).ap f

def Ys (σ : Rep E) (w : Word) (f : Jet d.zone E) : Jet d.zone E :=
  List.rec (motive := fun _ => Jet d.zone E) f (fun a _ => σ.Y a) w

variable (σ : Rep E) (a : Axis) (w v : Word) (f : Jet d.zone E)

theorem run_Y [UIdx] (z : d.zone.Loc) :
    σ.Y a f z = f.Z a z - σ.op a (f z) := rfl

@[simp] theorem Ys_nil : σ.Ys [] f = f := rfl

theorem Ys_cons : σ.Ys (a :: w) f = σ.Y a (σ.Ys w f) := rfl

theorem Ys_append : σ.Ys (w ++ v) f = σ.Ys w (σ.Ys v f) := by
  induction w with
  | nil => rfl
  | cons a _ ih => exact congrArg (σ.Y a) ih

theorem Y_time : σ.Y .time f = f.Z .time :=
  Jet.ext fun _ => sub_zero _

theorem Y_radial : σ.Y .radial f = f.Z .radial :=
  Jet.ext fun _ => sub_zero _

theorem zero_Y : (0 : Rep E).Y a f = f.Z a :=
  Jet.ext fun z => by rw [run_Y, op_zero, zero_apply, sub_zero]

theorem zero_Ys : (0 : Rep E).Ys w f = f.Zs w := by
  induction w with
  | nil => rfl
  | cons a _ ih => rw [Ys_cons, ih, zero_Y]; rfl

end Far.Rep

theorem Zone.Represents.eq_Y [UIdx] {f : Jet d.zone E} {g : V 4 → E}
    (h : Zone.Represents f.run g) (σ : Far.Rep E) (a : Axis) (z : d.zone.Loc) :
    σ.Y a f z = σ.D a g z.val := by
  rw [Far.Rep.D, (h.kerrZ a).eq, h.eq]
  rfl

end
end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr
