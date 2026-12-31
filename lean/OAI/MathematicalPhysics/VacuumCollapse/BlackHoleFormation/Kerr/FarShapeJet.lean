module

public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.Far.Shape
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.FarAxisJet

/-!
# Far system on fields

We use upper-case `Pj,Qj` for the projection endomorphism fields;
lower-case `p,q` for applying them. `Lj` is the whole system.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr

set_option autoImplicit false

@[expose] public section
noncomputable section

open SmoothBranching.Ultra
open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Normed

def Drum.jxi (d : Drum) : Jet d.zone ℝ :=
  d.jx.post (·⁻¹) fun z => contDiffAt_id.inv (d.good.x_pos z.property).ne'

@[simp] lemma Drum.jxi_apply (d : Drum) [UIdx] (z : d.zone.Loc) :
    d.jxi z = (x z)⁻¹ := rfl

namespace Far
variable {d : Drum}
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

def Rep.Y? (σ : Rep E) : Option Axis → Jet d.zone E → Jet d.zone E
  | none => id
  | some a => σ.Y a

@[simp] theorem Rep.Y?_none (σ : Rep E) (u : Jet d.zone E) : σ.Y? none u = u := rfl

@[simp] theorem Rep.Y?_some (σ : Rep E) (a : Axis) (u : Jet d.zone E) :
    σ.Y? (some a) u = σ.Y a u := rfl

namespace Shape
open SmoothBranching

variable (s : Shape E)

def Pj (d : Drum) : Jet d.zone (End E) := d.jang.post s.P fun _ => s.cdP.contDiffAt

def Qj (d : Drum) : Jet d.zone (End E) :=
  d.jang.post s.Q fun _ => contDiffAt_const.sub s.cdP.contDiffAt

def Tj (d : Drum) : Jet d.zone (End E) := d.jang.post s.T fun _ => s.cdT.contDiffAt

def Aj (d : Drum) : Jet d.zone (End E) := d.jang.post s.A fun _ => s.cdA.contDiffAt

def Bj (d : Drum) (i : Fin 3) : Jet d.zone (End E) :=
  d.jang.post (s.B i) fun _ => (s.cdB i).contDiffAt

def p (u : Jet d.zone E) : Jet d.zone E := (s.Pj d).ap u

def q (u : Jet d.zone E) : Jet d.zone E := (s.Qj d).ap u

def pp (K : Jet d.zone (End E)) : Jet d.zone (End E) :=
  let c := Jet.const d.zone (ContinuousLinearMap.compL ℝ E E E)
  (c.ap (s.Pj d)).ap ((c.ap K).ap (s.Pj d))

def mainJ (d : Drum) : Option Axis → Jet d.zone (End E)
  | some .time => s.Tj d
  | some .radial => ((1/2 : ℝ) • d.jx) • s.Pj d - d.jxi • s.Aj d
  | some (.ang i) => s.Bj d i
  | none => (2 * d.jx) • s.Pj d

def Lj (K : Option Axis → Jet d.zone (End E)) (u : Jet d.zone E) : Jet d.zone E :=
  ∑ i, (s.mainJ d i + K i).ap (s.spin.Y? i u)

variable [UIdx] (z : d.zone.Loc)

@[simp] theorem run_Pj : s.Pj d z = s.P (ang z) := rfl

@[simp] theorem run_Qj : s.Qj d z = s.Q (ang z) := rfl

@[simp] theorem run_Tj : s.Tj d z = s.T (ang z) := rfl

@[simp] theorem run_Aj : s.Aj d z = s.A (ang z) := rfl

@[simp] theorem run_Bj (i : Fin 3) : s.Bj d i z = s.B i (ang z) := rfl

@[simp] theorem run_p (u : Jet d.zone E) : s.p u z = s.P (ang z) (u z) := rfl

@[simp] theorem run_q (u : Jet d.zone E) : s.q u z = s.Q (ang z) (u z) := rfl

@[simp] theorem run_pp (K : Jet d.zone (End E)) :
    s.pp K z = (s.P (ang z)).comp ((K z).comp (s.P (ang z))) := rfl

@[simp] theorem run_mainJ (i : Option Axis) :
    s.mainJ d i z = s.main (ang z) (x z) i := by
  match i with
  | some .radial => simp [mainJ, main, div_eq_inv_mul, mul_smul]
  | none => simp [mainJ, main]
  | some .time | some (.ang _) => rfl

theorem run_Lj (K : Option Axis → Jet d.zone (End E)) {u : Jet d.zone E}
    {g : V 4 → E} (hu : Zone.Represents u.run g) :
    s.Lj K u z = s.L z (fun i => K i z) g := by
  rw [Lj, L, Jet.run_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Jet.run_ap, Jet.run_add, run_mainJ]
  congr 1
  cases i with
  | none => exact (hu.eq z).symm
  | some a => exact hu.eq_Y s.spin a z

end Shape
end Far

end
end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr
