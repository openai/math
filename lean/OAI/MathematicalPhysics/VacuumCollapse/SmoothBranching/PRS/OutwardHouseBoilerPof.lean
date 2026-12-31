module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Boiler.Apron
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.OutwardHouseDesk
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.House.Camera
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Tone
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Storm.Canyon
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Storm.Weight

/-!
# The outward-chamber wave coefficients (PRS II.C, III.F–G)

These torus extensions put the local wave problems in the setting of chamber
machines. In the disk use exactly:

* metric-equation linearization for settings with calibrated target, at the
  given metric and **with the current stress**;
* constraint propagation coefficients;
* wave coefficients on vector fields (auxiliary Lie derivative construction).

The stress choice avoids order-zero conversion errors off shell. In vacuum
these are the emitter's wave operators on the disk. Their common principal
matrix is `aof`.

We also set up the geometric requirement on weights used for estimates
in the presence of concentration. This uses the (base) extension `aof` as
a frame field.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS

set_option autoImplicit false

@[expose] public section
noncomputable section

open scoped VacuumCollapse.Extensions.Matrix

open Cyl EAlg EAlg.Reduced WJ Set Filter House Ultra
open Render (VField grav)
open scoped Topology ContDiff Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise

sb_fix_matrix

namespace Boiler

def screen : Apron 0.1385 0.139 :=
  Classical.choice (Apron.nonempty (by norm_num) (by norm_num))

def torU (b : Bool) (g : Fabric) : V 4 → Ten ℝ :=
  screen.extend (fun x t => Tone.shrink t (outU b g x))

def aof (b : Bool) (g : Fabric) (x : V 4) : Mat 4 4 :=
  psym (torU b g x)

def calParam (b : Bool) (g : Fabric) (d : VField) :=
  outParam b d (-gau d g) (grav g)

def torParam (b : Bool) (g : Fabric) (d : VField) : V 4 → Param :=
  screen.extend (fun x t => t • calParam b g d x)

def Pof (b : Bool) (g : Fabric) (d : VField) (x : V 4) : LC SymIx ℝ :=
  form.lin (torParam b g d x, j2 (torU b g) x)

def Cof (b : Bool) (g : Fabric) (d : VField) (x : V 4) : LC Ix ℝ :=
  cw (torParam b g d x, j1 (torU b g) x)

def Xof (b : Bool) (g : Fabric) (d : VField) (x : V 4) : LC Ix ℝ :=
  xw (torParam b g d x, j1 (torU b g) x)

variable (b : Bool) (g : Fabric) (d : VField) {x : V 4}

lemma Pof_a : (Pof b g d x).a = aof b g x := rfl
lemma Cof_a : (Cof b g d x).a = aof b g x := rfl
lemma Xof_a : (Xof b g d x).a = aof b g x := rfl

lemma torU_near (hx : rad (sp x) ≤ 0.1385) : torU b g =ᶠ[𝓝 x] outU b g :=
  (screen.near _ hx).trans (Eventually.of_forall fun _ => Tone.shrink_one _)

lemma torParam_apply (hx : rad (sp x) ≤ 0.1385) :
    torParam b g d x = calParam b g d x :=
  (screen.near _ hx).self_of_nhds.trans (one_smul _ _)

lemma aof_apply (hx : rad (sp x) ≤ 0.1385) :
    aof b g x = psym (outU b g x) := by
  rw [aof, (torU_near b g hx).self_of_nhds]

lemma Pof_apply (hx : rad (sp x) ≤ 0.1385) : Pof b g d x = outP b g d x := by
  rw [Pof, torParam_apply b g d hx, j2_congr (torU_near b g hx)]
  rfl

lemma Cof_apply (hx : rad (sp x) ≤ 0.1385) :
    Cof b g d x = cw (calParam b g d x, j1 (outU b g) x) := by
  rw [Cof, torParam_apply b g d hx, j1_congr (torU_near b g hx)]

lemma Xof_apply (hx : rad (sp x) ≤ 0.1385) :
    Xof b g d x = xw (calParam b g d x, j1 (outU b g) x) := by
  rw [Xof, torParam_apply b g d hx, j1_congr (torU_near b g hx)]

lemma torU_per : PDE.PerOn univ (torU b g) := screen.per _
lemma torParam_per : PDE.PerOn univ (torParam b g d) := screen.per _
lemma aof_per : (Ground.curry (aof b g)).Per univ := (torU_per b g).comp psym

end Boiler

namespace House.Desk

open Boiler

structure WeightOK (D : Desk) (R : Bool → Hy (V 4 → ℝ)) : Prop where
  weight (b : Bool) : Ev (Storm.Weight D.P (R b))
  reach (b : Bool) : ∃ B δ : Hy ℝ, Std 1 B ∧ δ ≺[Budget.subpow 1 D.K] 1 ∧
    Ev (Storm.Reach D.K (R b) (aof b D.base) B δ)
  floor (b : Bool) (x : Hy (V 4)) :
    Ev (0.119 ≤ rad (sp x) ∧ ‖sp x‖ ≤ 1 / 2) → 1 ≲[Budget.level 1] R b x

namespace WeightOK
variable {D : Desk} {R : Bool → Hy (V 4 → ℝ)}

lemma bound (h : D.WeightOK R) (b : Bool) (x : Hy (V 4)) : R b x ≲[Budget.level 1] 1 := by
  obtain ⟨B, δ, hB, -, hs⟩ := h.reach b
  refine (Budget.bound_one _).mpr ⟨B, hB, hs.mono fun hi => ?_⟩
  rw [abs_of_pos (hi.pos x)]
  exact hi.bound x

lemma cover (h : D.WeightOK R) : Desk.Cover R := h.bound

lemma floor120 (h : D.WeightOK R) (b : Bool) (x : Hy (V 4))
    (hx : Ev (rad (sp x) ∈ Icc 0.120 0.13)) : 1 ≲[Budget.level 1] R b x :=
  h.floor b x (hx.mono fun hi =>
    ⟨le_trans (by norm_num) hi.1, (norm_le_rad _).trans (hi.2.trans (by norm_num))⟩)

end WeightOK
end House.Desk

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS
