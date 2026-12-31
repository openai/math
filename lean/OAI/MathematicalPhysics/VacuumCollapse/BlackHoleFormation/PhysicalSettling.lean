module

public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.PhysicalScri
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.Model.Defs
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManTends
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Lor.LorGlobalDefs

/-!
# Settling to Kerr

Meaning of "exterior settles" in VI.A, adapted from the extent discussion
§JG9. Here we use **hyperboloidal** cylinders. Thus cylinder times cover a
future portion of the boundary (on each generator); we don't include
spatial infinity in this chart. The cylinder includes the event horizon
except for a generator omitted at contact; we give explicit extent and
cofinality properties ensuring this is the late exterior.

Convergence on bounded radial ranges includes time derivatives and is
through high finite order; it holds even through the omission, by the use
of an auxiliary metric. The auxiliary chart lives in the collar ambient
manifold; membership in the completed spacetime is tested by `A.D`.
-/

@[expose] public section

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation

set_option autoImplicit false
noncomputable section

open SmoothBranching
open Set Filter Kerr
open scoped Matrix Matrix.Norms.Elementwise

/-- Metric of the final Kerr spacetime of mass `L * Model.mass p`,
in the coordinates rescaled by the length unit `L`. -/
def kerrLimit (L : ℝ) (p z : V 4) : Mat 4 4 :=
  L ^ 2 • ((x z)^2)⁻¹ • Model.g p z

/-- Induced metric of a final Kerr horizon cut. -/
def kerrCut (L : ℝ) (p : V 4) (n : sph 2) : Mat 2 2 :=
  let c (u : sph 2) := polar 0 (Model.xPlus p) u.val
  let J := jac (sph 2) (flat 4) c n
  Jᵀ * kerrLimit L p (c n) * J

/-- Data for the settling chart and the graph of its horizon. -/
structure KerrTail (N : Mfd 4) where
  c : OpenPartialHomeomorph N (V 4)
  /-- Upper bound for x in the auxiliary cylinder (excluded). -/
  w : ℝ
  /-- Value of x on the horizon as a function of time and unit direction. -/
  height : ℝ × V 3 → ℝ

namespace KerrTail
variable {M N : Mfd 4} (T : KerrTail N)

def gap (z : V 4) := T.height (z 0, ang z) - x z

/-- Auxiliary cylinder domain (chart may extend further). -/
def domain := {z : V 4 | 0 < z 0 ∧ x z ∈ Ico 0 T.w}

/-- The positive-x part, where the physical metric is used. -/
def bulk := {z : V 4 | 0 < z 0 ∧ x z ∈ Ioo 0 T.w}

/-- Completed exterior (closure of visibility, and Scri) in the collar.
For valid attachments this includes the entire closure-of-visibility:
that set lies inside the collar image. -/
def exterior (A : Attachment M N) : Set N :=
  {x ∈ A.P | A.map x ∈ closure A.visible} ∪ A.scri

/-- Points of the cylinder later than a given positive time. -/
def later (r : ℝ) := T.c.symm '' {z ∈ T.domain | r < z 0}

variable (L : ℝ) (p : V 4) (g : Lor M) (U : Set M) (A : Attachment M N)

/-- In case of contact the hole `q` is a generator of the auxiliary graph horizon:
its pairs admit causal joins, in this regular cylinder with temporal coordinate,
on a graph that's achronal. -/
def Generator (q : ℝ → V 4) : Prop :=
  (∀ t : ℝ, 0 < t → q t ∈ T.bulk ∧ q t 0 = t ∧ T.gap (q t) = 0) ∧
  ∀ s t, 0 < s → s < t → (A.g.inChart T.c).Causal T.bulk (q s) (q t)

structure Good (contact : Prop) : Prop where
  unit_pos : 0 < L
  rotating : ‖p‖ < 1/100 ∧ Model.spin p ≠ 0
  width : Model.xPlus p < T.w ∧ T.w < 9/10

  iso : A.g.IsoEmb g 21 A.P U A.map
  chart : IsChart N 21 T.c
  target : T.domain ⊆ T.c.target
  regular : (A.g.inChart T.c).Regular 20 T.bulk
  temporal : (A.g.inChart T.c).TemporalOn (fun z => z 0) T.bulk

  /-- C²⁰ convergence to the final metric on compacta (bounded radial sets). -/
  settles (z) : x z ∈ Ioo 0 T.w →
    TendsCAt 20 atTop
      (fun (s : ℝ) z' => (A.g.inChart T.c).mat (z' + tx s 0))
      (kerrLimit L p) z
  in_range (t n) : 0 < t → rad n = 1 → T.height (t,n) ∈ Ioo 0 T.w
  smooth (t n) : 0 < t → rad n = 1 → ContDiffAt ℝ 20 T.height (t,n)
  levels (t n) : rad n = 1 →
    TendsCAt 20 atTop
      (fun (s : ℝ) y => T.height (y.1 + s, y.2))
      (fun _ => Model.xPlus p) (t,n)

  scri (z) : z ∈ T.domain → (T.c.symm z ∈ A.scri ↔ x z = 0)
  visible (z) : z ∈ T.bulk →
    (0 < T.gap z ↔ T.c.symm z ∈ A.P ∧ A.map (T.c.symm z) ∈ A.visible)

  horizon (z) : z ∈ T.bulk → T.c.symm z ∈ A.P →
    (A.map (T.c.symm z) ∈ A.horizon U ↔ T.gap z = 0)
  achronal (z z') : T.gap z = 0 → T.gap z' = 0 →
    ¬ (A.g.inChart T.c).Chron T.bulk z z'
  omission : ∃ q, (contact → T.Generator A q) ∧ ∀ z ∈ T.bulk, T.gap z = 0 →
    (T.c.symm z ∉ A.P ↔ contact ∧ z = q (z 0))

  /-- Cylinder time extended by zero off the cylinder is nondecreasing
  and continuous in the collar completion. -/
  clock : ∃ t : N → ℝ, (∀ x, 0 ≤ t x) ∧ (∀ r, 0 ≤ r → ∀ x, x ∈ T.later r ↔ r < t x) ∧
    ContinuousOn t A.D ∧ (∀ x y, A.h.Causal A.D x y → t x ≤ t y)

  /-- Each late cylinder is reachable from every point of the completed
  exterior (and thus in particular cofinal on Scri). -/
  cofinal (r) (x) : 0 ≤ r → x ∈ exterior A →
    ∃ y ∈ exterior A ∩ T.later r, A.h.Causal A.D x y

  /-- Except at contact, the rest of the completed exterior reachable
  from a given compact set is itself contained in a compact set. -/
  rest : ¬ contact → ∀ r, 0 ≤ r → ∀ K ⊆ A.D, IsCompact K →
    ∃ B ⊆ A.D, IsCompact B ∧
      A.h.future A.D K ∩ exterior A ⊆ T.later r ∪ B

end KerrTail

/-- Settling of the late exterior to rotating subextremal Kerr. -/
def Settling {M N : Mfd 4} (L : ℝ) (p : V 4) (g : Lor M) (U : Set M)
    (A : Attachment M N) (contact : Prop) : Prop :=
  ∃ T : KerrTail N, T.Good L p g U A contact

end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation
