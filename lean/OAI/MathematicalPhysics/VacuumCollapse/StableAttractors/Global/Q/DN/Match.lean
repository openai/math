module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Global.Q.DN.Defs
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Global.Opt.QOptics
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Global.Q.Projection

/-!
# Matching a state to a double-null metric

[V, Q2.1]. At a shell point `x` (unit quaternion, negative u) use
the state to define a tetrad at `project x`, hence a metric in the sense
of a pointwise form. We assume positive frame orientation (`0 < det s`)
in use. Matching asserts agreement with a given metric field projection by
projection; thus in particular the metric prescription has no vertical
(gauge-angle) dependence.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Global.Q.DN

set_option autoImplicit false

@[expose] public section
noncomputable section

/-- Matrix of E coefficients dropping the vertical column. Tetrad index first,
reference angular index second. -/
def horiz (s : State) : Mat 2 := fun i j => E s i j.castSucc

/-- Angular vectors of the tetrad. -/
def scr (x : Shell) (s : State) (i : Fin 2) : X 3 :=
  ∑ j, horiz s i j • screen x.2 j

/-- Angular shift vector. -/
def shift (x : Shell) (s : State) : X 3 :=
  ∑ j : Fin 2, b s j.castSucc • screen x.2 j

/-- Tetrad matrix (columns in order L, N, screen). -/
def basis (x : Shell) (s : State) : Mat 4 :=
  let z := project x
  Mat.tp ![Opt.L z, (f s)⁻¹ • (Opt.U z + Opt.A z (shift x s)),
    Opt.A z (scr x s 0), Opt.A z (scr x s 1)]

def mink : Mat 4 := ![![0, -1, 0, 0], ![-1, 0, 0, 0], ![0, 0, 1, 0], ![0, 0, 0, 1]]

/-- Metric making this tetrad a null frame (in rectangular coordinates). -/
def metric (x : Shell) (s : State) : Mat 4 :=
  mink.pull (basis x s).inv

/-- Metric agrees throughout region. -/
def Matches (v : Field) (h : X 4 → Mat 4) (s : Set Plane) : Prop :=
  ∀ x ∈ tube s, h (project x) = metric x (v x)

/-- Plane region appropriate for matching theorem: dense interior; u < 0, y ≥ 0. -/
def Region (s : Set Plane) : Prop :=
  s ⊆ closure (interior s) ∧ ∀ p ∈ s, p.1 < 0 ∧ 0 ≤ p.2

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Global.Q.DN
