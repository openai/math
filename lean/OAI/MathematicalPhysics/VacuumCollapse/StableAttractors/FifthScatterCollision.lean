module
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FifthScatterAmp
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FifthFarRecipe

/-! # Plane collision data -/

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors

set_option autoImplicit false

/-- Continuous data of one plane interaction; ordinary as well as K-dependent. -/
@[ext] structure Collision (n : ℕ) where
  leaf : Fin n → Label
  out : Label
deriving Inhabited

variable {n : ℕ}

structure Collision.Ok (c : Collision n) : Prop where
  arity : n = 3 ∨ n = 4
  leaf (i : Fin n) : (c.leaf i).Ok
  out : c.out.Ok
  inj : Function.Injective (fun i => (c.leaf i).dir)
  sep (i : Fin n) : (c.leaf i).dir ≠ c.out.dir
  resonance : ∑ i, Far.sign i • (c.leaf i).cov = c.out.cov

namespace Far

/-- Conjugation for a negative leg. -/
def signAct (i : Fin n) (z : ℂ) : ℂ :=
  if sign i < 0 then star z else z

def Row.collision (r : Row) (lab : Addr → Label) : Collision r.n :=
  ⟨fun i => lab (r.leaf i), lab r.out⟩

/-- Signed difference of weak phases at a row. -/
def Row.mismatch (r : Row) (lab : Addr → Label) (chirp : Addr → Chirp) (z : X 4) : ℝ :=
  let φ a := (chirp a).eval ((lab a).proj.mv z)
  (∑ i, sign i • φ (r.leaf i)) - φ r.out

end Far

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors
