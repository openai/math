module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoLorentzADM

/-!
# Normal, orthonormal, and null frame conventions
-/

@[expose] public section

noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors

set_option autoImplicit false

variable {d n : ℕ}

/-- The columns of `F` form a Lorentz orthonormal basis; orientation not included. -/
def OrthoFrame (g F : Mat (n+1)) : Prop := g.pull F = mink n

/-- Double-null matrix with positive cross term. -/
def nullMink : Mat 4 :=
  fun i j => if i = 0 then (if j = 3 then 1 else 0)
    else if i = 3 then (if j = 0 then 1 else 0)
    else (if i = j then 1 else 0)

/-- Columns `(k,e₁,e₂,n)`, with null `k,n` paired to **+1**. -/
def NullFrame (g F : Mat 4) : Prop := g.pull F = nullMink

namespace Mat

/-- Coefficient map for projection onto a nondegenerate subspace with basis `A`.
`A.mm (g.proj A)` is the orthogonal projection. -/
def proj (g : Mat d) (A : Mat d n) : Mat n d :=
  (g.pull A).inv.mm (A.tp.mm g)

/-- Future unit normal to a spacelike hyperplane, given by
projection and normalization. -/
def unitNormal (g : Mat (n+1)) (τ : X (n+1)) (A : Mat (n+1) n) : X (n+1) :=
  let u := -g.inv.mv τ
  let w := u - A.mv ((g.proj A).mv u)
  (Real.sqrt (-g.bil w w))⁻¹ • w

/-- Extend a coframe by prepending a coordinate. -/
def prepend (a : ℝ) (b : X n) (B : Mat n) : Mat (n+1) :=
  Fin.cons (X.cons a 0) (fun i => X.cons (B.mv b i) (B i))

/-- Cholesky coframe for a positive definite matrix, with the convention
`g = Bᵀ B` and **lower** triangular `B`. -/
def chol : {d : ℕ} → Mat d → Mat d
  | 0, _ => Mat.one 0
  | _+1, g =>
    let b := g.slice.inv.mv (X.tail (g 0))
    let a := Real.sqrt (g 0 0 - g.slice.bil b b)
    prepend a b (chol g.slice)

/-- A lower triangular orthonormal coframe defined on temporal metrics. -/
def coframe (g : Mat (n+1)) : Mat (n+1) :=
  prepend g.lapse g.shift g.slice.chol

end Mat

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors
