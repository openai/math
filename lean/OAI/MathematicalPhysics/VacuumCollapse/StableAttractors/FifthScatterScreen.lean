module
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Collision
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FifthFarRegular
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# Screen products and choice of chirps (Beam.7)

The screen is a hyperplane through a vertex (width coordinates).
Stationary mismatch targets use the rank-one quadratic `Quad4.screen`.
We give geometry and chirps to realize quadratic mismatches — see
`ScreenAPI` for results. (For another use of “screen” see the
`Fifth.Screen` folder; these modules are in `Fifth.Scatter`.)
-/

public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors

set_option autoImplicit false

@[expose] section

/-- Plane phase difference target `c + dot b z + a.bil z z`. -/
@[ext] structure Quad4 where
  c : ℝ
  b : X 4
  a : Mat 4
deriving Inhabited

def Quad4.eval (p : Quad4) (z : X 4) : ℝ :=
  p.c + dotProduct p.b z + p.a.bil z z

/-- Screen mismatch `c + dot b z + π k (dot τ z)^2`. -/
def Quad4.screen (τ : X 4) (k : ℝ) (c : ℝ := 0) (b : X 4 := 0) : Quad4 :=
  ⟨c, b, fun i j => Real.pi * k * (τ i * τ j)⟩

namespace Chirp

def equiv : Chirp ≃ ℝ × X 3 × Mat 3 where
  toFun p := (p.c, p.b, p.a)
  invFun p := ⟨p.1, p.2.1, p.2.2⟩

instance : NormedAddCommGroup Chirp := equiv.normedAddCommGroup
instance : NormedSpace ℝ Chirp := equiv.addEquiv.normedSpace ℝ

end Chirp

namespace Quad4

def equiv : Quad4 ≃ ℝ × X 4 × Mat 4 where
  toFun p := (p.c, p.b, p.a)
  invFun p := ⟨p.1, p.2.1, p.2.2⟩

instance : NormedAddCommGroup Quad4 := equiv.normedAddCommGroup
instance : NormedSpace ℝ Quad4 := equiv.addEquiv.normedSpace ℝ

end Quad4

namespace Label

/-- Matrix sending a label to its point on the screen `τ⬝z=0`. -/
def screen (L : Label) (τ : X 4) : Mat 4 3 :=
  fun i j => L.lift i j - L.ray i * L.lift.tp.mv τ j / dotProduct τ L.ray

/-- Quadratic stationary phase factor, `cis(π/4)/|τ·ray|`. -/
def screenCoeff (L : Label) (τ : X 4) : ℂ :=
  Complex.exp (Complex.I * (Real.pi / 4 : ℝ)) / (|dotProduct τ L.ray| : ℝ)

end Label

variable {n : ℕ}

namespace Collision

/-- Screen product: stationary version of `scatterWith`.
With transversality (`τ · ray ≠ 0`), `phase` is only evaluated
on the screen; one can either include the full mismatch or drop
its `π K^χ (τ·z)^2` term. -/
def screenWith (c : Collision n) (weight : X 4 → (Fin n → Hel) → Hel → ℂ)
    (phase : X 4 → ℝ) (τ : X 4) (f : Fin n → X 3 → Amp) (y : X 3) : Amp :=
  let z := (c.out.screen τ).mv y
  fun ho =>
    c.out.screenCoeff τ * Complex.exp (Complex.I * phase z) *
      ∑ hv, weight z hv ho * c.factor f z hv

def screen (c : Collision n) (phase : X 4 → ℝ) (τ : X 4)
    (f : Fin n → X 3 → Amp) : X 3 → Amp :=
  c.screenWith (fun _ => c.coeff) phase τ f

end Collision

end -- expose

variable {n : ℕ}

namespace ChirpSolve

open Far

/-! Use three distinct non-hub legs A, B, C.
* `third`: supply the mixed coefficient in ray directions A and B
  by a term from C.
* Now the remainder splits into terms from A and B respectively:
  `drop` (project along ray A onto the section `cov B = 0`),
  and what's left after `drop`.
* Descend to labels (`onLabel`). -/

private def onLabel (L : Label) (Q : Quad4) : Chirp :=
  ⟨Q.c, L.lift.tp.mv Q.b, Q.a.pull L.lift⟩

private def third (A B C : Label) (Q : Quad4) : Quad4 :=
  let mixed := Q.a.bil A.ray B.ray + Q.a.bil B.ray A.ray
  let k := mixed / (2 * dotProduct C.cov A.ray * dotProduct C.cov B.ray)
  ⟨0, 0, fun i j => k * C.cov i * C.cov j⟩

private def dropMat (A B : Label) : Mat 4 :=
  fun i j => Mat.one 4 i j - A.ray i * B.cov j / dotProduct B.cov A.ray

private def drop (A B : Label) (Q : Quad4) : Quad4 :=
  let p := dropMat A B
  ⟨Q.c, p.tp.mv Q.b, Q.a.pull p⟩

private def roles (hub : RayId n) : RayId n × RayId n × RayId n :=
  Classical.epsilon fun (a, b, c) => [hub, a, b, c].Nodup

private def put (A B C : Label) (a b c : RayId n) (Q : Quad4)
    (i : RayId n) : Chirp :=
  let z := third A B C Q
  let x := drop A B (Q - z)
  let y := Q - z - x
  (sgn i : ℝ) •
    if i = a then onLabel A x
    else if i = b then onLabel B y
    else if i = c then onLabel C z
    else 0

end ChirpSolve

/-- Chirps giving a prescribed mismatch, vanishing at the hub. -/
def Collision.chirps (c : Collision n) (hub : Far.RayId n)
    (M : Quad4) : Far.RayId n → Chirp :=
  let v := ChirpSolve.roles hub
  ChirpSolve.put (c.atLeg v.1) (c.atLeg v.2.1) (c.atLeg v.2.2) v.1 v.2.1 v.2.2 M

open scoped Classical in
/-- Chirps giving a prescribed mismatch on each row of a star gate. -/
def Far.StarGate.chirps (s : Far.StarGate n) (L : Addr → Label)
    (M : Addr → Quad4) : Addr → Chirp := fun a =>
  let matchesPort (ik : Addr × Far.RayId n) :=
    ik.1 ∈ s.keys ∧ s.port ik.1 ik.2 = a
  let ik := Classical.epsilon matchesPort
  if matchesPort ik then
    (s.collision L ik.1).chirps (s.share.getD none) (M ik.1) ik.2
  else 0

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors
