module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Screen.OuterTheory

/-!
# Singular homogeneous Jacobi field at the empty solution

For the first outer order of the matching construction (ADS). The mass term at the empty solution has a static
spherical representative; below allow also changing time unit and
angular frame.

* `L`: reference lapse, `a`: central angular rate, i.e. use
  `Collar.shift (L-1) (-a)`.
* `w`: price of tilt.
-/

@[expose] public section

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Screen

set_option autoImplicit false

noncomputable section

open ZoomCalc AxK
open scoped Matrix

open Wave Wave.Lab Echo Hear Outer

variable [Request] [Design] [Block] [Loom]

namespace Outer

section
variable {X R : Type} [Reps X R]

structure Static (S : Scope X) (j : ℝ) (L : X → K) (a : X → KV 3)
    (h : X → LabTen) : Prop where
  line : S.Line 0 j 1 0 h
  drive (u) : u ∈ S.F.dom → S.dDrive h u = 0
  clean (u) : u ∈ S.F.dom → CleanVar (S.σ u).ν
    (fun _ => ADS.Collar.shift (L u - 1) (-a u)) (h u)
  mom (u) : u ∈ S.F.dom → dmom (S.σ u) (fun _ => ADS.Collar.shift (L u - 1) (-a u)) (h u) = 0
  eq (u) : u ∈ S.F.dom → ∀ θ x, x ∈ fieldSet 0 →
    linRes (S.σ u).ν (fun _ => ADS.Collar.shift (L u - 1) (-a u)) (h u) θ x = 0
  expansion (u) : u ∈ S.F.dom → ∀ y ∈ punctured,
    let x := Kin.toLab ftn (S.Q u) y
    High 0 (rhoDisk x) → Price 0
      ((rhoDisk x)⁻¹ • (Kin.inner ftn (S.Q u) (h u) y - Jhead (L u) 0 y))
end

structure Kott (f : K → KV 3 → LabTen) : Prop where
  family {X R : Type} [Reps X R] {S : Scope X} {j} {L : X → K} {a : X → KV 3} :
    S.Strike j → S.Item 1 (fun u => L u - 1) → S.Item 1 a →
    Static S j L a (fun u => f (L u) (a u))

  tilt {w : ℝ} {L a} : 0 < w → Price w (L - 1) → Price w a → ∀ θ x, x ∈ fieldSet 0 →
    Price w (rhoDisk x • (f L a θ x - f 1 0 θ x))

  spherical (θ θ' t) (M : KMat 3 3) : Mᵀ * M = 1 → ∀ x ∈ fieldSet 0,
    f 1 0 θ x = (ADS.Collar.border M)ᵀ *
      f 1 0 θ' (ktx t (M *ᵥ space x)) * ADS.Collar.border M

def kott : K → KV 3 → LabTen := Classical.epsilon Kott

end Outer

class KottTheory : Prop where
  spec : Kott kott

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Screen
