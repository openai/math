module

public import OAI.MathematicalPhysics.VacuumCollapse.VIKerrWeylSpin
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.VRing

/-!
# Weyl spinor / two-form dictionary

The representation-theoretic isomorphism
`Spin ↔ {w : Two LorAlg | IsWeyl w}` intertwines also the differential
Bianchi symbols.

For orientation only, `w = toTwo ψ` corresponds to
`H(w(v,u))^A_B = ε^{AE} ψ_EBCD σ(v)^{CC'} σ(u)^{DD'} ε_{C'D'}`,
with ε_01 = 1 and ε^01 = −1, in the conventions of `Weyl.Spin`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse

set_option autoImplicit false

open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Normed ContDiff

noncomputable section
namespace BlackHoleFormation.Kerr.Spin
open scoped SmoothBranching.PolyFamily
open SmoothBranching.CEFE

@[expose] public section
open SmoothBranching

def ofAxial (a : Fin 3 → V 2) : LorAlg :=
  (fun i => a i 0, fun i => -a i 1)

/-- Complex symmetric trace-free 3×3 matrix encoding ψ. -/
def stf (ψ : Spin) : Fin 3 → Fin 3 → V 2 :=
  let xx := ψ 0 - (2 : ℝ) • ψ 2 + ψ 4
  let yy := -ψ 0 - (2 : ℝ) • ψ 2 - ψ 4
  let zz := (4 : ℝ) • ψ 2
  let xy := jC (ψ 4 - ψ 0)
  let xz := (2 : ℝ) • (ψ 3 - ψ 1)
  let yz := (2 : ℝ) • jC (ψ 3 + ψ 1)
  row3 (row3 xx xy xz) (row3 xy yy yz) (row3 xz yz zz)

def toTwo (ψ : Spin) : Two LorAlg :=
  let e := fun i => ofAxial (stf ψ i)
  (e, fun i => -(e i).dual)

/-- Project a Lorentz-algebra valued two-form onto the Weyl summand.
We take the matching chirality part, then the symmetric trace-free part. -/
def ofTwo (w : Two LorAlg) : Spin :=
  let a := fun i => (1/2 : ℝ) • axial (w.1 i + (w.2 i).dual)
  let diff := a 0 0 - a 1 1
  let xy := jC (a 0 1 + a 1 0)
  let xz := a 0 2 + a 2 0
  let yz := jC (a 1 2 + a 2 1)
  row5
    ((1/4 : ℝ) • (diff + xy))
    ((-1/8 : ℝ) • (xz + yz))
    ((1/12 : ℝ) • ((2 : ℝ) • a 2 2 - a 0 0 - a 1 1))
    ((1/8 : ℝ) • (xz - yz))
    ((1/4 : ℝ) • (diff - xy))

end -- public

poly_compile [ofAxial, stf, toTwo, ofTwo]

public section
open scoped SmoothBranching.VRing

theorem lin_toTwo : IsLinearMap ℝ toTwo := by poly_fam

theorem lin_ofTwo : IsLinearMap ℝ ofTwo := by poly_fam

theorem isWeyl_toTwo (ψ : Spin) : IsWeyl (toTwo ψ) := by
  unfold IsWeyl
  vring

theorem ofTwo_toTwo (ψ : Spin) : ofTwo (toTwo ψ) = ψ := by vring

theorem toTwo_ofTwo {w} (h : IsWeyl w) : toTwo (ofTwo w) = w := by
  vring_mod [h]

theorem toTwo_act (m : LorAlg) (ψ : Spin) :
    toTwo (act m ψ) = infrot m (toTwo ψ) := by
  vring_mod [ψ]

theorem ofTwo_infrot (m w) : ofTwo (infrot m w) = act m (ofTwo w) := by
  vring_mod [w]

theorem good_iff (d) : Good d ↔ d₂ (fun i => toTwo (d i)) = 0 := by
  unfold Good
  constructor <;> intro h <;> vring_mod [h]

end
end BlackHoleFormation.Kerr.Spin

end

end OAI.MathematicalPhysics.VacuumCollapse
