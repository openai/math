module
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.SecondCfg
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Source.Frame

/-!
# Low frame coordinates (EPacket.Frame)

`Low` has formulas for projection of symbols onto these coordinates
and polynomial extension.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep

set_option autoImplicit false

@[expose] public section
noncomputable section

open Source

/-- Coordinates for an infinitesimal physical operator through weight zero.
Signs: `phase` records matching derivatives of `H / ξ_v` when the order-one
symbol is `−iH`; `spin` records an infinitesimal rotation (doubling on TT);
spin and scalar are taken in Weyl symbols. -/
inductive FIndex [Epoch]
  | phase (i : LowKey cfg)
  | spin
  | scalar
deriving DecidableEq, Fintype, Inhabited

variable [Epoch]

instance : Encodable FIndex := Fintype.toEncodable FIndex

abbrev FVec := FIndex → ℝ

def FVec.mk (a : Low cfg) (s : ℝ) : FVec
  | .phase i => a.1 i
  | .spin => a.2
  | .scalar => s

def FVec.low (x : FVec) : Low cfg := (fun i => x (.phase i), x .spin)

/-- Pack the matching frame derivatives, and scalar. -/
def FVec.record (p : Frame cfg) (s : ℝ) : FVec :=
  mk (project p) s

def FVec.frame (x : FVec) : Frame cfg :=
  injectLow x.low

namespace FVec

@[simp] lemma low_mk (a : Low cfg) (s : ℝ) : low (mk a s) = a := rfl

@[simp] lemma mk_scalar (a : Low cfg) (s : ℝ) : mk a s .scalar = s := rfl

@[simp] lemma mk_low (x : FVec) : mk x.low (x .scalar) = x :=
  funext fun i => by cases i <;> rfl

def coords : FVec ≃ₗ[ℝ] Low cfg × ℝ where
  toFun x := (low x, x .scalar)
  invFun y := mk y.1 y.2
  left_inv x := mk_low x
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

end FVec

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep
