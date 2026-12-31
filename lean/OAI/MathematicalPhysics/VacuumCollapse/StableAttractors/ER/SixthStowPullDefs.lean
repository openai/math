module
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.WaveEinsteinEquation

/-!
# Coordinate pullback for the reduced equation (V E1)

Conventions used also on the cylinder overlap. Pullback of tensors and
connections depends on the coordinate map through its 2-jet. Defined also
when the map isn't a local diffeomorphism; we'll use these as total field
extensions, and only assert identities on the genuine overlap.
-/

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER

set_option autoImplicit false

def pullCov (φ : VecF) (v : VecF) (x : X 4) : X 4 :=
  (jac φ x).tp.mv (v (φ x))

def pullVec (φ : VecF) (v : VecF) (x : X 4) : X 4 :=
  (jac φ x).inv.mv (v (φ x))

def pullTen (φ : VecF) (g : TenF) (x : X 4) : Ten ℝ :=
  pack ((tensor g (φ x)).pull (jac φ x))

abbrev ConnF := X 4 → Four (Ten ℝ)

/-- Pullback of connection coefficients, including the Hessian term.
Packing loses nothing (torsion-free). -/
def pullConn (φ : VecF) (Γ : ConnF) (x : X 4) (k : Fin 4) : Ten ℝ :=
  pack fun i j => ∑ a, (jac φ x).inv k a *
    (Mat.pull (unpack (Γ (φ x) a)) (jac φ x) i j + hes4 φ x i j a)

def pullAux (φ : VecF) (A : AuxF) (x : X 4) : Aux ℝ :=
  Raw.aux (pullCov φ (Raw.z ∘ A) x) (pullConn φ (Raw.conn ∘ A) x)
    (pullVec φ (Raw.T ∘ A) x) (pullCov φ (Raw.b ∘ A) x)

def pullFrozen (φ : VecF) (s : Frozen) : Frozen where
  a := pullAux φ s.a
  lam := s.lam ∘ φ
  f := pullTen φ s.f

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER
