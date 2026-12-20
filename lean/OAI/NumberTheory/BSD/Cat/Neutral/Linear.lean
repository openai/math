module

public import OAI.NumberTheory.BSD.Cat.Neutral.Tensor
public import OAI.NumberTheory.BSD.Cat.Neutral.Map
public import OAI.NumberTheory.BSD.Central.Arith.MapLinear
import OAI.NumberTheory.BSD.Cat.Mat.Scalars

/-!
# Scalars on the neutral category

A compatible scalar action induces one on neutrals with underlying maps
definitionally the given maps on generic fibers.
-/

@[expose] public section
noncomputable section

open OAI.NumberTheory.ShaFiniteness Stage Obj

namespace OAI.NumberTheory.BSD.AC

instance (A : AC) [A.G.Rational] : A.N.Rational :=
  Rational.of_bijective (fun X => Rational.nsmul_bijective (A.nG.obj X))

variable {A : AC} [A.Tensor] {K : Type*} [Semiring K]

namespace KLin

variable (k : A.KLin K)

/-- Scalar action on neutrals (even without tensor closure). -/
def NScalars : A.N.Scalars K where
  map X := {
    toFun r := A.ofNbMap X X (k.map (A.nb X) r)
    map_zero' := A.nG.injective_map (map_zero (k.G.map (A.nG.obj X)))
    map_one' := A.nG.injective_map (map_one (k.G.map (A.nG.obj X)))
    map_add' r s := A.nG.injective_map (map_add (k.G.map (A.nG.obj X)) r s)
    map_mul' r s := A.nG.injective_map (map_mul (k.G.map (A.nG.obj X)) r s)
  }
  comm f r := A.nG.injective_map (k.G.comm (A.nG.map f) r)

theorem nG_linear' : A.nG.Linear k.NScalars k.G.toScalars :=
  fun _ _ => rfl

theorem nC_linear' : A.nC.Linear k.NScalars k.C.toScalars :=
  fun X r => A.nC_map_ofNbMap (k.map (A.nb X) r)

variable [A.Ntensor]

/-- Induced tensor-compatible action. -/
@[implicit_reducible] def N : A.N.KLin K where
  toScalars := k.NScalars
  map_tens X Y r := A.nG.injective_map (k.G.map_tens (A.nG.obj X) (A.nG.obj Y) r)

theorem nG_linear : A.nG.Linear k.N.toScalars k.G.toScalars :=
  k.nG_linear'

theorem nC_linear : A.nC.Linear k.N.toScalars k.C.toScalars :=
  k.nC_linear'

theorem nbMap_scalar (X : A.N.Obj) (r : K) :
    A.nbMap (k.N.map X r) = k.map (A.nb X) r :=
  A.nbMap_ofNbMap _

theorem nbMap_act {X Y : A.N.Obj} (f : X ⟶ₒ Y) (r : K) :
    A.nbMap (k.N.act r f) = k.act r (A.nbMap f) :=
  Bundle.Hom.ext_fiber rfl

@[simp] theorem restrict_N {K' : Type*} [Semiring K'] (φ : K' →+* K) :
    (k.restrict φ).N = k.N.restrict φ := rfl

end KLin

namespace Map

variable {B : AC} [B.Tensor] {F : Map A B} [F.PresNeutral]
variable {k : A.KLin K} {k' : B.KLin K}

theorem Linear.NScalars (h : F.Linear k k') :
    F.N.Linear k.NScalars k'.NScalars := by
  intro X r
  apply B.nG.injective_map
  rw [F.nG_map_N, k.nG_linear', k'.nG_linear']
  exact h.G _ _

variable [A.Ntensor] [B.Ntensor]

theorem Linear.N (h : F.Linear k k') :
    F.N.Linear k.N.toScalars k'.N.toScalars :=
  h.NScalars

end Map
end OAI.NumberTheory.BSD.AC
