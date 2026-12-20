module

public import OAI.NumberTheory.BSD.Central.Point.Regular
public import OAI.NumberTheory.BSD.Central.Arith.KLin
import OAI.NumberTheory.BSD.Central.Point.RegularOps

/-! # Compatible scalar action on a point -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.AC.Point

open ShaFiniteness Stage

variable {A : AC} [A.Tensor] (P : A.Point)
variable {K : Type*} [Semiring K] (k : A.KLin K) {B D : A.Bundle}

def pushKLin : P.D.KLin K := P.F.pushKLin k.C

theorem linear_pushKLin : P.F.Linear k.C.toScalars (P.pushKLin k).toScalars :=
  P.F.linear_pushKLin k.C

theorem pushKLin_eq (k' : P.D.KLin K)
    (h : P.F.Linear k.C.toScalars k'.toScalars) :
    P.pushKLin k = k' :=
  P.F.pushKLin_eq k.C k' h

theorem genPoint_pushKLin :
    A.genPoint.pushKLin k = k.G :=
  k.push_eq

theorem map_scalar (B : A.Bundle) (r : K) :
    P.map (k.map B r) = (P.pushKLin k).map (P.obj B) r :=
  (P.rel_map _).unique ((P.linear_pushKLin k).rel_scalar _ _)

theorem map_act (r : K) (f : B ⟶ᵦ D) :
    P.map (k.act r f) = (P.pushKLin k).act r (P.map f) := by
  unfold KLin.act Scalars.act
  rw [map_comp, map_scalar]

theorem sync_scalar (B : A.Bundle) (r : K) :
    P.Sync B B (k.G.map B.fiber r) ((P.pushKLin k).map (P.obj B) r) := by
  rw [← map_scalar]
  exact P.sync_map (k.map B r)

theorem rhom_scalar (B : A.Bundle) (r : K) :
    P.rhom B B (k.G.map B.fiber r) = (P.pushKLin k).map (P.obj B) r :=
  (P.sync_scalar k B r).rhom_eq

variable {P}

theorem Sync.act {f : B.fiber ⟶ₒ D.fiber} {g : P.obj B ⟶ₒ P.obj D}
    (h : P.Sync B D f g) (r : K) :
    P.Sync B D (k.G.act r f) ((P.pushKLin k).act r g) :=
  (P.sync_scalar k D r).comp h

theorem Regular.act {f : B.fiber ⟶ₒ D.fiber} (h : P.Regular B D f) (r : K) :
    P.Regular B D (k.G.act r f) :=
  ⟨_, h.sync.act k r⟩

theorem Regular.rhom_act {f : B.fiber ⟶ₒ D.fiber} (h : P.Regular B D f) (r : K) :
    P.rhom B D (k.G.act r f) = (P.pushKLin k).act r (P.rhom B D f) :=
  (h.sync.act k r).rhom_eq

end OAI.NumberTheory.BSD.AC.Point
