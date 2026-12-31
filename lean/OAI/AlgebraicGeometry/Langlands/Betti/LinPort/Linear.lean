module

public import OAI.AlgebraicGeometry.Langlands.Betti.Port
public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.LinCx

/-! Linear presheaves and external products. -/

@[expose] public section

noncomputable section

namespace OAI.AlgebraicGeometry.Langlands.Betti

open EtaleTheory TopologicalSpace

structure LinPort (X K : Type) [TopologicalSpace X] [Field K] where
  obj : Opens X → LinCx K
  res {U V} : V ≤ U → (obj U).Hom (obj V)
  id (U i x) : (res (le_refl U)).f.f i x = x
  comp {U V W} (h : V ≤ U) (k : W ≤ V) (i x) :
    (res k).f.f i ((res h).f.f i x) = (res (k.trans h)).f.f i x

namespace LinPort

variable {X K : Type} [TopologicalSpace X] [Field K]
variable (P Q : LinPort X K)

def port : Port X where
  obj U := (P.obj U).cx
  res h := (P.res h).f
  id := P.id
  comp := P.comp

structure Pair (R : LinCx K) where
  app (U) : (P.obj U).Pair R (Q.obj U)
  nat {U V} (h : V ≤ U) {i j n} (e : i+j=n) (x y) :
    (Q.res h).f.f n ((app U).p.cup e x y) =
      (app V).p.cup e ((P.res h).f.f i x) y

end LinPort
end OAI.AlgebraicGeometry.Langlands.Betti
