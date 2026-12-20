module
public import OAI.NumberTheory.BSD.C03.Transport.Defs

/-!
# The input to the bundle-to-coherent upgrade

Preliminary data for constructing a transport:
generic transport + a correspondence of bundles, preserving sums,
tensor product and penalized laws. This will suffice as input to
construct also a monoidal coherent transport.

Used in the construction of limits, and in flattening iterated limits.
-/

@[expose] public section
noncomputable section

open OAI.NumberTheory.ShaFiniteness Stage Stage.Obj OAI.NumberTheory.HeckeWeil.AR Function Filter
open scoped Topology

namespace OAI.NumberTheory.BSD.AC

namespace Transport

variable {ι : Type*}

structure Proto (u : Ultrafilter ι) (A : ι → AC) (B : AC)
    [∀ i, (A i).Tensor] [B.Tensor] extends Generic u A B where
  pass (X : ∀ i, (A i).Bundle) (x : B.Bundle)
    (l : G.Link (fun i => (X i).fiber) x.fiber) : Prop
  ui {X x l} : pass X x l → UI u X
  has {X} : UI u X → ∃ x l, pass X x l
  unit : pass (fun i => (A i).unit) B.unit G.unitLink
  prod {X Y x y l m} : pass X x l → pass Y y m →
    pass (fun i => X i ×ᵦ Y i) (x ×ᵦ y) (l.prod m)
  tens {X Y x y l m} : pass X x l → pass Y y m →
    pass (fun i => X i ⊗ᵦ Y i) (x ⊗ᵦ y) (l.tens m)
  penalized {X x l} : pass X x l → LawLim u X x l.cut

namespace Proto

variable {u : Ultrafilter ι} {A : ι → AC} {B : AC} [∀ i, (A i).Tensor] [B.Tensor]
variable (P : Proto u A B)

structure Enhancement where
  data : Extended P.toGeneric
  obj {X x l} (h : P.pass X x l) : data.C.Link (fun i => (X i).obj) x.obj
  comm {X x l} (h : P.pass X x l) :
    data.square.Compat (fun i => (X i).link) x.link (obj h) l

namespace Enhancement
variable {P} (e : P.Enhancement)

@[implicit_reducible] def transport : Transport u A B := ⟨_, e.data⟩

@[implicit_reducible] def link {X x l} (h : P.pass X x l) : e.transport.Link X x :=
  ⟨P.ui h, e.obj h, l, e.comm h⟩

end Enhancement
end Proto
end Transport
end OAI.NumberTheory.BSD.AC

/-!
# Interface for constructing transports from bundle data and
# for recognizing limits (used for iterated limits)
-/

namespace OAI.NumberTheory.BSD.AC.Transport

class UpgradeAPI : Prop where
  upgrade {ι : Type} {u : Ultrafilter ι} {A : ι → AC} {B : AC}
      [∀ i, (A i).Tensor] [B.Tensor] (P : Proto u A B) : Nonempty P.Enhancement
  isLimit_of_lift {ι : Type} {u : Ultrafilter ι} {A : ι → AC} {B : AC}
      [∀ i, (A i).Tensor] [B.Tensor] (P : Transport u A B) [UFree u]
      (ultra : P.G.Ultra u) (lift : ∀ x, ∃ X, Nonempty (P.Link X x)) : P.IsLimit

export UpgradeAPI (isLimit_of_lift)

namespace Proto
export UpgradeAPI (upgrade)

end Proto
end OAI.NumberTheory.BSD.AC.Transport
