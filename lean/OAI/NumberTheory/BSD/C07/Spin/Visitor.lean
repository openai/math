module

public import OAI.NumberTheory.BSD.C07.Spin.Valid
public import OAI.NumberTheory.BSD.Central.Arith.Ext
public import OAI.NumberTheory.BSD.C03.Strong.Amp
public import OAI.NumberTheory.BSD.Cat.Neutral.Basic
public import OAI.NumberTheory.BSD.Cat.PairCut

/-!
# Visits

Shape of arithmetic extension underlying the rotation API.
-/

@[expose] public section
noncomputable section

open OAI.NumberTheory.ShaFiniteness Stage
open OAI.NumberTheory.RankCircuits.EC (Geo)

namespace OAI.NumberTheory.BSD.Spin
open C07

/-- A visit: extension to `T`, neutral factor `J` over `T`; also
an extension from `T` to a further system `U`.

Though motions can occur over `U`, we need their action on integral
inputs to realize over `T`. This allows applications on `T` itself,
which can retain trimming and density. -/
structure Visit (S T U : ArithSys) where
  ext : S.Ext T
  J : T.A.N.Obj
  rank : J.vol = 1
  inc : T.Ext U

namespace Visit

variable {S T U : ArithSys} (V : Visit S T U)

/-- Base map with the neutral spectator on the right. -/
@[implicit_reducible] def map : S.A.Map T.A :=
  (T.A.nb V.J).tensRight.comp V.ext.F.toMap

/-- On generic stages; with spectator, going all the way to `U`. -/
@[implicit_reducible] def g : AddFun S.A.G U.A.G :=
  V.inc.F.G.comp V.map.G

/-- Pairing before the last extension. -/
def pairing : V.map.G.Pairing V.map.G V.ext.F.G :=
  (AddFun.Pairing.tensRight (T.A.nb V.J).fiber).comp V.ext.F.G.pairing

/-- Pairing over which to pass extra tensor factors through motions. -/
def passPair : V.g.Pairing V.g (V.inc.F.G.comp V.ext.F.G) :=
  V.inc.F.G.pairing.comp V.pairing

/-- Required properties of a motion along this visit; besides these
we will need calibration. -/
structure Good (E : Geo) (m : Motion V.g) : Prop where
  valid : m.Valid E S.k.G.toScalars U.k.G.toScalars
  passenger : m.Passenger E S.k.G.toScalars V.passPair
  duet {p r} {X : ℚ → ℚ → S.A.G.Obj} {u : GDuet X}
    (hu : u.Valid E S.k.G.toScalars x z p r) :
    (m.first p u).Valid E U.k.G.toScalars x z p r
  /-- On models by neutral bundles, with integral actions and gates, the
  output action also comes from integral arrows (already over `T`). -/
  integral (B : ℚ → S.A.Bundle) (neutral : ∀ d, (B d).Neutral)
    {p} {v : GVoice (fun d => (B d).fiber)}
    (hv : v.Valid E S.k.G.toScalars x p)
    (op : ∀ d ∈ p, ∀ d' ∈ p, ∀ s ∈ marks E (x.w (d'-d)),
      ∃ f : B d ⟶ᵦ B d', f.fiber = v.op d d' s)
    (gate : ∀ A, ∀ d ∈ p, ∃ f : B d ⟶ᵦ B d, f.fiber = v.gate A d) :
    ∀ d ∈ p, ∀ d' ∈ p, ∀ s ∈ marks E (x.w (d'-d)),
      ∃ f : V.map.bundle (B d) ⟶ᵦ V.map.bundle (B d'),
        V.inc.F.G.map f.fiber = (m.run p v).op d d' s

end Visit
end OAI.NumberTheory.BSD.Spin
