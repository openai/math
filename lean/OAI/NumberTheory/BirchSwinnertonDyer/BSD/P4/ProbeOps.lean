module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX.Probe
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Sense.SenseTransport

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4

open P2 SharedCat _root_.CategoryTheory CategoryTheory

namespace Sense

open P3

variable {R : Realization} [R.World] {p : Nat.Primes}
variable {I J K : Type} [Finite I] [LinearOrder I] (S : Sense R p I)
variable [Finite J] [LinearOrder J] [Finite K] [LinearOrder K]
variable {B : AxBlock (Refinement.Axis 0) J} {C : AxBlock (Refinement.Axis 0) K}

def growTo (e : I ↪ J) (h : S.B.Sub e B) {x : Wrd I} {y : Wrd J}
    (r : x.reaxis e = y) :
    Txn (Obj.change (S.enlarge h.subset)) (LegTwist.inflateTMap S.ref e)
      (S.X x) ((S.withB B).X y) := by
  subst y
  exact S.grow e h _

variable (e : I ↪ K) (f : J ↪ K) (h : S.B.Sub e C) (k : B.Sub f C)
  (hd : Disjoint S.B.s B.s)

def stackTo {x : Wrd I} {y : Wrd J} {z : Wrd K}
    (r : x.reaxis e * y.reaxis f = z) :
    Stack (S.tensor h k hd).day (LegTwist.joinMap S.ref e f)
      (S.X x) ((S.withB B).X y) ((S.withB C).X z) := by
  subst z
  exact S.stack e f h k hd _ _

end Sense

namespace WX

variable {C : Context} {W V : WX C}

namespace Step
variable (s : W.Step V) (t : V.Probe)
variable {x : W.α → Wrd W.I} {y : V.α → Wrd V.I}

abbrev probePull : (s.probe t).sense.P ⥤ t.sense.P :=
  (s.probe t).sense.enlarge (s.probe_sub t).subset

abbrev probeTxn (e : s.word x = y) :
    Txn (Obj.change (s.probePull t)) (s.probeTM t)
      ((s.probe t).sense.X (x (s.r t.i))) (t.sense.X (y t.i)) :=
  (s.probe t).sense.growTo s.e (s.probe_sub t) (congrFun e t.i)

end Step

namespace Limb.Apart

variable {L M : V.Limb} (h : L.Apart M) (t : V.Probe)
variable {x : V.α → Wrd L.I} {y : V.α → Wrd M.I} {z : V.α → Wrd V.I}

abbrev probeTensor : BiAdd (L.probe t).sense.P (M.probe t).sense.P t.sense.P :=
  (L.probe t).sense.tensor (L.step.probe_sub t) (M.step.probe_sub t) (h.probe_disjoint t)

abbrev probeChart (e : L.joinWord M x y = z) :
    Stack (h.probeTensor t).day (L.probeJoin M t)
      ((L.probe t).sense.X (x t.i)) ((M.probe t).sense.X (y t.i)) (t.sense.X (z t.i)) :=
  (L.probe t).sense.stackTo _ _ (L.step.probe_sub t) (M.step.probe_sub t)
    (h.probe_disjoint t) (congrFun e t.i)

end Limb.Apart

end WX
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4
