module

public import OAI.NumberTheory.BSD.Cat.LinkCut
public import OAI.NumberTheory.BSD.Cat.Ultra.Link
public import OAI.NumberTheory.BSD.C09.Chart.Prod

/-! Transport of swap and reassociation. -/

public section

namespace OAI.NumberTheory.ShaFiniteness.Stage
open Obj

namespace AddFun.Link
variable {C D : Stage} {F : AddFun C D}
variable {X Y Z : C.Obj} {x y z : D.Obj}
variable (l : F.Link X x) (m : F.Link Y y) (n : F.Link Z z)

@[xfer] lemma rel_prodComm :
    (l.prod m).relIso (m.prod l) (prodComm X Y) (prodComm x y) :=
  (l.rel_snd m).prod (l.rel_fst m)

@[xfer] lemma rel_prodAssoc :
    ((l.prod m).prod n).relIso (l.prod (m.prod n))
      (prodAssoc X Y Z) (prodAssoc x y z) :=
  ((l.rel_fst m).comp ((l.prod m).rel_fst n)).prod
    (((l.rel_snd m).comp ((l.prod m).rel_fst n)).prod ((l.prod m).rel_snd n))

end AddFun.Link

namespace Transport.Link
variable {ι : Type*} {C : ι → Stage} {D : Stage} {F : Transport C D}
variable {X Y Z : ∀ i, (C i).Obj} {x y z : D.Obj}
variable (l : F.Link X x) (m : F.Link Y y) (n : F.Link Z z)

@[xfer] lemma rel_prodComm :
    (l.prod m).relIso (m.prod l) (fun i => prodComm (X i) (Y i)) (prodComm x y) :=
  (l.rel_snd m).prod (l.rel_fst m)

@[xfer] lemma rel_prodAssoc :
    ((l.prod m).prod n).relIso (l.prod (m.prod n))
      (fun i => prodAssoc (X i) (Y i) (Z i)) (prodAssoc x y z) :=
  ((l.rel_fst m).comp ((l.prod m).rel_fst n)).prod
    (((l.rel_snd m).comp ((l.prod m).rel_fst n)).prod ((l.prod m).rel_snd n))

end Transport.Link
end OAI.NumberTheory.ShaFiniteness.Stage
