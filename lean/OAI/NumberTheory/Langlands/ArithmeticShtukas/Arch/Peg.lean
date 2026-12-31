module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Arch.Warm
public import OAI.NumberTheory.Langlands.LatticeModifications.Emission.DepotKeys

public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Arch

open DG LatticeModifications Emission PIT Supply Filter
open scoped Ac
/-! Warm unit pegs on air, inclusion and sample. -/

@[expose] section

open _root_.CategoryTheory
variable {K : Ac.{0}} [Tensor K] [Serre.Available.{0}]
variable {I J : Type} {S : Theme I} {T : Theme J} {U : UFrame I} {V : UFrame J}
variable {x : Years K S} {y : Years K T} {b : U.Branch V} {k : Shift x b y}
variable {L : Type} {D : UFrame L} {H : L → Type} {Z : ∀ i, UFrame (H i)}

set_option backward.isDefEq.respectTransparency.types false in
structure AirPeg (k : Shift x b y) (c : Seal.Mode) (F : Face) (m : S.Records) (n : T.Records) where
  admits : (k.projector F m n).Admits
  carry : (admits.signal F.plainHead.eff).Carry
    (((x.screen U F m).key c).post (((bareDepot K c).emit k F m n).h)) ((y.screen V F n).key c)

def AirPeg.iso {c F m n} (p : AirPeg k c F m n) :
    ((bareDepot K c).emit k F m n).h.obj (W x U c F m) ≅ W y V c F n :=
  p.carry.iso (point x U F m)

structure InclPeg (x : Years K S) (U : UFrame I) (c : Seal.Mode) (F : Face) (m n : S.Records) where
  incl : (x.stage U).Includes F m F n
  shape :
    ((x.scene U F m).gen c).post (((bareDepot K c).fleet U x).incl F m n).h ≅
      ((x.scene U F n).gen c).pre (incl.seeds F.plainHead.eff)

def InclPeg.iso {c F m n} (p : InclPeg x U c F m n) :
    (((bareDepot K c).fleet U x).incl F m n).h.obj (W x U c F m) ≅ W x U c F n :=
  Graph.Rep.isoAt p.shape (vertex x U F m)

structure SamplePeg (x : Years K S) (π : (D.bind Z).Reindex U)
    (c : Seal.Mode) (F : Face) (m : S.Records) where
  pre : ((x.clips π F m).grove.seeds F.plainHead.eff).Rep
    (x.repeatBook π F m c).bup.pre.Obj
  rows (i) : pre.post ((x.repeatBook π F m c).bup.eval i).h ≅
    ((x.clips π F m).lift F.plainHead.eff i).fill (x.clipRows π F m c i)
  out : pre.post (x.repeatBook π F m c).bup.q.h ≅
    (((x.scene U F m).gen c).pre ((x.clips π F m).forget F.plainHead.eff)).post
      ((bareDepot K c).scan x π F m).h

abbrev clip (x : Years K S) (π : (D.bind Z).Reindex U) (F : Face) (m : S.Records) :
    ((x.clips π F m).grove.seeds F.plainHead.eff).Obj :=
  (⟨(x.lot U F m).grain (one I K),warm (x.lot U F m), fun _ => 0,
    .of_forall fun i => warm ((x.pull (π.piece i)).lot (Z i) F (m.pull (π.piece i)))⟩,0)

namespace SamplePeg
variable {π : (D.bind Z).Reindex U} {c F m} (p : SamplePeg x π c F m)

abbrev seat := p.pre.obj (clip x π F m)

def rowIso (i : L) :
    ((x.repeatBook π F m c).bup.eval i).h.obj p.seat ≅
      W (x.pull (π.piece i)) (Z i) c F (m.pull (π.piece i)) :=
  Graph.Rep.isoAt (p.rows i) (clip x π F m) ≪≫
    ((x.clips π F m).lift F.plainHead.eff i).iso _ (clip x π F m)
      (warm ((x.pull (π.piece i)).lot (Z i) F (m.pull (π.piece i))))

def iso :
    ((bareDepot K c).scan x π F m).h.obj (W x U c F m) ≅
      (x.repeatBook π F m c).bup.q.h.obj p.seat :=
  Graph.Rep.isoAt p.out.symm (clip x π F m)

end SamplePeg
end
end OAI.NumberTheory.Langlands.ArithmeticShtukas.Arch
