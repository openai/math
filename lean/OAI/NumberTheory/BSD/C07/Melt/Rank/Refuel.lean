module

public import OAI.NumberTheory.BSD.C07.Melt.Rank.Make
public import OAI.NumberTheory.BSD.Central.Arith.Ext
public import OAI.NumberTheory.BSD.Cat.Neutral.Strong
import OAI.NumberTheory.BSD.C03.Strong.BundleOps
import OAI.NumberTheory.BSD.C03.Strong.Tens

/-!
# Transport fuel through extension

Only the fuel bundle (not the whole recipe) needs to be linked.
-/

public section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.BSD.C07.Trial

open ShaFiniteness Stage AC
open RankCircuits.EC (Geo)

variable {S T : ArithSys} {E : Geo} (e : S.Ext T)
variable {P : Probes E S.A.N} {Q : Probes E T.A.N}

def fuelLink (l : P.Link e.F.N Q) (i : Index) :
    e.F.Link (fuel S E P i) (fuel T E Q i) :=
  Map.Link.tens
    (Map.Link.tensor fun _ => e.coord _)
    (Map.Link.pi fun _ => e.F.nbLink ((l _).link _))

end OAI.NumberTheory.BSD.C07.Trial
