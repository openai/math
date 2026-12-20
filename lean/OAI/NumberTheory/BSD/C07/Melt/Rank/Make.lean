module

public import OAI.NumberTheory.BSD.C07.Melt.Rank.Rig
public import OAI.NumberTheory.BSD.C07.Melt.Event
public import OAI.NumberTheory.BSD.C07.Pair.Plus.Key
public import OAI.NumberTheory.BSD.C07.Horiz.Diag
public import OAI.NumberTheory.BSD.C12.Test.Core
public import OAI.NumberTheory.BSD.Cat.Neutral.Basic

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxSynthPendingDepth 2

open OAI.NumberTheory.RankCircuits.EC (Geo)

namespace OAI.NumberTheory.BSD.C07.Rank

open ShaFiniteness Stage AC
open Trial

variable (S : ArithSys) (E : Geo) (P : Probes E S.A.N) (r : Rig) (d : Dial)

abbrev steam : S.A.Bundle :=
  horizObj S.coord (fun _ : Unit => d.hotCQ)

abbrev spice (q : Fin 4) : S.A.Bundle :=
  S.A.nb ((P.one (r.test q)).eval r.shaft)

abbrev aroma (q : Fin 4) : S.A.Bundle :=
  S.A.nb ((P.one (r.test q)).eval r.highP)

def yLabel (t : MarkVal) : (geoMarkAlg E .E).Lbl Unit :=
  keyOut E .E r.y (d.hotAQ - d.aq) t

def zMap (t : MarkVal) : d.water S ⟶ᵦ steam S d :=
  Bundle.Hom.tensor (fun _ => Horiz.Zop S.coord E r.z _ _ t)

def pMap (q : Fin 4) (t : MarkVal) : spice S E P r q ⟶ᵦ aroma S E P r q :=
  S.A.nbMap ((P.one (r.test q)).act _ _ t)

@[implicit_reducible]
def make : Recipe S E d where
  v k := spice S E P r k.1
  flask k := steam S d ⊗ᵦ aroma S E P r k.1
  card k α β := (r.paper d E k.2 α β).map fun s =>
    (yLabel E r d s.y, zMap S E r d s.z ⊗ₕᵦ pMap S E P r k.1 s.p)

end OAI.NumberTheory.BSD.C07.Rank

namespace OAI.NumberTheory.BSD.C07.Trial

/-- A recipe for each trial tag at the requested dial. We will see it
is valid, ranked, and paired with the other tags. -/
def recipe (S : ArithSys) (E : Geo) (P : Probes E S.A.N)
    (i : Option Index) (d : Dial) : Recipe S E d :=
  Rank.make S E P (rig i) d

/-- Fuel for the permanent trials. -/
abbrev fuel (S : ArithSys) (E : Geo) (P : Probes E S.A.N)
    (i : Index) : S.A.Bundle :=
  (recipe S E P (some i) i.1.1).fuel

end OAI.NumberTheory.BSD.C07.Trial
