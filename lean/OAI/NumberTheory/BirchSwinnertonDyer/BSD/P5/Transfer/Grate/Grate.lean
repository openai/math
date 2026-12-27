module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.OpenPortWave
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Transfer.Braid
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Transfer.AtollLite
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.PrismBand
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Short

/-!
# Lookup between leaf sectors and giant-place scalar bands
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Transfer.Grate

open P4 OpenPort _root_.CategoryTheory CategoryTheory BSD.Bound Depth P3.Vol Log
variable {B : Basin} (D : Atoll B) (a : D.Test)

abbrev stone : Braid B.toContext :=
  ⟨_,B.rock_valid (D.c.bay a)⟩

abbrev bare := (stone D a).bare.pool
abbrev pool (Y : Primary) := ((stone D a).prim Y).pool

lemma short : (stone D a).bare.X.ShortAt D.d.giant :=
  (B.beach_short a).mono (D.le.trans D.d.giant_large.le)

abbrev shot (k l : ℤ) : SectorProj a.face (slab D.d (bare D a) k l) :=
  (stone D a).bare.valid.bandPrism (short D a) k l

abbrev Tracks {A S : Ocean B.R.W} (f : Surf D.d A S) (k l : ℤ) :=
  ∃ g : Ice (slab D.d A k l) (slab D.d S k l), Reads f g

/-- A matrix entry between primary coefficients and the scalar object
that detects scalar cuts. -/
structure Latch (Y : Primary) where
  p : Surf D.d (bare D a) (pool D a Y)
  q : Surf D.d (pool D a Y) (bare D a)
  p_reads (k l) : Tracks D p k l
  q_reads (k l) : Tracks D q k l
  window (k l) (s : Set (ℝ → ℝ)) (_hs : IsSector a.face s) :
    Reads (p ≫ (D.c.pmL Y (huge D.d)).cut a s ≫ q)
      ((frost _).map ((shot D a k l).cut s))

variable {D a} {Y : Primary}

abbrev Latch.buzz (t : Latch D a Y) (s : a.Socket) :
    Surf D.d (bare D a) (bare D a) :=
  t.p ≫ (D.c.clockL Y (huge D.d) s).exp ≫ t.q

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Transfer.Grate
