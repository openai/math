module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Windrose.Register
import OAI.NumberTheory.Langlands.ArithmeticShtukas.RUp.Relax

/-!
# Regional purchase profiles

We can ask for an x,y era purchase at any profile on this lot.
Later the era broker takes a price (`pr`) and vouches for badges.
This is just the input to that broker.

* Any profile makes compatible clearance passes.
* Thus can use clearance resonance, possibly only high.
* In particular, one-lot Sensor calls can name their host profile,
  while redemption at a mixer can buy a red-qualified profile.
* After purchase, brackets use stepped shutters for moving independently
  of purchases.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Windrose

open LatticeModifications Aero Regional Supply Emission

variable {F : Type} [Field F] [NumberField F]
    {g : Config F} {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Evaluators K]
    {L : Ac.{0}} [Tensor L]
    {q p : Pole g K} {b : Spark g} {a : Pilot q p} {w : Coord g}

/-- Authority to buy a paired era purchase. -/
structure Profile (R : RGov g K L) where
  extra : List (Visit g K)
  i : R.Pad mainU
  pass : Pass g K MainIdx

namespace Profile

variable {R : RGov g K L} (P : Profile R)

structure Ready (pr : Regional.Price g K) (b : Spark g) (a : Pilot q p) (w : Coord g) : Prop where
  land : lot b a w
  region : On a.v P.extra w
  apt : R.RApt (Windrose.region a.v P.extra) (w.xy.ramp MainIdx) P.i
  tempo : P.i.tempo = mainTempo
  primary : P.pass.Primary
  hot : P.pass.Hot pr mainU (Windrose.region a.v P.extra)
    (w.xy.ramp MainIdx) land.sign (pigment a.v w)
  split : g.SplitAt P.pass.v.d

variable {P} {pr : Regional.Price g K}

lemma Ready.mast (h : P.Ready pr b a w) {f} (up : RUp R f) :
    Mast R a.v w P.i :=
  ⟨up.retreat h.region h.apt .plain,h.tempo⟩

lemma Ready.license [Serre.Available.{0}] [Theme.GrowLaw] (h : P.Ready pr b a w)
    {f} (up : RUp R f) {D : Depot L} (c : R.Crosswind D f a.v) :
    ∃ jx jy, License R b a w P.i jx jy :=
  Windrose.license c h.land (h.mast up)

def clear (v : Vista g K) (t : Fare g) (e : List (Visit g K)) (i : R.Pad mainU) : Profile R :=
  ⟨e,i,t.pass v⟩

variable {t : Fare g} (v : a.Valid b) (f : t.OK a.v pr w)
include v f

lemma Ready.clears (h : P.Ready pr b a w) : (clear a.v t P.extra P.i).Ready pr b a w :=
  ⟨h.land,h.region,h.apt,h.tempo,t.primary _,f.hot h.land h.region,v.vista.split⟩

lemma clears_plain (l : lot b a w) {i} (s : Mast R a.v w i) :
    (clear a.v t [] i).Ready pr b a w :=
  ⟨l,lot.on l v,s.1,s.2,t.primary _,f.hot l (lot.on l v),v.vista.split⟩

end Profile

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Windrose
