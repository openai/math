module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Laureate.Enamel
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Laureate.Vat.Voice
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Laureate.Throw
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Laureate.Throw.Serve
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Laureate.Lullaby
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Laureate.Reed.Whistle
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Laureate.Offer.Reveal
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Laureate.Bright.Stock

/-!
# Lifting an incoming wire carrier
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Laureate

open _root_.CategoryTheory DG

open LatticeModifications Supply Galley Hall

variable {K : Ac.{0}} [Tensor K] {S : Store.{0}} {I J : Type} {U : UFrame I} {V : UFrame J}
  [Serre.Available.{0}] {x : Brine K S U} {y : Brine K S V} {z : Galley.Bow x} {w : Galley.Bow y}
  {F : Face} {L : Layout S}
variable {r : Derby z w F L}
variable {g : SSP.Gate x.W y.W} {base : J → I} {core : S.Region} {Λ : Type}
  (p : SSP.Prize Λ g base core)
variable [Db.Law]

open DG.Brand Press
open scoped Ac

open Vat
variable {p} {c : Cup r} {κ : Chords p r} {v : Enamel p c}
  {t : Throw (rainbow p) Unit r.a.cell}
  {f : Leg (guild p).toPier r.pier}


abbrev Sings (t : Throw (rainbow p) Unit r.a.cell) (f : Leg (guild p).toPier r.pier)
    (κ : Chords p r) :=
  t.Lands (ear p) f κ

namespace Sings

variable (h : Sings t f κ) (n : v.Gleams κ)
include h n

lemma bright :
    Bright c.priceC (fun X => c.j.ob (f.a.ob (x.Ws.wearing X))) :=
  ((n.bright (t.dest ())).reindex (t.aim ())).iso (fun X =>
    ((h.fits () X).push c.j).iso.symm)

lemma lift (l : f.Fits) :
    ∃ w : Lift (guild p) c.venue, (w.withLeg f).Fits := by
  obtain ⟨u,o,_⟩ := h.serve n.nods
  have pin (i) : Speed c.priceC c.priceP 1 (c.u i) :=
    Speed.one.mpr fun _ => n.clear.pin _ _
  have flute : Flute (voice p) := (reed p).flute
  exact flute.win (nods p) pin n.clear.fits l o
    ((Fits.refl _).adjust rfl ((c.d.comp f.o).comp_eta).symm) (h.bright n)


variable {q : Lift (guild p) c.venue}

omit h n in
def beat (t : Throw (rainbow p) Unit r.a.cell) (q : Lift (guild p) c.venue) (X : x.Spool) :
    Brand c.C.Obj :=
  push q.c (added p (x.t X)) * (vertex (x.Ws.wearing X) q.blue)⁻¹ *
    push c.j (t.hop () X)

lemma reveals (l : (q.withLeg f).Fits) {X Y} (g : (rainbow p).arr X Y) :
    Across (beat t q X) (beat t q Y)
      (q.c.h.map (printWire (rainbow p) g)) (v.act (t.dest ()) (t.send () g)) := by
  obtain ⟨u,o,d⟩ := h.serve n.nods
  have pin : Speed c.priceC c.priceP 1 (c.u 1) := Speed.one.mpr fun _ => n.clear.pin _ _
  have e := (o.reveal (nods p) n.clear.fits l pin (fun _ => h.bright n)).across () g
  rw [map_inv,map_inv] at e
  exact (((sings p g).push q.c).trans e).trans (d () g)

end Sings

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Laureate
