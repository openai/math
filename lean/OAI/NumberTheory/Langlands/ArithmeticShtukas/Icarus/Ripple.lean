module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Icarus.Cooper

/-!
# Backsolve a step from any reachable roll
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Icarus

open _root_.Filter LatticeModifications
open scoped Ac

open _root_.CategoryTheory Emission
open PIT Supply Place Display Alps DG

section

variable {ι : Type} {L : _root_.OAI.NumberTheory.Langlands.LatticeModifications.Lab ι}

structure Garden (S : Scene L) : Prop where
  ready : S.Ready
  tested : Tested S

lemma Garden.seated [SealLaw] {S : Scene L} (g : Garden S) : Seated S :=
  g.ready.seated _

end

namespace Atlas
variable [Wires.ExtensionKit.{0,0}] [Serre.Available.{0}] [Brew] [Blend]
variable [GenericKit.{0}]
variable {F : Type} [Field F] [NumberField F] {B : Backdrop} [QLinear B.N]
variable {I J : Type} {U : UFrame I} {V : UFrame J}
variable {x : Atlas F B U V} {k : x.Voyages} {n : x.Fleet} {T : I → Tray}
variable {z : Cache k n T} {f : Face} {c : Cabin} {e : Bool}

abbrev Crossing (x : Atlas F B U V) (f) := ∀ e, x.trip f e

/-- Both sparse crop and Echo peg signal are available (see Reed). -/
structure Resonance (k : x.Voyages) {f} (g : x.Crossing f) : Prop where
  source : Source (S := x.east f) (x.gate f)
  tested : Tested (x.east f)
  prepared : Wick.Prepared x.old f
  tuned (ep) (d) : Garden (x.horn f d ep)
  vibrates (d : Cabin) (ep) :
    ∃ (w : Window k f ep) (b : Wick.Bleach (x.finish ep) f),
      Broadcast (x.gate f) (b.aperture (d.fstBurst V)) w.signal
        (g ep ≫ x.reed f d ep)

namespace Cache

abbrev seeds (z : Cache k n T) (f) (c : Cabin) :=
  (z.grove f c).graph.box (mapKey f)

structure Chamber (z : Cache k n T) (f : Face) (c : Cabin) where
  scene : Scene f.cone
  gate : (z.seeds f c).Map scene.seed

namespace Chamber

variable (s : z.Chamber f c)
abbrev venue := hall s.scene
abbrev gen := tag s.scene s.gate
abbrev offer := (hall (x.east f)).C ⟶ s.venue.C

structure Small : Prop extends Garden s.scene where
  tiny : s.scene.Tiny .direct

end Chamber

namespace Patron
variable [Horizon] (m : z.Patron f)
variable {d : Cabin}

def Plays (s : z.Chamber f c) (p : s.offer) :=
  Broadcast (S := x.east f) (x.gate f) s.gate (m.signal c) p

def Heard (s : z.Chamber f c) :=
  ∃ p, m.Plays s p

structure Ripple (s : z.Chamber f c) (t : z.Chamber f d)
    (g : s.venue.C ⟶ t.venue.C) : Prop where
  unit : UnitPrice g
  across : Nonempty (Transmits (m.signal c) s.gen (m.signal d) t.gen g.h)

abbrev gateEP (b : Wick.Bleach (x.finish e) f) (c) :=
  b.aperture (Cabin.fstBurst c V)

structure Refrain (s : z.Chamber f c)
    (ee : Bool) (g : s.venue.C ⟶ (hall (x.horn f c ee)).C) : Prop where
  unit : UnitPrice g
  across : ∀ (w : Window k f ee) (b : Wick.Bleach (x.finish ee) f),
    Nonempty (Relay (m.signal c) s.gen w.signal (tag _ (gateEP b c)) g.h)

variable {m} {s : z.Chamber f c} {t : z.Chamber f d}

abbrev Heard.response (hs : m.Heard s) :=
  Exists.choose hs

lemma Heard.plays (hs : m.Heard s) : m.Plays s hs.response :=
  Exists.choose_spec hs

variable {g : x.Crossing f} (h : Resonance k g)
include h

variable {p : s.offer} {q : t.offer} {i : s.venue.C ⟶ t.venue.C}

lemma Plays.passport (hp : m.Plays s p) (hs : s.Small) :
    (hall (x.east f)).Passport s.venue (.id _) 1 p :=
  (UnitPrice.iff_passport h.tested hs.tested).mp (Broadcast.shows hp)

variable [SealLaw]

lemma Plays.across (hp : m.Plays s p) (hq : m.Plays t q)
    (ht : t.Small) (hi : m.Ripple s t i) :
    p ≫ i = q :=
  Broadcast.square h.source ((m.pigeon c).full _) hp hq ht.seated hi.unit hi.across.some.relay

lemma Ripple.reflect (hi : m.Ripple s t i)
    (hs : s.Small) (ht : t.Small)
    (hq : m.Heard t) : m.Heard s := by
  have ne : f.cone.tube.Nonempty := by
    obtain ⟨z,hz,_⟩ := hs.tiny Empty Empty.elim one_pos
    exact ⟨z,hz⟩
  exact Broadcast.recover h.source ((m.pigeon c).full _) hq.plays
    hs.seated ht.seated hs.tiny hi.unit hi.across.some ne

lemma Plays.epic (hp : m.Plays s p)
    {j : s.venue.C ⟶ (hall (x.horn f c e)).C} (hj : m.Refrain s e j) :
    p ≫ j = g e ≫ x.reed f c e := by
  obtain ⟨w,b,r⟩ := h.vibrates c e
  exact Broadcast.square h.source ((m.pigeon c).full _) hp r (h.tuned e c).seated
    hj.unit (hj.across w b).some

end Patron
end Cache
end Atlas

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Icarus
