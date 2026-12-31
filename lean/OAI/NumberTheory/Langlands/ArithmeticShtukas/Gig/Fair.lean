module
public import OAI.NumberTheory.Langlands.LatticeModifications.Stereo.Career
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Gig.Breeze
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Gig.Signal

/-!
# Year-gauge fair weather

Era weather entitlement on a signal: trajectory plays along a breeze;
root gauge aligns with all limiting colors. Calm if fair over a whole
mission pitch.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Gig
open ArithmeticIntersections Arith LatticeModifications Supply Clearance Latitude Regional WireSys Choreo

variable {F : Type} [Field F] [NumberField F]
  [HaveSun] [GenericKit.{0}] [Wires.ExtensionKit.{0, 0}]
  {g : Config F} {I J : Type} {U : UFrame I} {V : UFrame J}

variable {W : Pallas g} {X : I → WireSys W.bg.N}

namespace Signal
variable (z : Signal W)

abbrev tune (s : Sign) (fc : Col → g.clock.Color) : Tune z.l z.a :=
  ⟨s.pair,s.left,s.right,z.n,z.w s fc,z.D,z.card,z.hi⟩

abbrev dial (s : Sign) (fc : Col → g.clock.Color) (j : ℚ) :=
  (z.tune s fc).dial j

abbrev Primary : Prop := z.hi = (z.card.g : ℝ)

structure Fair (D : Daylight g.setup)
    (d : Deck U) (f : Face) (sched : I → Schedule g.clock)
    (s : Sign) (fc : Col → g.clock.Color)
    (b : U.Branch V) (T : J → z.Track) : Prop
    extends Breeze D (z.tune s fc) d f sched b T z.t (g.clock.vol z.δ) where
  paints : ∀ i ∈ f, z.t.colors i = z.fold fc i

end Signal

abbrev Mood.Calm (z : Mood W X) (D : Daylight g.setup)
    (d : Deck U) (f : Face) (sched : I → Schedule g.clock)
    (s : Sign) (fc : Col → g.clock.Color) : Prop :=
  z.Fair D d f sched s fc (pitch U z.run) z.run.site

variable {D : Daylight g.setup}
  {d : Deck U} {f : Face} {sched : I → Schedule g.clock}
  {s : Sign} {fc : Col → g.clock.Color}

namespace Signal
variable {z : Signal W}
  {b : U.Branch V} {T : J → z.Track}

lemma Fair.trace (h : z.Fair D d f sched s fc b T)
    {L : Type} {Z : UFrame L} {c : U.Branch Z} {g : L → J}
    (e : Traces b c g) : z.Fair D d f sched s fc c (T ∘ g) :=
  ⟨h.toBreeze.trace e,h.paints⟩

lemma Fair.visit {T : I → z.Track} (h : z.Fair D d f sched s fc (.id U) T)
    (e : ∀ i, (X i).Emb z.o.sys) :
    (z.visit U e T).Calm D d f sched s fc :=
  h.trace (radio_pitch U e T)

lemma Fair.drive (h : z.Fair D d f sched s fc b T)
    (p : Fuze X (fun _ : J => z.o.sys)) :
    (z.drive b T p).Calm D d f sched s fc :=
  h.trace (.sigma b)

end Signal

lemma Booking.fair {z : Booking W X U V} (e : z.Live)
    (h : z.Calm D d f sched s fc) :
    z.Fair D d f sched s fc z.b z.T := by
  obtain ⟨_,q,r⟩ := e.frame
  rw [r]
  exact h.trace q

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Gig

/-! # Era chamber venue -/

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Gig
open ArithmeticIntersections Arith LatticeModifications Supply Clearance Latitude Regional WireSys Choreo

variable {F : Type} [Field F] [NumberField F]
  [HaveSun] [GenericKit.{0}] [Wires.ExtensionKit.{0, 0}]
  {g : Config F} {I J : Type} {U : UFrame I} {V : UFrame J}

variable {W : Pallas g} {X : I → WireSys W.bg.N}

def Mood.meeting (z : Mood W X) (s : Sign) (fc : Col → g.clock.Color)
    (j : ℚ) : Stereo.Meeting g.setup X :=
  ⟨z.o,z.l,z.a,z.run,(z.dial s fc j).b⟩

abbrev Signal.bill (z : Signal W) (s : Sign) (fc : Col → g.clock.Color)
    (j : ℚ) :=
  (z.dial s fc j).price z.t

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Gig
