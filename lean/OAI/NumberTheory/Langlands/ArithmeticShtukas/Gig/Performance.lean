module
public import OAI.NumberTheory.Langlands.Staging
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Gig.Seat
public import OAI.NumberTheory.Langlands.LatticeModifications.Couture.Hallway.Nexus
public import OAI.NumberTheory.Langlands.LatticeModifications.Place.Actual.Plate
public import OAI.NumberTheory.Langlands.LatticeModifications.Rush.Film.Finale
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Tune
public import OAI.NumberTheory.Langlands.UFrame.Branch.Far
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Gig.Embark

/-!
# Horizontal entry to an era width episode

Actually arrive at an episode through a motion route serving the ingress
side of the KH charge story. On a width frame we ask for a film finale at
the mission scale, and for admission of the era stage motion even for
positive-sticker year-wind emission (hence `Done`).
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Gig
open ArithmeticIntersections Arith LatticeModifications Supply Theme Emission Couture

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
  [HaveSun] [GenericKit.{0}] [Wires.ExtensionKit.{0, 0}]
  {I : Type} {U : UFrame I}
  [VelocityKit.{0}]
  {W : Palace S} {X : WireSys W.bg.N} {J : Type} {V : UFrame J}
  {p : Nat.Primes} {l : S.Scope p} {y : ℕ → S.QuakeShape}
open Rush Filter

variable (W)
/-- Film syntax reducing to the actual plate's. -/
def flick (e : (W.B.prime p).Eval) (l : S.Scope p) :
    Film l W.bg.N.op ((W.act p e).script S) where
  year w := W.hall.year (W.poster p e w)
  ask := (W.act p e).ask

abbrev dials (e : (W.B.prime p).Eval) (l : S.Scope p) : (flick W e l).Dials :=
  fun w => W.hall.buttons (W.poster p e w)

namespace Seat
variable {W} [Reamp.{0}] [Serre.Available.{0}]

abbrev showtime (P : Seat W X U) (e : (W.B.prime p).Eval)
    (b : U.Branch V) (w : J → ℝ) (k : Route I J X (W.o p e).sys) :=
  W.hall.shift P.dress (staged b) (W.poster p e ∘ w ∘ Sigma.fst)
    (fun i j => k i j.1)

/-- Gate requirement *in addition* to weather at the booked dial.
Here the frame already includes the width extension. -/
structure Performance (P : Seat W X U) (e : (W.B.prime p).Eval)
    (b : U.Branch V) (T : J → Terrain l y) (w : J → ℝ)
    (k : Route I J X (W.o p e).sys) (q : ℝ) : Prop where
  fitting : Terrain.Fitting V P.f T
  wide : Tendsto w V.f atTop
  done : W.hall.Done P.dress (staged b) (W.poster p e ∘ w ∘ Sigma.fst)
    (fun i j => k i j.1)
  finale : (flick W e l).Finale ⊤ ⊤ P.buttons (dials W e l)
    (fun _ => S.clock.totalDim) P.A P.f T w (P.showtime e b w k) (slotScale q)

/-- Reprise for any farther width. -/
def Encore (P : Seat W X U) (e : (W.B.prime p).Eval)
    (b : U.Branch V) (T : J → Terrain l y)
    (k : Route I J X (W.o p e).sys) (q : ℝ) : Prop :=
  ∀ {L : Type} {Z : UFrame L} (c : V.Branch Z) {w : L → ℝ}, c.Far w →
    P.Performance e (b.trans c) (T ∘ c.base) w (fun i j => k i (c.base j)) q

lemma Encore.extend {P : Seat W X U} {e : (W.B.prime p).Eval}
    {b : U.Branch V} {T : J → Terrain l y}
    {k : Route I J X (W.o p e).sys} {q : ℝ} (h : P.Encore e b T k q)
    {L : Type} {Z : UFrame L} (c : V.Branch Z) :
    P.Encore e (b.trans c) (T ∘ c.base) (fun i j => k i (c.base j)) q :=
  fun d _ s => h (c.trans d) (s.pre c)

variable {P : Seat W X U} {e : (W.B.prime p).Eval}
  {b : U.Branch V} {T : J → Terrain l y} {w : J → ℝ}
  {k : Route I J X (W.o p e).sys} {q : ℝ}

abbrev Ticket (P : Seat W X U) (e : (W.B.prime p).Eval)
    (b : U.Branch V) (T : J → Terrain l y) (w : J → ℝ)
    (k : Route I J X (W.o p e).sys) :=
  Embark (P.showtime e b w k) ((flick W e l).finalPatch T) P.deck P.m

omit [VelocityKit] [Serre.Available] in
lemma Seated.over (s : P.Seated) : (⊤ : TempoBand U).Over P.deck P.f := by
  exact ⟨s.under,fun _ c => s.under.valid.tempo _ c⟩

lemma Performance.ticket [CableKit]
    (h : P.Performance e b T w k q) (s : P.Seated) : ∃ n, P.Ticket e b T w k n :=
  embark h.finale.ignited h.finale.lets s.over s.ok

lemma Performance.air
    (h : P.Performance e b T w k q) (s : P.Seated)
    {n} (a : P.Ticket e b T w k n)
    {f : Face} (ne : f.Nonempty) (c : P.deck.Covers f) :
    (P.showtime e b w k).Air P.buttons ((dials W e l).finalButtons w)
      (fun _ => S.clock.totalDim) f P.m n (slotScale q f) :=
  Embark.air a h.finale.ignited h.finale.lets (fun _ => h.finale.rolls)
    h.finale.sunrise h.finale.active.sunrise s.over s.ok ne c

end Seat
end OAI.NumberTheory.Langlands.ArithmeticShtukas.Gig
