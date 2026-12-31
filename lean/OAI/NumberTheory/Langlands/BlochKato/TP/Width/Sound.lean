module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Concerto.Tactus.Service
public import OAI.NumberTheory.Langlands.BlochKato.TP.Width.Strike
public import OAI.NumberTheory.Langlands.BlochKato.TP.Width.Answer
public import OAI.NumberTheory.Langlands.BlochKato.TP.Width.Duet
public import OAI.NumberTheory.Langlands.BlochKato.TP.Gait.Desk.Performs

/-!
# Fork test

Here we do the digit calculation for spectator splitting. Work at a
single zoom with common battery across all desks. For each bare-bounded
score and fork and swift schedule, each reading by `strike` is
low enough to use the digit compatibility for spectator increases.
Thus at each active axis, and all swift schedules, the digits of the
pushed score (same fork) are just pushforwards of the original digits.
This is also compatible with adding two
pushed scores. Therefore at this zoom we may apply the answer
transport lemmas (`Answer.push`, `Answer.split`) on actual digits.
The outcome is transport for the whole fork test (`Audible`):
does every fork's digit array read an auxiliary solution?
That is: for raising at a spectator by a step we can transport
passing the fork test forward to the push; for complementary steps
we can transport from the sum of the pushes back to the respective
source scores (all this on bare-bounded source scores supported
on the active axes). See `Session.raise` and `Session.split`.

Combining with the Cascade criterion at all epochs gives the bounded-score
criterion, under hypotheses made explicit in `duet`.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Width
open Gait Studio
open Scale Concerto Amp
open scoped NNReal

section

variable {epochIndex : Unit} [epoch : Epoch epochIndex]
variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Stabilizers K]
  [MeasurableSpace K] [BorelSpace K] [SecondCountableTopology K] [HasContact K]
  {D : Cadre K} {dye : D.Pigment} (B : Braid D dye) (T : TanShift D.E)
  {S : Finset (Place ℚ)} {J : Type} [Fintype J] (r : Echo.Radar K J)
  (U : Zoom T.target) {W : D.Swivel dye} {R : Rates K} {ℓ : LieQuotient K}
  {I : Batch} (bat : Battery (W.aura (T.zoom U)) R ℓ S I)
  {p : ℕ} [Fact p.Prime] (rot : Rotor K p J)

section
variable (W R I)

/-- Digit array of the fork readings. -/
def marks (d : Desk K) (m : Fork U I) (y : (d.concerto B T r).Score) (x k) :=
  d.emit B T U W R I x k (strike (d.concerto B T r) m y x k)
end

/-- Fork test at this battery. -/
def Audible (d : Desk K) (A : Finset ℕ) (y : (d.concerto B T r).Score) : Prop :=
  ∀ m, Answer d (bat.fleet.roll rot) A (marks B T r U W R I d m y)

/-- Auxiliary inputs, simultaneously for all desks here. -/
structure Session : Prop where
  adj : ∀ d : Desk K, d.Plays D S → d.Adjusts (bat.fleet.roll rot)
  perf {d : Desk K} : d.Plays D S → d.Performs B T U bat rot

namespace Session

variable {B T r U bat rot}
  (h : Session B T U bat rot)
  {A : Finset ℕ} {z : ℕ} {d d' e : Desk K}

local notation "C " d:arg => Desk.concerto d B T r
local notation "M" => marks B T r U W R I

variable {y : (d.concerto B T r).Score} {y' : (d'.concerto B T r).Score} {a a' : ℝ≥0}

section
variable (m : Fork U I) {x : ℕ} {k : ℕ → ℕ}

private theorem strike_push :
    strike (C e) m (push B T r d e y) x k =
      d.rackTo B T U I J e x k (strike (C d) m y x k) :=
  strike_map (C d) m (C e)
    (fun i => LinearMap.piMap fun _ : J => B.rise T (d.page x i) (e.page x i))
    (fun _ => rfl) k

include h

private theorem off (hd : d.Plays D S) (hz : y x = 0) (hk : swift k) :
    M d m y x k = 0 := by
  rw [marks, strike_zero (C d) m hz]
  exact (h.perf hd).zero x hk

private theorem pushed (s : Step D S A z d e) (bound : y ∈ (bare B T r d).ball a)
    (hx : x ∈ A) (hk : swift k) :
    (C e).Low room (strike (C e) m (push B T r d e y) x k) ∧
    M e m (push B T r d e y) x k = voiceUp ((s.shared hx).bill I k) (M d m y x k) := by
  have low := strike_low (C d) m (bound x) hk
  unfold marks
  rw [strike_push]
  exact ⟨(h.perf s.src).rackTo_ice (s.shared hx) hk room_pos low,
    (h.perf s.src).to_emit (s.shared hx) hk low⟩

private theorem add (hd : d.Plays D S) {t : (C d).Score} (hk : swift k)
    (hy : (C d).Low room (strike (C d) m y x k)) (ht : (C d).Low room (strike (C d) m t x k)) :
    M d m (y + t) x k = M d m y x k + M d m t x k := by
  unfold marks
  rw [strike_add]
  exact (h.perf hd).add hk hy ht

end

include h

theorem raise (s : Step D S A z d e) (bound : y ∈ (bare B T r d).ball a)
    (off : ∀ x ∉ A, y x = 0)
    (src : Audible B T r U bat rot d A y) :
    Audible B T r U bat rot e A (push B T r d e y) := fun m =>
  Answer.push h.adj s (src m)
    (fun _ hx _ hk => (h.pushed m s bound hx hk).2)
    (fun x hx _ hk => h.off m s.dst (push_off (off x hx)) hk)

theorem split (s : Tripod D S A z d d' e)
    (bound : y ∈ (bare B T r d).ball a)
    (bound' : y' ∈ (bare B T r d').ball a')
    (off : ∀ x ∉ A, y x = 0)
    (dst : Audible B T r U bat rot e A (push B T r d e y + push B T r d' e y')) :
    Audible B T r U bat rot d A y := by
  intro m
  refine Answer.split (u' := M d' m y') h.adj s (dst m) (fun x hx k hk => ?_)
    (fun x hx _ hk => h.off m s.left.src (off x hx) hk)
  have l := h.pushed m s.left bound hx hk
  have r' := h.pushed m s.right bound' hx hk
  exact (h.add m s.left.dst hk l.1 r'.1).trans (congrArg₂ (· + ·) l.2 r'.2)

end Session

end

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Stabilizers K]
  [MeasurableSpace K] [BorelSpace K] [SecondCountableTopology K] [HasContact K]
  {D : Cadre K} {dye : D.Pigment} {B : Braid D dye} {T : TanShift D.E}
  {S : Finset (Place ℚ)} {J : Type} [Fintype J] {r : Echo.Radar K J}
  (W : D.Swivel dye) (R : Rates K) (ℓ : LieQuotient K)
  {p : ℕ} [Fact p.Prime] (rot : Rotor K p J)

local notation "BatteryOn " U:arg => Battery (W.aura (T.zoom U)) R ℓ S theater

/-- Bounded-score criterion from Cascade service and session supplies:
at each epoch we have a joint choice of zoom, battery, and flowing cascades
for all relevant desks, identifying the fork tests and supporting the
digit compatibility and auxiliary solution transport. -/
theorem duet (svc : ∀ d : Desk K, d.Plays D S → (d.tactus B T r).Service)
    (supply : ∀ {t} [Epoch t], ∃ (U : Zoom T.target) (bat : BatteryOn U),
      Session B T U bat rot ∧ ∀ d : Desk K, d.Plays D S →
        ∃ F : Cascade (d.concerto B T r) U seats, F.Flowing (d.tactus B T r) ∧
          ∀ A y, F.Takes A 0.06 y ↔ Audible B T r U bat rot d A y) :
    Duet B T S r := by
  have pos : (0 : ℝ) < 0.06 := by norm_num
  -- Transport between full balls follows from transport on the fork test.
  have viaTest {d e : Desk K} (hd : d.Plays D S) (he : e.Plays D S) {A y z a b}
      (hy : y ∈ full B T r d A a) (hz : z ∈ (bare B T r e).ball b)
      (step : ∀ {t} [Epoch t] (U : Zoom T.target) (bat : BatteryOn U),
        Session B T U bat rot →
        Audible B T r U bat rot d A y → Audible B T r U bat rot e A z) :
      z ∈ full B T r e A b := by
    refine (svc _ he).oracle pos z hz ?_
    intro t _
    obtain ⟨U, bat, ses, good⟩ := supply (t := t)
    obtain ⟨F, f, hf⟩ := good d hd
    obtain ⟨G, g, hg⟩ := good e he
    refine ⟨U, G, g, (hg A z).mpr (step U bat ses ((hf A y).mp ?_))⟩
    exact ((svc _ hd).forward f).takes small_seats pos hy
  constructor
  · intro _ _ _ _ s _ _ _ hy hz
    exact viaTest s.src s.dst hy hz fun _ _ ses =>
      ses.raise s (bare_of_full hy) hy.2.1
  · intro _ _ _ _ _ s _ _ _ _ _ hz hz' off hy
    exact viaTest s.left.dst s.left.src hy hz fun _ _ ses =>
      ses.split s hz hz' off

end OAI.NumberTheory.Langlands.BlochKato.TP.Width
