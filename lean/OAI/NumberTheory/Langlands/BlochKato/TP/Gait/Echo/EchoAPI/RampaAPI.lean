module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Gait.Echo.HeardAPI
public import OAI.NumberTheory.Langlands.BlochKato.TP.Gait.Echo.Frequency
public import OAI.NumberTheory.Langlands.BlochKato.TP.Gait.Echo.Discrepancy
public import OAI.NumberTheory.Langlands.BlochKato.TP.Gait.Echo.Resonant
public import OAI.NumberTheory.Langlands.BlochKato.TP.Gait.Echo.Reception
public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Aura.Shines.Glass
public import OAI.NumberTheory.Langlands.BlochKato.TP.MUL.YLease

/-!
# Echo interface: positional resonance is equivalent to reception with a smudge

This is a comparison result in the modified Arch construction, part of P9.
The frequency is a key parameter. We take it polynomially related
to the Zoom index and not much smaller, and can vary it to control
precision margins.

The left side of `EchoAPI.hear` is a cochain criterion after
shift to fog (see `Resonant`). On the right we have
a transferred pulse test (see `Blip` for the single-row predicate).
-/

open OAI.NumberTheory.Langlands.BlochKato

variable {epochIndex : Unit} [epoch : TP.Epoch epochIndex]

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Gait.Echo

open Studio

open Scale MUL

variable [Burst]

structure EchoAPI : Prop where
  heard : HeardAPI
  hear
      {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Stabilizers K]
      [MeasurableSpace K] [BorelSpace K] [SecondCountableTopology K] [HasContact K]
      [ContactMarginal K] [PrimeDistribution K]
      {I : ℕ → Type} {J : Type} [Fintype J]
      {r : Radar K J} {l : LieQuotient K}
      {A : Aura K} (h : A.Shines r.R) {q : QBatch I}
      {M : Fleet (A.dust I).X}
      (rated : Rated r l) (lease : YLease h.toStageLights q l r.S M)
      {T : Track K I} (ok : T.OK r A)
      {d : HZ} (hd : Den d)
      {a : Slip A T.ar} {b : J → Slip A T.br}
      {s : (A.dust I).X.W T.a} {t : J → (A.dust I).X.W T.b}
      (ha : (h.rubbing q ok.aTab).Rep d a s)
      (hb : ∀ j, (h.rubbing q ok.bTab).Rep d (b j) (t j))
      (i : J) :
    Resonant (h.dust_ok q) (ok.juiced.den.mul hd) ok.gPay ok.wPay
      (discrepancy (fun j => M.move (fun z => r.X z i j) T.x T.y T.E (T.fee r.S))
        ok.aPay ok.bPay s t) ↔
    ∃ ε, A.T.Smudge (A.etching T.vr) (Factor T.p * d).intReal ε ∧ Reception r T i a b ε

lemma EchoAPI.span (h : EchoAPI) : SpanAPI := HeardAPI.span h.heard

end OAI.NumberTheory.Langlands.BlochKato.TP.Gait.Echo
