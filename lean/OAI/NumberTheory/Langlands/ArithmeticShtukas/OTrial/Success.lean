module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Race
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Exposure
public import OAI.NumberTheory.Langlands.LatticeModifications.AssayRun.Runs

/-!
# Direct lag probes

Through one excursion to a donor, starting with its pre-offsets
and a color schedule. The probes for reading
rank cuts by ordinary assays.

Lags escape after each speed index; after specialization the verdict
will be sought on every represented cut (`Mission.Run.Takes`).
The specialization itself (`exactCut`) is always such a cut.

-/

@[expose] public section
noncomputable section

open OAI.NumberTheory.Langlands.ArithmeticIntersections

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.OTrial

open LatticeModifications Supply
open Filter _root_.Topology

variable {F : Type} [Field F] [NumberField F] {g : Config F}
    [Arith.HaveSun] [GenericKit.{0}] [Wires.ExtensionKit.{0, 0}]
    {s : Stage g.d.N} {I : Type}

/-- Lag choices inside each trial index. -/
structure Sweep (I A : Type) where
  J : Type
  frame : I → UFrame J
  turns : I → J → A → ℤ

def Sweep.Escapes {A} (k : Sweep I A) (u : UFrame I) : Prop :=
  ∀ᶠ i in u.f, Lags.Escapes (k.frame i) (k.turns i)

omit [Arith.HaveSun] [GenericKit] [Wires.ExtensionKit] in
theorem Sweep.available (I A : Type) [Finite A] :
    ∃ k : Sweep I A, ∀ u, k.Escapes u :=
  let L : Lags A := Classical.ofNonempty
  ⟨⟨_, fun _ => L.u, fun _ => id⟩, fun _ => .of_forall fun _ => L.escapes⟩

variable (W : Pallas g) (S : Finset Nat.Primes)
    (τ : Hall.Fold W.T s.Axis)
    (x : _root_.OAI.NumberTheory.Langlands.LatticeModifications.Ramp g.clock I)
    (e : Excursion g W.T.K s I) (hd : e.d.p ∉ g.S₀) (k : Sweep I s.Packet)

/-- Direct probes. -/
def direct :
    Mission.Run (fun _ : I => W.gsys S s) (W.o e.d hd)
      (W.scope e.d hd) (fun _ => g.slot (W.scope e.d hd)) :=
  fun i => Hall.race W S s τ e.d hd (e.pre i) (k.frame i) (k.turns i)
    (fun _ => (e.hues x).colors i)

variable {w : I → Sigils}

abbrev exactCut (cut : ∀ i, W.bg.Cuts g.setup (W.gsys S s) (w i)) :
    (direct W S τ x e hd k).Actual w :=
  fun j => (W.pspec S s τ e.d hd (e.roll j.1 (k.turns j.1 j.2))).sp (cut j.1)


lemma takes_iff (u : UFrame I) (cut : ∀ i, W.bg.Cuts g.setup (W.gsys S s) (w i)) (cut') :
    (direct W S τ x e hd k).Takes u cut cut' ↔
      ∀ᶠ i in u.f,
        Tendsto (fun j => dist (exactCut W S τ x e hd k cut ⟨i,j⟩) (cut' ⟨i,j⟩))
          (k.frame i).f (𝓝 0) :=
  Iff.rfl

lemma takes_exact (u : UFrame I) (cut : ∀ i, W.bg.Cuts g.setup (W.gsys S s) (w i)) :
    (direct W S τ x e hd k).Takes u cut (exactCut W S τ x e hd k cut) := by
  rw [takes_iff]
  exact .of_forall fun i => by simpa only [dist_self] using tendsto_const_nhds

end OAI.NumberTheory.Langlands.ArithmeticShtukas.OTrial

/-!
## Ordinary assays at rank through direct probes
-/

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.OTrial

open LatticeModifications Supply AssayRun
open Filter _root_.Topology

variable {F : Type} [Field F] [NumberField F] {g : Config F}
    [Arith.HaveSun] [GenericKit.{0}] [Wires.ExtensionKit.{0, 0}]
    {s : Stage g.d.N} {I : Type}

variable [VelocityKit.{0}]

/-- Authenticity assertion on a fixed microscope.
Verdicts on **all** single-slot words.
See `LagRun` and `LagVerdict`.
-/
structure Success (W : Pallas g) (S : Finset Nat.Primes) (hS : g.S₀ ⊆ S)
    (τ : Hall.Fold W.T s.Axis)
    (x : _root_.OAI.NumberTheory.Langlands.LatticeModifications.Ramp g.clock I)
    (p : I → (W.bg.script g.setup (W.gsys S s)).Plan)
    (L : Loupe I) : Prop where
  calibrated : L.Calibrated x.shape
  run {e : Excursion g W.T.K s I} (eligible : e.Eligible S L.frame x)
      (k : Sweep I s.Packet) (escape : k.Escapes L.frame) :
    ∃ t, LagRun L x.shape (direct W S τ x e
      (fun h => eligible.ok.prime (hS h)) k) t p

end OAI.NumberTheory.Langlands.ArithmeticShtukas.OTrial
