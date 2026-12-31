module

public import OAI.NumberTheory.Langlands.BlochKato.OpticsReplica
public import OAI.NumberTheory.Langlands.BlochKato.Flip
public import OAI.NumberTheory.Langlands.BlochKato.Tone.Copies

/-!
# Eye replication theorem API

Weak convergence is tested against arbitrary L¹ weights. This includes
temperature probes varying over the phase space, with bounded thermal
norm on the replica. If a phase extraction agrees on a pair of distances
almost everywhere, there is pointwise agreement; this helps in proving
prismaticity from sector estimates.

The convergence hypotheses do not need uniform bounds on stage norms for
all n; along the ultrafilter one has them for free.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato

open Filter MeasureTheory MeasurableSpace EN Lab

/-- Readings in the replica. -/
structure Eye.RepLaw {X : Geo finiteKit} {Ω : Type} [MeasurableSpace Ω]
    (e : Eye X Ω) (μ : Measure Ω) (d : PosReal) : Prop
    extends e.IsReplica μ d (e.repl μ d) where
  prism : e.Prismatic → (e.repl μ d).Prismatic
  δ_flip {A} (k) (x y : State (replica d X) A) (s ω) :
    (e.repl μ d).δ (repFlip k x) (repFlip k y) s ω = (e.repl μ d).δ x y s ω
  δ_flipLeft {A B} (k) (x y : State (replica d X) (prod A B)) (s ω) :
    (e.repl μ d).δ (repFlipLeft k x) (repFlipLeft k y) s ω = (e.repl μ d).δ x y s ω
  weak_δ {A} {u v : RepSeq X A} {x y : State (replica d X) A}
    (hu : RepTo u x) (hv : RepTo v y) (s) :
    Weakly μ UFrame.omega.f
      (fun n ω => repScale d n ^ 2 * e.δ (u n) (v n) s ω ^ 2)
      (fun ω => (e.repl μ d).δ x y s ω ^ 2)
  weak_j {A} {u v : RepSeq X A} {x y : State (replica d X) A}
    (hu : RepTo u x) (hv : RepTo v y) :
    Weakly μ UFrame.omega.f
      (fun n ω => repScale d n ^ 2 * (e.shade ω).j (u n) (v n))
      (fun ω => ((e.repl μ d).shade ω).j x y)
  weak_J {A} {u : RepSeq X A} {x : State (replica d X) A}
    (hu : RepTo u x) {t : Ω → Tone A} (ht : AEMeasurable t μ)
    (good : ∀ᵐ ω ∂μ, (t ω).Good)
    {M : ℝ} (bdd : ∀ᵐ ω ∂μ, dist ((t ω).state (replica d X)) 0 ≤ M) :
    Weakly μ UFrame.omega.f
      (fun n ω => repScale d n ^ 2 * e.J (u n) ((t ω).copies n) ω)
      (fun ω => (e.repl μ d).J x (t ω) ω)

class RepEyeAPI : Prop where
  repLaw {X : Geo finiteKit} [IsCone X]
    {Ω : Type} [MeasurableSpace Ω] [CountablyGenerated Ω]
    {μ : Measure Ω} [SigmaFinite μ] [NeZero μ] {e : Eye X Ω}
    (h : e.Law μ) (d : PosReal) : e.RepLaw μ d

end OAI.NumberTheory.Langlands.BlochKato
