module

public import OAI.NumberTheory.Langlands.BlochKato.OpticsDefs
public import OAI.NumberTheory.Langlands.BlochKato.ReplicationReplica
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# The phasewise replica

Averages of squared solar distances give the replica solar distance.
Use versions chosen so the `Eye.Law` is preserved (it includes CAT(0)
realizability at every phase), and so are further distance equalities.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato

open Filter MeasureTheory EN
open scoped Topology

variable {Ω : Type} [MeasurableSpace Ω]

/-- Weak-star limit (test all L¹ weights). No boundedness assumed by the
definition, but applications intended for essentially bounded functions. -/
def Weakly {I : Type} (μ : Measure Ω) (l : Filter I)
    (f : I → Ω → ℝ) (g : Ω → ℝ) : Prop :=
  ∀ w : Ω → ℝ, Integrable w μ →
    Tendsto (fun i => ∫ ω, w ω * f i ω ∂μ) l (𝓝 (∫ ω, w ω * g ω ∂μ))

namespace Eye

variable {X : Geo finiteKit}

/-- Criteria for versions of the solar distances in the replica. -/
structure IsReplica (e : Eye X Ω) (μ : Measure Ω) (d : PosReal)
    (r : Eye (replica d X) Ω) : Prop where
  law : r.Law μ
  weakly {A} {u v : RepSeq X A} {x y : State (replica d X) A} :
    RepTo u x → RepTo v y →
      Weakly μ UFrame.omega.f
        (fun n ω => repScale d n ^ 2 * ((e.shade ω).D (u n) (v n)) ^ 2)
        (fun ω => ((r.shade ω).D x y)^2)
  eq_const {A} (x y : State (replica d X) A) (a : ℝ) :
    (∀ᵐ ω ∂μ, (r.shade ω).D x y = a) → ∀ ω, (r.shade ω).D x y = a
  eq_of_ae {A B} (x y : State (replica d X) A) (z w : State (replica d X) B) :
    (∀ᵐ ω ∂μ, (r.shade ω).D x y = (r.shade ω).D z w) →
    ∀ ω, (r.shade ω).D x y = (r.shade ω).D z w

def repl (e : Eye X Ω) (μ : Measure Ω) (d : PosReal) : Eye (replica d X) Ω :=
  letI : Nonempty (Eye (replica d X) Ω) := ⟨⟨fun _ _ _ => 0, fun _ _ _ _ => 0⟩⟩
  Classical.epsilon (IsReplica e μ d)

end Eye
end OAI.NumberTheory.Langlands.BlochKato
