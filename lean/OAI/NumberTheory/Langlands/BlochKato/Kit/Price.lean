module

public import OAI.NumberTheory.Langlands.BlochKato.Kit.Job
public import OAI.NumberTheory.Langlands.BlochKato.Plan

/-!
# Stage prices

Defined by limits of χ on clipped casts. See `Kit.InvoiceAPI`
for stage theorem and `Engine.Pays` for replica law.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.Kit

open Section Mark Lab EN

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
  {B : Surface G} {F : Fam B.D} [Scene F] [Gates F]
  {A : Lab finiteKit}
  (K : Kit F)

open _root_.Filter _root_.Topology

/-- Stage price convergence requirement. -/
def Bills (m : Act K.remote A) (x : ℝ) : Prop :=
  ∀ ⦃w : Place A⦄ ⦃J : K.Job A⦄, J.Valid w → ∀ ⦃C : Script.Chart B A⦄, C.Presents m.s →
    Tendsto (fun n => ((J n).cast C m.rig).chi.toReal) atTop (𝓝 x)

/-- Stage price. -/
def pay (m : Act K.remote A) : ℝ := Classical.epsilon (K.Bills m)

end OAI.NumberTheory.Langlands.BlochKato.Kit
