module

public import OAI.NumberTheory.Langlands.BlochKato.SR.Broadcast
public import OAI.NumberTheory.Langlands.BlochKato.SR.Note

/-!
# Gap audition at words
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.BlochKato.SR

open Cal EN Lab Filter _root_.MeasureTheory
open scoped Topology

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K]
  {n m : ℕ} {B : Movie K n m} {S : Roll K} {T : Screen B S} {a : T.R}

def Render.booth (r : Render a) (i) (χ α β) (x y) :=
  fee (r.score i) χ α β (r.engage i x) (r.engage i y)

/-- Single note audition using both energy experiments (base and note). -/
structure Audition {A : Venue T} (o : Bool) (r : ℝ)
    (W : Window A) (N : Note T a) (L : ℝ) : Prop where
  int (i y x) :
    Integrable (fun z => W.obs o r N i y z - W.obs o r N i x z)
      ((legMeasure (T.Gr i) A.p).restrict (W.event i))
  whispers i : Whispers (W.echo o r N i) (2*L)
  paid (i : T.I) (k : ℕ+) {α β χ} :
    let s := A.render o (0 : Edit T a) k
    let t := A.render o N.edit k
    0 < α → 0 < β → 0 ≤ s.price i → χ ≤ t.price i →
    ∀ y z, s.engage i y ∈ (s.score i).dom → s.engage i z ∈ (s.score i).dom →
      ∀ x x',
      W.echo o r N i y z ≤ 4 * Real.sqrt (r / (W.mass * α * β)) *
        (s.booth i 0 α β x y + s.booth i 0 α β x z +
          t.booth i χ α β x' y + t.booth i χ α β x' z)

end OAI.NumberTheory.Langlands.BlochKato.SR
