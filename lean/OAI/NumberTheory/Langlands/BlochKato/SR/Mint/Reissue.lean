module

public import OAI.NumberTheory.Langlands.BlochKato.SR.Fleet
public import OAI.NumberTheory.Langlands.BlochKato.HS.Guard

/-!
# Reissuing a mint's baseline at a modification

We only record the changed grade pair and spectral response, not
its own earnings.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.BlochKato.SR.Mint

open Analysis.Langlands

open _root_.MeasureTheory
open scoped RealInnerProductSpace

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
  {Ω : Type} [MeasurableSpace Ω]
  {M : Age.Score G} {μ : Measure Ω} {lab : Ω → TimeGroup G}

variable (B : Mint M μ lab)

/-- Contribution of the modification to a reading. -/
def update (w : TimeGroup G → ℝ) (m : B.Edit) (x : B.X) : ℝ :=
  B.bill (fun ω => w (lab ω) * (B.P ω).J (m ω) x)

structure Reissue where
  d : DegreePair B.X
  vec : B.X → M.Space

variable {B}

def Reissue.fare (C : B.Reissue) (f : Age G) (x : B.X) :=
  Age.V f * C.d.h x + Age.H f * C.d.v x - ⟪M.vec f,C.vec x⟫

structure Reissue.Valid (C : B.Reissue) (m : B.Edit) (e : ℝ) : Prop where
  guard : HS.Guard C.d C.vec e
  hdom : C.d.h.dom = B.d.h.dom
  vdom : C.d.v.dom = B.d.v.dom
  h {x} (hx : x ∈ B.d.h.dom) : C.d.h x = B.d.h x + B.update (fun _ => 1) m x
  v {x} (hx : x ∈ B.d.v.dom) : C.d.v x = B.d.v x + B.update Age.u m x
  fare {x} (hx : x ∈ B.d.dom) {f} (hf : Paper M f) :
    C.fare f x = B.fare f x + B.update (M.r f) m x

end OAI.NumberTheory.Langlands.BlochKato.SR.Mint
