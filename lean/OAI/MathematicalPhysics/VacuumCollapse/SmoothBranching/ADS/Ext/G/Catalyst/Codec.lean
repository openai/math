module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.Catalyst

/-!
# A renderer for catalysts

The contract `CodecTheory` gives real representatives for data derived
from a catalyst (at a zoom). In particular there is a way to supply
wave-label sets and waveform parameters using ordinary real data; we can
specify real iteration hypotheses in terms of these. We leave the choice
of this rendering existential.

To use this contract, take the renderer `D` and its property from
`CodecTheory.renderer`. `D` has no dependence on the zoom.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.Catalyst

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open ZoomCalc Ultra

/-- Data of a renderer. -/
structure Renderer where
  labels (c : Catalyst ℝ) (beats : ℝ) : Finset (Label ℝ)
  /-- Snap to integer coordinates. -/
  snap : Label ℝ → Label ℝ
  hz (c : Catalyst ℝ) (F : ℝ) (l : Label ℝ) : ℝ
  phase (c : Catalyst ℝ) (F : ℝ) (l : Label ℝ) (u : ℝ) (Y : Fin 3 → ℝ) : ℝ
  weight (c : Catalyst ℝ) (F : ℝ) (k : ℕ) (l : Label ℝ) : ℂ

namespace Renderer

variable [Zoom] (D : Renderer) (c : Catalyst K) (beats : K)
  (raw : Hy (Catalyst ℝ)) (br : Hy ℝ)

/-- The raw-version correspondence, for valid labels. -/
structure Prints (l : Label K) (x : Hy (Label ℝ)) : Prop where
  mem : l ∈ (c.labels beats).set
  valid : Ev (x ∈ D.labels raw br)
  reads : Reads l x

/-- Laws of the renderer, for a fixed correspondence of catalysts. -/
structure Works (r : ℝ) : Prop where
  -- discrete correspondence of label sets
  sound {x : Hy (Label ℝ)} : Ev (x ∈ D.labels raw br) →
    ∃ l : Label K, D.Prints c beats raw br l x
  snap {l : Label K} {x : Hy (Label ℝ)} :
    l ∈ (c.labels beats).set → Reads l x →
    D.Prints c beats raw br l (D.snap x)
  unique {l : Label K} {x y : Hy (Label ℝ)} :
    D.Prints c beats raw br l x → D.Prints c beats raw br l y → Ev (x = y)
  -- rendered data
  leaf {l : Label K} {x : Hy (Label ℝ)} :
    D.Prints c beats raw br l x → Ev (l.leaf = x.leaf)
  hz {l : Label K} {x : Hy (Label ℝ)} :
    D.Prints c beats raw br l x →
    Reads (c.labelHz r l) (D.hz raw (freqR r) x)
  phase {l : Label K} {x : Hy (Label ℝ)}
      {u : K} {ur : Hy ℝ} {Y : Fin 3 → K} {Yr : Hy (Fin 3 → ℝ)} :
    D.Prints c beats raw br l x → Reads u ur → Reads Y Yr →
    Reads (c.labelPhase r l u Y) (D.phase raw (freqR r) x ur Yr)
  weight (k : ℕ) {l : Label K} {x : Hy (Label ℝ)} :
    D.Prints c beats raw br l x →
    Reads (c.labelWeight r k l) (D.weight raw (freqR r) k x)
  -- sums on the lattice of labels
  sum {A R : Type} [AddCommGroup A] [Module K A] [Prices A] [Arcs A] [Cart A]
      [Reps A R] [AddCommGroup R] [Module ℝ R] [RepsCart A R]
      {f : Label K → A} {g : Hy (Label ℝ → R)} :
    (∀ {l : Label K} {x : Hy (Label ℝ)},
      D.Prints c beats raw br l x → Reads (f l) (g x)) →
    Reads (integralZ (c.labels beats) f) (∑ x ∈ D.labels raw br, g x)

end Renderer

def Renderer.Correct (D : Renderer) : Prop :=
  ∀ [Zoom] {r : ℝ} {c : Catalyst K} {beats : K}
    {raw : Hy (Catalyst ℝ)} {br : Hy ℝ},
    0 < r → Ev (raw.GoodR (freqR r)) → c.Fits raw →
    Reads beats br → Ev (∃ n : ℤ, br / 2 = n) →
    D.Works c beats raw br r

/-- Renderer and existence facts used in implementing iteration over ℝ. -/
class CodecTheory : Prop where
  renderer : ∃ D : Renderer, D.Correct
  decode [Zoom] {r : ℝ} {raw : Hy (Catalyst ℝ)} :
    0 < r → Ev (raw.GoodR (freqR r)) →
    ∃ c : Catalyst K, c.Fits raw ∧ c.Good r
  sharp [Zoom] {r : ℝ} {c : Catalyst K} {raw : Hy (Catalyst ℝ)}
      {slack : K} {s : Hy ℝ} :
    0 < r → Ev (raw.GoodR (freqR r)) → c.Fits raw →
    (∀ n, Ev (raw.FineR n (freqR r) s)) → Reads slack s → c.Sharp slack
  stock (n : ℕ) : ∀ᶠ F in Filter.atTop,
    ∀ slack : ℝ, slack ≤ 1/100 →
    ∃ raw : Catalyst ℝ, raw.GoodR F ∧ raw.FineR n F slack
  fine_anti {m n : ℕ} {F slack : ℝ} {raw : Catalyst ℝ} :
    1 ≤ F → m ≤ n → raw.FineR n F slack → raw.FineR m F slack

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.Catalyst
