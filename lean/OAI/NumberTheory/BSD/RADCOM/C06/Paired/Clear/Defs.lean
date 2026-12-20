module
public import OAI.NumberTheory.BSD.RADCOM.Pencil.Sound
public import OAI.NumberTheory.BSD.RADCOM.Pencil.Cut.BundleDefs
public import OAI.NumberTheory.BSD.RADCOM.C03.Slope.NeutralLinear
public import OAI.NumberTheory.BSD.RADCOM.C03.Coh.LinearDefs
public import OAI.NumberTheory.BSD.RADCOM.Cat.FreeUl
public import OAI.NumberTheory.BSD.RADCOM.Hub.Sat.Defs

@[expose] public noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.Paired
open Filter Topology Sheet OAI.NumberTheory.HeckeWeil.AR
variable {W : Coh}

/-- Cheap family of generic cuts: normalized degree tends to zero. -/
structure Cheap (L : Filter ℕ) (r : ℕ → ℝ) (A : ℕ → W.C.Ob)
    (X : ℕ → W.G.Cut) : Prop where
  reg : ∀ᶠ i in L, W.Reg (A i) (X i)
  tends : Tendsto (fun i => W.deg (A i) (X i) / r i) L (𝓝 0)

/-- Approximable by cheap families in normalized rank distance. -/
def AlmostCheap (L : Filter ℕ) (r : ℕ → ℝ) (A : ℕ → W.C.Ob)
    (X : ℕ → W.G.Cut) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ Y, Cheap L r A Y ∧
    ∀ᶠ i in L, dist (X i) (Y i) / r i ≤ ε

variable {T : Tower} [W.Linear KB]

/-- Neutral pen with a generic flat family, ready for a clearance test. -/
structure ForClear (S : Finset ℕ) (D : Set (HMat ℕ))
    (F : Pen T W.C) (X : HMat ℕ → W.G.Cut) : Prop where
  sound : F.Sound W.Neutral
  supp : F.supp = S
  dom : F.dom = D
  flat : F.gen.FlatCut X

/-- A family with the clearance criterion at one width. -/
structure Clearing (L : Filter ℕ) (r : ℕ → ℝ) (S : Finset ℕ)
    (D : Set (HMat ℕ)) (F : ℕ → Pen T W.C)
    (X : ℕ → HMat ℕ → W.G.Cut) : Prop where
  pos : ∀ᶠ i in L, 0 < r i
  stage : ∀ᶠ i in L, ForClear S D (F i) (X i)
  bound {u} : u ∈ D → IsBoundedUnder (· ≤ ·) L (fun i => W.r ((F i).obj u) / r i)
  cheap : ∃ u ∈ D, AlmostCheap L r (fun i => (F i).obj u) (fun i => X i u)

/-- Neutral realization in the limit of a clearing family. -/
def Shows (U : Ultrafilter ℕ) (r : ℕ → ℝ) (S : Finset ℕ)
    (D : Set (HMat ℕ)) (F : ℕ → Pen T W.C)
    (X : ℕ → HMat ℕ → W.G.Cut) : Prop :=
  ∃ G : Pen T W.N, G.Fine ∧ G.supp = S ∧ G.dom = D ∧
    ∀ u ∈ D, Tendsto (fun i => (W.r ((F i).obj u) - len (X i u)) / r i) U (𝓝 (G.obj u).rk)

/-- Clearance criterion. -/
class ClearTheory : Prop where
  shows {W : Coh} [W.Core] [W.Dense] [W.Trimmed] [W.Monster] [W.Scaled] [W.Linear KB]
    {T : Tower} [T.Laws]
    {U : Ultrafilter ℕ} [FreeUl U] {r : ℕ → ℝ} {S : Finset ℕ} {D : Set (HMat ℕ)}
    {F : ℕ → Pen T W.C} {X} :
    Clearing U r S D F X → Shows U r S D F X

end OAI.NumberTheory.BSD.RADCOM.Paired
