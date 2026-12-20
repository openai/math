module

public import OAI.NumberTheory.BSD.RADCOM.C04.Join.Restrict

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.C04.Join
open OAI.NumberTheory.HeckeWeil.AR OAI.NumberTheory.ShaFiniteness Filter
open scoped Topology

variable {ι κ : Type} [FlagTheory.{1}]

/-- Data to state the results of restricting the common lift.
The projection k indexes data determined before choosing the scale indices. -/
structure Trial (l : Filter ι) (k : ι → κ) where
  /-- First ambient. -/
  L : κ → Type 1
  [rankL : ∀ n, RankLat (L n)]
  /-- Second ambient before restriction. -/
  R : κ → Type 1
  [rankR : ∀ n, RankLat (R n)]
  /-- Lift -/
  G : ∀ n, F (L n) → F (R n)
  /-- Second restriction -/
  C : ∀ i, R (k i)
  /-- Scale Λ: divide second scores by Λ -/
  scale : ι → ℝ

attribute [instance] Trial.rankL Trial.rankR

namespace Trial
variable {l : Filter ι} {k : ι → κ} (T : Trial l k)

/-- Restricted second ambient. -/
abbrev R' (i : ι) : Type 1 := Set.Iic (T.C i)

/-- Test depends only on the first data index. -/
abbrev Test := ∀ n, F (T.L n)

/-- Uniform bounds on a test. -/
def bounds (f : T.Test) (a b : ℝ) : Prop := ∀ᶠ i in l, InCap a b (f (k i))

/-- Restricted score before clipping. -/
def raw (f : T.Test) (i : ι) : F (T.R' i) :=
  restr (T.C i) (dil (T.scale i)⁻¹ (T.G (k i) (f (k i))))

/-- Restricted, clipped score. -/
def roll (f : T.Test) (a b : ℝ) (i : ι) : F (T.R' i) :=
  clip (T.raw f i) a b

structure Sound : Prop where
  mass : ∀ᶠ i in l, total (T.L (k i)) = 1
  rank : ∀ᶠ i in l, 0 < len (T.C i)
  pos : ∀ᶠ i in l, 0 < T.scale i
  lift : ∀ᶠ i in l, Isometry (T.G (k i)) ∧ T.G (k i) 0 = 0
  tail {f : T.Test} {a b : ℝ} (hf : T.bounds f a b) :
    Tendsto (fun i => gap (anchor a) (T.raw f i) / len (T.C i)) l (𝓝 0)
  two {f g : T.Test} {a t b : ℝ} (hf : T.bounds f a b) (hg : T.bounds g a b)
      (ha : a ≤ t) (hb : t ≤ b) :
    ∀ ε > (0 : ℝ), ∀ᶠ i in l,
      (len (T.roll f a b i ⊓ anchor t) + gap (T.roll g a b i) (anchor t)) / len (T.C i)
        ≤ len (f (k i) ⊔ g (k i)) + ε

/-- A test is good if bounded, has law agreement after clipping to
test bounds, and respects order when comparing with bigger tests. -/
structure Good (f : T.Test) : Prop where
  bounded : ∃ a b, T.bounds f a b
  law {a b : ℝ} (hf : T.bounds f a b) (t : ℝ) :
    Tendsto (fun i =>
      gap (T.roll f a b i) (anchor t) / len (T.C i) - gap (f (k i)) (anchor t)) l (𝓝 0)
  order {g : T.Test} {a b : ℝ} (hf : T.bounds f a b) (hg : T.bounds g a b)
      (h : ∀ᶠ i in l, f (k i) ≤ g (k i)) :
    Tendsto (fun i =>
      gap (T.roll f a b i) (T.roll g a b i) / len (T.C i)) l (𝓝 0)

end Trial
end OAI.NumberTheory.BSD.RADCOM.C04.Join
