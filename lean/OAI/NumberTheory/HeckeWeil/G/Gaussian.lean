module
public import OAI.NumberTheory.HeckeWeil.G.Reset
public import Mathlib.Probability.Distributions.Gaussian.Real

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.HeckeWeil.G

open OAI.NumberTheory.HeckeWeil.AR

/-!
# Gaussian extension API

* Start with an arbitrary stage.
* Pass to a robust stage, possibly with a new frame of registers.
* Obtain **core** subsets on old (recoded) registers.
  They contain the embedded centers, have Gaussian scores
  (generic core), satisfy a split
  fixed-point property, and are saturated under specified optimizations:
  for references in the core, the minimizer in the **whole** rank space
  lies in the core.
-/

variable {P : Type} {ν : P → ℝ} {F G : Frame}

/-- Embedding on centers. Values elsewhere irrelevant. -/
structure CEmb (W : Web F) (V : Web G) (r : Recode F G) where
  pt : ∀ {A}, W A → V (r A)
  zero (A) : pt (0 : W A) = 0
  center {A} {x : W A} : Center x → Center (pt x)
  dist {A} {x y : W A} : Center x → Center y → dist (pt x) (pt y) = dist x y
  act {A B} (g : A ⟶ᵍ B) {x : W A} : Center x → pt (g ▷ᵍ x) = r.map g ▷ᵍ pt x
  ten {A B} {x : W A} {y : W B} :
    Center x → Center y → pt (x ⊗ᵍ y) = r.zip A B ▷ᵍ (pt x ⊗ᵍ pt y)

/-- Extension of stages. -/
structure Step (S T : Stage ν) where
  r : Recode S.F T.F
  gen : CEmb S.X T.X r
  loc (v : P) : CEmb (S.Y v) (T.Y v) r
  solar {A} (v) {x : S.X A} (hx : Center x) :
    (loc v).pt (S.R v x) = T.R v (gen.pt x)
  height {A} {x : S.X A} (hx : Center x) : T.h (gen.pt x) ≤ S.h x

/-- Tail flips over a recoding. -/
structure Flips (r : Recode F G) where
  gate (n : ℕ) (A : F) : r A ⟶ᵍ r A
  sq (n A) : gate n A ≫ᵍ gate n A = G.id (r A)
  natural (n : ℕ) {A B : F} (g : A ⟶ᵍ B) :
    r.map g ≫ᵍ gate n B = gate n A ≫ᵍ r.map g
  zip (n A B) : gate n A ⊠ᵍ gate n B ≫ᵍ r.zip A B =
    r.zip A B ≫ᵍ gate n (A ▣ B)

/-- Partial flip on the first factor. -/
def Flips.part {r : Recode F G} (f : Flips r) (n : ℕ) (A B : F) :
    r (A ▣ B) ⟶ᵍ r (A ▣ B) :=
  (r.zip A B)⁻¹ᵍ ≫ᵍ f.gate n A ⊠ᵍ G.id _ ≫ᵍ r.zip A B

open Filter Topology

/-- Entropy subspaces, before passing to anchor parallel sets. -/
structure Core {W : Web F} {V : Web G} [CompleteCat V] {r : Recode F G}
    (e : CEmb W V r) (f : Flips r) where
  set (A : F) : Set (V (r A))
  center {A} {x} : x ∈ set A → Center x
  closed (A) : IsClosed (set A)
  convex {A} {x y} (hx : x ∈ set A) (hy : y ∈ set A) (t) : chord x y t ∈ set A
  act {A B} (g : A ⟶ᵍ B) {x} (hx : x ∈ set A) : r.map g ▷ᵍ x ∈ set B
  ten {A B} {x y} (hx : x ∈ set A) (hy : y ∈ set B) :
    r.zip A B ▷ᵍ (x ⊗ᵍ y) ∈ set (A ▣ B)
  incl {A} {x : W A} (hx : Center x) : e.pt x ∈ set A
  flip_set (n : ℕ) {A} {x} (hx : x ∈ set A) : f.gate n A ▷ᵍ x ∈ set A
  flip_input (n : ℕ) {A} {x : W A} (hx : Center x) : f.gate n A ▷ᵍ e.pt x = e.pt x
  tail_fixed (A) :
    set A ⊆ closure {x ∈ set A | ∀ᶠ n in atTop, f.gate n A ▷ᵍ x = x}
  flip_part (n : ℕ) (A B) {x} (hx : x ∈ set (A ▣ B)) :
    f.part n A B ▷ᵍ x ∈ set (A ▣ B)
  factor (A B) {x} (hx : x ∈ set (A ▣ B))
      (hfix : ∀ᶠ n in atTop, f.part n A B ▷ᵍ x = x) :
    ∃ y ∈ set A, ∃ z ∈ set B, r.zip A B ▷ᵍ (y ⊗ᵍ z) = x

/-- Centered Gaussian score, via calls. -/
def Normal {X : Type*} [WBT X] (x : X) : Prop :=
  ∀ t, call 0 x t =
    ∫ a, max (a - t) 0 ∂(ProbabilityTheory.gaussianReal 0 (size x ^ 2).toNNReal)

structure Upgrade (S : Stage ν) where
  T : Stage ν
  robust : Robust T
  step : Step S T
  flips : Flips step.r
  X : Core step.gen flips
  Y (v) : Core (step.loc v) flips
  cone {A} {x} (hx : x ∈ X.set A) (t) : dil t x ∈ X.set A
  solar {A} (v) {x} (hx : x ∈ X.set A) : T.R v x ∈ (Y v).set A
  optim (A) (μ : P → ℝ) (hμ : 0 ≤ μ) (hμ' : μ ≤ ν)
      (s : Finset P) (z) (hz : ∀ v, z v ∈ (Y v).set A)
      (p) (hp : p ∈ X.set A) :
    hn (aug μ T.R T.h s z p) ∈ X.set A
  normal {A} {x} (hx : x ∈ X.set A) : Normal x
  refine_all (A : S.F) (n : ℕ) (hn : 0 < n) :
    ∃ (B : T.F) (g : powReg B n ⟶ᵍ step.r A),
      ∀ x ∈ X.set A, ∃ y, Center y ∧ Normal y ∧ g ▷ᵍ powPt y n = x

class GaussianAPI : Prop where
  upgrade {P : Type} {ν : P → ℝ} (S : Stage ν) : Nonempty (Upgrade S)

end OAI.NumberTheory.HeckeWeil.G
