module

public import OAI.NumberTheory.ExtendedRiemannHypothesis.Price.Defs

/-!
# Twist bundles

A twist shuffles bundles of tensor copies independently on each of three pages;
it retains a tag at the origin. Index the twist by finite sets:

* a tag alphabet `Tag`;
* a set `Col` of colors;
* a family `Box c` of bundle sets of each color.

Associated to each tag and page is a permutation of bundles of each color.

The twist takes one tensor per color, replicates it on each bundle of the color,
and then takes one product for each tag (permuting bundles). Finally it sums over
tags with the tag retained as a leg.

Our layout is addressed using the **input** bundles: the tensor itself is then
a trivial product, and the permutations enter the Layout relation.

In applications the bundles are powered tensors; the color then specifies, among
other things, the bundle length and the folding applied on that color. Arbitrary
extra colors are allowed (key to splitting sums along patterns of bundle counts).
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.BSD.C02.Rot.Twist

open Transcendence.Tensor

abbrev Page := Fin 3

structure Deck where
  Tag : Type
  Col : Type
  Box : Col → Type
  [ftag : Fintype Tag]
  [ntag : Nonempty Tag]
  [fcol : Fintype Col]
  [fbox (c) : Fintype (Box c)]
  /-- Shuffle by page (input to output). -/
  perm (t : Tag) (a : Page) (c : Col) : Equiv.Perm (Box c)

attribute [instance] Deck.ftag Deck.ntag Deck.fcol Deck.fbox

namespace Deck
variable (D : Deck) {K X S : Type}

abbrev Index (A : D.Col → Type) := D.Tag × (∀ c, D.Box c → A c)

variable {A : D.Col → Type}

/-- Read the inputs for one output bundle (one page). -/
def read (x : D.Index A) (a : Page) (c : D.Col) (b : D.Box c) : A c :=
  x.2 c ((D.perm x.1 a c).symm b)

def layout (page : X → Page) (o : S) (f : D.Col → X → S)
    (L : ∀ c, Layout X (A c)) : Layout S (D.Index A) where
  rel s x y := (o = s → x.1 = y.1) ∧ ∀ c u, f c u = s → ∀ b,
    (L c).rel u (D.read x (page u) c b) (D.read y (page u) c b)
  equivalence s := {
    refl := fun _ => ⟨fun _ => rfl, fun c _ _ _ => (L c).refl ..⟩
    symm := fun h => ⟨fun e => (h.1 e).symm, fun c u e b => (L c).symm (h.2 c u e b)⟩
    trans := fun h g => ⟨fun e => (h.1 e).trans (g.1 e),
      fun c u e b => (L c).trans (h.2 c u e b) (g.2 c u e b)⟩
  }
  separate {x y} h := by
    have e := (h o).1 rfl
    refine Prod.ext e (funext fun c => funext fun b => (L c).separate fun u => ?_)
    simpa [read, e] using (h _).2 c u rfl (D.perm y.1 (page u) c b)
  glue z g := by
    let t := (g o).1
    choose x hx using fun c b => (L c).glue (z.2 c b)
      (fun u => D.read (g (f c u)) (page u) c (D.perm t (page u) c b))
    refine ⟨(t, x), fun s => ⟨by rintro rfl; rfl, ?_⟩⟩
    rintro c u rfl b
    simpa [read] using hx c ((D.perm t (page u) c).symm b) u

theorem rel_layout (page : X → Page) (o : S) (f : D.Col → X → S)
    (L : ∀ c, Layout X (A c)) (s x y) :
    (D.layout page o f L).rel s x y ↔
      (o = s → x.1 = y.1) ∧ ∀ c u, f c u = s → ∀ b,
        (L c).rel u (D.read x (page u) c b) (D.read y (page u) c b) :=
  .rfl

def tensor [CommMonoid K] (T : ∀ c, A c → K) (x : D.Index A) : K :=
  ∏ c, ∏ b, T c (x.2 c b)

/-- Total number of copies on bundles. We work in reals as we use it for normalization. -/
def copies (len : D.Col → ℕ) : ℝ := ∑ c, Fintype.card (D.Box c) * (len c : ℝ)

def logTag : ℝ := Real.log (Fintype.card D.Tag)

def overhead (len : D.Col → ℕ) : ℝ :=
  ∑ c, Fintype.card (D.Box c) * Real.log (1 + len c)

end Deck
end OAI.NumberTheory.BSD.C02.Rot.Twist
