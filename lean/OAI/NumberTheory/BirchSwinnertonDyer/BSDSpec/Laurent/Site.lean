module
public import Mathlib.CategoryTheory.Sites.Sheaf
public import Mathlib.Algebra.Category.Grp.Basic
public import Mathlib.Topology.Instances.ENNReal.Lemmas
public import Mathlib.Topology.Connected.TotallyDisconnected
public import Mathlib.Topology.LocallyConstant.Algebra

/-!
# The entropy site for Laurent expansion

We describe the **saturated site** directly (with possible infinite
losses). Thus ultrapowers, etc., used for constructing one aren't
needed for reading the comparison. Quiet parts rather than pointed
tests.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Laurent

open CategoryTheory Limits Opposite
open scoped ENNReal

/-- Tests, losses, and spaces used for labels.

The first part characterizes maps factoring through quiet parts, and
products and zero fibers. Losses are subadditive under composition,
with the exact pairing rule in terms of zero fibers. We include two
saturation properties (splitting tails; loss-efficient cones).
-/
structure TestSite where
  T : Type
  [category : SmallCategory T]
  nonempty_hom (X Y : T) : Nonempty (X ⟶ Y)
  term : T
  term_unique {X : T} (f g : X ⟶ term) : f = g

  prod (X Y : T) : T
  fst {X Y : T} : prod X Y ⟶ X
  snd {X Y : T} : prod X Y ⟶ Y
  pair {A X Y : T} (f : A ⟶ X) (g : A ⟶ Y) : A ⟶ prod X Y
  pair_fst {A X Y : T} (f : A ⟶ X) (g : A ⟶ Y) : pair f g ≫ fst = f
  pair_snd {A X Y : T} (f : A ⟶ X) (g : A ⟶ Y) : pair f g ≫ snd = g
  prod_ext {A X Y : T} {f g : A ⟶ prod X Y} :
    f ≫ fst = g ≫ fst → f ≫ snd = g ≫ snd → f = g

  silent {X Y : T} (f : X ⟶ Y) : Prop
  silent_pre {X Y Z : T} (f : X ⟶ Y) {g : Y ⟶ Z} : silent g → silent (f ≫ g)
  silent_post {X Y Z : T} {f : X ⟶ Y} (g : Y ⟶ Z) : silent f → silent (f ≫ g)
  silent_pair {A X Y : T} {f : A ⟶ X} {g : A ⟶ Y} :
    silent f → silent g → silent (pair f g)
  silent_term : silent (𝟙 term)

  fiber {X Y : T} (f : X ⟶ Y) : T
  ι {X Y : T} (f : X ⟶ Y) : fiber f ⟶ X
  mono_ι {X Y : T} (f : X ⟶ Y) : Mono (ι f)
  silent_fiber {X Y : T} (f : X ⟶ Y) : silent (ι f ≫ f)
  lift_exists {A X Y : T} (f : X ⟶ Y) (g : A ⟶ X) :
    silent (g ≫ f) → ∃ l : A ⟶ fiber f, l ≫ ι f = g
  quiet_unitFiber (X : T) : silent (𝟙 (fiber (𝟙 X)))

  loss {X Y : T} (f : X ⟶ Y) : ℝ≥0∞
  loss_iso {X Y : T} (e : X ≅ Y) : loss e.hom = 0
  loss_comp {X Y Z : T} (f : X ⟶ Y) (g : Y ⟶ Z) :
    loss (f ≫ g) ≤ loss f + loss g
  loss_pair {A X Y : T} (f : A ⟶ X) (g : A ⟶ Y) :
    loss (pair f g) = loss f + loss (ι f ≫ g)
  tails (X : ℕ → T) :
    ∃ A : ℕ → T, ∀ n, Nonempty (A n ≅ prod (A (n+1)) (X n))
  cone {Y : T} {X : ℕ → T} {B : ℝ≥0∞}
      (f : ∀ n, X (n+1) ⟶ X n)
      (g : ∀ n, X n ⟶ Y)
      (hc : ∀ n, f n ≫ g n = g (n+1))
      (hb : ∀ n, loss (g n) ≤ B) :
      ∃ (A : T) (p : ∀ n, A ⟶ X n),
        (∀ n, p (n+1) ≫ f n = p n) ∧ loss (p 0 ≫ g 0) ≤ B

  -- Entropy topology: silencers, and stably zero cost.
  J : GrothendieckTopology T
  cover {U} (S : Sieve U) :
    S ∈ J U ↔
      (∀ V (f : V ⟶ U), silent f → S f) ∧
      ∀ V (f : V ⟶ U), (⨅ W, ⨅ g : W ⟶ V, ⨅ (_ : S (g ≫ f)), loss g) = 0

  X : T → Type
  [nonempty (U) : Nonempty (X U)]
  [top (U) : TopologicalSpace (X U)]
  [compact (U) : CompactSpace (X U)]
  [hausdorff (U) : T2Space (X U)]
  [totDisconn (U) : TotallyDisconnectedSpace (X U)]
  fwd {U V} : (U ⟶ V) → C(X U, X V)
  fwd_id (U) : fwd (𝟙 U) = .id _
  fwd_comp {U V W} (a : U ⟶ V) (b : V ⟶ W) :
    fwd (a ≫ b) = (fwd b).comp (fwd a)

namespace TestSite

attribute [instance] category nonempty top compact hausdorff totDisconn

variable (S : TestSite)

def Quiet (U) := S.silent (𝟙 U)

def cost {U : S.T} (p : ∀ {V}, (V ⟶ U) → Prop) : ℝ≥0∞ :=
  ⨅ V, ⨅ f : V ⟶ U, ⨅ (_ : p f), S.loss f


abbrev Sh := Sheaf S.J AddCommGrpCat.{0}

def Reduced (F : S.Sh) : Prop :=
  ∀ U, S.Quiet U → Subsingleton (F.obj.obj (op U))

def entropy (F : S.Sh) : ℝ≥0∞ :=
  ⨆ U, ⨆ x : F.obj.obj (op U), S.cost (fun f => F.obj.map f.op x = 0)

abbrev L (U : S.T) (A : Type) := LocallyConstant (S.X U) A

def pull {U V} {A} (a : V ⟶ U) : S.L U A → S.L V A :=
  LocallyConstant.comap (S.fwd a)

/-- A privacy field: sub-presheaf of clopens (Boolean algebra via bits).
All bits on quiet tests are readable; readability local.

Saturation `full` says every bit that depends only on readable bits is readable.
With compact X this is equivalent to closure under finitary Boolean functions. -/
structure Signal where
  bit {U} : S.L U Bool → Prop
  full {U} (x : S.L U Bool) :
    (∀ u v, (∀ g, bit g → g u = g v) → x u = x v) → bit x
  pull {U V} (a : V ⟶ U) {x : S.L U Bool} : bit x → bit (S.pull a x)
  quiet {U} : S.Quiet U → ∀ x : S.L U Bool, bit x
  closed {U} (x : S.L U Bool) :
    (∀ V (a : V ⟶ U) ε, 0 < ε →
      ∃ (W : S.T) (b : W ⟶ V), S.loss b < ε ∧ bit (S.pull (b ≫ a) x)) → bit x

namespace Signal

variable {S} (p q : S.Signal)

instance : LE S.Signal :=
  ⟨fun p q => ∀ ⦃U⦄ ⦃x : S.L U Bool⦄, p.bit x → q.bit x⟩

/-- The whole label is readable. -/
def read {U A} (x : S.L U A) :=
  ∀ u v, (∀ g, p.bit g → g u = g v) → x u = x v

def info (A : Type) : ℝ≥0∞ :=
  ⨆ U, ⨆ x : S.L U A, ⨆ (_ : p.read x), S.cost (fun a => q.read (S.pull a x))

def Intersect (r : S.Signal) : Prop :=
  ∀ (A : Type) (U) (x : S.L U A), r.read x ↔ p.read x ∧ q.read x

end Signal
end TestSite
end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Laurent
