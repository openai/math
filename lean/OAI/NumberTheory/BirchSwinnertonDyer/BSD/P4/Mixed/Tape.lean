module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Mixed.Film
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Log.Plot.Tidy
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Germ.Offers

/-!
# Betti projectors for unary-band requests
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits
namespace BSD.P4.Mixed
open P2 Log

open BSD.Bound SharedCat

/-- A family of requests without scope constraints. -/
structure Reel (α : Type) where
  b : Budget α
  B : α → AxBlock ℝ Unit
  c : α → ℝ
  h : Ctrl b.u ℝ
  s : Cut (Ctrl b.u ℝ)
  m : Cut (Ctrl b.u ℝ)
  l : Cut (Ctrl b.u ℝ)

abbrev Scope := AxBlock ℝ Unit → Prop

variable {α : Type}

namespace Reel

/-- The requests used by Germ. -/
structure OK (r : Reel α) (U : Scope) (g : ℝ) : Prop where
  light : r.b.Light
  blocks : ∀ i, U (r.B i)
  lin : Lin r.b.u r.c
  bound : Germ.Range (-g) g r.c r.h r.s r.m r.l

lemma OK.mono {U : Scope} {r : Reel α} {g g' : ℝ} (h : r.OK U g) (le : g' ≤ g) :
    r.OK U g' :=
  ⟨h.light, h.blocks, h.lin, h.bound.mono (neg_le_neg le) le⟩

variable (r : Reel α)

abbrev x (i : α) := (r.B i).k ()

-- Arch endpoints: short, middle, long.
abbrev z₁ (i : α) := -r.h i + r.s.val i
abbrev z₂ (i : α) := -r.h i + r.m.val i
abbrev z (i : α) := -r.h i + r.l.val i

abbrev band (i : α) : Band := ⟨r.x i, r.c i, r.h i, r.z i⟩

variable (R : Realization) [R.World] {m n : BSD.Shape}

abbrev roll (n : BSD.Shape) (i : α) := (r.band i).roll R n

abbrev path (m n : BSD.Shape) := ∀ i, r.roll R m i ⟶ r.roll R n i

abbrev mat (f : Matrix n m ℤ) : r.path R m n := fun i => (r.band i).mat R f

abbrev short (m : BSD.Shape) (i : α) := (r.band i).crop R m (r.z₁ i)

abbrev trunc (m : BSD.Shape) : r.path R m m :=
  fun i => (r.band i).crop R m (r.z₂ i) ≫ (r.band i).back R m (r.z₂ i)

abbrev test (i : α) (p : Nat.Primes) (k : ℕ) : Test R := ⟨r.band i,p,k⟩

abbrev live (i : α) := R.live (r.B i).s

variable {R}

abbrev Tidy {X Y : α → Raw R.A} (f : ∀ i, X i ⟶ Y i) :=
  R.plot.Tidy r.b (r.live R) f

end Reel

/-- Projector solution: a family of tidy integral endomorphisms on the Betti band. -/
structure Tape (R : Realization) [R.World] (r : Reel α) (a : UW) where
  f : r.path R a.ι a.ι
  tidy : r.Tidy f
  keep : ∀ i, f i ≫ r.short R a.ι i = r.short R a.ι i
  tail : ∀ i, r.trunc R a.ι i ≫ f i = f i
  idem : ∀ i, f i ≫ f i = f i
  range : ∀ i p k, imageSubobject ((R.eye p k).map (f i)) = (r.test R i p k).V a

namespace Tape

def Plays {R : Realization} [R.World] {r : Reel α} {a b : UW}
    (x : Tape R r a) (y : Tape R r b) (M : Matrix b.ι a.ι ℤ) : Prop :=
  ∀ i, x.f i ≫ r.mat R M i = r.mat R M i ≫ y.f i

abbrev see {R : Realization} [R.World] {r : Reel α} {a : UW}
    (x : Tape R r a) (i : α) (p : Nat.Primes) (k : ℕ) :=
  (R.eye p k).map (x.f i)

end BSD.P4.Mixed.Tape

end OAI.NumberTheory.BirchSwinnertonDyer
