module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Laurent.Site
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Skylark.Patterns.Syntax

/-!
# Identifying a test site and signals exactly

* Objects and arrows from ultrapower of patterns.
* Stone spaces: clopens from ultraproduct of power sets of
  letters; letter sequences still give dense points.
* Reader signal: explicitly, the local closure of raw entailment bits.
-/

@[expose] public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Skylark

open CategoryTheory Filter Topology Laurent Patterns

variable {S : Type}

def Matches {U : ℕ → Pattern S} {X : Type}
    (atPoint : (∀ n, (U n).Letter) → X)
    (x : X → Bool) (y : ∀ n, (U n).Letter → Bool) : Prop :=
  ∀ u, ∀ᶠ n in hyperfilter ℕ, x (atPoint u) = y n (u n)

variable [SemilatticeInf S] [OrderBot S]

structure Stamp (d : Pattern S → ℝ) (T : TestSite) where
  -- As in Laurent.QuietSource.Builds; first fields adapted from there.
  seq : T.T ≃ (ℕ → Pattern S)
  join {X Y} : (∀ n, seq X n ⟶ seq Y n) → (X ⟶ Y)
  onto (X Y) : Function.Surjective (join (X := X) (Y := Y))
  join_eq {X Y} (a b : ∀ n, seq X n ⟶ seq Y n) :
    join a = join b ↔ ∀ᶠ n in hyperfilter ℕ, a n = b n
  id (X) : join (fun _ => 𝟙 _) = 𝟙 X
  comp {X Y Z} (a : ∀ n, seq X n ⟶ seq Y n) (b : ∀ n, seq Y n ⟶ seq Z n) :
    join (fun n => a n ≫ b n) = join a ≫ join b
  silent {X Y} (a : ∀ n, seq X n ⟶ seq Y n) :
    T.silent (join a) ↔ ∀ᶠ n in hyperfilter ℕ, Pattern.silent (a n)
  loss {X Y} (a : ∀ n, seq X n ⟶ seq Y n) :
    Tendsto (fun n => ENNReal.ofReal
      (d (seq Y n) - d (seq X n) + d (Pattern.fiber (a n))))
      (hyperfilter ℕ) (𝓝 (T.loss (join a)))

  point (X) : (∀ n, (seq X n).Letter) → T.X X
  dense (X) : DenseRange (point X)
  natural {X Y} (a : ∀ n, seq X n ⟶ seq Y n) (u) :
    T.fwd (join a) (point X u) = point Y (fun n => a n (u n))
  represent {X} (x : T.L X Bool) : ∃ y, Matches (point X) x y
  clopen {X} (y) : ∃ x : T.L X Bool, Matches (point X) x y

variable {d : Pattern S → ℝ} {T : TestSite}

def Stamp.Raw (m : Stamp d T) (s : S) {X} (x : T.L X Bool) : Prop :=
  ∃ y, Matches (m.point X) x y ∧
    ∀ᶠ n in hyperfilter ℕ, ∀ u v, (m.seq X n).agree s u v → y n u = y n v

def Stamp.Bears (m : Stamp d T) (s : S) (p : T.Signal) : Prop :=
  ∀ X (x : T.L X Bool), p.bit x ↔
    ∀ Y (a : Y ⟶ X) ε, 0 < ε →
      ∃ (Z : T.T) (b : Z ⟶ Y), T.loss b < ε ∧ m.Raw s (T.pull (b ≫ a) x)

end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Skylark
