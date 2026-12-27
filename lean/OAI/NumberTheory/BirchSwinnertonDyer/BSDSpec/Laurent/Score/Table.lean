module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Laurent.Score.Stage
public import Mathlib.Topology.Algebra.OpenSubgroup
public import Mathlib.Topology.Instances.ZMod

/-!
# Recovery recipe: auxiliary finite coefficients

Take finite tables (on group quotients), quotients by constants,
and use a periodic sequence of tables on a double via a character.

-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory Limits

namespace BSDSpec.Laurent.Score

open Impact BSD.P3.Replay

variable {L : Lobby} {w : Winds L} {R : Type} [CommRing R]
  {J : Type 1} [LargeCategory J] {z : J ⥤ Form L}

/-- Notation to work in the language of a coefficient category E,
e.g., saying a construction is natural. Each object presented as
a coefficient diagram; morphisms act on the presentations.

There are no fullness or faithfulness requirements: in the recipe,
E serves only to organize the formulas; what matters are these
presentations. -/
structure Orchestra (E : Type 1) [Category.{1} E] [Preadditive E]
    (w : Winds L) (z : J ⥤ Form L) (R : Type) [CommRing R] where
  view : E ⥤ J ⥤ ModCat R
  additive : view.Additive
  tone (M j) : Tone (w.atLeg (z.obj j)) ((view.obj M).obj j)
  small (M j) : (tone M j).Small L.S
  fixed (M j) : IsLocallyConstant (fun g => (tone M j).ρ g)
  step (M) {i j} (f : i ⟶ j) :
    (tone M i).Carries (tone M j) (w.transfer (z.map f)) ((view.obj M).map f)
  changeCoeff {M N} (u : M ⟶ N) (j) :
    (tone M j).Carries (tone N j) (.id _) ((view.map u).app j)

attribute [instance] Orchestra.additive

variable {E : Type 1} [Category.{1} E] [Preadditive E]
variable (O : Orchestra E w z R)

abbrev Orchestra.diagram (M : E) := O.view.obj M
abbrev Orchestra.note (M : E) (j : J) := (O.diagram M).obj j

/-- Input complex notated in E. -/
def Orchestra.voice (x : Ch E) : Voice w z R where
  x := (liftCh O.view).obj x
  tone i := O.tone (x.X i)
  map i := O.step (x.X i)
  diff i i' j := O.changeCoeff (x.d i i') j

variable (w z)

/-- Level choice: finite group quotient at each vertex, compatible
along arrows. -/
structure Pitch where
  N (j : J) : OpenNormalSubgroup (w.atLeg (z.obj j))
  le {i j} (f : i ⟶ j) {g} : g ∈ N j → w.transfer (z.map f) g ∈ N i

/-- Notation for a table index. -/
structure Keys where
  slots (j : J) : Type
  rotate (j) : slots j → w.atLeg (z.obj j) → slots j
  back {i j} : (i ⟶ j) → slots j → slots i

abbrev Duplex := (ZMod 4)ˣ

def pairKeys (χ : L.Q →ₜ* Duplex) : Keys w z where
  slots _ := Duplex
  rotate j x g := x * χ (w.into (z.obj j) g)
  back _ x := x

variable {w z}

def Pitch.keys (s : Pitch w z) : Keys w z where
  slots j := w.atLeg (z.obj j) ⧸ (s.N j).toSubgroup
  rotate _ x g := x * QuotientGroup.mk g
  back f := QuotientGroup.map _ _ (w.transfer (z.map f)).toMonoidHom (fun _ h => s.le f h)

def Deep (q : Pitch w z → Prop) : Prop :=
  ∃ s : Pitch w z, ∀ t : Pitch w z, t.N ≤ s.N → q t

/-- Table construction, natural in coefficients, with the
usual action and change of vertex. -/
structure Tables (k : Keys w z) (B : E ⥤ E) where
  read (M j) : O.note (B.obj M) j ≃ₗ[R] (k.slots j → O.note M j)
  natural {M N} (u : M ⟶ N) (j x a) :
    read N j ((O.view.map (B.map u)).app j x) a =
      (O.view.map u).app j (read M j x a)
  act (M j g x a) :
    read M j ((O.tone _ j).ρ g x) a =
      (O.tone M j).ρ g (read M j x (k.rotate j a g))
  step (M) {i j} (f : i ⟶ j) (x a) :
    read M j ((O.diagram _).map f x) a =
      (O.diagram M).map f (read M i x (k.back f a))

/-- Two-term layer B → Q, table to quotient by constants. -/
structure Change (s : Pitch w z) where
  B : E ⥤ E
  Q : E ⥤ E
  π : B ⟶ Q
  tables : Tables O s.keys B
  surjective (M j) : Function.Surjective ((O.view.map (π.app M)).app j)
  kernel (M j x) :
    (O.view.map (π.app M)).app j x = 0 ↔ ∃ y, tables.read M j x = fun _ => y

open HomologicalComplex

/-- Table terms of the periodic resolution. -/
structure Pulse (χ : L.Q →ₜ* Duplex) where
  F : E ⥤ Ch E
  negative (M i) : i < 0 → IsZero ((F.obj M).X i)
  tables (n : ℕ) : Tables O (pairKeys w z χ) (F ⋙ eval E _ (n : ℤ))
  differential (n : ℕ) (M j x) (a : Duplex) :
    (tables (n+1)).read M j ((O.view.map ((F.obj M).d n _)).app j x) a =
      let t := (tables n).read M j x
      if n % 2 = 0 then t a - t (-1 * a) else t a + t (-1 * a)

end BSDSpec.Laurent.Score

end OAI.NumberTheory.BirchSwinnertonDyer
