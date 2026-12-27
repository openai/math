module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Ports.Kinetic

/-!
# Kinetic sectors

Additional properties. Sector action on a coefficient-indexed family of
kinetic star systems. And a rigidity test, which even identifies squares
across kinetic systems by squares on static restrictions.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Ports

set_option autoImplicit false

open CategoryTheory Laurent

namespace Test

/-- Sector = Boolean combination of comparisons on time differences. -/
inductive Sector (a : Test) : Set (ℕ → ℝ) → Prop where
  | empty : a.Sector ∅
  | inter {s t} : a.Sector s → a.Sector t → a.Sector (s ∩ t)
  | compl {s} : a.Sector s → a.Sector sᶜ
  | wall {i j} (l : ℝ) : i ∈ a.face → j ∈ a.face → a.Sector {t | t i - t j ≤ l}

/-- Time tuples with positive thickness at every leaf. -/
def times (a : Test) : Set (ℕ → ℝ) :=
  {t | ∀ i, a.Leaf i → 0 < a.wind i (t i - t a.root)}

/-- Sector for a bit. -/
def stripe (a : Test) (i : ℕ) (l : ℝ) (n : ℕ) : Set (ℕ → ℝ) :=
  {t | t i - t a.root ∈ Set.Ico l (l+1) ∧ Odd ⌊2 ^ (n+1) * (t i - t a.root - l)⌋}

def Shrinks (a b : Test) : Prop :=
  a.face = b.face ∧ a.root = b.root ∧ ∀ i, a.Leaf i → b.wind i ≤ a.wind i

end Test

variable {P : Plaza} {L : Alphabet P} {B : Board L ℂ} (D : Dock B)
  {I : Type*} [Category* I]

/-- Joint clocks via sectors.

* `cut`: static projections for sectors (values outside sectors immaterial).
* `τ`: leaf-minus-center time, given by the bit formula via sectors.
* `E`: the corresponding exponential exp(−zτ).
* Index times by all vertices on the face, including center with time zero.
* `shift`: using i as common time origin, E's identify the static
  and twisted systems. In particular, with i the old center,
  analytic restriction = static restriction then E at target.
-/
structure Sectors (F : I ⥤ Test ⥤ D.Obj) where
  cut (X a) (s : Set (ℕ → ℝ)) : End ((F.obj X).obj a)
  constant (X) {a s} : Test.Sector a s → D.Constant (cut X a s).asHom
  inter (X) {a s t} : Test.Sector a s → a.Sector t →
    cut X a (s ∩ t) = cut X a s * cut X a t
  compl (X) {a s} : Test.Sector a s → cut X a sᶜ = 1 - cut X a s
  support (X) {a s} : Test.Sector a s → Disjoint s a.times → cut X a s = 0

  move (X) {a b s} (f : a ⟶ b) : Test.Sector a s →
    (cut X a s).asHom ≫ (F.obj X).map f = (F.obj X).map f ≫ (cut X b s).asHom
  natural {X Y} (f : X ⟶ Y) {a s} : Test.Sector a s →
    (cut X a s).asHom ≫ (F.map f).app a = (F.map f).app a ≫ (cut Y a s).asHom
  split (X) {a b} (f : a ⟶ b) : Test.Shrinks a b → IsSplitEpi ((F.obj X).map f)
  clip (X) {a b s} (f : a ⟶ b) : Test.Shrinks a b → a.Sector s →
    (∀ t ∈ s, ∀ i, a.Leaf i → a.wind i (t i - t a.root) = b.wind i (t i - t a.root)) →
    ∃ r, (F.obj X).map f ≫ r = (cut X a s).asHom ∧ r ≫ (F.obj X).map f = (cut X b s).asHom

  τ (X a) (i : ℕ) : End ((F.obj X).obj a)
  zero (X a) : τ X a a.root = 0
  dial (X) {a i} (l : ℝ) : Test.Leaf a i →
    (∀ t ∈ a.times, t i - t a.root ∈ Set.Ico l (l+1)) →
    Dial D l (fun n => cut X a (a.stripe i l n)) (τ X a i)

  E (X a) (i : ℕ) : End ((F.obj X).obj a)
  exp (X) {a i} : i ∈ Test.face a →
    IsIso (E X a i).asHom ∧ ∀ k,
      D.coeff (E X a i).asHom k = ((-1)^k / k.factorial : ℂ) • (τ X a i ^ k).asHom
  shift (X) {a b i} (f : a ⟶ b) : i ∈ Test.face a →
    (E X a i).asHom ≫ (F.obj X).map f = D.coeff ((F.obj X).map f) 0 ≫ (E X b i).asHom
  commute (X) {a i j} : i ∈ Test.face a → j ∈ a.face → Commute (E X a i) (E X a j)
  commute_cut (X) {a i s} : i ∈ Test.face a → a.Sector s →
    Commute (E X a i) (cut X a s)
  natural_exp {X Y} (f : X ⟶ Y) {a i} : i ∈ Test.face a →
    (E X a i).asHom ≫ (F.map f).app a = (F.map f).app a ≫ (E Y a i).asHom

/-- Intertwining test. For a restriction a → b, suppose v at b is
compatible with passing to all single-spoke shaves (e.g. induces
maps of those restriction systems). Then (u,v) intertwines
restriction iff it intertwines static restriction.
Even for u,v entire, and for any kinetic systems. -/
def Kinetic.Intertwining : Prop :=
  ∀ (F G : Test ⥤ D.Obj), Kinetic D F → Kinetic D G →
    ∀ {a b} (f : a ⟶ b) (u : F.obj a ⟶ G.obj a) (v : F.obj b ⟶ G.obj b),
      (∀ {c} (g : b ⟶ c), b.Shaves c a.root → ∃ w, F.map g ≫ w = v ≫ G.map g) →
      (F.map f ≫ v = u ≫ G.map f ↔ D.coeff (F.map f) 0 ≫ v = u ≫ D.coeff (G.map f) 0)

end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Ports
