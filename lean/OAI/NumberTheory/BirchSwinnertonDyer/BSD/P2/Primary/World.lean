module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.CountCat.Length
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Count.Room
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Tint
public import OAI.NumberTheory.BirchSwinnertonDyer.CategoryTheory.Functor.LenPres


@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Primary

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open SharedCat _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Count Filter _root_.CategoryTheory CategoryTheory Limits
open scoped Classical

variable {σ : Scale}

abbrev wire (F : Level) (c : Coords σ) (u : ℝ) : CountCat σ :=
  room c F (u • Pole.H)

def cap (F : Level) (c : Coords σ) := c.volume * F.degree

/-- Tape matrix action, literal level. -/
def feed {c d : Coords σ} (F : Level) (u v : ℝ) (M : Mat c d) :
    wire F c u ⟶ wire F d v :=
  roomMap c d F _ _ M

def wirePin (F : Level) (c : Coords σ) (u : ℝ) (p : Pole) :
    Subobject (wire F c u) :=
  imageSubobject (roomIncl c F (u • Pole.H - p) _)

section

variable (σ) {A B : ℕ → Type}

/-- Valid matrix for shift `s`: eventual integrality and literal growth bound.
Applied for `s = v - u`, width difference. -/
structure Allowed (F : Level) (s : ℝ) (M : ∀ n, Matrix (B n) (A n) Qbar) : Prop where
  bound : MatBound σ F (s • Pole.H) M
  entire : ∀ᶠ n in σ.f, ∀ i j, IsIntegral ℤ (M n i j)

/-- Full column rank. -/
def Inj [∀ n, Fintype (A n)] (M : ∀ n, Matrix (B n) (A n) Qbar) :=
  ∀ᶠ n in σ.f, Function.Injective (M n).mulVec

end

/-- A primary predicate world (only parts relevant to our use). -/
structure World (σ : Scale) (F : Level) where
  C : Type
  [cat : SmallCategory C]
  [ab : Abelian C]
  [length : Length C]
  [complete : Length.Complete C]
  inc : CountCat σ ⥤ C
  [add : inc.Additive]
  [lim : PreservesFiniteLimits inc]
  [colim : PreservesFiniteColimits inc]
  lenPres : inc.LenPres
  box (c : Coords σ) (u : ℝ) (B : FreqBox) (g : F.G) : Subobject (inc.obj (wire F c u))
  loc (c : Coords σ) (u : ℝ) : LocTests (Subobject (inc.obj (wire F c u)))

namespace World

attribute [instance] cat ab length complete add lim colim

variable {F : Level} (w : World σ F)

abbrev tape (c : Coords σ) (u : ℝ) : w.C := w.inc.obj (wire F c u)

/-- Tape matrix action in a world. -/
def through {c d : Coords σ} (u v : ℝ) (M : Mat c d) : w.tape c u ⟶ w.tape d v :=
  w.inc.map (feed F u v M)

def dye (c : Coords σ) (u : ℝ) (B : FreqBox) (t : Tint) : Subobject (w.tape c u) :=
  ⨅ g ∈ t.fiber F, w.box c u B g

def anchor (c : Coords σ) (u : ℝ) (p : Pole) : Subobject (w.tape c u) :=
  ⨅ (B : FreqBox) (g : F.G) (_ : B.pole (.single F g) ≤ p), w.box c u B g

def pin (c : Coords σ) (u : ℝ) (p : Pole) : Subobject (w.tape c u) :=
  (wirePin F c u p).fmap w.inc

def cut (c : Coords σ) (u : ℝ) (p : Pole) : Subobject (w.tape c u) :=
  w.pin c u p.pin ⊓ w.anchor c u p.anchor

/-- Generic slot rules. -/
class Good : Prop where
  anti_box (c : Coords σ) {u} (hu : 0 ≤ u) {B B' : FreqBox} (h : B ≤ B') (g) :
    w.box c u B' g ≤ w.box c u B g
  size_joint (c : Coords σ) {u} (hu : 0 ≤ u)
    {ι : Type} (s : Finset ι) (B : ι → FreqBox) (g : ι → F.G)
    (hs : (s : Set ι).Pairwise (fun i j => g i = g j → Disjoint (B i).band (B j).band)) :
    size (⨅ i ∈ s, w.box c u (B i) (g i)) =
      cap F c * (u - ∑ i ∈ s, (B i).μ / F.degree)⁺
  le_pull_box {c d : Coords σ} {u v} (hu : 0 ≤ u) (hv : u ≤ v)
    {M : Mat c d} (hM : Allowed σ F (v - u) M) (B g) :
    w.box c u B g ≤ (w.box d v B g).pull (w.through u v M)
  pull_box {c d : Coords σ} {u v} (hu : 0 ≤ u) (hv : u ≤ v)
    {M : Mat c d} (hM : Allowed σ F (v - u) M) (hi : Inj σ M) (B g) :
    (w.box d v B g).pull (w.through u v M) = w.box c u B g

end World
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Primary
