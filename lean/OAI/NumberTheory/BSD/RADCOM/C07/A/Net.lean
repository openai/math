module

public import OAI.NumberTheory.BSD.RADCOM.C07.A.Syntax
public import OAI.NumberTheory.BSD.RADCOM.C07.A.Single.Defs
public import OAI.NumberTheory.BSD.RADCOM.C04.Fan.Defs
public import OAI.NumberTheory.BSD.RADCOM.Rank.On.Defs

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Cones

@[ext] structure Net (Λ L : Type*) extends Grid L where
  y : ℕ → Λ → ℝ → L
  z : ℕ → Λ → ℝ → L

variable {Λ L : Type*}

namespace Net

variable (n : Net Λ L)

def packet : ℕ ⊕ ℕ → Λ → ℝ → L :=
  Sum.elim n.y n.z

def frame (p : Pairing Λ) (i : ℕ) : Single.Frame Λ L where
  toGrid := n.toGrid
  y := n.y i
  z g := n.z (p.j i) (p.tag i g)

variable [Lattice L]

/-- Paired rectangle. -/
def rect (p : Pairing Λ) (s : Finset ℕ) (r : Grant Λ) : L :=
  fjoin (n.box r.b) s fun i =>
    n.y i (r.g i) (r.y i) ⊔ n.z (p.j i) (p.tag i (r.g i)) (r.z i)

/-- Basic net data (no pairing). -/
structure Basic (B : Box) (sh : Shape) : Prop where
  grid : n.toGrid.Basic B
  fans : IsFanFam n.lo n.hi sh.axes sh.width n.packet
  stable ⦃b : Box⦄ : b ≤ B →
    FamStable n.lo n.hi sh.axes sh.width n.packet (n.box b)

variable [InfSet L]

def span (p : Pairing Λ) (s : Finset ℕ) (ok : Grant Λ → Prop) : L :=
  sInf (insert n.hi (n.rect p s '' {r | ok r}))

/-- Paired cut. -/
def cone (B : Box) (p : Pairing Λ) (t : Test) : L :=
  n.span p t.s fun r => r.Valid B t.s ∧ t.Allows r

def atom (B : Box) (p : Pairing Λ) : Atom → L
| .cone t => n.cone B p t
| .box b => n.box b

def event (B : Box) (p : Pairing Λ) (e : Event) : L :=
  e.kern n.hi (n.box B) (n.atom B p)

@[simp] theorem event_var (B : Box) (p : Pairing Λ) (a : Atom) :
    n.event B p (.var a) = n.atom B p a := rfl
@[simp] theorem event_top (B : Box) (p : Pairing Λ) :
    n.event B p .top = n.box B := rfl
@[simp] theorem event_bot (B : Box) (p : Pairing Λ) :
    n.event B p .bot = n.hi := rfl

@[simp] theorem event_sup (B : Box) (p : Pairing Λ) (e f : Event) :
    n.event B p (.sup e f) = n.event B p e ⊓ n.event B p f := rfl
@[simp] theorem event_inf (B : Box) (p : Pairing Λ) (e f : Event) :
    n.event B p (.inf e f) = n.event B p e ⊔ n.event B p f := rfl

variable [SupSet L]

/-- Rank consistency, independent of pairing. -/
structure Uniform (B : Box) (sh : Shape) (rank : L → ℝ) (m : ℝ) : Prop
    extends n.Basic B sh where
  isRank : IsRankOn n.lo n.hi rank
  mass : n.toGrid.Uniform B rank m

structure Law (B : Box) (sh : Shape) (rank : L → ℝ) (m : ℝ) (p : Pairing Λ) : Prop
    extends n.Uniform B sh rank m where
  pairing : p.Valid sh.Y sh.Z
  bij : ∀ i ∈ p.s, Function.Bijective (p.tag i)
  single ⦃i : ℕ⦄ : i ∈ p.s →
    (n.frame p i).Law B rank m (sh.a i) (sh.c (p.j i))

end Net

variable [Lattice L]

/-- Cut stable under subband projections. -/
structure Grid.BandStable (g : Grid L) (B : Box) (w : L) : Prop where
  mem : w ∈ Set.Icc g.lo g.hi
  splits ⦃l r : Box⦄ : B.Bin l r → SplitsAt (g.box l) (g.box r) w

structure Net.Invariant (n : Net Λ L) (B : Box) (sh : Shape) (p : Pairing Λ)
    (s : Finset ℕ) (w : L) : Prop where
  band : n.toGrid.BandStable B w
  vert ⦃i : ℕ⦄ : i ∈ s → FanStable n.lo n.hi (sh.a i) (n.y i) w
  horiz ⦃i : ℕ⦄ : i ∈ s → FanStable n.lo n.hi (sh.c (p.j i)) (n.z (p.j i)) w

end OAI.NumberTheory.BSD.RADCOM.Cones
