module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Ports.Geography
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Ports.Inventory
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Ports.Stove
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Ports.Presents

/-!
# Integral model anchored to Laurent expansions

We calibrate an inventory at one lookout (a finite chart, so
tests are restricted to those whose axes are in it).

1. Identify **all reductions** of each Laurent stream, as a
   whole tape, with the corresponding Laurent spaces of the
   chronicle at the reference rectangle. With two-sided depth
   control and explicit squares.
2. Require the **quotient** by meromorphic expansion, at primes
   in S.
3. **Heat the arch stream**: any window is fed integrally
   by arithmetic labels. The input in every reduction is
   prescribed by the chronicle and the Betti basis.

We also specify agreement on overlapping lookouts.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Ports

set_option autoImplicit false

open CategoryTheory Limits Laurent

variable {P : Plaza} {L : Alphabet P}
  {C : Chamber L} {D : Dock C.Z}
  {M : Menu} {S : Finset Nat.Primes}
  (N : Lookout L) (s : Scene M S) (A : Chronicle N.rig s.W)

namespace Thermo

abbrev Z : Laurent.Ab := .of ℤ ℤ
abbrev salt (p : Nat.Primes) (n : ℕ) : FiniteAb :=
  ⟨.of ℤ (ZMod (p.val ^ n)), inferInstance⟩
def sprinkle (p : Nat.Primes) (n : ℕ) : Z ⟶ (salt p n).obj :=
  ModuleCat.ofHom (Int.castRingHom (ZMod (p.val ^ n))).toAddMonoidHom.toIntLinearMap

/-- Sector-dependent coefficient for feeding arch Laurent
sections. With representative g for a prolongation, use
g·reflect(g) as canonical representative, and the i-th column
of its action.

`f` is a label of homs out of the cyclic group, specified
by the image of 1. -/
def Rosy {I : Finset ℝ} (a : Shape I) (X : Profile) (p n) (i : X.ι)
    (f : Paint → ((salt p n).obj ⟶ (X.A p n).obj)) : Prop :=
  (Mode.laur s.arch).Label a.face f ∧ ∀ x,
    f x (1 : ZMod _) =
      X.spin p n (x a.root * s.reflect (x a.root)) (X.vector p n (Pi.single i 1))

open Classical in
/-- Heat columns into a depth window; jointly split.
(Slot maps outside the window are ignored.) -/
structure Hearth (d) (R : Reel C D) (ι : Type) [Fintype ι] (k l : ℤ) where
  Ω : Grain C.R
  wire : (N.rig.W d).obj Z ≅ Ω.disc
  displays : Ω.Displays (N.signal d) (wire.inv ≫ (N.j d).app Z)
  column (i : ι) (j) : Ω.Map (R.slot j)
  row (i : ι) (j) : (R.slot j).Map Ω
  split :
    ∀ j, R.d j ∈ Set.Ico k l → ∀ t, R.d t ∈ Set.Ico k l →
      (∑ i, (row i j).disc ≫ (column i t).disc) =
        if h : j = t then eqToHom (congrArg (fun u => (R.slot u).disc) h) else 0

/-- Read a single arch window.

Raise the reference rectangle to d by heating. Thus, by Merlin
inversion, the tap at d transports back (as `u` after reduction
from integer wires). Act by the rosy label, enter tape, and read
the window: this must be the reduction of the heat column. -/
def Lit (a : Shape N.I) (X : Profile) (R : Reel C D)
    (enter : ∀ p n, A.L s.arch N.base a (X.A p n) ⟶ R.tape p n)
    (k l : ℤ) (d) (le : N.base ≤ d)
    (H : Hearth N d R X.ι k l) : Prop :=
  ∀ p n,
    ∃ u : (N.rig.W d).obj Z ⟶ A.L s.arch N.base a (salt p n),
      u ≫ A.rise (.laur s.arch) le a _ =
        (N.rig.W d).map (sprinkle p n) ≫ A.tap (.laur s.arch) d a _ ∧
      ∀ i, ∃ f, Rosy s a X p n i f ∧
        let w := u ≫ A.act (.laur s.arch) N.base ⟨a,trivial⟩ (salt p n) (X.A p n) f ≫ enter p n
        (∀ j, R.d j < k → w ≫ R.read p n j = 0) ∧
        ∀ j, R.d j ∈ Set.Ico k l →
          w ≫ R.read p n j = H.wire.hom ≫ (H.column i j).disc ≫ (R.slot j).reduce p n

def Warm (a : Shape N.I) (X : Profile) (R : Reel C D)
    (enter : ∀ p n, A.L s.arch N.base a (X.A p n) ⟶ R.tape p n)
    (k l : ℤ) (d) (le : N.base ≤ d) : Prop :=
  ∃ H, Lit N s A a X R enter k l d le H

/-- Change-of-root label, to go from source to target
coefficient coordinates. -/
def turn {I : Finset ℝ} (a b : Shape I) (X : Profile) (p n) (x : Paint) :=
  X.spin p n (x b.root * (x a.root)⁻¹)

abbrev snow (X : M.Entries S) := (M.systemOf X).A

variable (I : Inventory M S C D s.W.V)

/-- The identifications with taped reductions, and reserve bounds. -/
structure Entry where
  reserve : M.Entries S → Nat.Primes → NNReal
  enter (X a ha r v p n) :
    A.L v N.base (N.shape a ha) (snow X p n) ⟶ (I.L X a r v).tape p n

variable (f : Entry N s A I)

structure Fits : Prop where
  iso (X a ha r v p n) : IsIso (f.enter X a ha r v p n)
  reduce (X a ha r v p) {m n} (h : m ≤ n) :
    f.enter X a ha r v p n ≫ (I.L X a r v).reduce p h =
      A.map (.laur v) N.base (N.shape a ha) (snow X p n) (snow X p m)
        ((M.systemOf X).lower p h) ≫
      f.enter X a ha r v p m
  coeff {X Y} (g : X ⟶ Y) (a ha r v p n) :
    f.enter X a ha r v p n ≫ (I.lcoeff g a r v).map p n =
      A.map (.laur v) N.base (N.shape a ha) (snow X p n) (snow Y p n)
        (M.reduce g.hom.hom p n) ≫
      f.enter Y a ha r v p n
  move (X) {a b : Test} (ha hb) (h : a ≤ b) {r t} (g : a.Fits b r t) (v p n) :
    let label := turn (N.shape a ha) (N.shape b hb) (M.systemOf X) p n
    (Mode.laur v).Label (N.shape b hb).face label ∧
    f.enter X a ha r v p n ≫ (I.lmove X h g v).map p n =
      A.move le_rfl le_rfl (N.spine.mono h) (snow X p n) ≫
      A.act (.laur v) N.base ⟨N.shape b hb,trivial⟩ _ _ label ≫
      f.enter X b hb t v p n
  /-- Tape k sits between Merlin depths k and k minus a fee.
  Fee only at the p-place; linear in n and in exp(r). -/
  depth (X p n a ha r v) (k : ℤ) :
    let merlin := A.depth v N.base (N.shape a ha) (snow X p n)
    let tape := Chronicle.pre (f.enter X a ha r v p n) ((I.L X a r v).depth p n k)
    merlin k ≤ tape ∧
    ∀ l : ℝ, l ≤ k → (s.range v p → l + Real.exp r * (n * (f.reserve X p : ℝ)) ≤ k) →
      tape ≤ merlin l
  quotient (X a ha r p n) : p ∈ S →
    Presents
      (fun v => A.expand v _ _ _ ≫ f.enter X a ha r v p n)
      (fun v => (I.π X a r v).map p n)
  heat (X a ha r) (k l : ℤ) : k ≤ 0 →
    ∃ broad, ∀ d, Heated (N.shape a ha) s.arch k broad N.base d →
    ∀ le : N.base ≤ d,
      Warm N s A (N.shape a ha) (M.systemOf X) (I.L X a r s.arch)
        (f.enter X a ha r s.arch) k l d le

end Thermo

def Calibration (I : Inventory M S C D s.W.V) : Prop :=
  ∃ f, Thermo.Fits N s A I f

namespace Thermo

variable (K : Sky L) {I J : Finset ℝ}

/-- Pad a rectangle on other axes by the reference pole. -/
def pad (d : Chart K.w I) (i : ℝ) : SAC.Pole :=
  if h : i ∈ I then d.val ⟨i,h⟩ else K.b • SAC.H

/-- Same rectangle (modulo padding), same star. -/
def Match (d : Chart K.w I) (a : Shape I) (d' : Chart K.w J) (a' : Shape J) : Prop :=
  pad K d = pad K d' ∧ a.face = a'.face ∧ a.root = a'.root ∧ a.seam = a'.seam

/-- Overlapping records agree **literally**, using heterogeneous
equality to compare arrows or subobjects across object equalities. -/
structure Agree (K : Sky L) (s : Scene M S)
    {live : ↑I ⊆ K.axes} {live' : ↑J ⊆ K.axes}
    {stock : Inventory M S C D s.W.V}
    {A : Chronicle (K.wires I live) s.W} {A' : Chronicle (K.wires J live') s.W}
    (f : Entry (K.look I live) s A stock) (g : Entry (K.look J live') s A' stock) : Prop where
  wire (d d') : pad K d = pad K d' →
    (K.wires I live).W d = (K.wires J live').W d' ∧
    K.wire live d ≍ K.wire live' d'
  value (d a d' a') : Match K d a d' a' → ∀ m B,
    A.V m d a B = A'.V m d' a' B
  tap (d a d' a') : Match K d a d' a' → ∀ m B,
    A.tap m d a B ≍ A'.tap m d' a' B
  map (d a d' a') : Match K d a d' a' → ∀ m B E u,
    A.map m d a B E u ≍ A'.map m d' a' B E u
  depth (d a d' a') : Match K d a d' a' → ∀ v B k,
    A.depth v d a B k ≍ A'.depth v d' a' B k
  act (d a d' a') : Match K d a d' a' → ∀ m h h' B E u,
    A.act m d ⟨a,h⟩ B E u ≍ A'.act m d' ⟨a',h'⟩ B E u
  move (d a d' a') (e b e' b') : Match K d a d' a' → Match K e b e' b' →
    ∀ {m n} (i : m ≤ n) (j : d ≤ e) (k : a ≤ b) (j' : d' ≤ e') (k' : a' ≤ b') B,
      A.move i j k B ≍ A'.move i j' k' B
  enter (X a ha ha' r v p n) :
    f.enter X a ha r v p n ≍ g.enter X a ha' r v p n
  reserve : f.reserve = g.reserve

end Thermo

end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Ports
