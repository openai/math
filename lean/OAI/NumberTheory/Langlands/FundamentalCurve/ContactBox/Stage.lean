module

public import OAI.NumberTheory.Langlands.FundamentalCurve.ContactBox.Magazine

public import OAI.NumberTheory.Langlands.FundamentalCurve.ContactBox.Torch

/-!
# A stage for constructing edge tests

A stage has axes (windows) indexed by I and chips (coefficient factors)
indexed by C, with widths `w` and `v` respectively. Normalized rank: unit total.
Generators: axis prefix; rail (radix subspace) on one chip;
packet on one axis together with one chip. Our orientation is dual, so
the packet has proportion (mass / chip width), and we label the rail by
its *codimension* on the chip.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.ContactBox

/-- Labels for generators. -/
inductive Seed (K : Type) [TopologicalSpace K] [MeasurableSpace K] (I C : Type) where
  | axis (i : I) (t : ℝ)
  | rail (c : C) (p : Bool) (a : ℝ)
  | packet (i : I) (c : C) (A : Light K)

/-- Stage data without prescribing widths. -/
structure Stage (K : Type) [TopologicalSpace K] [MeasurableSpace K] (I C : Type) where
  L : Type
  [lat : Lattice L]
  [ord : BoundedOrder L]
  [ranked : Ranked L]
  lit : Seed K I C → L

attribute [instance] Stage.lat Stage.ord Stage.ranked

variable {K : Type} [TopologicalSpace K] [MeasurableSpace K] {I C : Type}

/-- Footprint restriction. -/
def Seed.In (s : Set I) (t : Set C) : Seed K I C → Prop
  | .axis i _ => i ∈ s
  | .rail c _ _ => c ∈ t
  | .packet i c _ => i ∈ s ∧ c ∈ t

namespace Stage

variable (X : Stage K I C)

/-- A cut given by an expression with restricted footprint. -/
inductive Built (s : Set I) (t : Set C) : X.L → Prop
  | bot : Built s t ⊥
  | top : Built s t ⊤
  | lit {g} (hg : Seed.In s t g) : Built s t (X.lit g)
  | inf {x y} (hx : Built s t x) (hy : Built s t y) : Built s t (x ⊓ y)
  | sup {x y} (hx : Built s t x) (hy : Built s t y) : Built s t (x ⊔ y)

def Small := ∀ x, X.Built Set.univ Set.univ x

abbrev axis (i : I) (t : ℝ) := X.lit (.axis i t)
abbrev rail (c : C) (p : Bool) (a : ℝ) := X.lit (.rail c p a)
abbrev packet (i : I) (c : C) (A : Light K) := X.lit (.packet i c A)

variable [Group K] [BorelSpace K] [IsTopologicalGroup K] [CompactSpace K]

/-- The algebraic core. -/
structure Basic (w : Shape I) (v : Magazine C) : Prop where
  zero : rk (⊥ : X.L) = 0
  one : rk (⊤ : X.L) = 1
  mono_axis (i) : Monotone (X.axis i)
  rk_axis (i t) : rk (X.axis i t) = min (max t 0) (w i) / w i
  rk_rail (c p a) (ha : 0 ≤ a) (le : a ≤ v c) : rk (X.rail c p a) = (v c - a) / v c
  rk_packet (i c A) (le : A.mass ≤ v c) : rk (X.packet i c A) = A.mass / v c
  compl (i c A) (le : A.mass ≤ v c) (p) :
    IsCompl (X.packet i c A) (X.rail c p A.mass)
  compl_rail (c a b) (ha : 0 ≤ a) (hb : 0 ≤ b) (he : a + b = v c) :
    IsCompl (X.rail c false a) (X.rail c true b)
  mono_packet (i c) {A F : Light K} (le : A ≤ F) (hf : F.mass ≤ v c) :
    X.packet i c A ≤ X.packet i c F
  product {s s' t t'} (ds : Disjoint s s') (dt : Disjoint t t')
      {x y} (hx : X.Built s t x) (hy : X.Built s' t' y) :
    rk (x ⊓ y) = rk x * rk y
  shared (i c) (A : Light K) (h : A.mass ≤ v c)
      (g : Seed K I C) (hg : g.In Set.univ {d | d ≠ c}) :
    rk (X.packet i c A ⊓ X.lit g) = rk (X.packet i c A) * rk (X.lit g)

variable [SecondCountableTopology K]

/-- The packet overlap estimate and self erosion. -/
structure Counts (w : Shape I) (v : Magazine C) (S : Site K) : Prop where
  upper (i j c) (A F : Light K) (hf : A.mass + F.mass ≤ v c)
      (hd : i = j → Disjoint (tsupport A) (tsupport F)) :
    rk (X.packet i c A ⊓ X.packet j c F) ≤ S.query i j A F / v c / w i
  beam (i c) (A F Y : Light K) (ha : A.mass ≤ v c) (hf : F.mass ≤ v c)
      (hy : Y.Away) (h : A.Clears F Y) :
    X.packet i c A ⊓ X.axis i (S.depth Y) ≤ X.packet i c F

end Stage

variable [Group K] [BorelSpace K] [IsTopologicalGroup K]

/-- A padded and turned name. -/
def Seed.byPad {J D : Type} (f : I ↪ J) (g : C ↪ D) (a : I → TimeGroup K) :
    Seed K I C → Seed K J D
  | .axis i t => .axis (f i) (TimeGroup.scale (a i) * t)
  | .rail c p r => .rail (g c) p r
  | .packet i c A => .packet (f i) (g c) (A.right (a i))

/-- Shift back after slicing. -/
def Seed.bySlice {u w : Shape I} (R : u.Slice w) : Seed K I C → Seed K I C
  | .axis i t => .axis i (t + R.shift i)
  | g => g

namespace Stage

variable (X : Stage K I C)

/-- Placement of generators. -/
structure Pad {J D : Type} (Y : Stage K J D)
    (f : I ↪ J) (g : C ↪ D) (a : I → TimeGroup K) where
  map : BoundedLatticeHom X.L Y.L
  rank (x) : rk (map x) = rk x
  lit (k) : map (X.lit k) = Y.lit (k.byPad f g a)

/-- Erosion placement (on the same type of axes and chips). -/
structure Slice [Fintype I] (Y : Stage K I C) {u w : Shape I} (R : u.Slice w) where
  map : LatticeHom X.L Y.L
  gaps (x y) : w.vol * gap (map x) (map y) = u.vol * gap x y
  bot : map ⊥ = Y.axis R.i R.a
  top : map ⊤ = Y.axis R.i R.b
  lit (g) : map (X.lit g) = map ⊥ ⊔ (Y.lit (g.bySlice R) ⊓ map ⊤)

/-- Literal extension on seeds. -/
structure Extension (Y : Stage K I C) where
  map : BoundedLatticeHom X.L Y.L
  rank (x) : rk (map x) = rk x
  lit (k) : map (X.lit k) = Y.lit k

variable [CompactSpace K]

/-- Activated slit calculation; may be given on an extension.
Only used for `i ≠ j`. -/
structure Eye (w : Shape I) (v : Magazine C) (S : Site K) (i j : I) where
  slit : Light K → X.L
  rank (F) (h : S.Covers (w i) (w j) F) : rk (slit F) = S.toll F / w i
  mono (F G) (hf : S.Covers (w i) (w j) F) (hg : S.Covers (w i) (w j) G)
    (le : S.On F G) : slit F ≤ slit G
  press (F G Y) (hf : S.Covers (w i) (w j) F) (hg : S.Covers (w i) (w j) G)
    (hy : Y.Away) (h : F.Clears G Y) (hd : w j ≤ S.depth Y) : slit F ≤ slit G
  free (F) (hf : S.Covers (w i) (w j) F) (x) (hx : X.Built ∅ Set.univ x) :
    rk (slit F ⊓ x) = rk (slit F) * rk x
  packet (F) (hf : S.Covers (w i) (w j) F) (k c) (A : Light K) (ha : A.mass ≤ v c) :
    rk (slit F ⊓ X.packet k c A) = rk (slit F) * rk (X.packet k c A)
  slide (c) (A F Y H : Light K) (ha : A.mass ≤ v c) (hf : F.mass ≤ v c)
      (hy : S.Covers (w i) (w j) (H+Y)) (h : A.Clears F Y) :
    X.packet i c A ⊓ slit (H+Y) ≤ X.packet j c F ⊔ slit H
  reverse (c) (A F Y : Light K) (ha : A.mass ≤ v c) (hf : F.mass ≤ v c)
      (hy : S.Covers (w i) (w j) Y) (h : A.Clears F Y.back) :
    X.packet j c A ⊓ slit Y ≤ X.packet i c F

end Stage

end OAI.NumberTheory.Langlands.FundamentalCurve.ContactBox
