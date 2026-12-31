module

public import OAI.NumberTheory.Langlands.ED.Code.Surface

/-!
# Configurations for the alignment reactor

A configuration for a pair of positive and a pair of negative directions.
Reusable across width matrices. The crossings are covered by the given
samples. Points are presented as explicit torsion lifts.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ED.Code

open Torsion
open Matrix


/-- Suitable width, with all four crossing pairs ample
(we won't need edges for all four at once). -/
structure Ample (B : Mat) (p q : Bool → Dir) : Prop where
  symm : B.IsSymm
  neg : B.det < 0
  pairs (j k) : AmplePair B (p j) (q k)

/-- Samples on each translate. -/
structure Panel (J : Type) where
  pt : J → P
  w : J → K0

/-- A family of translates and associated samples. -/
structure Batch (I J : Type) where
  dir : Dir
  base : I → Plane
  panel : Panel J

/-- Families around an anchor pair `false`, with `I` translates
in each family and `J` samples per translate. -/
structure Config (I J : Type) where
  pos : Bool → Batch I J
  neg : Bool → Batch I J

variable {I J : Type}

def Config.Ample (c : Config I J) (B : Mat) : Prop :=
  Code.Ample B (fun j => (c.pos j).dir) (fun k => (c.neg k).dir)

/-- Actual curve point at a sample. -/
def Batch.loc (r : Batch I J) (a : I × J) : Plane :=
  along r.dir (r.base a.1) (r.panel.pt a.2)

/-- Samples contain all crossings (up to periods). -/
def Covered (r s : Batch I J) : Prop :=
  ∀ (i j : I) (x y : P),
    Periods (along s.dir (s.base j) y - along r.dir (r.base i) x) →
    ∃ k l, red x = red (r.panel.pt k) ∧ red y = red (s.panel.pt l)

open scoped Classical in
/-- Crossing matrix between panels, with residue weights removed on the right.
Use with `r` the positive side, `s` the negative side. -/
def wire [Phases] (B : Mat) (u : Plane) (r s : Batch I J)
    (b a : I × J) : K0 :=
  if Periods (s.loc b - r.loc a) then
    deck B u (s.loc b - r.loc a) (r.loc a) / s.panel.w b.2
  else 0

section
variable [Division] [TorsionData] [Phases] [Fintype J]

/-- Enough for residue duality. -/
structure Panel.OK (S : Panel J) : Prop where
  distinct : Function.Injective (red ∘ S.pt)
  nz (j) : S.w j ≠ 0
  ann {f} (hf : f ∈ code (Fintype.card J) (-(∑ j, S.pt j))) :
    ∑ j, S.w j * f (S.pt j) = 0

variable [Fintype I]

/-- A family ample for interpolation. -/
structure Batch.OK (r : Batch I J) (B : Mat) : Prop where
  panel : r.panel.OK
  positive : 1 < deg B r.dir
  enough : deg B r.dir + 1 < Fintype.card J
  distinct : Distinct r.dir r.base
  size : -B.det * deg B r.dir < Fintype.card I

structure Config.OK (c : Config I J) (B : Mat) : Prop where
  ample : c.Ample B
  pos (j) : (c.pos j).OK B
  neg (k) : (c.neg k).OK (-B)
  cover (j k) : Covered (c.pos j) (c.neg k)

end

/-- Existence, first taking the number of translates sufficiently
large, then the number of samples per translate sufficiently large.
The same configuration works for any of the given finitely many widths. -/
class ConfigLaw [Division] [TorsionData] [Phases] : Prop where
  get {p q} {G : Set Mat} (hf : G.Finite) (h : ∀ B ∈ G, Ample B p q) :
    ∃ N : ℕ, ∀ (I : Type) [Fintype I], N ≤ Fintype.card I →
      ∃ M : ℕ, ∀ (J : Type) [Fintype J], M ≤ Fintype.card J →
        ∃ c : Config I J, (∀ j, (c.pos j).dir = p j) ∧ (∀ k, (c.neg k).dir = q k) ∧
          ∀ B ∈ G, c.OK B

/-- Parameters for an array of evaluation maps. -/
structure Stripe (I n : Type) where
  d : ℤ
  u : I → P
  row : n → P

variable {n : Type}

def Stripe.width (s : Stripe I n) : Width n :=
  (1 / (s.d : ℚ)) • Width.sq s.row

abbrev Stripe.Coord (s : Stripe I n) := I × Fin s.d.toNat

def Stripe.Good (s : Stripe I n) [Fintype J] (_ : Panel J) : Prop :=
  0 < s.d ∧ s.d < Fintype.card J

/-- The complementary parameters for residue duality. -/
def Stripe.comp (s : Stripe I n) [Fintype J] (S : Panel J) : Stripe I n where
  d := Fintype.card J - s.d
  u i := -(∑ j, S.pt j) - s.u i
  row := -s.row

@[simp] lemma Stripe.comp_comp [Fintype J] (s : Stripe I n) (S : Panel J) :
    (s.comp S).comp S = s := by simp [comp]

@[simp] lemma Stripe.good_comp [Fintype J] (s : Stripe I n) (S : Panel J) :
    (s.comp S).Good S ↔ s.Good S := by simp [Good, comp, and_comm]

abbrev Rows (n : Type) := Matrix (Fin 2) n P

namespace Batch

/-- Positive-side parameters, for inclusion. -/
def left (r : Batch I J) (B : Mat) (u : Plane) (L : Rows n) : Stripe I n where
  d := deg B r.dir
  u i := twist B u r.dir (r.base i)
  row := vp r.dir ᵥ* L

/-- Negative-side parameters, for testing (quotient). -/
def testSide (r : Batch I J) (B : Mat) (u : Plane) (L : Rows n) : Stripe I n where
  d := deg (-B) r.dir
  u i := twist (-B) (-u) r.dir (r.base i)
  row := -(vp r.dir ᵥ* L)

/-- Negative-side parameters, for inclusion. -/
def right [Fintype J] (r : Batch I J) (B : Mat) (u : Plane) (L : Rows n) : Stripe I n :=
  (r.testSide B u L).comp r.panel

variable [Fintype J] (r : Batch I J) (B : Mat) (u : Plane) (L : Rows n)

lemma right_d : (r.right B u L).d = Fintype.card J + deg B r.dir := by
  simp [right, Stripe.comp, testSide]

lemma right_u (i) :
    (r.right B u L).u i = -(∑ j, r.panel.pt j) + twist B u r.dir (r.base i) := by
  simp [right, Stripe.comp, testSide, twist_neg]

lemma right_row : (r.right B u L).row = vp r.dir ᵥ* L := by
  simp [right, Stripe.comp, testSide]

variable [Fintype I] [Division] [TorsionData] [Phases] {r B}

lemma OK.left_good (h : r.OK B) : (r.left B u L).Good r.panel :=
  ⟨lt_trans zero_lt_one h.positive, lt_trans (lt_add_one _) h.enough⟩

lemma OK.test_good (h : r.OK (-B)) : (r.testSide B u L).Good r.panel :=
  h.left_good (-u) L

lemma OK.right_good (h : r.OK (-B)) : (r.right B u L).Good r.panel :=
  (Stripe.good_comp ..).mpr (h.test_good ..)

end Batch

open scoped Classical in
/-- Intermediate width in the two-variable case. -/
def centerWidth (B : Mat) : Width (Fin 2) :=
  if h : (-(mp B)⁻¹).IsHermitian then ⟨_, h⟩ else 0

lemma centerWidth_val {B : Mat} (hs : B.IsSymm) :
    (centerWidth B).val = -(mp B)⁻¹ := by
  have h : (mp B).IsHermitian := by
    ext i j : 1
    simp [hs.apply i j]
  rw [centerWidth, dite_eq_left h.inv.neg]

def middleWidth (B : Mat) (L : Rows n) : Width n :=
  (centerWidth B).pull L

abbrev Middle (B : Mat) := Fin (-B.det).toNat

end OAI.NumberTheory.Langlands.ED.Code
