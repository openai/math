module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.RapidCut
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.Formal.Support
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.Formal.End
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound.Basic


@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory BSD.Bound BSD.P3.Vol

universe w w' v u₀

namespace BSD.P6

variable {I : Type*} {x y z : I → RList}

/-- Family of matrices on lists. -/
def PMatrix (R : Type*) (y x : I → RList) :=
  ∀ i, Matrix (y i) (x i) R

namespace PMatrix

variable {R : Type*}

/-- Constructor (type hint). -/
def of (F : ∀ i, (y i) → (x i) → R) : PMatrix R y x := F

@[simp] theorem of_apply (F : ∀ i, (y i) → (x i) → R) (i a b) : of F i a b = F i a b := rfl

@[ext] theorem ext {F G : PMatrix R y x} (h : ∀ i a b, F i a b = G i a b) : F = G :=
  funext fun i => Matrix.ext (h i)

/-- Reindex the family. -/
def reindex (F : PMatrix R y x) {J : Type*} (r : J → I) :
    PMatrix R (fun j => y (r j)) (fun j => x (r j)) :=
  fun j => F (r j)

@[simp] theorem reindex_apply (F : PMatrix R y x) {J : Type*} (r : J → I) (j) :
    F.reindex r j = F (r j) := rfl

variable [AddCommGroup R]

instance : AddCommGroup (PMatrix R y x) :=
  inferInstanceAs (AddCommGroup (∀ i, Matrix (y i) (x i) R))

instance {S : Type*} [Semiring S] [Module S R] : Module S (PMatrix R y x) :=
  inferInstanceAs (Module S (∀ i, Matrix (y i) (x i) R))

@[simp] theorem zero_apply (i) : (0 : PMatrix R y x) i = 0 := rfl

@[simp] theorem add_apply (F G : PMatrix R y x) (i) : (F + G) i = F i + G i := rfl

@[simp] theorem neg_apply (F : PMatrix R y x) (i) : (-F) i = -F i := rfl

@[simp] theorem sub_apply (F G : PMatrix R y x) (i) : (F - G) i = F i - G i := rfl

@[simp] theorem smul_apply {S : Type*} [Semiring S] [Module S R] (r : S) (F : PMatrix R y x) (i) :
    (r • F) i = r • F i := rfl

@[simp] theorem sum_apply {J : Type*} (s : Finset J) (F : J → PMatrix R y x) (i) :
    (∑ j ∈ s, F j) i = ∑ j ∈ s, F j i := Finset.sum_apply ..

variable [Mul R] [TopologicalSpace R]

instance : HMul (PMatrix R z y) (PMatrix R y x) (PMatrix R z x) :=
  ⟨fun G F => of fun i a b => ∑' c, G i a c * F i c b⟩

theorem mul_apply (G : PMatrix R z y) (F : PMatrix R y x) (i a b) :
    (G * F) i a b = ∑' c, G i a c * F i c b := rfl

/-- Summability for the product. -/
def CanMul (G : PMatrix R z y) (F : PMatrix R y x) : Prop :=
  ∀ i a b, Summable (fun c => G i a c * F i c b)

theorem CanMul.hasSum {G : PMatrix R z y} {F : PMatrix R y x}
    (h : G.CanMul F) (i a b) :
    HasSum (fun c => G i a c * F i c b) ((G * F) i a b) :=
  (h i a b).hasSum

end PMatrix

/-- Joint bound on the sizes of prefixes. -/
def PFormat (u : I → ℝ) (x : I → RList) : Prop :=
  Moderate (fun p : I × ℕ => |u p.1| + ell p.2)
    (fun p => Fintype.card ((x p.1).cut p.2))

/-- Entry index; output coordinate first. -/
@[ext]
structure PCoord (y x : I → RList) where
  i : I
  row : y i
  col : x i

namespace PCoord

abbrev dy (e : PCoord y x) := (y e.i).d e.row
abbrev dx (e : PCoord y x) := (x e.i).d e.col

def param (u : I → ℝ) (e : PCoord y x) : ℝ :=
  |u e.i| + ell e.dx + ell e.dy

end PCoord

abbrev PMatrix.entry {R : Type*} (F : PMatrix R y x) (e : PCoord y x) : R := F e.i e.row e.col

variable {C : Type*} [Category* C] [Preadditive C] [CostCat C] [Linear ℝ C]
variable {W : C}

/-- Base data for a family. -/
structure PBase (W : C) (I : Type*) where
  u : I → ℝ
  S : I → Subalgebra ℝ (End W)
  closed : ∀ i, IsClosed (S i : Set (End W))
  /-- Unit for propagation budget. -/
  rate : I → ℝ
  /-- Unit for right endpoint of PM support interval. -/
  roof : I → ℝ
  one_le_rate : ∀ i, 1 ≤ rate i
  one_le_roof : ∀ i, 1 ≤ roof i
  moderate_rate : Moderate u rate
  poly_roof : Poly u roof

namespace PBase

theorem rate_pos (b : PBase W I) (i) : 0 < b.rate i := zero_lt_one.trans_le (b.one_le_rate i)
theorem roof_pos (b : PBase W I) (i) : 0 < b.roof i := zero_lt_one.trans_le (b.one_le_roof i)

/-- The simple case (e.g., ordinary short stars): rate and roof both bounded. -/
class Simple (b : PBase W I) : Prop where
  bounded_rate : ∃ K, ∀ i, b.rate i ≤ K
  bounded_roof : ∃ K, ∀ i, b.roof i ≤ K

theorem bounded_rate (b : PBase W I) [b.Simple] : ∃ K, ∀ i, b.rate i ≤ K :=
  Simple.bounded_rate

theorem bounded_roof (b : PBase W I) [b.Simple] : ∃ K, ∀ i, b.roof i ≤ K :=
  Simple.bounded_roof

variable {J : Type*}

/-- Compatibility for reindexing. -/
structure CanReindex (b : PBase W I) (c : PBase W J) (r : J → I) : Prop where
  param : Poly c.u (fun j => b.u (r j))
  supp : ∀ j, b.S (r j) ≤ c.S j
  rate : ∃ K, ∀ j, b.rate (r j) ≤ K * c.rate j
  roof : ∃ K, ∀ j, b.roof (r j) ≤ K * c.roof j

section

variable (W) (u : I → ℝ) (S : I → Subalgebra ℝ (End W))
  (closed : ∀ i, IsClosed (S i : Set (End W)))

/-- Common case: rate and roof 1. -/
@[instance_reducible] def basic (closed : ∀ i, IsClosed (S i : Set (End W))) : PBase W I where
  u := u
  S := S
  closed := closed
  rate _ := 1
  roof _ := 1
  one_le_rate _ := le_rfl
  one_le_roof _ := le_rfl
  moderate_rate := Moderate.const ..
  poly_roof := Poly.const ..

instance : (basic W u S closed).Simple := ⟨⟨1, fun _ => le_rfl⟩, ⟨1, fun _ => le_rfl⟩⟩

end

/-- Point case: unit index and given support. -/
abbrev single (W : C) (S : Subalgebra ℝ (End W)) (closed : IsClosed (S : Set (End W))) :
    PBase W Unit :=
  basic W (fun _ => 0) (fun _ => S) (fun _ => closed)

abbrev point (b : PBase W I) (i : I) : PBase W Unit := single W (b.S i) (b.closed i)

theorem can_point (b : PBase W I) (i : I) : b.CanReindex (b.point i) (fun _ => i) :=
  ⟨Poly.const .., fun _ => le_rfl,
    ⟨_, fun _ => (mul_one (b.rate i)).ge⟩, ⟨_, fun _ => (mul_one (b.roof i)).ge⟩⟩

section
variable (b : PBase W I) (r : J → I) (u : J → ℝ) (hr : Poly u (fun j => b.u (r j)))

/-- Pull back, with new parameter. -/
@[instance_reducible] def pull (hr : Poly u (fun j => b.u (r j))) : PBase W J where
  u := u
  S j := b.S (r j)
  closed _ := b.closed _
  rate j := b.rate (r j)
  roof j := b.roof (r j)
  one_le_rate _ := b.one_le_rate _
  one_le_roof _ := b.one_le_roof _
  moderate_rate := (b.moderate_rate.comp r).mono hr
  poly_roof := (b.poly_roof.comp r).mono hr

theorem can_pull : b.CanReindex (b.pull r u hr) r :=
  ⟨hr, fun _ => le_rfl, ⟨1, fun _ => (one_mul _).ge⟩, ⟨1, fun _ => (one_mul _).ge⟩⟩

instance [b.Simple] : (b.pull r u hr).Simple := by
  obtain ⟨K,hK⟩ := b.bounded_rate
  obtain ⟨L,hL⟩ := b.bounded_roof
  exact ⟨⟨K,fun j => hK (r j)⟩, ⟨L,fun j => hL (r j)⟩⟩
end

end PBase

namespace PMatrix

def const (F : PMatrix (End W) y x) : PMatrix (End (Formal.of W)) y x :=
  of fun i r c => Formal.constRingHom W (F i r c)

omit [Linear ℝ C] [CostCat C] in
@[simp] theorem const_apply (F : PMatrix (End W) y x) (i r c) :
    F.const i r c = Formal.constRingHom W (F i r c) := rfl

/-- Weight profile used for propagation. -/
def drop (a : ℝ) (e : PCoord y x) : ℝ :=
  max (e.dx - Real.exp (-a) * e.dy) 0

/-- Forward profile: strong decay in input depth if mapping strictly down in depth. -/
def dropF (e : PCoord y x) : ℝ :=
  if e.dy < e.dx then e.dx else 0

variable (b : PBase W I)

/-- Joint PM estimate with given decay profile, delay and constant. -/
def Bound (a : ℝ) (d : PCoord y x → ℝ) (K : ℝ) (F : PMatrix (End (Formal.of W)) y x) : Prop :=
  PMWeight (PCoord.param b.u) (fun _ => a) (fun e => K * b.roof e.i)
    (fun e => -(d e) / (K * b.rate e.i)) F.entry

def Decay (a : ℝ) (d : PCoord y x → ℝ) (F : PMatrix (End (Formal.of W)) y x) : Prop :=
  ∃ K, 1 ≤ K ∧ a ≤ K ∧ F.Bound b a d K

/-- Propagation with delay ≥ a. Includes a support interval with lower bound a. -/
def Delay (a : ℝ) (F : PMatrix (End (Formal.of W)) y x) : Prop :=
  F.Decay b a (drop a)

def Supported (F : PMatrix (End (Formal.of W)) y x) : Prop :=
  ∀ i r c, F i r c ∈ Formal.support (b.S i)

/-- Good matrix: propagation, format and support, before specifying idempotents. -/
structure Good (F : PMatrix (End (Formal.of W)) y x) : Prop where
  source : PFormat b.u x
  target : PFormat b.u y
  supported : F.Supported b
  bounded : ∃ a, F.Delay b a

end PMatrix

/-- Objects of the category, presented with a depth-diagonal static idempotent.
`l` is the family of lists (matrix indices). -/
structure PCat (b : PBase W I) where
  l : I → RList
  e : PMatrix (End W) l l
  format : PFormat b.u l
  depth : ∀ i r c, (l i).d r ≠ (l i).d c → e i r c = 0
  supported : ∀ i r c, e i r c ∈ b.S i
  weight : Weight (PCoord.param b.u) (fun _ => 0) e.entry
  idem : e * e = e

namespace PCat

variable {b : PBase W I}

/-- Morphism: propagation with some (possibly negative) delay, and support. -/
structure Hom (X Y : PCat b) where
  mat : PMatrix (End (Formal.of W)) Y.l X.l
  supported : mat.Supported b
  bounded : ∃ a, mat.Delay b a
  mat_e : mat * X.e.const = mat
  e_mat : Y.e.const * mat = mat

theorem Hom.good {X Y : PCat b} (f : Hom X Y) : f.mat.Good b :=
  ⟨X.format, Y.format, f.supported, f.bounded⟩

end PCat

end BSD.P6

end OAI.NumberTheory.BirchSwinnertonDyer
