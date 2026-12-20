module

public import Mathlib.Algebra.Group.Subgroup.Lattice
public import OAI.AlgebraicGeometry.Resolution.Graded.Cox.Dot

/-!
# Cox frames and character bounds

A Cox frame assigns a character (integer degree vector) to each coordinate and
a vector of radii to each valuation. Pairing the two gives a scalar weight. A
coordinate is active if its log value attains this weight. Auxiliary variables
have unit degrees and log value zero.

`Frame.exists_ample_refinement` in `Cox.Refinement` starts with an anchored frame.
At each test and for each axis, some active coordinate has degree `-m eᵢ` for
a common positive integer `m`. The refined frame admits an `AmpleMonomial`
of the same degree at every test. Its active characters generate the integer lattice.

Consider an expression `z j = ∑ cₐ z ^ a` in which only active variables have
negative exponents. Each difference `eⱼ - a` is an admissible comparison.
For a finite family of such comparisons, `Frame.RefinesComparisons` turns a
scalar weight inequality into a degree inequality on each axis where the
refined radius is nonzero.
-/

@[expose] public section

namespace OAI.AlgebraicGeometry.Resolution.Graded.Cox

/--
Linear weights on a tuple indexed by `J`, parameterized by a set `X` of tests.
The radii `radius x : T → Γ` are additive. The resulting boundary coordinates
will have log values given by their negatives.
-/
structure Frame (X J Γ T : Type*) where
  /-- Integer character for each coordinate. -/
  degree : J → T → ℤ
  /-- Radii, to be nonnegative. -/
  radius : X → T → Γ

variable {X J Γ T : Type*}

namespace Frame

section Characters

/-- Logarithmic weight of a coordinate at a test. -/
def weight [AddCommGroup Γ] [Fintype T] (F : Frame X J Γ T) (x : X) (j : J) : Γ :=
  dot (F.degree j) (F.radius x)

/-- Characters of both coordinate and auxiliary boundary variables.
Boundary variables are dummy coordinates 1 (log value 0), given the corresponding unit degrees. -/
noncomputable def character (F : Frame X J Γ T) : J ⊕ T → T → ℤ :=
  Sum.elim F.degree unit

variable [AddCommGroup Γ] [LinearOrder Γ] [Fintype T]

/-- Active coordinates, including auxiliaries, given log values `v`. -/
def active (F : Frame X J Γ T) (v : X → J → Γ) (x : X) : Set (J ⊕ T) :=
  Sum.elim (fun j => v x j = F.weight x j) (fun t => F.radius x t = 0)

/-- Radii are nonnegative and every coordinate weight bounds its log value. -/
structure Bounds (F : Frame X J Γ T) (v : X → J → Γ) : Prop where
  radius_nonneg : 0 ≤ F.radius
  le_weight : v ≤ F.weight

/-- Initial anchoring condition. For each test and each boundary axis, there is a
coordinate attaining its bound with degree a fixed negative multiple of the unit vector. -/
def Anchored (F : Frame X J Γ T) (v : X → J → Γ) : Prop :=
  ∃ m : ℤ, 0 < m ∧ ∀ x t, ∃ j, F.degree j = (-m) • unit t ∧ v x j = F.weight x j

/-- Refinement can decrease weights but preserves coincident degrees, zero radii,
zero degrees and nonpositivity of degrees. -/
structure Refines {T' : Type*} [Fintype T']
    (G : Frame X J Γ T') (F : Frame X J Γ T) : Prop where
  weight_le : G.weight ≤ F.weight
  radius_zero : ∀ x, F.radius x = 0 → G.radius x = 0
  degree_eq : ∀ i j, F.degree i = F.degree j → G.degree i = G.degree j
  degree_zero : ∀ j, F.degree j = 0 → G.degree j = 0
  degree_nonpos : ∀ j, F.degree j ≤ 0 → G.degree j ≤ 0

variable [Fintype J]

/--
An effective monomial of degree `θ` supported on the active coordinates at `x`.
The exponent vectors `lift t` represent the standard basis characters. Multiplying
the pivot by any coordinate and dividing by the lift of its degree yields another
effective monomial of degree `θ`.
-/
structure AmpleMonomial (F : Frame X J Γ T) (v : X → J → Γ) (x : X) (θ : T → ℤ) where
  /-- Exponents of a monomial of degree `θ`. -/
  pivot : J ⊕ T → ℤ
  /-- Laurent monomials of the standard basis degrees, in active coordinates. -/
  lift : T → J ⊕ T → ℤ
  pivot_nonneg : 0 ≤ pivot
  pivot_supported : ∀ i, i ∉ F.active v x → pivot i = 0
  pivot_degree : dot pivot F.character = θ
  lift_supported : ∀ t i, i ∉ F.active v x → lift t i = 0
  lift_degree : ∀ t, dot (lift t) F.character = unit t
  shifted_nonneg : ∀ i, 0 ≤ pivot + (unit i - dot (F.character i) lift)

/-- Every test admits an ample monomial of the same strictly negative degree. -/
def HasAmpleDegree (F : Frame X J Γ T) (v : X → J → Γ) : Prop :=
  ∃ θ : T → ℤ, (∀ t, θ t < 0) ∧ ∀ x : X, Nonempty (F.AmpleMonomial v x θ)

/--
Difference vectors on which we can upgrade a scalar weight inequality.
The sum of the *positive* entries on inactive coordinates must be at most one.
-/
def AdmissibleComparison (F : Frame X J Γ T) (v : X → J → Γ) (x : X) (d : J → ℤ) : Prop :=
  ∃ j : J, ∀ i, v x i ≠ F.weight x i → d i ≤ unit j i

/--
Upgrade scalar inequalities on an input frame to componentwise character inequalities
(on the support of the output radii).
-/
def RefinesComparisons {T' : Type*}
    (G : Frame X J Γ T') (F : Frame X J Γ T) (v : X → J → Γ) (D : Set (J → ℤ)) : Prop :=
  ∀ x d, d ∈ D → F.AdmissibleComparison v x d → 0 ≤ dot d (F.weight x) →
    ∀ t, G.radius x t ≠ 0 → 0 ≤ dot d G.degree t

end Characters

section Pairings

variable (F : Frame X J Γ T)

lemma character_inl (j : J) : F.character (.inl j) = F.degree j := rfl
lemma character_inr (t : T) : F.character (.inr t) = unit t := rfl

variable [AddCommGroup Γ] [Fintype T]

lemma inl_mem_active {v : X → J → Γ} {x : X} {j : J} :
    Sum.inl j ∈ F.active v x ↔ v x j = F.weight x j := Iff.rfl

lemma inr_mem_active {v : X → J → Γ} {x : X} {t : T} :
    Sum.inr t ∈ F.active v x ↔ F.radius x t = 0 := Iff.rfl

lemma mem_active {v : X → J → Γ} {x : X} {i : J ⊕ T} :
    i ∈ F.active v x ↔ Sum.elim (v x) 0 i = dot (F.character i) (F.radius x) := by
  cases i with
  | inl j => exact Iff.rfl
  | inr t =>
    rw [inr_mem_active, character_inr, unit_dot]
    exact eq_comm

lemma dot_weight [Fintype J] (a : J → ℤ) (x : X) :
    dot a (F.weight x) = dot (dot a F.degree) (F.radius x) :=
  (dot_assoc ..).symm

variable {F} {v : X → J → Γ}

lemma Bounds.le_dot [LinearOrder Γ] (hb : F.Bounds v) (x : X) (i : J ⊕ T) :
    Sum.elim (v x) 0 i ≤ dot (F.character i) (F.radius x) := by
  cases i with
  | inl j => exact hb.le_weight x j
  | inr t => rw [character_inr, unit_dot]; exact hb.radius_nonneg x t

variable [Fintype J]

lemma Bounds.dot_le [LinearOrder Γ] [IsOrderedAddMonoid Γ]
    (hb : F.Bounds v) (x : X) {a : J ⊕ T → ℤ} (ha : 0 ≤ a) :
    dot a (Sum.elim (v x) 0) ≤ dot (dot a F.character) (F.radius x) := by
  rw [dot_assoc]
  exact dot_mono ha (hb.le_dot x)

lemma dot_active {x : X} {a : J ⊕ T → ℤ}
    (ha : ∀ i, i ∉ F.active v x → a i = 0) :
    dot a (Sum.elim (v x) 0) = dot (dot a F.character) (F.radius x) := by
  rw [dot_assoc]
  refine dot_congr fun i hi => F.mem_active.mp ?_
  exact not_not.mp (mt (ha i) hi)

namespace AmpleMonomial
variable {x : X} {θ : T → ℤ} (c : F.AmpleMonomial v x θ)

lemma dot_pivot : dot c.pivot (Sum.elim (v x) 0) = dot θ (F.radius x) := by
  rw [dot_active c.pivot_supported, c.pivot_degree]

lemma dot_lift (t : T) : dot (c.lift t) (Sum.elim (v x) 0) = F.radius x t := by
  rw [dot_active (c.lift_supported t), c.lift_degree, unit_dot]

lemma shifted_degree (i : J ⊕ T) :
    dot (c.pivot + (unit i - dot (F.character i) c.lift)) F.character = θ := by
  rw [add_dot, c.pivot_degree, sub_dot, unit_dot, dot_assoc, show
    (fun t => dot (c.lift t) F.character) = unit from funext c.lift_degree, dot_units,
    sub_self, add_zero]

end AmpleMonomial

end Pairings

/-! ## The lattice generated by active characters -/

variable [Fintype T] [AddCommGroup Γ]
variable (F : Frame X J Γ T) (v : X → J → Γ)

/-- Lattice spanned by active characters. -/
noncomputable def activeLattice (x : X) : AddSubgroup (T → ℤ) :=
  AddSubgroup.closure (F.character '' F.active v x)

lemma character_mem_activeLattice {x : X} {i : J ⊕ T} (hi : i ∈ F.active v x) :
    F.character i ∈ F.activeLattice v x :=
  AddSubgroup.subset_closure (Set.mem_image_of_mem _ hi)

/-- The active character lattice at each test has full rank over `ℚ`. -/
def FullRank : Prop := ∀ (x : X) (a : T → ℤ), ∃ n : ℤ, 0 < n ∧ n • a ∈ F.activeLattice v x

/-- Active characters span the whole lattice. -/
def GeneratesLattice : Prop := ∀ x, F.activeLattice v x = ⊤

end Frame

end OAI.AlgebraicGeometry.Resolution.Graded.Cox
