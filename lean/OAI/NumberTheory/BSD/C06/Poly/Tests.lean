module

public import OAI.NumberTheory.BSD.C06.Poly.Defs
public import OAI.NumberTheory.BSD.C06.Poly.Pair
public import OAI.NumberTheory.BSD.C09.Wave.Phase

set_option autoImplicit false

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.EP

open scoped Quaternion

/-- Test token: axes of specified colors and a unit label, oriented from
the first axis to the second. -/
@[ext] structure Test where
  a : Axis
  b : Axis
  q : UQuat
  div_a : a.div = true
  div_b : b.div = true
  ne : a ≠ b

instance : DecidableEq Test := Classical.typeDecidableEq _

def Test.scope (t : Test) : Scope := {t.a, t.b}

def Test.diag (t : Test) (x y : ℝ) : Width :=
  x • FMat.outer t.a.row + y • FMat.outer t.b.row

def Test.op (t : Test) (x y : MarkRow) : Op := e x t.a.row * e t.b.row y

/-- A family of polynomials indexed by sets of tests.
The empty index corresponds to the original, without auxiliaries. -/
abbrev Family := Finset Test → Poly

/-- Distinct marks throughout. -/
def Bunch (T : Finset Test) : Prop :=
  (T : Set Test).Pairwise (fun t u => Disjoint t.scope u.scope)

def axes (T : Finset Test) : Scope := T.biUnion Test.scope

/-- Normalization on a single test, including the CM choice. -/
structure Single (t : Test) (P : Poly) : Prop where
  diag : ∀ x y, P (t.diag x y) = x + y
  tr : t.a.color = t.b.color →
    (e t.a.row t.b.row • P) 0 = -2 * (t.q : ℍ).re
  cm : t.a.color = .M → t.b.color = .M →
    (e (Complex.I • t.a.row) t.b.row • P) 0 =
      -2 * (star (t.q : ℍ) * Quaternion.ofComplex Complex.I).re

/-- Two-edge cycles including reading backwards. -/
structure Cycle₂ (t u : Test) (P : Poly) : Prop where
  tr : t.b.color = u.a.color → u.b.color = t.a.color →
    ((e t.b.row u.a.row * e u.b.row t.a.row) • P) 0 =
      -2 * ((u.q : ℍ) * (t.q : ℍ)).re
  aligned : t.a.color = u.a.color → t.b.color = u.b.color →
    (t.op u.a.row u.b.row • P) 0 =
      -2 * (star (u.q : ℍ) * (t.q : ℍ)).re

/-- Three-edge cycles (only the forward orientation is needed). -/
def Cycle₃ (t u v : Test) (P : Poly) : Prop :=
  t.b.color = u.a.color → u.b.color = v.a.color → v.b.color = t.a.color →
    ((e t.b.row u.a.row * e u.b.row v.a.row * e v.b.row t.a.row) • P) 0 =
      -2 * ((v.q : ℍ) * (u.q : ℍ) * (t.q : ℍ)).re

/-- Test law: the polynomials of a quaternionic test family. -/
structure QT (τ : Family) : Prop where
  «on» : ∀ ⦃T⦄, Bunch T → (τ T).On (axes T)
  split : ∀ ⦃U V⦄, Bunch (U ∪ V) → Disjoint U V →
    Split (axes U) (axes V) (τ (U ∪ V)) (τ U) (τ V)
  empty : τ ∅ = 1
  single : ∀ t, Single t (τ {t})
  cycle₂ : ∀ t u : Test, Disjoint t.scope u.scope → Cycle₂ t u (τ {t, u})
  cycle₃ : ∀ t u v : Test, Disjoint t.scope u.scope →
    Disjoint t.scope v.scope → Disjoint u.scope v.scope →
    Cycle₃ t u v (τ {t, u, v})

def Colors (K : Set Color) (s : Scope) : Prop :=
  ∀ ⦃i : Axis⦄, i ∈ s → i.div = true → i.color ∈ K

/-- A bunch avoiding a given scope and within the specified palette. -/
structure OK (K : Set Color) (b : Scope) (T : Finset Test) : Prop where
  bunch : Bunch T
  disj : Disjoint b (axes T)
  colors : Colors K (axes T)

/-- Consistent extension against a test law. The old scope is `s`.
To allow cutting down the scope after a link etc., can block a larger set `b`
from use in fresh tests. Can also restrict the palette if not all colors are
in use in the old scope. -/
structure IsXP (τ : Family) (K : Set Color) (b s : Scope) (P : Family) : Prop where
  qt : QT τ
  colors : Colors K s
  sub : s ⊆ b
  «on» : ∀ ⦃T⦄, OK K b T → (P T).On (s ∪ axes T)
  split : ∀ ⦃U V⦄, OK K b (U ∪ V) → Disjoint U V →
    Split (s ∪ axes U) (axes V) (P (U ∪ V)) (P U) (τ V)

/-- Full palette and no extra blocking. -/
abbrev XP (τ : Family) (s : Scope) (P : Family) := IsXP τ Set.univ s s P

/-! ## The reading -/

structure ReadsOn (b s : Scope) (f : Test → Poly) (W : Width) (g : QPair) : Prop where
  supp : g.On (s.filter fun i => i.div = true)
  spec : ∀ (t : Test), Disjoint b t.scope → ∀ ⦃x y : MarkRow⦄,
    RealRowIn s t.a.color x → RealRowIn s t.b.color y →
    -2 * ((t.q : ℍ) * g x.toQ y.toQ).re = (t.op x y • f t) (W.restrict s s)

def Reads (s : Scope) (f : Test → Poly) (W : Width) (g : QPair) : Prop :=
  ∃ b, ReadsOn b s f W g

/-- Extending linearly the partial reading. -/
def Reading (s : Scope) (L : (Test → Poly) →ₗ[ℝ] (Width → QPair)) : Prop :=
  ∀ f W g, Reads s f W g → L f W = g

/-- Hermitian form via singleton tests. -/
@[no_expose]
def readH (s : Scope) : (Test → Poly) →ₗ[ℝ] (Width → QPair) :=
  Classical.epsilon (Reading s)

theorem readH_spec_of_exists {s : Scope} (h : ∃ L, Reading s L) :
    Reading s (readH s) :=
  Classical.epsilon_spec h

/-- Hermitian form of a family, at width `W`. -/
def H (s : Scope) (P : Family) (W : Width) : QPair :=
  readH s (fun t => P {t}) W

/-! ## Operations -/

/-- Merge a bunch of tests into the old scope. -/
def adjoin (P : Family) (U : Finset Test) : Family :=
  fun T => P (U ∪ T)

/-- Rotation phases: fixing the auxiliary CM color. -/
def phase (r : UQuat) : Color → UQuat
  | .E => r
  | .M => 1

def Test.rotate (r : UQuat) (t : Test) : Test :=
  { t with q := phase r t.b.color * t.q * (phase r t.a.color)⁻¹ }

/-- Rotate labels. -/
def rotate (r : UQuat) (P : Family) : Family :=
  fun T => P (T.image (Test.rotate r⁻¹))

/-! ## Scope utilities -/

namespace Test

variable (t : Test) {i : Axis}

@[simp] theorem a_mem : t.a ∈ t.scope := Finset.mem_insert_self ..
@[simp] theorem b_mem : t.b ∈ t.scope := by simp [scope]

theorem mem_scope : i ∈ t.scope ↔ i = t.a ∨ i = t.b := by simp [scope]

theorem nonempty : t.scope.Nonempty := ⟨_, t.a_mem⟩

theorem allDiv : AllDiv t.scope := by
  intro i hi
  rcases t.mem_scope.mp hi with rfl | rfl
  · exact t.div_a
  · exact t.div_b

end Test

variable {t : Test} {T U V : Finset Test}

theorem scope_subset_axes (h : t ∈ T) : t.scope ⊆ axes T :=
  fun _ hi => Finset.mem_biUnion.mpr ⟨_, h, hi⟩

theorem axes_mono (h : U ⊆ V) : axes U ⊆ axes V := by
  intro i hi
  obtain ⟨_, ht, hi⟩ := Finset.mem_biUnion.mp hi
  exact scope_subset_axes (h ht) hi

@[simp] theorem axes_empty : axes ∅ = ∅ := by simp [axes]

@[simp] theorem axes_singleton (t : Test) : axes {t} = t.scope := by simp [axes]

@[simp] theorem axes_union (U V : Finset Test) :
    axes (U ∪ V) = axes U ∪ axes V := by rw [axes, axes, axes, Finset.union_biUnion]

@[simp] theorem axes_insert (t : Test) (T : Finset Test) :
    axes (insert t T) = t.scope ∪ axes T := by simp [axes]

theorem axes_allDiv (T : Finset Test) : AllDiv (axes T) := by
  intro i hi
  obtain ⟨t, _, hi⟩ := Finset.mem_biUnion.mp hi
  exact t.allDiv hi

theorem disjoint_of_axes (h : Disjoint (axes U) (axes V)) : Disjoint U V :=
  Finset.disjoint_left.mpr fun t hU hV =>
    Finset.disjoint_left.mp h (scope_subset_axes hU t.a_mem) (scope_subset_axes hV t.a_mem)

@[simp] theorem Bunch.empty : Bunch ∅ := by simp [Bunch]
@[simp] theorem Bunch.singleton (t : Test) : Bunch {t} := by simp [Bunch]

theorem Bunch.mono (h : Bunch V) (hUV : U ⊆ V) : Bunch U :=
  fun _ ht _ hu => h (hUV ht) (hUV hu)

theorem Bunch.left (h : Bunch (U ∪ V)) : Bunch U := h.mono Finset.subset_union_left
theorem Bunch.right (h : Bunch (U ∪ V)) : Bunch V := h.mono Finset.subset_union_right

theorem Bunch.disj_axes (h : Bunch (U ∪ V)) (d : Disjoint U V) :
    Disjoint (axes U) (axes V) := by
  apply Finset.disjoint_left.mpr
  intro i hi hj
  obtain ⟨t, ht, hi⟩ := Finset.mem_biUnion.mp hi
  obtain ⟨u, hu, hj⟩ := Finset.mem_biUnion.mp hj
  have ne : t ≠ u := by rintro rfl; exact Finset.disjoint_left.mp d ht hu
  exact Finset.disjoint_left.mp (h (Finset.mem_union_left _ ht) (Finset.mem_union_right _ hu) ne)
    hi hj

theorem Bunch.union (hu : Bunch U) (hv : Bunch V) (d : Disjoint (axes U) (axes V)) :
    Bunch (U ∪ V) := by
  intro t ht u hw ne
  rcases Finset.mem_union.mp ht with ht|ht <;> rcases Finset.mem_union.mp hw with hw|hw
  · exact hu ht hw ne
  · exact Disjoint.mono (scope_subset_axes ht) (scope_subset_axes hw) d
  · exact Disjoint.mono (scope_subset_axes ht) (scope_subset_axes hw) d.symm
  · exact hv ht hw ne

theorem Bunch.insert (h : Bunch T) (d : Disjoint t.scope (axes T)) :
    Bunch (insert t T) := by
  rw [← Finset.singleton_union]
  exact (Bunch.singleton _).union h (by simpa)

variable {K : Set Color} {b b' : Scope}

@[simp] theorem Colors.univ (s : Scope) : Colors Set.univ s := by simp [Colors]

theorem Colors.mono (h : Colors K b) (hs : b' ⊆ b) : Colors K b' :=
  fun _ hi => h (hs hi)

@[simp] theorem colors_union : Colors K (b ∪ b') ↔ Colors K b ∧ Colors K b' :=
  ⟨fun h => ⟨h.mono Finset.subset_union_left, h.mono Finset.subset_union_right⟩,
   fun h _ hi => (Finset.mem_union.mp hi).elim (fun hi => h.1 hi) (fun hi => h.2 hi)⟩

theorem colors_test : Colors K t.scope ↔ t.a.color ∈ K ∧ t.b.color ∈ K := by
  refine ⟨fun h => ⟨h t.a_mem t.div_a, h t.b_mem t.div_b⟩, ?_⟩
  rintro ⟨ha, hb⟩ i hi _
  rcases t.mem_scope.mp hi with rfl|rfl <;> assumption

theorem OK.empty : OK K b ∅ := ⟨.empty, by simp, by simp [Colors]⟩

theorem ok_singleton :
    OK K b {t} ↔ Disjoint b t.scope ∧ Colors K t.scope := by
  constructor
  · intro h
    simpa only [axes_singleton] using And.intro h.disj h.colors
  · rintro ⟨h, d⟩
    exact ⟨.singleton _, by simpa, by simpa⟩

theorem ok_univ :
    OK Set.univ b T ↔ Bunch T ∧ Disjoint b (axes T) :=
  ⟨fun h => ⟨h.bunch, h.disj⟩, fun ⟨h, d⟩ => ⟨h, d, .univ _⟩⟩

theorem OK.mono (h : OK K b V) (hUV : U ⊆ V) : OK K b U :=
  ⟨h.bunch.mono hUV, h.disj.mono_right (axes_mono hUV), h.colors.mono (axes_mono hUV)⟩

theorem OK.weaken (h : OK K b T) (hs : b' ⊆ b) : OK K b' T :=
  ⟨h.bunch, h.disj.mono_left hs, h.colors⟩

theorem OK.union (hu : OK K b U) (hv : OK K b V) (d : Disjoint (axes U) (axes V)) :
    OK K b (U ∪ V) :=
  ⟨hu.bunch.union hv.bunch d, by simp [hu.disj, hv.disj], by simp [hu.colors, hv.colors]⟩

/-- Existence of a test with prescribed label and colors avoiding a finite set. -/
theorem fresh (c d : Color) (q : UQuat) (s : Scope) :
    ∃ t : Test, Disjoint s t.scope ∧ t.a.color = c ∧ t.b.color = d ∧ t.q = q := by
  obtain ⟨a, ha, ea, da⟩ := exists_fresh_axis c true s
  obtain ⟨b, hb, eb, db⟩ := exists_fresh_axis d true (insert a s)
  simp only [Finset.mem_insert, not_or] at hb
  refine ⟨⟨a, b, q, da, db, Ne.symm hb.1⟩, ?_, ea, eb, rfl⟩
  change Disjoint s {a, b}
  simp [ha, hb.2]

@[simp] theorem Test.rotate_a (r : UQuat) (t : Test) : (t.rotate r).a = t.a := rfl
@[simp] theorem Test.rotate_b (r : UQuat) (t : Test) : (t.rotate r).b = t.b := rfl
@[simp] theorem Test.rotate_scope (r : UQuat) (t : Test) : (t.rotate r).scope = t.scope := rfl
@[simp] theorem Test.rotate_op (r : UQuat) (t : Test) : (t.rotate r).op = t.op := rfl

end OAI.NumberTheory.BSD.EP
