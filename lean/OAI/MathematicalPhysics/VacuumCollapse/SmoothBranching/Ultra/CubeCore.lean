module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.Base
public import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
public import Mathlib.Analysis.Normed.Module.Basic
public import Mathlib.Tactic.DefEqTransformations

/-!
# Finite-difference cubes

A way of encoding regularity estimates used in the proof. Values on cube vertices
play the role of plots; a weighted sum `Box.N` of norms of mixed differences
`cdif` controls them up to order `Box.dim`. It is submultiplicative and controls
all face restrictions.

Cubes (`Cu E`) use an implicit argument for the vertex. Nest outside-in:
`x : HC E` means `x : Hy (Cu E)`. Thus e.g.
`Ev (b.At (x = y))` and `Ev (b.N (x + y) ≤ b.N x + b.N y)` elaborate.

Under `[CIdx]` (as in `b.At`), the current vertex is `bits`. Don't introduce
another `[CIdx]` when working pointwise unless deliberately switching vertices.
`vertex s x` explicitly evaluates at `s`.
If `h : b.At p`, use `h hs` for `hs : bits ⊆ b.axes`, and `h.vertex hs` for
arbitrary `s`. After introducing a vertex (`intro i hs`), can use `beta_reduce`
to normalize the goal before rewriting.

Beware: ascription can block implicit lambda insertion. Use
`vertex s (x+1)` or `vertex s (x+1 : Cu E)`, not `vertex s (x+1 : E)`.
And watch for shadowing: `cdif s (cshift bits x)` does *not* shift by an
outer vertex; write `cdif s (cshift j.bits x)` with `j` explicit.
**Always type cube binders explicitly**, e.g.
`∀ x : Cu E, b.Aff r x → ...`. Omitting the type will often silently
infer a statement about *constant* cubes.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra

set_option autoImplicit false
@[expose] public section

noncomputable section

open Finset

/-- Cube index (vertex). Like `UIdx`, instance implicit, **no global instance**. -/
class CIdx where
  /-- Axes at which the bit is one. -/
  bits : Finset ℕ

export CIdx (bits)

/-- Cube (on every set of axes simultaneously). -/
abbrev Cu (E : Sort*) := [CIdx] → E

abbrev HC (E : Sort*) := Hy (Cu E)

variable {m r s t : Finset ℕ} {i : ℕ} {α : Sort*}

/-- Evaluation at a vertex. Use `simp only [vertex]` to beta reduce. -/
def vertex (s : Finset ℕ) (x : Cu α) : α := @x ⟨s⟩

@[simp] theorem vertex_bits (x : Cu α) [CIdx] : vertex bits x = x := rfl

@[simp] theorem vertex_const (s : Finset ℕ) (x : α) : vertex s x = x := rfl

/-- Holds on all vertices in the cube with axes `m`. -/
def OnCube (m : Finset ℕ) (p : Cu Prop) : Prop :=
  ∀ ⦃_ : CIdx⦄, bits ⊆ m → p

theorem onCube_iff {p : Cu Prop} : OnCube m p ↔ ∀ s ⊆ m, vertex s p :=
  ⟨fun h s => @h ⟨s⟩, fun h _ => h bits⟩

namespace OnCube

variable {p q : Cu Prop}

theorem mono (h : OnCube m p) (hpq : OnCube m (p → q)) : OnCube m q :=
  fun _ hs => hpq hs (h hs)

theorem subset (h : OnCube m p) (hs : s ⊆ m) : OnCube s p :=
  fun _ ht => h (ht.trans hs)

theorem vertex_eq {x y : Cu α} (h : OnCube m (x = y)) (hs : s ⊆ m) :
    vertex s x = vertex s y := @h ⟨s⟩ hs

theorem vertex (h : OnCube m p) (hs : s ⊆ m) : @p ⟨s⟩ := @h ⟨s⟩ hs

end OnCube

/-- Force bits to one. -/
def cshift (r : Finset ℕ) (x : Cu α) [CIdx] : α :=
  vertex (bits ∪ r) x

@[simp] theorem vertex_cshift (r s : Finset ℕ) (x : Cu α) :
    vertex s (cshift r x) = vertex (s ∪ r) x := rfl

@[simp] theorem cshift_empty (x : Cu α) [CIdx] : cshift ∅ x = x := by
  rw [cshift, union_empty, vertex_bits]

@[simp] theorem cshift_cshift (r s : Finset ℕ) (x : Cu α) [CIdx] :
    cshift r (cshift s x) = cshift (r ∪ s) x := by
  rw [cshift, vertex_cshift, union_assoc]; rfl

theorem OnCube.shift {p : Cu Prop} (h : OnCube m p)
    (hr : r ⊆ m) : OnCube m (cshift r p) :=
  fun _ hs => h.vertex (union_subset hs hr)

/-! ## Mixed differences -/

section Add

variable {E F : Type*} [AddCommGroup E] [AddCommGroup F]

/-- Mixed difference in directions `s`, based at ∅. -/
def cdif (s : Finset ℕ) (x : Cu E) : E :=
  ∑ t ∈ s.powerset, (-1 : ℤ) ^ (s \ t).card • vertex t x

@[simp] theorem cdif_empty (x : Cu E) :
    cdif ∅ x = vertex ∅ x := by simp [cdif]

theorem cdif_congr {x y : Cu E} (h : OnCube s (x = y)) : cdif s x = cdif s y :=
  sum_congr rfl fun t ht => by rw [h.vertex_eq (mem_powerset.mp ht)]

theorem cdif_add (s : Finset ℕ) (x y : Cu E) :
    cdif s (x + y) = cdif s x + cdif s y := by
  simp only [cdif, vertex, smul_add, sum_add_distrib]

theorem cdif_sub (s : Finset ℕ) (x y : Cu E) :
    cdif s (x - y) = cdif s x - cdif s y := by
  simp only [cdif, vertex, smul_sub, sum_sub_distrib]

@[simp] theorem cdif_neg (s : Finset ℕ) (x : Cu E) :
    cdif s (-x) = -cdif s x := by
  simp only [cdif, vertex, smul_neg, sum_neg_distrib]

@[simp] theorem cdif_zero (s : Finset ℕ) :
    cdif s 0 = (0 : E) := by
  simp only [cdif, vertex, smul_zero, sum_const_zero]

theorem map_cdif {G : Type*} [FunLike G E F] [AddMonoidHomClass G E F]
    (f : G) (s : Finset ℕ) (x : Cu E) :
    f (cdif s x) = cdif s (f x) := by
  simp only [cdif, map_sum, map_zsmul, vertex]

theorem cdif_const_smul {R : Type*} [DistribSMul R E]
    (s : Finset ℕ) (c : R) (x : Cu E) :
    cdif s (c • x) = c • cdif s x :=
  (map_cdif (DistribSMul.toAddMonoidHom E c) s x).symm

theorem cdif_sum {ι : Type*} (s : Finset ℕ) (u : Finset ι) (x : Cu (ι → E)) :
    cdif s (∑ i ∈ u, x i) = ∑ i ∈ u, cdif s (x i) := by
  simp only [cdif, vertex, smul_sum]
  rw [sum_comm]

theorem cdif_apply {ι : Type*} {G : ι → Type*} [∀ i, AddCommGroup (G i)]
    (s : Finset ℕ) (x : Cu (∀ i, G i)) (i : ι) :
    cdif s x i = cdif s (x i) :=
  map_cdif (Pi.evalAddMonoidHom G i) s x

theorem cdif_insert (hi : i ∉ s) (x : Cu E) :
    cdif (insert i s) x = cdif s (cshift {i} x) - cdif s x := by
  unfold cdif
  rw [sum_powerset_insert hi, ← sum_sub_distrib, ← sum_add_distrib]
  apply sum_congr rfl
  intro t ht
  rw [insert_sdiff_insert, sdiff_insert_of_notMem hi,
      insert_sdiff_of_notMem _ (show i ∉ t from fun h => hi (mem_powerset.mp ht h)),
      card_insert_of_notMem (show i ∉ s \ t from fun h => hi (sdiff_subset h)),
      pow_succ, mul_neg_one, neg_smul,
      vertex_cshift, union_comm, singleton_union, neg_add_eq_sub]

theorem cdif_insert' (hi : i ∉ s) (x : Cu E) :
    cdif (insert i s) x = cdif s (cshift {i} x - x) := by
  rw [cdif_insert hi, cdif_sub]

theorem cdif_singleton (i : ℕ) (x : Cu E) :
    cdif {i} x = vertex {i} x - vertex ∅ x := by
  simpa only [insert_empty_eq, cdif_empty, vertex_cshift, empty_union] using
    cdif_insert (notMem_empty i) x

/-- Ignoring a coordinate kills the mixed difference. -/
theorem cdif_eq_zero {x : Cu E} (hi : i ∈ s)
    (h : OnCube s (cshift {i} x = x)) : cdif s x = 0 := by
  rw [← insert_erase hi, cdif_insert (notMem_erase _ _),
      cdif_congr (h.subset (erase_subset ..)), sub_self]

theorem cdif_const (hs : s.Nonempty) (x : E) : cdif s x = 0 := by
  obtain ⟨_, hi⟩ := hs
  exact cdif_eq_zero hi (fun _ _ => rfl)

/-- Boolean inversion. -/
theorem sum_cdif (s : Finset ℕ) (x : Cu E) :
    ∑ t ∈ s.powerset, cdif t x = vertex s x := by
  induction s using Finset.induction_on generalizing x with
  | empty => simp
  | @insert i s hi ih =>
    rw [sum_powerset_insert hi, ← sum_add_distrib]
    have e : vertex (insert i s) x = vertex s (cshift {i} x) := by
      rw [vertex_cshift, union_comm, singleton_union]
    rw [e, ← ih]
    apply sum_congr rfl
    intro t ht
    rw [cdif_insert (show i ∉ t from fun h => hi (mem_powerset.mp ht h)), add_sub_cancel]

theorem cdif_eq_of_sum (a : Finset ℕ → E) {x : Cu E}
    (h : ∀ t ⊆ s, ∑ r ∈ t.powerset, a r = vertex t x) : cdif s x = a s := by
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    have e := h s Subset.rfl
    rw [← sum_cdif, ← add_sum_erase _ _ (mem_powerset.mpr Subset.rfl),
      ← add_sum_erase _ _ (mem_powerset.mpr Subset.rfl)] at e
    have he : ∑ r ∈ s.powerset.erase s, cdif r x = ∑ r ∈ s.powerset.erase s, a r := by
      apply sum_congr rfl
      intro r hr
      obtain ⟨hne, hr⟩ := mem_erase.mp hr
      have hrs := mem_powerset.mp hr
      exact ih r (Finset.ssubset_iff_subset_ne.mpr ⟨hrs, hne⟩) (fun t ht => h t (ht.trans hrs))
    rw [he] at e
    exact add_right_cancel e.symm

/-- Cube with prescribed mixed differences. -/
def csum {G : Type*} [AddCommMonoid G] (a : Finset ℕ → G) [CIdx] : G :=
  ∑ r ∈ bits.powerset, a r

@[simp] theorem cdif_csum (s : Finset ℕ) (a : Finset ℕ → E) :
    cdif s (csum a) = a s :=
  cdif_eq_of_sum a (fun _ _ => rfl)

/-- Mixed difference with varying anchor. -/
def cder (s : Finset ℕ) (x : Cu E) [j : CIdx] : E :=
  cdif s (cshift j.bits x)

theorem vertex_cder (r s : Finset ℕ) (x : Cu E) :
    vertex r (cder s x) = cdif s (cshift r x) := rfl

@[simp] theorem cder_empty (x : Cu E) [CIdx] : cder ∅ x = x := by
  simp only [cder, cdif_empty, vertex_cshift, empty_union, vertex_bits]

theorem cshift_cder (r s : Finset ℕ) (x : Cu E) [j : CIdx] :
    cshift r (cder s x) = cder s (cshift r x) := by
  rw [cshift, vertex_cder, cder]
  simp only [cshift_cshift]

theorem cdif_cder (h : Disjoint r s) (x : Cu E) :
    cdif r (cder s x) = cdif (r ∪ s) x := by
  induction r using Finset.induction_on generalizing x with
  | empty =>
    rw [cdif_empty, vertex_cder, empty_union]
    simp only [cshift_empty]
  | @insert i r hi ih =>
    obtain ⟨his, hrs⟩ := disjoint_insert_left.mp h
    rw [cdif_insert hi, insert_union, cdif_insert (notMem_union.mpr ⟨hi, his⟩)]
    simp only [cshift_cder, ih hrs]

theorem cder_cder (h : Disjoint r s) (x : Cu E) [CIdx] :
    cder r (cder s x) = cder (r ∪ s) x := by
  rw [cder]
  simp only [cshift_cder, cdif_cder h]
  rfl

theorem cdif_cshift (h : Disjoint s r) (x : Cu E) :
    cdif s (cshift r x) = ∑ t ∈ r.powerset, cdif (s ∪ t) x := by
  rw [← vertex_cder, ← sum_cdif]
  apply sum_congr rfl
  intro t ht
  rw [cdif_cder (h.symm.mono_left (mem_powerset.mp ht)), union_comm]

end Add

/-! ## Boxes -/

/-- Cube axes and lengths (in `(0,1]`). The lengths are given at *all* indices
to make restricting to faces easier. -/
@[ext]
structure Box where
  axes : Finset ℕ
  len : ℕ → ℝ
  pos : ∀ i, 0 < len i
  le_one : ∀ i, len i ≤ 1

namespace Box

variable (b : Box)

abbrev dim : ℕ := b.axes.card

abbrev At (p : Cu Prop) := OnCube b.axes p

def withAxes (s : Finset ℕ) : Box := { b with axes := s }

@[simp] theorem axes_withAxes (s : Finset ℕ) : (b.withAxes s).axes = s := rfl
@[simp] theorem len_withAxes (s : Finset ℕ) : (b.withAxes s).len = b.len := rfl
@[simp] theorem withAxes_axes : b.withAxes b.axes = b := rfl
@[simp] theorem withAxes_withAxes (s t : Finset ℕ) :
    (b.withAxes s).withAxes t = b.withAxes t := rfl

def erase (i : ℕ) : Box := b.withAxes (b.axes.erase i)

@[simp] theorem axes_erase (i : ℕ) : (b.erase i).axes = b.axes.erase i := rfl
@[simp] theorem len_erase (i : ℕ) : (b.erase i).len = b.len := rfl
@[simp] theorem erase_withAxes (i : ℕ) (s : Finset ℕ) :
    (b.erase i).withAxes s = b.withAxes s := rfl

theorem dim_erase_lt (hi : i ∈ b.axes) : (b.erase i).dim < b.dim :=
  card_erase_lt_of_mem hi

def unit (s : Finset ℕ) : Box := ⟨s, fun _ => 1, fun _ => one_pos, fun _ => le_rfl⟩
instance : Inhabited Box := ⟨unit ∅⟩

@[simp] theorem axes_unit (s : Finset ℕ) : (unit s).axes = s := rfl
@[simp] theorem len_unit (s : Finset ℕ) (i : ℕ) : (unit s).len i = 1 := rfl

def step (s : Finset ℕ) : ℝ := ∏ i ∈ s, b.len i

@[simp] theorem step_withAxes (s : Finset ℕ) : (b.withAxes s).step = b.step := rfl
@[simp] theorem step_erase (i : ℕ) : (b.erase i).step = b.step := rfl
@[simp] theorem step_unit (s t : Finset ℕ) : (unit s).step t = 1 := by simp [step]

theorem step_pos (s : Finset ℕ) : 0 < b.step s := prod_pos (fun i _ => b.pos i)
theorem step_nonneg (s : Finset ℕ) : 0 ≤ b.step s := (b.step_pos s).le
theorem step_le_one (s : Finset ℕ) : b.step s ≤ 1 :=
  prod_le_one₀ (fun i _ => (b.pos i).le) (fun i _ => b.le_one i)

@[simp] theorem step_empty : b.step ∅ = 1 := prod_empty
@[simp] theorem step_singleton (i : ℕ) : b.step {i} = b.len i := prod_singleton ..

theorem step_insert (hi : i ∉ s) : b.step (insert i s) = b.len i * b.step s :=
  prod_insert hi

theorem step_union (h : Disjoint s t) : b.step (s ∪ t) = b.step s * b.step t :=
  prod_union h

theorem step_mul_sdiff (ht : t ⊆ s) :
    b.step t * b.step (s \ t) = b.step s := by
  rw [← b.step_union disjoint_sdiff, union_sdiff_of_subset ht]

theorem step_anti (ht : t ⊆ s) : b.step s ≤ b.step t := by
  rw [← b.step_mul_sdiff ht]
  exact mul_le_of_le_one_right (b.step_nonneg t) (b.step_le_one _)

theorem step_mono (c : Box) (h : ∀ i ∈ s, b.len i ≤ c.len i) : b.step s ≤ c.step s :=
  prod_le_prod₀ (fun i _ => (b.pos i).le) h

theorem step_le_mul (c : Box) {R : ℝ} (h : ∀ i ∈ s, b.len i ≤ R * c.len i) :
    b.step s ≤ R ^ s.card * c.step s := by
  unfold step
  rw [← prod_const, ← prod_mul_distrib]
  exact prod_le_prod₀ (fun i _ => (b.pos i).le) h

section

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- Normalized mixed difference. -/
def coeff (s : Finset ℕ) (x : Cu E) : E := (b.step s)⁻¹ • cdif s x

theorem step_smul_coeff (s : Finset ℕ) (x : Cu E) :
    b.step s • b.coeff s x = cdif s x :=
  smul_inv_smul₀ (b.step_pos s).ne' _

theorem coeff_congr {x y : Cu E} (h : OnCube s (x = y)) :
    b.coeff s x = b.coeff s y := by
  rw [coeff, coeff, cdif_congr h]

@[simp] theorem coeff_empty (x : Cu E) :
    b.coeff ∅ x = vertex ∅ x := by simp [coeff]

@[simp] theorem coeff_withAxes (s : Finset ℕ) :
    (b.withAxes s).coeff (E := E) = b.coeff := rfl

@[simp] theorem coeff_erase (i : ℕ) :
    (b.erase i).coeff (E := E) = b.coeff := rfl

end

end Box

/-! ## Faces -/

/-- A face can also be used as a projection between boxes; see `Face.Fits`. -/
@[ext]
structure Face where
  axes : Finset ℕ
  anchor : Finset ℕ
deriving Inhabited

namespace Face

variable (f g : Face)

/-- Is a face in the cube `s`. -/
structure In (f : Face) (s : Finset ℕ) : Prop where
  axes : f.axes ⊆ s
  anchor : f.anchor ⊆ s
  disjoint : Disjoint f.axes f.anchor

/-- Projection from `c` onto a face in `b`, not increasing side lengths. -/
structure Fits (f : Face) (c b : Box) : Prop extends f.In b.axes where
  subset : f.axes ⊆ c.axes
  len : ∀ i ∈ f.axes, b.len i ≤ c.len i

def box (b : Box) : Box := b.withAxes f.axes

def map (s : Finset ℕ) : Finset ℕ := (s ∩ f.axes) ∪ f.anchor

def comp : Face := ⟨g.axes ∩ f.axes, f.map g.anchor⟩

def pull (x : Cu α) [CIdx] : α := vertex (f.map bits) x

def full (s : Finset ℕ) : Face := ⟨s, ∅⟩

@[simp] theorem axes_box (b : Box) : (f.box b).axes = f.axes := rfl
@[simp] theorem len_box (b : Box) : (f.box b).len = b.len := rfl
@[simp] theorem step_box (b : Box) : (f.box b).step = b.step := rfl

@[simp] theorem axes_comp : (f.comp g).axes = g.axes ∩ f.axes := rfl
@[simp] theorem anchor_comp : (f.comp g).anchor = f.map g.anchor := rfl

@[simp] theorem axes_full (s : Finset ℕ) : (full s).axes = s := rfl
@[simp] theorem anchor_full (s : Finset ℕ) : (full s).anchor = ∅ := rfl

theorem map_eq (hs : s ⊆ f.axes) : f.map s = s ∪ f.anchor := by
  rw [map, inter_eq_left.mpr hs]

@[simp] theorem map_full (m s : Finset ℕ) : (full m).map s = s ∩ m := by
  rw [map, axes_full, anchor_full, union_empty]

@[simp] theorem map_empty : f.map ∅ = f.anchor := by simp [map]

@[simp] theorem map_comp (s : Finset ℕ) : (f.comp g).map s = f.map (g.map s) := by
  rw [map, axes_comp, anchor_comp]
  simp only [map, union_inter_distrib_right, inter_assoc, union_assoc]

theorem vertex_pull (s : Finset ℕ) (x : Cu α) :
    vertex s (f.pull x) = vertex (f.map s) x := rfl

theorem pull_comp (x : Cu α) [CIdx] :
    (f.comp g).pull x = g.pull (f.pull x) := by
  rw [pull, map_comp]; rfl

theorem pull_eq (x : Cu α) [CIdx] (h : bits ⊆ f.axes) :
    f.pull x = cshift f.anchor x := by
  rw [pull, map_eq _ h]; rfl

theorem pull_full (x : Cu α) [CIdx] (h : bits ⊆ s) : (full s).pull x = x := by
  rw [pull, map_full, inter_eq_left.mpr h, vertex_bits]

variable {f g} {b c d : Box}

theorem In.map (hf : f.In m) (s : Finset ℕ) : f.map s ⊆ m :=
  union_subset ((inter_subset_right).trans hf.axes) hf.anchor

theorem In.pull (hf : f.In m) {p : Cu Prop} (hp : OnCube m p) [CIdx] : f.pull p :=
  hp.vertex (hf.map bits)

theorem In.comp (hf : f.In m) (hg : g.In s) : (f.comp g).In m where
  axes := inter_subset_right.trans hf.axes
  anchor := hf.map _
  disjoint := disjoint_union_right.mpr
    ⟨hg.disjoint.mono inter_subset_left inter_subset_left,
      hf.disjoint.mono_left inter_subset_right⟩

theorem Fits.comp (hf : f.Fits c b) (hg : g.Fits d c) : (f.comp g).Fits d b where
  toIn := hf.toIn.comp hg.toIn
  subset := inter_subset_left.trans hg.subset
  len i hi := (hf.len i (inter_subset_right hi)).trans (hg.len i (inter_subset_left hi))

theorem In.fits (hf : f.In b.axes) : f.Fits (f.box b) b where
  toIn := hf
  subset := Subset.rfl
  len _ _ := le_rfl

theorem full_in (hs : s ⊆ m) : (full s).In m :=
  ⟨hs, empty_subset _, disjoint_empty_right _⟩

theorem full_fits (b : Box) : (full b.axes).Fits b b :=
  (full_in Subset.rfl).fits

theorem box_comp (h : g.axes ⊆ f.axes) (b : Box) :
    (f.comp g).box b = g.box (f.box b) := by
  rw [box, axes_comp, inter_eq_left.mpr h]
  rfl

variable {E : Type*} [AddCommGroup E]

theorem cdif_pull (h : s ⊆ f.axes) (x : Cu E) :
    cdif s (f.pull x) = cdif s (cshift f.anchor x) :=
  cdif_congr (fun _ hs => f.pull_eq x (hs.trans h))

theorem cdif_pull_zero (h : ¬ s ⊆ f.axes) (x : Cu E) :
    cdif s (f.pull x) = 0 := by
  obtain ⟨i, hi, hi'⟩ := not_subset.mp h
  apply cdif_eq_zero hi
  intro _ _
  rw [cshift, vertex_pull, union_comm, singleton_union, map,
      insert_inter_of_notMem hi']
  rfl

end Face

/-! ## Cube norm -/

variable {E : Type*} [SeminormedAddCommGroup E]

namespace Box

variable (b : Box)

/-- Sum of norms of normalized mixed differences. -/
def N (x : Cu E) : ℝ :=
  ∑ s ∈ b.axes.powerset, ‖cdif s x‖ / b.step s

/-- `N` without the base point term. -/
def osc (x : Cu E) : ℝ :=
  ∑ s ∈ b.axes.powerset.erase ∅, ‖cdif s x‖ / b.step s

theorem N_congr {x y : Cu E} (h : b.At (x = y)) : b.N x = b.N y :=
  sum_congr rfl fun _ hs => by rw [cdif_congr (h.subset (mem_powerset.mp hs))]

theorem osc_congr {x y : Cu E} (h : b.At (x = y)) : b.osc x = b.osc y :=
  sum_congr rfl fun _ hs => by
    rw [cdif_congr (h.subset (mem_powerset.mp (mem_erase.mp hs).2))]

theorem N_eq (x : Cu E) : b.N x = ‖vertex ∅ x‖ + b.osc x := by
  rw [N, ← add_sum_erase _ _ (mem_powerset.mpr (empty_subset _)),
      cdif_empty, step_empty, div_one, osc]

theorem osc_nonneg (x : Cu E) : 0 ≤ b.osc x :=
  sum_nonneg fun _ _ => div_nonneg (norm_nonneg _) (b.step_nonneg _)

theorem osc_le_N (x : Cu E) : b.osc x ≤ b.N x := by
  rw [N_eq]
  exact le_add_of_nonneg_left (norm_nonneg _)

theorem N_nonneg (x : Cu E) : 0 ≤ b.N x :=
  (b.osc_nonneg x).trans (b.osc_le_N x)

@[simp] theorem osc_const (x : E) : b.osc x = 0 :=
  sum_eq_zero fun s hs => by
    rw [cdif_const (nonempty_iff_ne_empty.mpr (mem_erase.mp hs).1), norm_zero, zero_div]

@[simp] theorem N_const (x : E) : b.N x = ‖x‖ := by
  rw [N_eq, osc_const, vertex_const, add_zero]

theorem osc_sub_const (x : Cu E) (a : E) : b.osc (x - a) = b.osc x :=
  sum_congr rfl fun _ hs => by
    rw [cdif_sub, cdif_const (nonempty_iff_ne_empty.mpr (mem_erase.mp hs).1) a, sub_zero]

theorem N_sub_vertex (x : Cu E) : b.N (x - vertex ∅ x) = b.osc x := by
  rw [N_eq, osc_sub_const]
  simp only [vertex, sub_self, norm_zero, zero_add]

@[simp] theorem N_neg (x : Cu E) : b.N (-x) = b.N x := by
  simp only [N, cdif_neg, norm_neg]

@[simp] theorem osc_neg (x : Cu E) : b.osc (-x) = b.osc x := by
  simp only [osc, cdif_neg, norm_neg]

theorem N_add_le (x y : Cu E) : b.N (x + y) ≤ b.N x + b.N y := by
  unfold N
  rw [← sum_add_distrib]
  apply sum_le_sum
  intro s _
  rw [cdif_add, ← add_div]
  exact div_le_div_of_nonneg_right (norm_add_le ..) (b.step_nonneg _)

theorem osc_add_le (x y : Cu E) : b.osc (x + y) ≤ b.osc x + b.osc y := by
  rw [← N_sub_vertex, ← N_sub_vertex, ← N_sub_vertex]
  simp only [vertex, add_sub_add_comm]
  exact b.N_add_le ..

theorem N_sub_le (x y : Cu E) : b.N (x - y) ≤ b.N x + b.N y := by
  simpa only [sub_eq_add_neg, N_neg] using b.N_add_le x (-y)

theorem osc_sub_le (x y : Cu E) : b.osc (x - y) ≤ b.osc x + b.osc y := by
  simpa only [sub_eq_add_neg, osc_neg] using b.osc_add_le x (-y)

theorem cdif_div_le (hs : s ⊆ b.axes) (x : Cu E) :
    ‖cdif s x‖ / b.step s ≤ b.N x :=
  single_le_sum (fun t _ => div_nonneg (norm_nonneg (cdif t x)) (b.step_nonneg t))
    (mem_powerset.mpr hs)

theorem cdif_le (hs : s ⊆ b.axes) (x : Cu E) :
    ‖cdif s x‖ ≤ b.N x * b.step s :=
  (div_le_iff₀ (b.step_pos _)).mp (b.cdif_div_le hs x)

theorem cdif_div_le_osc (hs : s ⊆ b.axes) (hs' : s.Nonempty) (x : Cu E) :
    ‖cdif s x‖ / b.step s ≤ b.osc x :=
  single_le_sum (fun t _ => div_nonneg (norm_nonneg (cdif t x)) (b.step_nonneg t))
    (mem_erase.mpr ⟨hs'.ne_empty, mem_powerset.mpr hs⟩)

theorem cdif_le_osc (hs : s ⊆ b.axes) (hs' : s.Nonempty) (x : Cu E) :
    ‖cdif s x‖ ≤ b.osc x * b.step s :=
  (div_le_iff₀ (b.step_pos _)).mp (b.cdif_div_le_osc hs hs' x)

theorem N_le {x : Cu E} {R : ℝ}
    (h : ∀ s ⊆ b.axes, ‖cdif s x‖ ≤ R * b.step s) :
    b.N x ≤ 2 ^ b.dim * R := by
  calc b.N x
    _ ≤ ∑ _s ∈ b.axes.powerset, R := sum_le_sum fun s hs =>
        (div_le_iff₀ (b.step_pos s)).mpr (h s (mem_powerset.mp hs))
    _ = _ := by simp [dim]

theorem osc_le {x : Cu E} {R : ℝ} (hR : 0 ≤ R)
    (h : ∀ s ⊆ b.axes, s.Nonempty → ‖cdif s x‖ ≤ R * b.step s) :
    b.osc x ≤ 2 ^ b.dim * R := by
  rw [← N_sub_vertex]
  apply b.N_le
  intro s hs
  obtain rfl | hne := s.eq_empty_or_nonempty
  · simpa only [step_empty, mul_one, cdif_empty, vertex, sub_self, norm_zero]
  · rw [cdif_sub, cdif_const hne (vertex ∅ x), sub_zero]
    exact h s hs hne

section

variable [NormedSpace ℝ E]

theorem norm_coeff (s : Finset ℕ) (x : Cu E) :
    ‖b.coeff s x‖ = ‖cdif s x‖ / b.step s := by
  rw [coeff, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos (b.step_pos s),
      div_eq_inv_mul]

theorem coeff_le (hs : s ⊆ b.axes) (x : Cu E) :
    ‖b.coeff s x‖ ≤ b.N x := by
  rw [norm_coeff]; exact b.cdif_div_le hs x

theorem coeff_le_osc (hs : s ⊆ b.axes) (hs' : s.Nonempty) (x : Cu E) :
    ‖b.coeff s x‖ ≤ b.osc x := by
  rw [norm_coeff]; exact b.cdif_div_le_osc hs hs' x

theorem N_eq_sum (x : Cu E) :
    b.N x = ∑ s ∈ b.axes.powerset, ‖b.coeff s x‖ := by
  simp only [N, norm_coeff]

end

/-! ## Restriction, length change and peeling an axis -/

theorem osc_empty (h : b.axes = ∅) (x : Cu E) : b.osc x = 0 := by
  simp [osc, h]

theorem N_empty (h : b.axes = ∅) (x : Cu E) : b.N x = ‖vertex ∅ x‖ := by
  rw [N_eq, osc_empty b h, add_zero]

private theorem N_le_mul_aux (c : Box) {R : ℝ} (hR : 0 ≤ R)
    (ha : c.axes ⊆ b.axes) (x : Cu E)
    (h : ∀ s ⊆ c.axes, cdif s x ≠ 0 → b.step s ≤ R * c.step s) :
    c.N x ≤ R * b.N x := by
  unfold N
  rw [mul_sum]
  refine (sum_le_sum ?_).trans (sum_le_sum_of_subset_of_nonneg (powerset_mono.mpr ha)
    (fun s _ _ => mul_nonneg hR (div_nonneg (norm_nonneg _) (b.step_nonneg s))))
  intro s hs
  by_cases hz : cdif s x = 0
  · simp [hz]
  rw [← mul_div_assoc, div_le_div_iff₀ (c.step_pos s) (b.step_pos s),
      mul_comm R, mul_assoc]
  exact mul_le_mul_of_nonneg_left (h s (mem_powerset.mp hs) hz) (norm_nonneg _)

theorem N_le_mul (c : Box) {R : ℝ} (hR : 1 ≤ R) (ha : c.axes ⊆ b.axes)
    (h : ∀ i ∈ c.axes, b.len i ≤ R * c.len i) (x : Cu E) :
    c.N x ≤ R ^ c.dim * b.N x := by
  apply b.N_le_mul_aux c (pow_nonneg (zero_le_one.trans hR) _) ha
  intro s hs _
  exact (b.step_le_mul c (fun i hi => h i (hs hi))).trans
    (mul_le_mul_of_nonneg_right
      (pow_le_pow_right₀ hR (card_le_card hs)) (c.step_nonneg s))

theorem osc_le_mul (c : Box) {R : ℝ} (hR : 1 ≤ R) (ha : c.axes ⊆ b.axes)
    (h : ∀ i ∈ c.axes, b.len i ≤ R * c.len i) (x : Cu E) :
    c.osc x ≤ R ^ c.dim * b.osc x := by
  rw [← N_sub_vertex, ← N_sub_vertex]
  exact b.N_le_mul c hR ha h _

theorem osc_le_mul_small (c : Box) {R : ℝ} (hR : 0 ≤ R) (hR' : R ≤ 1)
    (ha : c.axes ⊆ b.axes) (h : ∀ i ∈ c.axes, b.len i ≤ R * c.len i) (x : Cu E) :
    c.osc x ≤ R * b.osc x := by
  rw [← N_sub_vertex, ← N_sub_vertex]
  apply b.N_le_mul_aux c hR ha
  intro s hs hne
  obtain rfl | hs' := s.eq_empty_or_nonempty
  · simp [vertex] at hne
  exact (b.step_le_mul c (fun i hi => h i (hs hi))).trans
    (mul_le_mul_of_nonneg_right
      (pow_le_of_le_one hR hR' hs'.card_pos.ne') (c.step_nonneg s))

theorem N_mono (c : Box) (ha : c.axes ⊆ b.axes)
    (h : ∀ i ∈ c.axes, b.len i ≤ c.len i) (x : Cu E) : c.N x ≤ b.N x := by
  simpa only [one_pow, one_mul] using b.N_le_mul c le_rfl ha
    (by simpa only [one_mul]) x

theorem osc_mono (c : Box) (ha : c.axes ⊆ b.axes)
    (h : ∀ i ∈ c.axes, b.len i ≤ c.len i) (x : Cu E) : c.osc x ≤ b.osc x := by
  rw [← N_sub_vertex, ← N_sub_vertex]
  exact b.N_mono c ha h _

theorem N_withAxes_le (h : s ⊆ b.axes) (x : Cu E) :
    (b.withAxes s).N x ≤ b.N x :=
  b.N_mono (b.withAxes s) h (fun _ _ => le_rfl) _

theorem osc_withAxes_le (h : s ⊆ b.axes) (x : Cu E) :
    (b.withAxes s).osc x ≤ b.osc x :=
  b.osc_mono (b.withAxes s) h (fun _ _ => le_rfl) _

/-- Peeling an axis. -/
theorem N_peel (hi : i ∈ b.axes) (x : Cu E) :
    b.N x = (b.erase i).N x + (b.erase i).N (cshift {i} x - x) / b.len i := by
  unfold N
  rw [← insert_erase hi, sum_powerset_insert (notMem_erase _ _),
      div_eq_mul_inv _ (b.len i), sum_mul, axes_erase, step_erase]
  congr 1
  apply sum_congr rfl
  intro s hs
  have his : i ∉ s := fun h => notMem_erase _ _ (mem_powerset.mp hs h)
  rw [cdif_insert' his, step_insert _ his, ← div_eq_mul_inv, div_div, mul_comm]

theorem osc_peel (hi : i ∈ b.axes) (x : Cu E) :
    b.osc x = (b.erase i).osc x + (b.erase i).N (cshift {i} x - x) / b.len i := by
  have e := b.N_peel hi x
  rw [N_eq, N_eq, add_assoc] at e
  exact add_left_cancel e

theorem N_cshift_singleton_le (hi : i ∈ b.axes) (x : Cu E) :
    b.N (cshift {i} x) ≤ b.N x := by
  rw [b.N_peel hi, b.N_peel hi x]
  simp only [cshift_cshift, union_idempotent, sub_self, N_const, norm_zero, zero_div, add_zero]
  calc (b.erase i).N (cshift {i} x)
    _ ≤ (b.erase i).N x + (b.erase i).N (cshift {i} x - x) := by
      simpa only [add_sub_cancel] using
        (b.erase i).N_add_le x (cshift {i} x - x)
    _ ≤ _ := add_le_add le_rfl
      (le_div_self ((b.erase i).N_nonneg _) (b.pos i) (b.le_one i))

theorem N_cshift_le (h : r ⊆ b.axes) (x : Cu E) :
    b.N (cshift r x) ≤ b.N x := by
  induction r using Finset.induction_on with
  | empty => simp
  | @insert i r _ ih =>
    obtain ⟨hi, hr⟩ := insert_subset_iff.mp h
    refine le_trans ?_ (ih hr)
    simpa only [cshift_cshift, singleton_union] using
      b.N_cshift_singleton_le hi (cshift r x)

theorem osc_cshift_le (h : r ⊆ b.axes) (x : Cu E) :
    b.osc (cshift r x) ≤ b.osc x := by
  rw [← b.N_sub_vertex x, ← b.osc_sub_const _ (vertex ∅ x)]
  exact (b.osc_le_N _).trans (b.N_cshift_le h (x - vertex ∅ x))

theorem vertex_le (h : s ⊆ b.axes) (x : Cu E) :
    ‖vertex s x‖ ≤ b.N x := by
  refine le_trans ?_ (b.N_cshift_le h x)
  rw [N_eq, vertex_cshift, empty_union]
  exact le_add_of_nonneg_right (b.osc_nonneg _)

theorem vertex_sub_le (h : s ⊆ b.axes) (x : Cu E) :
    ‖vertex s x - vertex ∅ x‖ ≤ b.osc x := by
  rw [← N_sub_vertex]
  exact b.vertex_le h (x - vertex ∅ x)

end Box

namespace Face

variable {f : Face} {b c : Box}

theorem N_pull_eq (h : f.axes ⊆ b.axes) (x : Cu E) :
    b.N (f.pull x) = (f.box b).N (cshift f.anchor x) := by
  unfold Box.N
  rw [← sum_subset (powerset_mono.mpr h)]
  · apply sum_congr rfl
    intro s hs
    rw [cdif_pull (mem_powerset.mp hs), step_box]
  · intro s _ hs
    rw [mem_powerset] at hs
    rw [cdif_pull_zero hs, norm_zero, zero_div]

theorem Fits.N_le (h : f.Fits c b) (x : Cu E) :
    c.N (f.pull x) ≤ b.N x := by
  rw [N_pull_eq h.subset]
  exact (b.N_mono (f.box c) h.axes h.len _).trans (b.N_cshift_le h.anchor x)

theorem Fits.osc_le (h : f.Fits c b) (x : Cu E) :
    c.osc (f.pull x) ≤ b.osc x := by
  rw [← b.N_sub_vertex x, ← c.osc_sub_const _ (vertex ∅ x)]
  exact (c.osc_le_N _).trans (h.N_le (x - vertex ∅ x))

theorem In.N_le (h : f.In b.axes) (x : Cu E) :
    (f.box b).N (f.pull x) ≤ b.N x := h.fits.N_le x

theorem In.osc_le (h : f.In b.axes) (x : Cu E) :
    (f.box b).osc (f.pull x) ≤ b.osc x := h.fits.osc_le x

end Face

/-! ## Affine test cubes -/

def affCu {G : Type*} [AddCommMonoid G] (z : G) (v : ℕ → G) : Cu G :=
  z + ∑ i ∈ bits, v i

namespace Box

variable (b : Box)

def Aff (r : ℝ) (x : Cu E) : Prop :=
  ∃ (z : E) (v : ℕ → E), (∀ i ∈ b.axes, ‖v i‖ ≤ r * b.len i) ∧ b.At (x = affCu z v)

/-- Maximum side length (zero in dimension zero). -/
def mesh : ℝ :=
  (insert 0 (b.axes.image b.len)).max' (insert_nonempty ..)

theorem mesh_le_iff {η : ℝ} : b.mesh ≤ η ↔ 0 ≤ η ∧ ∀ i ∈ b.axes, b.len i ≤ η := by
  simp [mesh, max'_le_iff]

theorem mesh_nonneg : 0 ≤ b.mesh := (b.mesh_le_iff.mp le_rfl).1

theorem len_le_mesh (hi : i ∈ b.axes) : b.len i ≤ b.mesh :=
  (b.mesh_le_iff.mp le_rfl).2 i hi

theorem mesh_le_one : b.mesh ≤ 1 := b.mesh_le_iff.mpr ⟨zero_le_one, fun i _ => b.le_one i⟩

end Box

/-- Bound for mixed differences on affine cubes. -/
def AxBound {F : Type*} [SeminormedAddCommGroup F] (n : ℕ) (s : Set E)
    (r η : ℝ) (M : ℕ → ℝ) (f : E → F) : Prop :=
  ∀ b : Box, b.dim ≤ n → b.mesh ≤ η → ∀ x : Cu E, b.Aff r x → b.At (x ∈ s) →
    ‖cdif b.axes (f x)‖ ≤ M b.dim * b.step b.axes

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra
