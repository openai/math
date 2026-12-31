module

public import OAI.NumberTheory.Langlands.DG.Tw
public import OAI.NumberTheory.Langlands.DG.Lin

/-!
# Linear complexes

Wrappers to operate `tw (lin C)` in familiar terms over `C`. Cells stored
with a shift; `A.cell i` sits in cohomological degree `-A.shift i`.

* `cpx C := tw (lin C)`. Homotopy category `(cpx C).Obj`.
* For `A : (cpx C).Obj`, use `A.idx`, `A.shift`, `A.cell`, `A.d`,
  `A.d_zero` (grading), `A.d_sq`.
* `cpx.mk` to build complexes; `cpx.z` to build a 0-cycle and `cpx.cl`
  its class in homotopy.
* `cpx.map` prolongs an additive functor.

See other files for laws, stupid triangles, etc.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.DG

open _root_.CategoryTheory
universe u v

variable (C : Type u) [Category.{0} C] [Preadditive C] [Linear ℚ C]

/-- Dg category of bounded cochain complexes on a ℚ-linear category. -/
abbrev cpx := tw (lin C)

variable {C}

namespace tw.Object

variable (A : (cpx C).Obj)

/-- The cells (individual summands), before shift. -/
@[instance_reducible] def cell (i : A.idx) : C := A.term i

/-- The differential. -/
def d (i j : A.idx) : A.cell i ⟶ A.cell j := A.δ i j

theorem d_zero (i j : A.idx) (h : A.shift i ≠ A.shift j + 1) : A.d i j = 0 := by
  by_contra h'
  have : 1 + A.shift j - A.shift i = 0 := (A.good.deg i j).unique (lin.deg ..) h'
  omega

theorem d_sq (i j : A.idx) : ∑ k, A.d i k ≫ A.d k j = 0 := by
  have t := (tw.good_iff.mp A.good).2.1 i j
  rw [lin.d, smul_zero, zero_add] at t
  exact t

end tw.Object

/-- Underlying matrix of a morphism of complexes. -/
abbrev cmat (A B : (cpx C).Obj) := ∀ i j, A.cell i ⟶ B.cell j

namespace cpx

open CategoryTheory.Langlands

private theorem deg_of_zero {a b : (lin C).Obj} {f : (lin C).hom a b} {n s t : ℤ}
    (h : s ≠ t + n → f = 0) : Deg (n + t - s) f := by
  by_cases e : s = t + n
  · rw [e, add_comm, sub_self]
    exact lin.deg ..
  rw [h e]
  exact Deg.zero ..

/-- Construct a complex. -/
@[instance_reducible] def mk (I : Fidx) (X : I → C) (s : I → ℤ) (d : ∀ i j, X i ⟶ X j)
    (h : ∀ i j, s i ≠ s j + 1 → d i j = 0)
    (dd : ∀ i j, ∑ k, d i k ≫ d k j = 0) : (cpx C).Obj :=
  ⟨⟨I, X, s⟩, d, by
    erw [tw.good_iff]
    refine ⟨fun i j => deg_of_zero (h i j), ?_, s, ?_⟩
    · intro i j
      erw [lin.d, smul_zero, zero_add]
      exact dd i j
    · intro i j hij
      exact h i j (by omega)⟩

/-- Chain map equations for a matrix. -/
structure ChainMap (A B : (cpx C).Obj) (f : cmat A B) : Prop where
  grade (i j) : A.shift i ≠ B.shift j → f i j = 0
  comm (i j) :
    ∑ k, f i k ≫ B.d k j =
    ∑ k, A.d i k ≫ f k j

variable {A B : (cpx C).Obj}

theorem baseD_eq_zero (f : tw.Arr A B) : tw.baseD f = 0 := by
  funext i j
  change sign _ • ((lin C).hom _ _).d _ = 0
  rw [lin.d, smul_zero]

theorem deg_iff (n) (f : cmat A B) :
    tw.MDeg n (f : tw.Arr A B) ↔ ∀ i j, A.shift i ≠ B.shift j + n → f i j = 0 := by
  constructor
  · intro h i j e
    by_contra hf
    have := (h i j).unique (lin.deg ..) hf
    omega
  · exact fun h i j => deg_of_zero (h i j)

theorem closed_iff (f : cmat A B) :
    tw.Closed A B f ↔ ChainMap A B f := by
  erw [tw.Closed, baseD_eq_zero, zero_add, deg_iff]
  simp only [add_zero]
  constructor
  · rintro ⟨gd, cm⟩
    exact ⟨gd, fun i j => congrFun (congrFun cm i) j⟩
  · exact fun h => ⟨h.grade, funext fun i => funext (h.comm i)⟩

variable (A B)

/-- Build a 0-cycle from a chain map. -/
@[instance_reducible] def z (f : cmat A B) (h : ChainMap A B f) : (cpx C).Z A B :=
  tw.z _ _ _ ((closed_iff f).mpr h)

/-- Homotopy class of a chain map. -/
def cl (f : cmat A B) (h : ChainMap A B f) : A ⟶ B := (cpx C).π (z A B f h)

variable {A B}

theorem exists_chain (k : A ⟶ B) :
    ∃ (f : cmat A B) (h : ChainMap A B f), cl A B f h = k := by
  obtain ⟨f, rfl⟩ := (cpx C).π_surjective k
  exact ⟨f.1, (closed_iff _).mp (tw.closed f), rfl⟩

variable (C)

/-- Single cell in degree zero. -/
@[instance_reducible] def single (X : C) : (cpx C).Obj :=
  tw.single (lin C) X

/-- Inclusion of degree-zero complexes. -/
@[instance_reducible] def ι : C ⥤ (cpx C).Obj :=
  { lin.ι C ⋙ (tw.ι (lin C)).h with obj := single C }

theorem ι_obj (X) : (ι C).obj X = single C X := rfl

instance : (ι C).Additive :=
  inferInstanceAs ((lin.ι C ⋙ (tw.ι (lin C)).h).Additive)

variable {C} {D : Type v} [Category.{0} D] [Preadditive D] [Linear ℚ D]
variable (F : C ⥤ D) [F.Additive]

/-- Prolong an additive functor to complexes. Explicit object for reduction. -/
@[instance_reducible]
def map : Strict (cpx C) (cpx D) :=
  { (lin.map F).tw with
    obj := fun A =>
      ⟨⟨A.idx, fun i => F.obj (A.cell i), A.shift⟩,
       fun i j => F.map (A.d i j),
       ((lin.map F).tw.obj A).good⟩ }

theorem map_def : map F = (lin.map F).tw := rfl

variable (A B)

theorem cell_map (i) : ((map F).obj A).cell i = F.obj (A.cell i) := rfl
theorem d_map (i j) : ((map F).obj A).d i j = F.map (A.d i j) := rfl

variable {A B}

theorem ChainMap.map {f : cmat A B} (h : ChainMap A B f) :
    ChainMap ((map F).obj A) ((map F).obj B) (fun i j => F.map (f i j)) :=
  (closed_iff _).mp (tw.closed ((cpx.map F).zmap (z A B f h)))

theorem map_cl (f : cmat A B) (h : ChainMap A B f) :
    (map F).h.map (cl A B f h) =
      cl ((map F).obj A) ((map F).obj B) _ (ChainMap.map F h) := by
  rw [cl, Strict.h_map_π]
  rfl

end cpx

end OAI.NumberTheory.Langlands.DG
