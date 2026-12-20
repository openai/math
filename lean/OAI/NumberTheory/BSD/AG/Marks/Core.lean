module

public import OAI.NumberTheory.BSD.AG.Widths.Basic
public import OAI.NumberTheory.BSD.Base
public import Mathlib.Algebra.Algebra.Pi
public import Mathlib.Algebra.Algebra.Operations

@[expose] public section
noncomputable section
open scoped Classical

namespace OAI.NumberTheory.BSD

/-- A point used to evaluate marker sections. `scope` and `code` are for
encoding an arbitrary finite tuple of fully divided points. `coord`
gives the actual coordinates on all axes in terms of that tuple.
The type is deliberately even independent of the choice of E. -/
@[ext] structure MarkPoint where
  scope : Scope
  code : Axis → ℚ → Kalg × Kalg × Kalg
  coord : Width
  divided : AllDiv scope
  rat : RatBlock coord
  cols : coord.Cols scope

/-- Apply substitution matrix to the coordinates of a point. The
behavior is specified for rational substitution matrices (`RatBlock`). -/
def MarkPoint.sub (A : Width) (p : MarkPoint) : MarkPoint :=
  if h : RatBlock (A * p.coord) ∧ (A * p.coord).Cols p.scope then
    { p with coord := A * p.coord, rat := h.1, cols := h.2 }
  else p

@[simp] theorem MarkPoint.scope_sub (A : Width) (p : MarkPoint) :
    (p.sub A).scope = p.scope := by unfold MarkPoint.sub; split <;> rfl

@[simp] theorem MarkPoint.code_sub (A : Width) (p : MarkPoint) :
    (p.sub A).code = p.code := by unfold MarkPoint.sub; split <;> rfl

/-- Scalar functions on marker points.
We do not impose any support, degree or section conditions here. -/
abbrev MarkVal := MarkPoint → Kalg

def pullM (A : Width) : MarkVal →ₐ[Kalg] MarkVal where
  toFun s p := s (p.sub A)
  map_zero' := rfl
  map_add' _ _ := rfl
  map_one' := rfl
  map_mul' _ _ := rfl
  commutes' _ := rfl

@[simp] theorem pullM_apply (A : Width) (s : MarkVal) (p : MarkPoint) :
    pullM A s p = s (p.sub A) := rfl

/-- Nowhere simultaneously vanishing on marker points. -/
def NoBase (s t : MarkVal) : Prop :=
  ∀ p, s p ≠ 0 ∨ t p ≠ 0

theorem NoBase.pullM {s t : MarkVal} (h : NoBase s t) (A : Width) :
    NoBase (pullM A s) (pullM A t) :=
  fun p => h (p.sub A)

/-- A raw marker value only uses a given scope. -/
def MarkVal.In (s : MarkVal) (J : Scope) : Prop :=
  ∀ p q : MarkPoint, p.scope = q.scope → p.code = q.code →
    (∀ i ∈ J, ∀ j, p.coord i j = q.coord i j) → s p = s q

theorem MarkVal.In.mono {s : MarkVal} {I J : Scope} (h : s.In I) (hIJ : I ⊆ J) :
    s.In J :=
  fun p q h1 h2 h3 => h p q h1 h2 (fun _ hi => h3 _ (hIJ hi))

theorem MarkVal.In.mul {s t : MarkVal} {J : Scope} (hs : s.In J) (ht : t.In J) :
    MarkVal.In (s*t) J :=
  fun p q h₁ h₂ h₃ => congrArg₂ (·*·) (hs p q h₁ h₂ h₃) (ht p q h₁ h₂ h₃)

theorem MarkVal.In.add {s t : MarkVal} {J : Scope} (hs : s.In J) (ht : t.In J) :
    MarkVal.In (s+t) J :=
  fun p q h₁ h₂ h₃ => congrArg₂ (·+·) (hs p q h₁ h₂ h₃) (ht p q h₁ h₂ h₃)


/-- Origin. The tuple index is empty. -/
instance : Zero MarkPoint :=
  ⟨{ scope := ∅, code := 0, coord := 0
     divided := by simp [AllDiv]
     rat := { cross := by simp, real := by simp, rat := by simp }
     cols := .zero }⟩

instance : Inhabited MarkPoint := ⟨0⟩

@[simp] theorem MarkPoint.sub_zero (A : Width) : MarkPoint.sub A 0 = 0 := by
  unfold sub; split
  · refine MarkPoint.ext rfl rfl ?_
    exact mul_zero A
  · rfl

variable {A B : Width} {s : MarkVal} {J : Scope}

theorem MarkPoint.coord_sub (hA : RatBlock A) (p : MarkPoint) :
    (p.sub A).coord = A * p.coord := by
  unfold sub
  rw [dite_eq_left (show _ ∧ _ from ⟨hA.mul p.rat, p.cols.mul⟩)]

theorem MarkPoint.sub_sub (hA : RatBlock A) (hB : RatBlock B) (p : MarkPoint) :
    (p.sub B).sub A = p.sub (A * B) :=
  MarkPoint.ext (by simp) (by simp) (by rw [coord_sub hA, coord_sub hB, coord_sub (hA.mul hB),
    FMat.mul_assoc])

theorem pullM_pullM (hA : RatBlock A) (hB : RatBlock B) (s : MarkVal) :
    pullM B (pullM A s) = pullM (A * B) s := by
  funext p
  simp only [pullM_apply, MarkPoint.sub_sub hA hB]

theorem MarkVal.In.pullM_congr (hs : s.In J) (hA : RatBlock A) (hB : RatBlock B)
    (h : ∀ i ∈ J, ∀ j, A i j = B i j) : pullM A s = pullM B s := by
  funext p
  refine hs (p.sub A) (p.sub B) (by simp) (by simp) fun i hi j => ?_
  rw [MarkPoint.coord_sub hA, MarkPoint.coord_sub hB, FMat.mul_apply, FMat.mul_apply]
  simp only [h i hi]

theorem pullM_in (hA : RatBlock A) (hc : A.Cols J) (s : MarkVal) : MarkVal.In (pullM A s) J := by
  intro p q h₁ h₂ h
  suffices p.sub A = q.sub A by simp [this]
  refine MarkPoint.ext (by simpa) (by simpa) (FMat.ext fun i j => ?_)
  rw [MarkPoint.coord_sub hA, MarkPoint.coord_sub hA, hc.mul_apply, hc.mul_apply]
  exact Finset.sum_congr rfl fun k hk => by rw [h k hk]

private theorem projRat (J : Scope) : RatBlock (projW J) where
  cross := by
    intro i j h
    have : i ≠ j := fun e => h (congrArg _ e)
    simp [projW, FMat.proj_apply, this]
  real := by
    intro i j h
    rw [FMat.proj_apply]
    split <;> simp
  rat := by
    intro i j
    rw [FMat.proj_apply]
    split <;> simp

theorem MarkVal.In.pullM_proj (hs : s.In J) : pullM (projW J) s = s := by
  funext p
  refine hs _ _ (by simp) (by simp) fun i hi j => ?_
  rw [MarkPoint.coord_sub (projRat J), FMat.proj_mul_apply, ite_eq_left hi]

theorem pullM_proj_eq_iff : pullM (projW J) s = s ↔ s.In J :=
  ⟨fun h => h ▸ pullM_in (projRat J) FMat.In.proj.2 s, MarkVal.In.pullM_proj⟩

end OAI.NumberTheory.BSD
