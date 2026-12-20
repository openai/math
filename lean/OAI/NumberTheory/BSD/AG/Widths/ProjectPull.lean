module

public import OAI.NumberTheory.BSD.AG.Widths.Restrict
public import OAI.NumberTheory.BSD.AG.Widths.Project

/-!
# Naturality of projection
-/

@[expose] public section

set_option autoImplicit false
noncomputable section

open scoped ComplexOrder

namespace OAI.NumberTheory.BSD

open FMat

variable {I J : Scope} {i j k l : Axis} {A W : Width}

lemma projectEntries_apply (W : Width) (i j : Axis) :
    projectEntries W i j = projectEntry i j (W i j) := rfl

private lemma div_compat (h : RealSubst A)
    (hi : A k i ≠ 0) (hj : A l j ≠ 0) (d : k = l ∨ (k.div ∧ l.div)) :
    i = j ∨ (i.div ∧ j.div) := by
  rcases d with rfl | ⟨dk, dl⟩
  · by_cases e : i = j
    · exact .inl e
    right
    exact ⟨Bool.eq_true_of_not_eq_false fun di => hj (h.ordinary di e hi),
           Bool.eq_true_of_not_eq_false fun dj => hi (h.ordinary dj (Ne.symm e) hj)⟩
  · right
    exact ⟨Bool.eq_true_of_not_eq_false fun di => hi (h.lower dk di),
           Bool.eq_true_of_not_eq_false fun dj => hj (h.lower dl dj)⟩

lemma projectEntry_pull (h : RealSubst A) (h' : RealSubst (star A)) (z : ℂ) :
    projectEntry i j (star (A k i) * z * A l j) =
      star (A k i) * projectEntry k l z * A l j := by
  by_cases hi : A k i = 0
  · simp [hi]
  by_cases hj : A l j = 0
  · simp [hj]
  have d : (i = j ∨ (i.div ∧ j.div)) ↔ (k = l ∨ (k.div ∧ l.div)) :=
    ⟨div_compat h' (by simpa) (by simpa), div_compat h hi hj⟩
  simp only [projectEntry, ← h.same_color hi, ← h.same_color hj, d]
  split
  · rename_i e
    split
    · rename_i ek
      have el := e.1.symm.trans ek
      apply Complex.ext <;> simp [h.real ek, h.real el]
    · rfl
  · simp

lemma projectEntries_pullW (h : RealSubst A) (h' : RealSubst (star A)) (W : Width) :
    projectEntries (pullW A W) = pullW A (projectEntries W) := by
  obtain ⟨_, hs⟩ := A.exists_rows
  ext1 i j
  simp only [projectEntries_apply, hs.pullW_apply, map_sum, projectEntry_pull h h']

/-- Equivariant for substitutions compatible in both directions.
E.g. between all-divided scopes; or for renaming. -/
lemma projectWidth_pullW (h : RealSubst A) (h' : RealSubst (star A)) (W : Width) :
    projectWidth (pullW A W) = pullW A (projectWidth W) := by
  rw [projectWidth_def, projectWidth_def, projectEntries_pullW h h', star_pullW,
    pullW_smul, pullW_add]

lemma projectWidth_pullW_of_allDiv (h : Block A) (hs : A.On I J)
    (di : AllDiv I) (dj : AllDiv J) (W : Width) :
    projectWidth (pullW A W) = pullW A (projectWidth W) :=
  projectWidth_pullW (dj.realSubst h hs.2) (di.realSubst h.star hs.adj.2) W

lemma projectWidth_restrict (W : Width) (J : Scope) :
    projectWidth (W.restrict J J) = (projectWidth W).restrict J J := by
  rw [← pullW_proj, ← pullW_proj]
  exact projectWidth_pullW .proj (by rw [star_proj]; exact .proj) W

lemma FMat.In.projectWidth (hs : W.In J) : (projectWidth W).In J := by
  rw [← hs.restrict_eq, projectWidth_restrict]
  exact .restrict

lemma ratBlock_projectEntries (h : ∀ i j, W i j ∈ QI) : RatBlock (projectEntries W) where
  cross := by
    intro i j ne
    simp [projectEntries_apply, projectEntry, ne]
  real := by
    intro i j ei
    simp only [projectEntries_apply, projectEntry, ite_eq_left ei]
    split
    · rfl
    · rfl
  rat := by
    intro i j
    rw [projectEntries_apply, projectEntry]
    split
    · split
      · exact ⟨(h i j).1, ⟨0, by simp⟩⟩
      · exact h i j
    · exact QI.zero_mem

lemma ratBlock_projectWidth (h : ∀ i j, W i j ∈ QI) : RatBlock (projectWidth W) := by
  rw [projectWidth_def, show (2 : ℝ)⁻¹ = ((2 : ℚ)⁻¹ : ℚ) by simp,
    Rat.cast_smul_eq_qsmul]
  exact ((ratBlock_projectEntries h).add (ratBlock_projectEntries h).star).qsmul _

lemma goodWidthIn_projectWidth (h : ∀ i j, W i j ∈ QI) (hs : W.In J) (d : AllDiv J) :
    GoodWidthIn J (BSD.projectWidth W) :=
  ⟨d.goodWidth (ratBlock_projectWidth h) (realWidth_projectWidth W).herm hs.projectWidth.1,
   hs.projectWidth⟩

end OAI.NumberTheory.BSD
