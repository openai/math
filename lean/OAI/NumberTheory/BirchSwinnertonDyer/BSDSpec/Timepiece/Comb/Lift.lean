module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Timepiece.Comb.Depth

/-!
Recognizing Laurent operators.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Timepiece.Comb
open Function
open scoped Classical

open _root_.CategoryTheory CategoryTheory Limits BSD.SharedCat FM
universe v u

/-!
Which ordinary linear operators on series have Laurent matrices? They must respect
the two layers of finiteness: (i) output on each input orthant has a uniform lower
bound, and (ii) each output cell depends on only finitely many input cells (per
orthant). These conditions are also sufficient, by Freyd-Mitchell fullness.
-/
section

variable {I J K : Type} {C : Type u} [Category.{v} C] [Abelian C] {X : C}

namespace Series

/-- Uniform support bounds, one for each input orthant. -/
def Bounds (f : Series I X →ₗ[R C] Series I X) : Prop :=
  ∀ b, ∃ d, ∀ u : Series I X, u.Above b → (f u).Above d

/-- Each output coefficient depends on finitely many inputs on each orthant. -/
def Row (f : Series I X →ₗ[R C] Series I X) : Prop :=
  ∀ i b, ∃ S : Finset (Cell I),
    ∀ u : Series I X, u.Above b → (∀ j ∈ S, u j = 0) → f u i = 0

lemma bounds_act (M : LM I (End X)) : Bounds M.act := by
  intro b
  obtain ⟨d, hd⟩ := M.orthant b
  refine ⟨d, fun u hu i hi => ?_⟩
  rw [LM.act_apply] at hi
  obtain ⟨j, hj⟩ := finsum_witness hi
  apply hd i j
  · exact hu _ (fun e => hj (by rw [e, map_zero]))
  · exact fun e => hj (by simp [e])

lemma row_act (M : LM I (End X)) : Row M.act := by
  intro i b
  refine ⟨(M.row i b).toFinset, fun u hu hz => ?_⟩
  rw [LM.act_apply]
  refine finsum_eq_zero_of_forall_eq_zero (fun j => ?_)
  by_cases h : M.entry i j = 0
  · simp [h]
  by_cases k : b ≤ j
  · rw [hz, map_zero]
    exact (Set.Finite.mem_toFinset _).mpr ⟨k, h⟩
  · rw [hu.eq_zero k, map_zero]

variable {f g : Series I X →ₗ[R C] Series I X}

/-- Row-continuous maps are determined on one-cell inputs. -/
lemma Row.ext (hf : Row f) (hg : Row g)
    (e : ∀ j x, f (single j x) = g (single j x)) : f = g := by
  apply LinearMap.ext
  intro u
  obtain ⟨b, hu⟩ := u.exists_above
  ext i
  obtain ⟨s, hs⟩ := hf i b
  obtain ⟨t, ht⟩ := hg i b
  let v : Series I X := ∑ j ∈ s ∪ t, single j (u j)
  have hv : v.Above b := by
    refine above_sum (fun j _ => ?_)
    by_cases h : b ≤ j
    · exact above_single h _
    · rw [hu.eq_zero h]; simp
  have hz : ∀ j ∈ s ∪ t, (u - v) j = 0 := by
    intro j hj
    rw [sub_apply, sub_eq_zero, sum_apply, Finset.sum_eq_single_of_mem j hj, single_same]
    intro k _ hk
    exact single_of_ne (Ne.symm hk) _

  specialize hs (u-v) (hu.sub hv) (fun j hj => hz _ (Finset.mem_union_left _ hj))
  specialize ht (u-v) (hu.sub hv) (fun j hj => hz _ (Finset.mem_union_right _ hj))
  rw [map_sub, sub_apply, sub_eq_zero] at hs ht
  rw [hs, ht]
  simp [v, e]

/-- Map between the indicated cells. -/
def opEntry (f : Series I X →ₗ[R C] Series I X) (i j : Cell I) : End X :=
  End.coeEnd (ofEl (eval i ∘ₗ f ∘ₗ single j))

lemma opEntry_apply (i j x) : ap (End.coeHom (opEntry f i j)) x = f (single j x) i := by
  simp [opEntry]

lemma opEntry_zero {i j} : opEntry f i j = 0 ↔ ∀ x, f (single j x) i = 0 := by
  rw [← End.coeHom_injective.eq_iff, ap_ext_iff]
  simp [opEntry_apply]

@[simp] lemma opEntry_act (M : LM I (End X)) (i j) :
    opEntry M.act i j = M.entry i j :=
  End.coeHom_injective (ap_ext (fun x => by rw [opEntry_apply, LM.act_single]))

def toLM (hb : Bounds f) (hr : Row f) : LM I (End X) where
  entry := opEntry f
  row i b := by
    obtain ⟨S, h⟩ := hr i b
    apply S.finite_toSet.subset
    rintro j ⟨hj, hne⟩
    by_contra hjs
    exact hne (opEntry_zero.mpr (fun x =>
      h (single j x) (above_single hj _) (fun k hk =>
        single_of_ne (fun e : k = j => hjs (e ▸ hk)) _)))
  orthant b := by
    obtain ⟨d, h⟩ := hb b
    refine ⟨d, fun i j hj hne => ?_⟩
    by_contra hi
    exact hne (opEntry_zero.mpr (fun x => (h _ (above_single hj x)).eq_zero hi))

lemma entry_toLM (hb : Bounds f) (hr : Row f) (i j) :
    (toLM hb hr).entry i j = opEntry f i j := rfl

lemma act_toLM (hb : Bounds f) (hr : Row f) : (toLM hb hr).act = f := by
  apply (row_act _).ext hr
  intro j x
  ext i
  rw [LM.act_single, entry_toLM, opEntry_apply]

lemma exists_lm (hb : Bounds f) (hr : Row f) : ∃ M : LM I (End X), M.act = f :=
  ⟨_, act_toLM hb hr⟩

lemma exists_lm_iff :
    (∃ M : LM I (End X), M.act = f) ↔ Bounds f ∧ Row f := by
  refine ⟨?_, fun h => exists_lm h.1 h.2⟩
  rintro ⟨M, rfl⟩
  exact ⟨bounds_act M, row_act M⟩

end Series
end

/-!
Recognition of Laurent operators using total-depth bounds.
-/
section

open BSD.P3.Radial Filter MeasureTheory

namespace Geometry

variable {I J K : Type} {C : Type u} [Category.{v} C] [Abelian C] [Length C] {X : C}
section
variable [Fintype I] (D : Geometry I X)
variable {f : Series I X →ₗ[R C] Series I X}

lemma row_of_depth (d : ℝ)
    (h : ∀ t u, D.Depth u t → D.Depth (f u) (t + d)) : Series.Row f := by
  intro i b
  obtain ⟨t, ht⟩ := D.depth_test i
  obtain ⟨T, hT⟩ := D.finite_depth_test b (t-d)
  refine ⟨T, fun u hu hz => ht _ ?_⟩
  simpa using h _ _ (hT u hu hz)

lemma exists_lm_of_depth (d : ℝ)
    (h : ∀ t u, D.Depth u t → D.Depth (f u) (t + d))
    (hb : Series.Bounds f) :
    ∃ M : LM I (End X), M.act = f ∧ D.Raises M total d := by
  obtain ⟨M, rfl⟩ := Series.exists_lm hb (D.row_of_depth d h)
  exact ⟨M, rfl, D.raises_iff.mpr h⟩

/-- If all coordinates but one stay in fixed bounded intervals,
a common depth bound implies a common cell support bound. -/
lemma above_of_strips (r : I) (a b : I → ℝ) (t : ℝ) :
    ∃ m, ∀ u, D.Depth u t →
      (∀ i ≠ r, ∀ᶠ x in D.supp u, x i ∈ Set.Ico (a i) (b i)) → u.Above m := by
  let s := Finset.univ.erase r
  let l i := if i = r then t - ∑ j ∈ s, b j else a i
  refine ⟨address D.c l, fun u hu hv => D.above_of_lower ?_⟩
  have hv' : ∀ᶠ x in D.supp u, ∀ i ≠ r, x i ∈ Set.Ico (a i) (b i) := by
    simpa using hv

  filter_upwards [hu.eventually, hv'] with x hx hvx i
  by_cases e : i = r
  · subst i
    have : x r + ∑ j ∈ s, x j = total x := by
      rw [total_apply]; exact Finset.add_sum_erase _ _ (Finset.mem_univ _)
    have : ∑ j ∈ s, x j ≤ ∑ j ∈ s, b j :=
      Finset.sum_le_sum (fun j hj => (hvx j (Finset.mem_erase.mp hj).1).2.le)
    simp only [l, _root_.ite_eq_left]; linarith
  · exact (_root_.ite_eq_right e : l i = a i).le.trans (hvx i e).1

lemma exists_lm_strips (r : I) (a b : I → ℝ) (d : ℝ)
    (h : ∀ t u, D.Depth u t → D.Depth (f u) (t + d))
    (hs : ∀ u i, i ≠ r → ∀ᶠ x in D.supp (f u), x i ∈ Set.Ico (a i) (b i)) :
    ∃ M : LM I (End X), M.act = f ∧ D.Raises M total d := by
  apply D.exists_lm_of_depth d h
  intro m
  obtain ⟨n, hn⟩ := D.above_of_strips r a b (total (start D.c m) + d)
  exact ⟨n, fun u hu => hn _ (h _ _ (D.depth_above hu)) (hs u)⟩

lemma exists_lm_unary [Unique I] (d : ℝ)
    (h : ∀ t u, D.Depth u t → D.Depth (f u) (t + d)) :
    ∃ M : LM I (End X), M.act = f ∧ D.Raises M total d :=
  D.exists_lm_strips default 0 0 d h (fun _ _ hi => (hi (Subsingleton.elim ..)).elim)

end

lemma exists_lm_strip (D : Geometry Bool X) {g : Series Bool X →ₗ[R C] Series Bool X}
    (i : Bool) (a b d : ℝ)
    (h : ∀ t u, D.Depth u t → D.Depth (g u) (t + d))
    (hs : ∀ u, ∀ᶠ x in D.supp (g u), x i ∈ Set.Ico a b) :
    ∃ M : LM Bool (End X), M.act = g ∧ D.Raises M total d := by
  apply D.exists_lm_strips (!i) (fun _ => a) (fun _ => b) d h
  intro u j hj
  have e : j = i := by cases i <;> cases j <;> simp_all
  exact e.symm ▸ hs u

end Geometry
end

end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Timepiece.Comb
