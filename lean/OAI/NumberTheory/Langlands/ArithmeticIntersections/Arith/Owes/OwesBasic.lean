module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Owes
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Chi
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.NeutralObj.NeutralLattice
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.MonoDegree
import OAI.NumberTheory.Langlands.AFBasic

/-!
# Propagation of debt

Lattice operations, push, pull, and neutral cylinders.
-/

public section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Owes

open scoped Ac

variable {R : Arith} {X Y : R.C} {ν c c' : ℝ} {U L U' L' : Sb X}

theorem mono (h : R.Owes ν U L c) (hl : L ≤ L') (hc : c ≤ c') :
    R.Owes ν U L' c' :=
  let ⟨V, u, l, b⟩ := h
  ⟨V, u, l.trans hl, b.trans hc⟩

theorem of_le (hl : U ≤ L) : R.Owes ν U L 0 :=
  ⟨U, le_rfl, hl, (sub_self _).le⟩

theorem total (ν : ℝ) (U L : Sb X) : R.Owes ν U L (R.chi ν U.obj) :=
  ⟨⊥, bot_le, bot_le, by simp⟩

theorem nonneg (h : R.Owes ν U L c) (hν : 0 ≤ ν) (hu : NeutralObj U.obj) : 0 ≤ c :=
  let ⟨_, u, _, b⟩ := h
  (sub_nonneg.mpr (hu.chi_le hν u)).trans b

/-- Sum of debts pays for both union and intersection. -/
theorem sup_inf (h : R.Owes ν U L c) (h' : R.Owes ν U' L' c') :
    ∃ a b, a + b ≤ c + c' ∧ R.Owes ν (U ⊔ U') (L ⊔ L') a ∧
      R.Owes ν (U ⊓ U') (L ⊓ L') b := by
  obtain ⟨V, u, l, b⟩ := h
  obtain ⟨V', u', l', b'⟩ := h'
  refine ⟨_, _, ?_,
    ⟨V ⊔ V', sup_le_sup u u', sup_le_sup l l', le_rfl⟩,
    ⟨V ⊓ V', inf_le_inf u u', inf_le_inf l l', le_rfl⟩⟩
  rw [sub_add_sub_comm, R.chi_sup_add_chi_inf, R.chi_sup_add_chi_inf, ← sub_add_sub_comm]
  exact add_le_add b b'

theorem sup (h : R.Owes ν U L c) (h' : R.Owes ν U' L' c') (hν : 0 ≤ ν)
    (hn : NeutralObj (U ⊓ U').obj) : R.Owes ν (U ⊔ U') (L ⊔ L') (c + c') :=
  let ⟨_, _, le, s, i⟩ := h.sup_inf h'
  s.mono le_rfl ((le_add_of_nonneg_right (i.nonneg hν hn)).trans le)

theorem inf (h : R.Owes ν U L c) (h' : R.Owes ν U' L' c') (hν : 0 ≤ ν)
    (hn : NeutralObj (U ⊔ U').obj) : R.Owes ν (U ⊓ U') (L ⊓ L') (c + c') :=
  let ⟨_, _, le, s, i⟩ := h.sup_inf h'
  i.mono le_rfl ((le_add_of_nonneg_left (s.nonneg hν hn)).trans le)

theorem shrink (h : R.Owes ν U L c) (hν : 0 ≤ ν) (hu : NeutralObj U.obj) (le : U' ≤ U) :
    R.Owes ν U' L c := by
  simpa only [inf_eq_right.mpr le, inf_top_eq, add_zero] using
    h.inf (of_le (U := U') le_top) hν (by rwa [sup_eq_left.mpr le])

/-- Conversely, enlarging the source costs the increment of χ. -/
theorem enlarge (h : R.Owes ν U L c) (le : U ≤ U') :
    R.Owes ν U' L (R.chi ν U'.obj - R.chi ν U.obj + c) := by
  obtain ⟨V, u, l, b⟩ := h
  refine ⟨V, u.trans le, l, ?_⟩
  calc
    _ = _ := (sub_add_sub_cancel _ (R.chi ν U.obj) _).symm
    _ ≤ _ := add_le_add le_rfl b

theorem push_of_monic (h : R.Owes ν U L c) {f : Mor X Y} (hf : f.Monic) :
    R.Owes ν (f.push U) (f.push L) c := by
  obtain ⟨V, u, l, b⟩ := h
  refine ⟨f.push V, f.push_mono u, f.push_mono l, ?_⟩
  rwa [R.chi_push_of_monic ν hf, R.chi_push_of_monic ν hf]

theorem push (h : R.Owes ν U L c) (f : Mor X Y) (hν : 0 ≤ ν)
    (hn : NeutralObj (U ⊓ f.ker).obj) :
    R.Owes ν (f.push U) (f.push L) c := by
  obtain ⟨V, u, l, b⟩ := h
  refine ⟨f.push V, f.push_mono u, f.push_mono l, ?_⟩
  rw [R.chi_push, R.chi_push, sub_sub_sub_comm]
  exact (sub_le_self _ (sub_nonneg.mpr (hn.chi_le hν (inf_le_inf u le_rfl)))).trans b

theorem pull (h : R.Owes ν U L c) (f : Mor Y X) (hν : 0 ≤ ν) (hu : NeutralObj U.obj) :
    R.Owes ν (f.pull U) (f.pull L) c := by
  obtain ⟨V, u, l, b⟩ := h.shrink hν hu (inf_le_left (b := f.range))
  refine ⟨f.pull V, f.pull_mono (u.trans inf_le_left), f.pull_mono l, ?_⟩
  rwa [R.chi_pull, R.chi_pull, add_sub_add_left_eq_sub,
    inf_eq_left.mpr (u.trans inf_le_right)]

/-- Tightening a target by a torsion quotient costs at most its degree. -/
theorem tighten (h : R.Owes ν U L c) (le : L' ≤ L) (hr : R.rk L'.obj = R.rk L.obj) :
    R.Owes ν U L' (c + (R.deg L.obj - R.deg L'.obj)) := by
  obtain ⟨V, u, l, b⟩ := h
  refine ⟨V ⊓ L', inf_le_left.trans u, inf_le_right, ?_⟩
  have hm := sup_le l le
  have r := (R.rk_mono hm).antisymm (hr.symm.trans_le (R.rk_mono le_sup_right))
  rw [← sub_add_sub_cancel _ (R.chi ν V.obj)]
  refine add_le_add b ?_
  calc
    _ = R.chi ν (V ⊔ L').obj - R.chi ν L'.obj :=
      sub_eq_sub_iff_add_eq_add.mpr (R.chi_sup_add_chi_inf ν V L').symm
    _ ≤ _ := by
      rw [chi, chi, r, hr, add_sub_add_right_eq_sub]
      exact sub_le_sub (R.deg_le_of_le hm r) le_rfl

protected theorem tRight (h : R.Owes ν U L c) (hy : NeutralObj Y) :
    R.Owes ν ((tRight Y).sub U) ((tRight Y).sub L) (c * R.rk Y) := by
  obtain ⟨V, u, l, b⟩ := h
  refine ⟨_, (tRight Y).sub_mono u, (tRight Y).sub_mono l, ?_⟩
  have := hy.isBundle
  have e (W : Sb X) : R.chi ν ((tRight Y).sub W).obj = R.chi ν W.obj * R.rk Y :=
    (R.chi_range_of_monic ν ((R.exact_right Y).map_monic W.incl_monic)).trans
      (hy.chi_tensor_left ν _)
  rw [e, e, ← sub_mul]
  exact mul_le_mul_of_nonneg_right b (R.rk_nonneg _)

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Owes
