module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Form.FormRestrict
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Form.Component.FormLattice
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Form.FormMetricDegree
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Form.FormMetricBip
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.ArithFormBounds

/-!
# Restriction and quotient on lattice components
-/

public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Form

open scoped Ac

variable {R : Arith} {X Y P Q : R.G} {M M' : Form X} {L L' : Form P}
  {N : Form Y} {S : Form Q}

namespace IsSub

variable {i : Mor P X} (h : M.IsSub i L)
include h

theorem pole_le {j : Mor Q Y} (g : N.IsSub j S)
    {f : Mor X Y} {u : Mor P Q} (e : i ≫ₐ f = u ≫ₐ j) :
    L.pole S u ≤ M.pole N f := by
  by_cases b : M.pole N f < ⊤
  swap; · exact le_top.trans (not_lt.mp b)
  obtain ⟨K, hk⟩ := exists_domain b
  obtain ⟨I, hi⟩ := exists_isSub h.monic ((rational_iff_of_le hk.le _).mpr h.rational)
  have r : I.Integral S u := by
    rw [g.test, ← e]
    exact hi.integral.seq hk.integral
  rw [hk.pole_eq]
  exact (Form.pole_le (hi.mono h hk.le) r).trans
    (ENNReal.ofReal_le_ofReal (hi.deg_le h hk.le))

theorem edist_le (g : M'.IsSub i L') : edist L L' ≤ edist M M' := by
  rw [edist_eq, edist_eq]
  exact add_le_add (h.pole_le g (by simp)) (g.pole_le h (by simp))

theorem glb {K : Form X} {I : Form P} (g : M'.IsSub i L') (k : K.IsSub i I)
    (s : IsGLB {M, M'} K) : IsGLB {L, L'} I := by
  constructor
  · rintro _ (rfl | rfl)
    · exact k.mono h (s.1 (by simp))
    · exact k.mono g (s.1 (by simp))
  · intro T hT
    rw [k.le_iff]
    exact .to_glb' s ((h.le_iff _).mp (hT (by simp))) ((g.le_iff _).mp (hT (by simp)))

/-- Restrict on components. -/
def restrict (U : M.Component) : L.Component :=
  let hr := (rational_iff_of_edist_lt U.finite _).mpr h.rational
  ⟨_, (U.val.isSub_restrict h.monic hr).edist_le h |>.trans_lt U.finite⟩

theorem isSub_restrict (U : M.Component) :
    U.val.IsSub i (h.restrict U).val :=
  U.val.isSub_restrict ..

@[simp] theorem restrict_inf (U V : M.Component) :
    h.restrict (U ⊓ V) = h.restrict U ⊓ h.restrict V :=
  Component.ext <|
    ((h.isSub_restrict U).glb (h.isSub_restrict V) (h.isSub_restrict _)
      (U.isGLB_val_inf V)).unique (Component.isGLB_val_inf ..)

@[simp] theorem restrict_base : h.restrict M.base = L.base :=
  Component.ext ((h.isSub_restrict _).unique h)

theorem restrict_mono : Monotone h.restrict :=
  fun _ _ r => (h.isSub_restrict _).mono (h.isSub_restrict _) r

end IsSub

namespace IsQuot

variable {p : Mor X P} (h : M.IsQuot p L)
include h

theorem pole_le {q : Mor Y Q} (g : N.IsQuot q S)
    {f : Mor X Y} {u : Mor P Q} (e : p ≫ₐ u = f ≫ₐ q) :
    L.pole S u ≤ M.pole N f := by
  by_cases b : M.pole N f < ⊤
  swap; · exact le_top.trans (not_lt.mp b)
  obtain ⟨K, hk⟩ := exists_domain b
  obtain ⟨I, hi⟩ := exists_isQuot h.epic ((rational_iff_of_le hk.le _).mpr h.rational)
  have r : I.Integral S u := by
    rw [hi.test, e]
    exact hk.integral.seq g.integral
  rw [hk.pole_eq]
  exact (Form.pole_le (hi.mono h hk.le) r).trans
    (ENNReal.ofReal_le_ofReal (hi.deg_le h hk.le))

theorem edist_le (g : M'.IsQuot p L') : edist L L' ≤ edist M M' := by
  rw [edist_eq, edist_eq]
  exact add_le_add (h.pole_le g (by simp)) (g.pole_le h (by simp))

theorem lub {K : Form X} {I : Form P} (g : M'.IsQuot p L') (k : K.IsQuot p I)
    (s : IsLUB {M, M'} K) : IsLUB {L, L'} I := by
  constructor
  · rintro _ (rfl | rfl)
    · exact h.mono k (s.1 (by simp))
    · exact g.mono k (s.1 (by simp))
  · intro T hT
    rw [k.le_iff]
    exact .of_lub s ((h.le_iff _).mp (hT (by simp))) ((g.le_iff _).mp (hT (by simp)))

/-- Quotient on components. -/
def quotient (U : M.Component) : L.Component :=
  let hr := (rational_iff_of_edist_lt U.finite _).mpr h.rational
  ⟨_, (U.val.isQuot_quotient h.epic hr).edist_le h |>.trans_lt U.finite⟩

theorem isQuot_quotient (U : M.Component) :
    U.val.IsQuot p (h.quotient U).val :=
  U.val.isQuot_quotient ..

@[simp] theorem quotient_sup (U V : M.Component) :
    h.quotient (U ⊔ V) = h.quotient U ⊔ h.quotient V :=
  Component.ext <|
    ((h.isQuot_quotient U).lub (h.isQuot_quotient V) (h.isQuot_quotient _)
      (U.isLUB_val_sup V)).unique (Component.isLUB_val_sup ..)

@[simp] theorem quotient_base : h.quotient M.base = L.base :=
  Component.ext ((h.isQuot_quotient _).unique h)

theorem quotient_mono : Monotone h.quotient :=
  fun _ _ r => (h.isQuot_quotient _).mono (h.isQuot_quotient _) r

end IsQuot

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Form
