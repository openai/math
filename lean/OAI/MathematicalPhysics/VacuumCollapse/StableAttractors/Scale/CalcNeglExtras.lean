module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Scale.CalcBounds
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcHSum

-- internal

/-!
# Some rules for calculating modulo negligible errors

For negligible differences see also `Negl.refl`, `Negl.symm` and
`Negl.trans` in `Calc.PolyAPI`. For hyperfinite sums (fixed
index type) see `Negl.hsum`.
-/

public section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Scale

set_option autoImplicit false

variable {K : Scale} {E : ℋ (Type*)} [∀ [Cur], SeminormedAddCommGroup E]

section
variable {S : ℋ (Type*)} [∀ [Cur], SeminormedAddCommGroup S]
  [∀ [Cur], DistribSMul S E] [∀ [Cur], IsBoundedSMul S E]
  {t : ℋ S} {x y : ℋ E}

theorem Modt.smul_negl (ht : K.Modt t) (hx : K.Negl x) : K.Negl (t • x) :=
  let ⟨m, h⟩ := ht
  fun n => (h.smul (hx (n - m))).mono (add_sub_cancel ..).le

theorem Modt.smul_negl_sub (ht : K.Modt t) (h : K.Negl (x - y)) :
    K.Negl (t • x - t • y) := by
  simpa only [smul_sub] using ht.smul_negl h

end

variable {ι : Type*} {f : ℋ (ι → E)}

theorem Negl.fsum [Fintype ι] (h : ∀ i, K.Negl (f i)) : K.Negl (∑ i, f i) :=
  fun d => Bd.sum _ fun i _ => h i d

/-- Isolate one term, up to negligible error. As with `Finset.sum_eq_single`
the index needn't belong to the summation set (if absent, the term must be
negligible). -/
theorem Negl.isolated {s : ℋ (Finset ι)} {j : ℋ ι} (hs : K.Modt (s.card : ℋ ℝ))
    (off : ∀ i : ℋ ι, Ev (i ∈ s) → Ev (i ≠ j) → K.Negl (f i))
    (absent : Ev (j ∉ s) → K.Negl (f j)) :
    K.Negl ((∑ i ∈ s, f i) - f j) := /-impl-/ by
  classical
  have h : K.Negl (∑ i ∈ s, (f i - if i = j then f j else 0)) := by
    refine .hsum hs fun i hi => ?_
    by_cases e : Ev (i = j)
    · exact Negl.zero.congr (e.mono fun e => by rw [ite_eq_left e, e, sub_self])
    · have ne := Ev.not_iff.mpr e
      exact (off i hi ne).congr (ne.mono fun e => by rw [ite_eq_right e, sub_zero])
  simp only [Finset.sum_sub_distrib, Finset.sum_ite_eq'] at h
  by_cases hj : Ev (j ∈ s)
  · exact h.congr (hj.mono fun hj => by rw [ite_eq_left hj])
  · replace hj := Ev.not_iff.mpr hj
    exact (h.sub (absent hj)).congr (hj.mono fun hj => by rw [ite_eq_right hj, sub_zero])

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Scale
