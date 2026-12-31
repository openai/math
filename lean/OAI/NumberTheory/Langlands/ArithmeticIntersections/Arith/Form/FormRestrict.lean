module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Form.FormSlice
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.FormDegree
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.FormSliceMap
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.ShortDegree

/-!
# Restriction and quotient exist for rational cuts

Also degree and degree formula.
-/

public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Form

open scoped Ac

variable {R : Arith} {X P : R.G} {M M' : Form X} {L L' : Form P}

namespace IsSub

variable {i : Mor P X} (h : M.IsSub i L)
include h

theorem d_push (u : Sb P) : M.d (i.push u) = L.d u := by
  rw [← M.form_rep, ← L.form_rep] at h
  obtain ⟨_, rfl, hi⟩ := (Bundle.isSub_form_iff L.rep M.rep i).mp h
  exact L.rep.d_push M.rep hi u

theorem d_range : M.d i.range = L.deg := by simpa using h.d_push ⊤

theorem rational : M.Rational i.range :=
  d_ne_bot.mp (by simp [h.d_range])

theorem deg_le (k : M'.IsSub i L') (e : M ≤ M') :
    L'.deg - L.deg ≤ M'.deg - M.deg := by
  have t := d_le_add e i.range
  rw [k.d_range, h.d_range, ← EReal.coe_add, EReal.coe_le_coe_iff] at t
  exact sub_le_iff_le_add'.mpr t

end IsSub

namespace IsQuot

variable {p : Mor X P} (h : M.IsQuot p L)
include h

theorem d_pull (u : Sb P) : M.d (p.pull u) = M.d p.ker + L.d u := by
  rw [← M.form_rep, ← L.form_rep] at h
  obtain ⟨_, rfl, hp⟩ := (Bundle.isQuot_form_iff M.rep L.rep p).mp h
  exact M.rep.d_pull L.rep hp u

theorem d_ker : M.d p.ker = ↑(M.deg - L.deg) := by
  have k := h.d_pull ⊤
  rw [Mor.pull_top, d_top, d_top] at k
  rw [EReal.coe_sub, k, EReal.add_sub_cancel_right]

theorem rational : M.Rational p.ker :=
  d_ne_bot.mp (by rw [h.d_ker]; exact EReal.coe_ne_bot _)

theorem deg_le (k : M'.IsQuot p L') (e : M ≤ M') :
    L'.deg - L.deg ≤ M'.deg - M.deg := by
  have t := d_mono e p.ker
  rw [k.d_ker, h.d_ker, EReal.coe_le_coe_iff] at t
  linarith

end IsQuot

theorem exists_isSub {i : Mor P X} (hi : i.Monic) (hr : M.Rational i.range) :
    ∃ L, M.IsSub i L := by
  let A := M.rep.sub _ i hi hr.fiber_sat
  refine ⟨A.form, ?_⟩
  suffices M.rep.form.IsSub i A.form from M.form_rep ▸ this
  exact (Bundle.isSub_form_iff ..).mpr ⟨_, Bundle.sub_map .., hr.satMono_incl⟩

theorem exists_isQuot {p : Mor X P} (hp : p.Epic) (hr : M.Rational p.ker) :
    ∃ L, M.IsQuot p L := by
  let A := M.rep.quotient _ hr.isSat.2 p hp hr.fiber_sat
  refine ⟨A.form, ?_⟩
  suffices M.rep.form.IsQuot p A.form from M.form_rep ▸ this
  exact (Bundle.isQuot_form_iff ..).mpr ⟨_, Bundle.quotient_map .., Sb.proj_epic _⟩

variable (M)

/-- Restriction. -/
def restrict (i : Mor P X) (hi : i.Monic) (hr : M.Rational i.range) : Form P :=
  (exists_isSub hi hr).choose

theorem isSub_restrict {i : Mor P X} (hi : i.Monic) (hr : M.Rational i.range) :
    M.IsSub i (M.restrict i hi hr) :=
  (exists_isSub hi hr).choose_spec

/-- Quotient. -/
def quotient (p : Mor X P) (hp : p.Epic) (hr : M.Rational p.ker) : Form P :=
  (exists_isQuot hp hr).choose

theorem isQuot_quotient {p : Mor X P} (hp : p.Epic) (hr : M.Rational p.ker) :
    M.IsQuot p (M.quotient p hp hr) :=
  (exists_isQuot hp hr).choose_spec

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Form
