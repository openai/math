module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Pole
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.FormDomain
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Form.FormUpper
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.ArithFormBounds
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.TorsionLength.Colength
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.Domain

/-!
# Relative degree

For forms at finite distance, alternate pole gives the signed cocycle delta.
Compute in a common upper bundle by shadow colength.
-/

public section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.TorsionLength

open scoped Ac

variable {R : Arith} (ℓ : TorsionLength R)

section

variable {A : R.Bundle} {L M : Form A.gen}

private theorem shadow_aid (h : M ≤ A.form) :
    A.Rat M.rep (aid _) ∧ A.shadow M = A.domain M.rep (aid _) := by
  have g : IsGLB {A.form, M} M := ⟨by simp [lowerBounds, h], fun _ k => k (by simp)⟩
  have w : A.form.IsDomain M.rep.form (aid _) M :=
    Form.domain_aid_iff.mpr (by rw [M.form_rep]; exact g)
  exact ⟨w.rat, w.shadow_eq⟩

theorem delta_shadow (h : L ≤ A.form) :
    ℓ.delta A.form L = ℓ (A.shadow L).quot := by
  obtain ⟨hf, e⟩ := shadow_aid h
  rw [delta, ℓ.pole_aid_eq_zero h, ENNReal.toReal_zero, sub_zero, e]
  simpa only [debit, L.form_rep] using ℓ.pole_toReal hf

theorem pole_shadow (hl : L ≤ A.form) (hm : M ≤ A.form) :
    (ℓ.pole L M (aid _)).toReal =
      ℓ.delta A.form M - ℓ (A.shadow M ⊔ A.shadow L).quot := by
  obtain ⟨hf, e⟩ := shadow_aid hm
  have := hf.torsion_fee
  rw [ℓ.delta_shadow hm, e,
    ℓ.quot_pull_add (A.fromForm hl), A.range_fromForm,
    add_sub_cancel_right, ← hf.domain_pre (C := L.rep)]
  simpa only [debit, L.form_rep, M.form_rep, Bundle.map_fromForm, Mor.aid_seq] using
    ℓ.pole_toReal ((L.rep.rat_map A (A.fromForm hl)).seq hf)

end

variable {P Q : R.G} {L M N : Form P}

theorem delta_sub (hl : L ≤ N) (hm : M ≤ N) :
    ℓ.delta L M = ℓ.delta N M - ℓ.delta N L := by
  rw [← N.form_rep] at hl hm ⊢
  erw [delta, ℓ.pole_shadow (A := N.rep) hl hm, ℓ.pole_shadow (A := N.rep) hm hl,
    sup_comm, sub_sub_sub_cancel_right]

theorem delta_add (h : edist L M < ⊤) (k : edist M N < ⊤) :
    ℓ.delta L N = ℓ.delta L M + ℓ.delta M N := by
  obtain ⟨I, hl, hm⟩ := Form.exists_upper_of_edist_lt h
  obtain ⟨J, hn, hi⟩ := Form.exists_upper_of_edist_lt
    ((edist_triangle _ M I).trans_lt
      (ENNReal.add_lt_top.mpr ⟨(edist_comm N M).trans_lt k, Form.edist_lt_of_le hm⟩))
  rw [ℓ.delta_sub (hl.trans hi) hn, ℓ.delta_sub (hl.trans hi) (hm.trans hi),
    ℓ.delta_sub (hm.trans hi) hn]
  abel

@[simp] theorem delta_self (L : Form P) : ℓ.delta L L = 0 := sub_self _

theorem delta_neg (L M : Form P) : ℓ.delta L M = -ℓ.delta M L := (neg_sub ..).symm

theorem delta_of_le (h : M ≤ L) :
    ℓ.delta L M = (ℓ.pole L M (aid P)).toReal := by
  simp only [delta, ℓ.pole_aid_eq_zero h, ENNReal.toReal_zero, sub_zero]

theorem delta_nonneg (h : M ≤ L) : 0 ≤ ℓ.delta L M := by
  rw [ℓ.delta_of_le h]; exact ENNReal.toReal_nonneg

theorem domain_toReal {Y : Form Q} {f : Mor P Q} (h : L.IsDomain Y f M) :
    (ℓ.pole L Y f).toReal = ℓ.delta L M := by
  rw [← L.form_rep, ← Y.form_rep] at h ⊢
  rw [ℓ.pole_toReal h.rat, ℓ.delta_shadow h.le, h.shadow_eq, debit]

theorem pole_glb (h : IsGLB {L, M} N) :
    (ℓ.pole L M (aid P)).toReal = ℓ.delta L N :=
  ℓ.domain_toReal (Form.domain_aid_iff.mpr h)

theorem pole_lub (h : IsLUB {L, M} N) :
    (ℓ.pole L M (aid P)).toReal = ℓ.delta N M := by
  rw [← N.form_rep] at h ⊢
  have hl : L ≤ N.rep.form := h.1 (by simp)
  have hm : M ≤ N.rep.form := h.1 (by simp)
  erw [ℓ.pole_shadow (A := N.rep) hl hm, sup_comm, ← N.rep.shadow_lub hl hm h,
    N.rep.shadow_self,
    ℓ.quot_top, sub_zero]

@[simp] theorem pole_aid_reframe (L M : Form P) (e : IsoA P Q) :
    ℓ.pole (L.reframe e) (M.reframe e) (aid Q) = ℓ.pole L M (aid P) := by
  simpa using ℓ.pole_reframe L M e e (aid P)

@[simp] theorem delta_reframe (L M : Form P) (e : IsoA P Q) :
    ℓ.delta (L.reframe e) (M.reframe e) = ℓ.delta L M := by simp [delta]

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.TorsionLength
