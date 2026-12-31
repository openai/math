module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.FormInterval
public import Mathlib.Order.Bounds.Basic

/-!
# Global meets and joins of forms admitting a common upper bound
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith

open scoped Ac

variable {R : Arith}

namespace Bundle

theorem integral_of_epic (A B C : R.Bundle)
    (p : Mor A.obj B.obj) (hp : p.Epic)
    (f : Mor B.gen C.gen) (h : A.Integral C (A.map B p ≫ₐ f)) :
    B.Integral C f := by
  obtain ⟨u, r⟩ := h
  have k : p.ker.incl ≫ₐ u = 0 := by
    apply ((Bundle.of p.ker.obj).map_eq_zero C).mp
    rw [map_seq _ A, r, ← Mor.seq_assoc, ← map_seq,
      Mor.le_ker_iff.mp le_rfl, map_zero, Mor.zero_seq]
  obtain ⟨g, e⟩ := hp.exists_desc u (Mor.le_ker_iff.mpr k)
  refine ⟨g, (A.epic_map B hp).cancel.mp ?_⟩
  rw [← map_seq, e, r]

variable (A : R.Bundle) {L M S : Form A.gen}

theorem integral_of_shadow_sup (B : R.Bundle) (hl : L ≤ A.form) (hm : M ≤ A.form)
    (hs : A.shadow L ⊔ A.shadow M = ⊤) (f : Mor A.gen B.gen)
    (h : L.rep.Integral B f) (k : M.rep.Integral B f) :
    A.Integral B f := by
  have ep : (bip.desc (A.fromForm hl) (A.fromForm hm)).Epic := by
    rw [Mor.epic_iff_range, bip.range_desc, range_fromForm, range_fromForm, hs]
  apply integral_of_epic (L.rep.bip M.rep) A B _ ep
  refine ⟨bip.desc h.lift k.lift, ?_⟩
  rw [map_desc, map_desc]
  apply bip.ext_out <;> simp

theorem push_fromForm_shadow (hl : L ≤ S) (hs : S ≤ A.form) :
    (A.fromForm hs).push (S.rep.shadow L) = A.shadow L := by
  have hl' : L ≤ S.rep.form := by simpa using hl
  simpa only [Form.reframe_refl] using
    S.rep.push_shadow hl' A (.refl _) _ (A.map_fromForm hs)

theorem exists_lub_shadow (hl : L ≤ A.form) (hm : M ≤ A.form) :
    ∃ S ≤ A.form, IsLUB {L, M} S ∧ A.shadow S = A.shadow L ⊔ A.shadow M := by
  obtain ⟨S, hs, h⟩ := A.exists_shadow (A.shadow L ⊔ A.shadow M)
    (by rw [fiber_sup, fiber_shadow A hl, top_sup_eq])
  have hls := (A.shadow_le_shadow hl hs).mp (by rw [h]; exact le_sup_left)
  have hms := (A.shadow_le_shadow hm hs).mp (by rw [h]; exact le_sup_right)
  refine ⟨S, hs, ⟨by simpa [upperBounds] using And.intro hls hms, ?_⟩, h⟩
  have hp : S.rep.shadow L ⊔ S.rep.shadow M = ⊤ := by
    apply (A.fromForm_monic hs).push_injective
    rw [Mor.push_sup, push_fromForm_shadow A hls, push_fromForm_shadow A hms, Mor.push_top,
      range_fromForm, h]
  intro T ht
  rw [Form.le_iff]
  exact S.rep.integral_of_shadow_sup T.rep (by simpa using hls) (by simpa using hms)
    hp _ ((L.le_iff T).mp (ht (by simp))) ((M.le_iff T).mp (ht (by simp)))

theorem exists_glb_shadow (hl : L ≤ A.form) (hm : M ≤ A.form) :
    ∃ S ≤ A.form, IsGLB {L, M} S ∧ A.shadow S = A.shadow L ⊓ A.shadow M := by
  obtain ⟨S, hs, h⟩ := A.exists_shadow (A.shadow L ⊓ A.shadow M)
    (by rw [fiber_inf, fiber_shadow A hl, fiber_shadow A hm, top_inf_eq])
  have hls := (A.shadow_le_shadow hs hl).mp (by rw [h]; exact inf_le_left)
  have hms := (A.shadow_le_shadow hs hm).mp (by rw [h]; exact inf_le_right)
  refine ⟨S, hs, ⟨by simpa [lowerBounds] using And.intro hls hms, ?_⟩, h⟩
  intro T ht
  have tl : T ≤ L := ht (by simp)
  have tm : T ≤ M := ht (by simp)
  have ta := tl.trans hl
  rw [← A.shadow_le_shadow ta hs, h, le_inf_iff,
    A.shadow_le_shadow ta hl, A.shadow_le_shadow ta hm]
  exact ⟨tl, tm⟩

theorem shadow_lub (hl : L ≤ A.form) (hm : M ≤ A.form) (h : IsLUB {L, M} S) :
    A.shadow S = A.shadow L ⊔ A.shadow M := by
  obtain ⟨T, _, h', k⟩ := A.exists_lub_shadow hl hm
  rwa [h.unique h']

theorem shadow_glb (hl : L ≤ A.form) (hm : M ≤ A.form) (h : IsGLB {L, M} S) :
    A.shadow S = A.shadow L ⊓ A.shadow M := by
  obtain ⟨T, _, h', k⟩ := A.exists_glb_shadow hl hm
  rwa [h.unique h']

end Bundle

namespace Form

variable {P Q : R.G} {L M S I : Form P}

theorem exists_lub (hl : L ≤ S) (hm : M ≤ S) : ∃ T, IsLUB {L, M} T :=
  (S.rep.exists_lub_shadow (by simpa using hl) (by simpa using hm)).imp
    fun _ h => h.2.1

theorem exists_glb (hl : L ≤ S) (hm : M ≤ S) : ∃ T, IsGLB {L, M} T :=
  (S.rep.exists_glb_shadow (by simpa using hl) (by simpa using hm)).imp
    fun _ h => h.2.1

theorem deg_lub_add_deg_glb (h : IsLUB {L, M} S) (k : IsGLB {L, M} I) :
    S.deg + I.deg = L.deg + M.deg := by
  have hs : S ≤ S.rep.form := by simp
  have hl : L ≤ S.rep.form := le_trans (h.1 (by simp)) hs
  have hm : M ≤ S.rep.form := le_trans (h.1 (by simp)) hs
  have hi : I ≤ S.rep.form := le_trans (k.1 (by simp)) hl
  rw [← S.rep.deg_shadow hs, ← S.rep.deg_shadow hi, ← S.rep.deg_shadow hl,
    ← S.rep.deg_shadow hm, S.rep.shadow_lub hl hm h, S.rep.shadow_glb hl hm k,
    R.deg_sup_add_deg_inf]

theorem deg_lt_of_lt (h : L < M) : L.deg < M.deg := by
  have hm : M ≤ M.rep.form := by simp
  have hl : L ≤ M.rep.form := h.le.trans hm
  rw [← M.rep.deg_shadow hl, ← M.rep.deg_shadow hm]
  apply lt_of_not_ge
  intro hd
  have le := (M.rep.shadow_le_shadow hl hm).mpr h.le
  have eq := R.eq_of_le_of_deg le (by
    rw [← M.rep.rank_fiber, ← M.rep.rank_fiber,
      M.rep.fiber_shadow hl, M.rep.fiber_shadow hm]) hd
  exact h.not_ge ((M.rep.shadow_le_shadow hm hl).mp eq.ge)

theorem Integral.of_lub {T : Form Q} {f : Mor P Q} (h : IsLUB {L, M} S)
    (hl : L.Integral T f) (hm : M.Integral T f) : S.Integral T f := by
  have h1 : L ≤ S.rep.form := by simpa using show L ≤ S from h.1 (by simp)
  have h2 : M ≤ S.rep.form := by simpa using show M ≤ S from h.1 (by simp)
  refine S.rep.integral_of_shadow_sup T.rep h1 h2 ?_ f hl hm
  rw [← S.rep.shadow_lub h1 h2 h]
  simpa using S.rep.shadow_self

theorem Integral.to_glb {T : Form Q} {f : Mor Q P} (hl : L ≤ S) (hm : M ≤ S)
    (h : IsGLB {L, M} I) (il : T.Integral L f) (im : T.Integral M f) :
    T.Integral I f := by
  have h1 : L ≤ S.rep.form := by simpa using hl
  have h2 : M ≤ S.rep.form := by simpa using hm
  have h3 : I ≤ S.rep.form := le_trans (h.1 (by simp)) h1
  obtain ⟨g, hg⟩ : T.Integral S f := by simpa using il.seq ((L.le_iff S).mp hl)
  rw [← hg]
  rw [Integral, ← S.rep.range_le_shadow_iff h3 T.rep, S.rep.shadow_glb h1 h2 h, le_inf_iff,
    S.rep.range_le_shadow_iff h1 T.rep, S.rep.range_le_shadow_iff h2 T.rep, hg]
  exact ⟨il, im⟩

end Form
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith
