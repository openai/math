module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.FormTransport
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Domain
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.BundleComparison
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.ArithFormBounds

/-!
# Bounds on forms in exact transport
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith

open scoped Ac


variable {R S : Arith} {P Q : R.G}

theorem Bundle.reframe_mapIso (A B : R.Bundle) (i : IsoA A.obj B.obj) :
    A.form.reframe (A.mapIso B i) = B.form := by
  rw [Form.reframe_eq_iff, Bundle.integral_form, Bundle.integral_form]
  exact ⟨⟨_, rfl⟩, ⟨_, rfl⟩⟩

namespace AddMap

variable (m : AddMap R S)

theorem reframe_cmp (A : R.Bundle) (A' : S.Bundle) (i : IsoA (m.c A.obj) A'.obj) :
    (m.form A.form).reframe (m.cmp A A' i) = A'.form := by
  rw [m.form_bundle]
  exact Bundle.reframe_mapIso ..

theorem form_bip (L : Form P) (M : Form Q) :
    (m.form (L.bip M)).reframe (m.g.bipIso ..) = (m.form L).bip (m.form M) := by
  rw [Form.bip, AddMap.form_bundle, AddMap.form, AddMap.form, Bundle.bip_form]
  have h : (m.bundle (L.rep.bip M.rep)).mapIso
      ((m.bundle L.rep).bip (m.bundle M.rep)) (m.c.bipIso ..) = m.g.bipIso P Q :=
    IsoA.ext (m.bundle_bipIso_hom ..)
  rw [← h]
  exact Bundle.reframe_mapIso ..

theorem sub_shadow (A : R.Bundle) {L : Form A.gen} (h : L ≤ A.form) :
    m.c.sub (A.shadow L) = (m.bundle A).shadow (m.form L) := by
  rw [← A.range_fromForm h, m.exactC.sub_range]
  have := ((m.bundle A).shadow_reframe (m.bundle L.rep) (.refl _)
    (m.c.map (A.fromForm h)) (by rw [m.bundle_map, A.map_fromForm, AF.map_aid]; rfl)).2
  rw [Form.reframe_refl] at this
  exact this.symm

theorem isLUB_form {L M N : Form P} (h : IsLUB {L, M} N) :
    IsLUB {m.form L, m.form M} (m.form N) := by
  induction N using Form.induction with
  | _ A =>
    have hl : L ≤ A.form := h.1 (by simp)
    have hm : M ≤ A.form := h.1 (by simp)
    have kl := m.form_mono hl
    have km := m.form_mono hm
    rw [m.form_bundle] at kl km ⊢
    obtain ⟨W, hw, lub, eq⟩ := (m.bundle A).exists_lub_shadow kl km
    rw [← m.sub_shadow A hl, ← m.sub_shadow A hm, ← m.exactC.sub_sup,
      ← A.shadow_lub hl hm h, A.shadow_self, m.c.sub_top] at eq
    have : (m.bundle A).form = W :=
      le_antisymm (((m.bundle A).shadow_le_shadow le_rfl hw).mp (by rw [eq]; exact le_top)) hw
    exact this ▸ lub

end AddMap
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith
