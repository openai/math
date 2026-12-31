module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.TokenRange
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.SpecVisible
public import OAI.NumberTheory.Langlands.AF.AbelCarries

/-!
# Tokens lift bundle arrows and cuts
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Map

open Set Function
open scoped Ac

variable {R S : Arith} (m : Map R S) (hm : Injective m.token)
include hm

theorem sub_range_lifts {P : R.G} {X : S.G} (f : Mor X (m.g P))
    (h : Token.arr .g f ∈ range m.token) :
    ∃ U : Sb P, m.g.sub U = f.range := by
  obtain ⟨t,e⟩ := h
  cases t <;> try contradiction
  rename_i s A B g
  rw [token] at e
  cases (Token.arr.inj e).1
  cases m.obj_inj hm _ (eq_of_heq (Token.arr.inj e).2.2.1)
  cases e
  exact ⟨_, m.exactG.sub_range g⟩

theorem sub_lifts {P : R.G} (V : Sb (m.g P))
    (h : Token.arr .g V.incl ∈ range m.token) :
    ∃ U : Sb P, m.g.sub U = V :=
  let ⟨U,e⟩ := m.sub_range_lifts hm _ h
  ⟨U,e.trans V.range_incl⟩

variable {A B : R.Bundle} {C D : S.Bundle}

omit hm in
/-- Integral comparison associated to strict equality of bundles. -/
def cmpEq (e : m.bundle A = C) : IsoA (m.c A.obj) C.obj :=
  IsoA.ofEq (congrArg Bundle.obj e)

theorem subCmp_lifts (e : m.bundle A = C) (V : C.Cut)
    (h : Token.arr .g V.incl ∈ range m.token) :
    ∃ U, V = m.subCmp A C (m.cmpEq e) U := by
  cases e
  obtain ⟨U,k⟩ := m.sub_lifts hm _ h
  exact ⟨U, ((m.subCmp_refl A U).trans k).symm⟩

theorem arr_lifts (e : m.bundle A = C) (e' : m.bundle B = D) (f : Mor C.obj D.obj)
    (h : Token.arr .c f ∈ range m.token) :
    ∃ g, m.c.Carries (m.cmpEq e) (m.cmpEq e') g f := by
  cases e
  cases e'
  obtain ⟨g, rfl⟩ := (m.arr_mem_range_iff hm .c (X := A.obj) (Y := B.obj) f).mp h
  exact ⟨g, (Mor.seq_aid (m.c.map g)).trans (Mor.aid_seq _).symm⟩

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Map
