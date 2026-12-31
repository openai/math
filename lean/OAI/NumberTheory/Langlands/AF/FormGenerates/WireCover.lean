module

public import OAI.NumberTheory.Langlands.AF.Generates
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Form.FormMetricBip
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Form.FormMetricDegree
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.Fiber
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.Map

/-! Generic subquotient covers from wires. -/

public section

namespace OAI.NumberTheory.Langlands.AF.FormGenerates

open scoped Ac

open ArithmeticIntersections Arith

variable {C : Ac} {R : Arith} {F : AF C R.B} {close : Bool}

theorem rational_sq (hf : F.FormGenerates close) (A : R.Bundle) :
    ∃ (X : C) (q : Sq (F.bundle X).gen A.gen),
      ((F.bundle X).bip A).Rational q.rel := by
  obtain ⟨M, hM, h⟩ := EMetric.mem_closure_iff.mp (hf.dense _ A.form) ⊤ (by simp)
  obtain ⟨X, q, hM⟩ := hM
  refine ⟨X, q, ?_⟩
  rw [← Bundle.rational_form, ← Bundle.bip_form]
  have e : edist ((F.bundle X).form.bip A.form) ((F.bundle X).form.bip M) < ⊤ := by
    simpa using h
  exact (Form.rational_iff_of_edist_lt e _).mpr (Form.d_ne_bot.mp hM.rat)

private theorem fst_monic {P Q : R.G} (q : Sq P Q) :
    (q.rel.incl ≫ₐ bip.fst).Monic := by
  intro x y e
  apply q.rel.incl_monic
  rw [Mor.seq_apply, Mor.seq_apply] at e
  rw [← bip.pair_eta (q.rel.incl x), ← bip.pair_eta (q.rel.incl y)]
  exact congrArg₂ bip.pair e (q.single (x := bip.fst.act (q.rel.incl.act x))
    (by rw [bip.pair_eta]; exact q.rel.incl_mem x)
    (by rw [e, bip.pair_eta]; exact q.rel.incl_mem y))

private theorem snd_epic {P Q : R.G} (q : Sq P Q) :
    (q.rel.incl ≫ₐ bip.snd).Epic := by
  intro y
  obtain ⟨x, hx⟩ := q.onto y
  rw [← q.rel.range_incl] at hx
  obtain ⟨z, hz⟩ := hx
  exact ⟨z, by rw [Mor.seq_apply, hz, bip.snd_pair]⟩

/-- Every bundle is generically covered by an actual subobject of a wire.
The map p need not itself be epi (when using completed generation). -/
theorem cover (hf : F.FormGenerates close) (A : R.Bundle) :
    ∃ (X : C) (D : R.Bundle) (i : Mor D.obj (F.bundle X).obj) (p : Mor D.obj A.obj),
      i.Monic ∧ (D.map A p).Epic := by
  obtain ⟨X, q, U, hU⟩ := hf.rational_sq A
  let B := F.bundle X
  let D := (B.bip A).sub U q.rel.incl q.rel.incl_monic (by rw [q.rel.range_incl]; exact hU)
  have e : D.map (B.bip A) U.incl = q.rel.incl := (B.bip A).sub_map ..
  refine ⟨X, D, U.incl ≫ₐ bip.fst, U.incl ≫ₐ bip.snd, (D.monic_map_iff B _).mp ?_, ?_⟩
  · rw [D.map_seq (B.bip A), e, Bundle.map_fst]
    exact fst_monic q
  · rw [D.map_seq (B.bip A), e, Bundle.map_snd]
    exact snd_epic q

end OAI.NumberTheory.Langlands.AF.FormGenerates
