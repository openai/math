module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.FormPole
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Form.FormMetric
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.FormInterval
import Mathlib.Tactic.Linarith

/-! # Poles of isomorphisms -/

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Form

open scoped Ac

variable {R : Arith} {X Y : R.G} (L : Form X) (M : Form Y) (i : IsoA X Y)

public lemma pole_hom_as_aid :
    L.pole M i.hom = (L.reframe i).pole M (aid Y) := by
  apply le_antisymm
  · simpa [pole_eq_zero.mpr (L.integral_reframe_hom i)] using
      pole_seq L (L.reframe i) M i.hom (aid Y)
  · simpa [pole_eq_zero.mpr (L.integral_reframe_inv i)] using
      pole_seq (L.reframe i) L M i.inv i.hom

public lemma pole_inv_as_aid :
    M.pole L i.inv = M.pole (L.reframe i) (aid Y) := by
  apply le_antisymm
  · simpa [pole_eq_zero.mpr (L.integral_reframe_inv i)] using
      pole_seq M (L.reframe i) L (aid Y) i.inv
  · simpa [pole_eq_zero.mpr (L.integral_reframe_hom i)] using
      pole_seq M L (L.reframe i) i.inv i.hom

public lemma pole_hom_finite :
    L.pole M i.hom < ⊤ ↔ edist (L.reframe i) M < ⊤ := by
  rw [pole_hom_as_aid, edist_lt_top]

variable {L M i}

public lemma pole_inv_finite (h : L.pole M i.hom < ⊤) :
    M.pole L i.inv < ⊤ := by
  rw [pole_inv_as_aid, ← edist_lt_top, edist_comm, ← pole_hom_finite]
  exact h

public lemma pole_hom_sub (h : L.pole M i.hom < ⊤) :
    (L.pole M i.hom).toReal - (M.pole L i.inv).toReal = L.deg - M.deg := by
  rw [pole_hom_finite] at h
  obtain ⟨_,hg⟩ := exists_glb_of_edist_lt h
  have hd := domain_aid_iff.mpr hg
  rw [pole_hom_as_aid,pole_inv_as_aid,hd.pole_toReal,hd.flip.pole_toReal,deg_reframe]
  linarith

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Form
