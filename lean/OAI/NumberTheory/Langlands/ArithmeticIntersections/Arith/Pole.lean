module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Debit
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.FormDomain
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.GraphRat
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.FormMap
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.FormBip

/-!
# Alternate poles

Composition and addition bounds.
-/

public section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith

open scoped Ac

variable {R : Arith} {P Q S : R.G} {L : Form P} {M : Form Q} {f : Mor P Q}

theorem Form.pole_lt_iff_rat :
    L.pole M f < ⊤ ↔ L.rep.Rat M.rep f := by
  rw [← Bundle.pole_lt_top, form_rep, form_rep]

namespace TorsionLength

variable (ℓ : TorsionLength R)

theorem pole_lt_top : ℓ.pole L M f < ⊤ ↔ L.pole M f < ⊤ := by
  rw [pole]
  split <;> simp_all

theorem pole_eq_top : ℓ.pole L M f = ⊤ ↔ L.pole M f = ⊤ := by
  simp only [← not_lt_top_iff, pole_lt_top]

variable {A B : R.Bundle} {g : Mor A.gen B.gen}

theorem debit_rep (hg : A.Rat B g) :
    ℓ.debit A.form.rep B.form.rep g = ℓ.debit A B g := by
  apply le_antisymm
  · simpa only [Mor.aid_seq, Mor.seq_aid] using
      ℓ.debit_comp hg A.integral_ofRep B.integral_toRep
  · have hr := Form.pole_lt_iff_rat.mp (Bundle.pole_lt_top.mpr hg)
    simpa only [Mor.aid_seq, Mor.seq_aid] using
      ℓ.debit_comp hr A.integral_toRep B.integral_ofRep

theorem pole_rep_eq (h : L.rep.Rat M.rep f) :
    ℓ.pole L M f = ENNReal.ofReal (ℓ.debit L.rep M.rep f) :=
  ite_eq_left (Form.pole_lt_iff_rat.mpr h)

theorem pole_eq (hg : A.Rat B g) :
    ℓ.pole A.form B.form g = ENNReal.ofReal (ℓ.debit A B g) := by
  rw [ℓ.pole_rep_eq (Form.pole_lt_iff_rat.mp (Bundle.pole_lt_top.mpr hg)), ℓ.debit_rep hg]

theorem pole_toReal (hg : A.Rat B g) :
    (ℓ.pole A.form B.form g).toReal = ℓ.debit A B g := by
  rw [ℓ.pole_eq hg, ENNReal.toReal_ofReal (ℓ.debit_nonneg hg)]

theorem pole_eq_zero (h : L.Integral M f) : ℓ.pole L M f = 0 := by
  have k : L.rep.Integral M.rep f := h
  rw [ℓ.pole_rep_eq k.rat, ℓ.debit_zero k, ENNReal.ofReal_zero]

theorem pole_aid_eq_zero {X : Form P} (h : L ≤ X) :
    ℓ.pole L X (aid P) = 0 :=
  ℓ.pole_eq_zero ((Form.le_iff ..).mp h)

@[simp] theorem pole_aid_self (L : Form P) : ℓ.pole L L (aid P) = 0 :=
  ℓ.pole_aid_eq_zero le_rfl

variable (L M)

@[simp] theorem pole_zero : ℓ.pole L M 0 = 0 := ℓ.pole_eq_zero (Form.integral_zero ..)

theorem pole_seq (N : Form S) (f : Mor P Q) (g : Mor Q S) :
    ℓ.pole L N (f ≫ₐ g) ≤ ℓ.pole L M f + ℓ.pole M N g := by
  rcases (le_top (a := ℓ.pole L M f)).eq_or_lt with h | h
  · rw [h, top_add]; exact le_top
  rcases (le_top (a := ℓ.pole M N g)).eq_or_lt with k | k
  · rw [k, add_top]; exact le_top
  rw [pole_lt_top, Form.pole_lt_iff_rat] at h k
  rw [ℓ.pole_rep_eq (h.seq k), ℓ.pole_rep_eq h, ℓ.pole_rep_eq k]
  exact (ENNReal.ofReal_le_ofReal (ℓ.debit_seq h k)).trans ENNReal.ofReal_add_le

theorem pole_add (f g : Mor P Q) :
    ℓ.pole L M (f + g) ≤ ℓ.pole L M f + ℓ.pole L M g := by
  rcases (le_top (a := ℓ.pole L M f)).eq_or_lt with h | h
  · rw [h, top_add]; exact le_top
  rcases (le_top (a := ℓ.pole L M g)).eq_or_lt with k | k
  · rw [k, add_top]; exact le_top
  rw [pole_lt_top, Form.pole_lt_iff_rat] at h k
  rw [ℓ.pole_rep_eq (h.add k), ℓ.pole_rep_eq h, ℓ.pole_rep_eq k]
  exact (ENNReal.ofReal_le_ofReal (ℓ.debit_add h k)).trans ENNReal.ofReal_add_le

@[simp] theorem pole_neg (f : Mor P Q) :
    ℓ.pole L M (-f) = ℓ.pole L M f := by
  suffices ∀ g, ℓ.pole L M (-g) ≤ ℓ.pole L M g from
    le_antisymm (this f) (by simpa using this (-f))
  intro g
  rcases (le_top (a := ℓ.pole L M g)).eq_or_lt with h | h
  · rw [h]; exact le_top
  rw [pole_lt_top, Form.pole_lt_iff_rat] at h
  rw [ℓ.pole_rep_eq h.neg, ℓ.pole_rep_eq h, ℓ.debit_neg h]

theorem pole_aid_triangle (X Y : Form P) :
    ℓ.pole L Y (aid P) ≤ ℓ.pole L X (aid P) + ℓ.pole X Y (aid P) := by
  simpa using ℓ.pole_seq L X Y (aid P) (aid P)

variable {L M}

theorem pole_comp_le {T : R.G} {X : Form S} {Y : Form T} {i : Mor S P}
    (hi : X.Integral L i) (f : Mor P Q) {p : Mor Q T} (hp : M.Integral Y p) :
    ℓ.pole X Y (i ≫ₐ f ≫ₐ p) ≤ ℓ.pole L M f := by
  calc
    _ ≤ ℓ.pole X L i + (ℓ.pole L M f + ℓ.pole M Y p) :=
      (ℓ.pole_seq ..).trans (add_le_add le_rfl (ℓ.pole_seq ..))
    _ = _ := by rw [ℓ.pole_eq_zero hi, ℓ.pole_eq_zero hp, add_zero, zero_add]

theorem pole_reframe {T : R.G} (L : Form P) (M : Form Q)
    (d : IsoA P S) (e : IsoA Q T) (f : Mor P Q) :
    ℓ.pole (L.reframe d) (M.reframe e) (d.inv ≫ₐ f ≫ₐ e.hom) = ℓ.pole L M f := by
  refine le_antisymm
    (ℓ.pole_comp_le (L.integral_reframe_inv _) f (M.integral_reframe_hom _)) ?_
  simpa using ℓ.pole_comp_le (L.integral_reframe_hom d)
    (d.inv ≫ₐ f ≫ₐ e.hom) (M.integral_reframe_inv e)

end TorsionLength
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith
