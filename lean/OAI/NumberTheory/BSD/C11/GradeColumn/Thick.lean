module
public import OAI.NumberTheory.ShaFiniteness.Bundle.Stage.Exact
public import OAI.NumberTheory.BSD.Prob.Degree.Basic

/-!
# Thickening an integral graph

For an integral map of a degree pair, we will grade its graph using a
square filtration. Compute the degree of a relation restricted over a
domain prefix and thickened vertically (the preimage of a grade graph).
Only requires supermodularity with the ext-degree additivity rule, not
a full chart.
-/

@[expose] public section

noncomputable section

open OAI.NumberTheory.HeckeWeil.AR OAI.NumberTheory.ShaFiniteness OAI.NumberTheory.ShaFiniteness.Stage OAI.NumberTheory.ShaFiniteness.Stage.Obj

namespace OAI.NumberTheory.BSD.C11.GradeColumn

variable {C : Stage} {X Y : C.Obj}

/-- Thickened graph. -/
def thick (f : X ⟶ₒ Y) (U : X.Cut) (V : Y.Cut) : (X ×ₒ Y).Cut :=
  f.graphOn U ⊔ (⊥ : X.Cut).prod V

variable (f : X ⟶ₒ Y) (U : X.Cut) (V : Y.Cut)

lemma pair_mem_thick (x : X) (y : Y) : (x, y) ∈ thick f U V ↔ x ∈ U ∧ y - f x ∈ V := by
  constructor
  · intro h
    obtain ⟨⟨x, y⟩, h, ⟨z, w⟩, h', e⟩ := Cut.mem_sup.mp h
    simp only [Hom.mem_graphOn, Cut.mem_prod, Cut.mem_bot] at h h'
    rcases h with ⟨hx, rfl⟩
    rcases h' with ⟨rfl, hw⟩
    change (_, _) = (_, _) at e
    cases e
    simpa using And.intro hx hw
  · rintro ⟨hx, hy⟩
    exact Cut.mem_sup.mpr ⟨(x, f x), by simpa, (0, y - f x), by simpa,
      Prod.ext (add_zero x) (add_sub_cancel (f x) y)⟩

lemma mem_thick (p : X ×ₒ Y) : p ∈ thick f U V ↔ p.1 ∈ U ∧ p.2 - f p.1 ∈ V :=
  pair_mem_thick f U V _ _

private lemma inf_strip :
    thick f U V ⊓ (⊥ : X.Cut).prod (⊤ : Y.Cut) = (⊥ : X.Cut).prod V := by
  apply Cut.ext
  rintro ⟨x, y⟩
  by_cases hx : x = 0 <;> simp [mem_thick, hx]

private lemma sup_strip :
    thick f U V ⊔ (⊥ : X.Cut).prod (⊤ : Y.Cut) = U.prod (⊤ : Y.Cut) := by
  apply le_antisymm
  · refine sup_le ?_ ?_
    · rintro ⟨x, y⟩ h
      simpa using ((pair_mem_thick ..).mp h).1
    · rintro ⟨x, y⟩ h
      have : x = 0 := by simpa using h
      simp [this]
  rintro ⟨x, y⟩ h
  have : x ∈ U := by simpa using h
  exact Cut.mem_sup.mpr ⟨(x, f x), by simp [mem_thick, this], (0, y - f x), by simp,
    Prod.ext (add_zero x) (add_sub_cancel (f x) y)⟩

lemma len_thick : len (thick f U V) = len U + len V := by
  have h := len_val (thick f U V) ((⊥ : X.Cut).prod (⊤ : Y.Cut))
  rw [inf_strip, sup_strip] at h
  simp only [Cut.len_prod] at h
  linarith


variable [C.Full]

def Bipair (D : Degree X.Cut) (E : Degree Y.Cut) (F : Degree (X ×ₒ Y).Cut) : Prop :=
  ∀ U V, F.extd (U.prod V) = D.extd U + E.extd V

namespace Bipair

variable {D : Degree X.Cut} {E : Degree Y.Cut} {F : Degree (X ×ₒ Y).Cut}

lemma extd_thick_le (h : Bipair D E F) : F.extd (thick f U V) ≤ D.extd U + E.extd V := by
  have e := F.supermod_extd (thick f U V) ((⊥ : X.Cut).prod (⊤ : Y.Cut))
  rw [h, inf_strip, sup_strip, h, h, D.extd_bot, zero_add, zero_add, ← add_assoc,
    add_comm (E.extd V)] at e
  exact (WithBot.add_le_add_iff_right (by simp : E.extd ⊤ ≠ ⊥)).mp e

lemma extd_thick (h : Bipair D E F) (hi : F.extd f.graph = D.extd ⊤) :
    F.extd (thick f U V) = D.extd U + E.extd V := by
  apply le_antisymm (h.extd_thick_le ..)
  have cut : D.extd U ≤ F.extd (f.graphOn U) := by
    let r := U.prod (⊤ : Y.Cut)
    have up : r ⊔ f.graph = (⊤ : X.Cut).prod (⊤ : Y.Cut) := by
      apply Cut.ext
      rintro ⟨x, y⟩
      simp only [Cut.mem_prod, Cut.mem_top, true_and, iff_true]
      exact Cut.mem_sup.mpr ⟨(0, y - f x), by simp [r], (x, f x), by simp,
        Prod.ext (zero_add x) (sub_add_cancel y (f x))⟩
    have dn : r ⊓ f.graph = f.graphOn U := Cut.ext fun _ => by simp [r]
    have e := F.supermod_extd r f.graph
    rw [up, dn, hi, h, h, add_assoc, add_comm (E.extd ⊤)] at e
    exact (WithBot.add_le_add_iff_right (by simp)).mp e
  have dn : f.graphOn U ⊓ (⊥ : X.Cut).prod V = ⊥ := by
    apply bot_unique
    rintro ⟨x, y⟩ h
    simp only [Cut.mem_inf, Cut.mem_prod, Cut.mem_bot, Hom.mem_graphOn] at h
    rcases h with ⟨⟨_, rfl⟩, rfl, _⟩
    exact Prod.ext rfl (map_zero f)
  have e := F.supermod_extd (f.graphOn U) ((⊥ : X.Cut).prod V)
  rw [dn, h] at e
  exact (add_le_add cut le_rfl).trans (by simpa [thick] using e)

lemma unpack_reg {u : X.Cut} {v : Y.Cut} {w : (X ×ₒ Y).Cut}
    (e : F.extd w = D.extd u + E.extd v) :
    F.reg w ↔ D.reg u ∧ E.reg v := by
  rw [← Degree.extd_ne_bot, e, WithBot.add_ne_bot, Degree.extd_ne_bot, Degree.extd_ne_bot]

lemma unpack {u : X.Cut} {v : Y.Cut} {w : (X ×ₒ Y).Cut}
    (e : F.extd w = D.extd u + E.extd v) (hu : D.reg u) (hv : E.reg v) :
    F.d w = D.d u + E.d v := by
  have hw := (unpack_reg e).mpr ⟨hu, hv⟩
  rw [F.extd_eq hw, D.extd_eq hu, E.extd_eq hv, ← WithBot.coe_add, WithBot.coe_eq_coe] at e
  exact e

lemma reg_prod (h : Bipair D E F) : F.reg (U.prod V) ↔ D.reg U ∧ E.reg V :=
  unpack_reg (h U V)

lemma d_prod (h : Bipair D E F) {u : X.Cut} {v : Y.Cut} (hu : D.reg u) (hv : E.reg v) :
    F.d (u.prod v) = D.d u + E.d v :=
  unpack (h u v) hu hv

end Bipair

end OAI.NumberTheory.BSD.C11.GradeColumn
