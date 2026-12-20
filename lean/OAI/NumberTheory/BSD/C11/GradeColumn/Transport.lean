module

public import OAI.NumberTheory.BSD.C11.GradeColumn.Grades
public import OAI.NumberTheory.BSD.C11.Mural.Tracks
public import OAI.NumberTheory.BSD.C09.Chart.IsoCut

/-! # Grading and change of coordinates -/

public section

open OAI.NumberTheory.HeckeWeil.AR OAI.NumberTheory.ShaFiniteness OAI.NumberTheory.ShaFiniteness.Stage OAI.NumberTheory.ShaFiniteness.Stage.Obj

namespace OAI.NumberTheory.BSD.Mural.Matches

variable {C : Stage} [C.Full] {X Y X' Y' : C.Obj}
variable {D : Degree X.Cut} {E : Degree Y.Cut} {D' : Degree X'.Cut} {E' : Degree Y'.Cut}
variable {f : X ≅ₒ Y} {g : X' ≅ₒ Y'}

private lemma reg_cut (he : ∀ U, E.extd (f.cut U) = D.extd U) (U) :
    E.reg (f.cut U) ↔ D.reg U := by
  rw [← Degree.extd_ne_bot, he, Degree.extd_ne_bot]

private lemma d_cut (he : ∀ U, E.extd (f.cut U) = D.extd U) {U} (h : D.reg U) :
    E.d (f.cut U) = D.d U := by
  simpa [E.extd_eq ((reg_cut he _).mpr h), D.extd_eq h] using he U

variable {ι κ : Type} [PartialOrder ι] [PartialOrder κ] {e : ι ≃o κ}

lemma flat_extd [Finite ι] [Finite κ] {m : Mural ι X X'} {n : Mural κ Y Y'}
    (h : m.Matches n e f g) (he : ∀ U, E.extd (f.cut U) = D.extd U)
    (hd : m.net.Flat D) : n.net.Flat E := by
  constructor
  intro s t
  rw [← h.net_pull, ← h.net_pull, ← Iso.cut_eq_map, ← Iso.cut_eq_map]
  refine ⟨(reg_cut he _).mpr (hd.reg _), (reg_cut he _).mpr (hd.reg _), ?_⟩
  rw [← map_inf, ← map_sup, ← map_inf, ← map_sup,
    d_cut he (hd.reg _), d_cut he (hd.reg _), d_cut he (hd.reg _), d_cut he (hd.reg _), hd.eq]

variable [Fintype ι] [Fintype κ] {m : Mural ι X X'} {n : Mural κ Y Y'} {p : ι → ℝ} {q : κ → ℝ}
variable (h : m.Matches n e f g)
variable (he : ∀ U, E.extd (f.cut U) = D.extd U)
variable (hq : ∀ i, q (e i) = p i)
variable (hD : D.Grades D' m p)
include h he hD

private lemma reg_iff (V : X'.Cut) :
    (n.Split (g.cut V) ∧ ∀ j, E.reg (n.back j (g.cut V))) ↔ D'.reg V := by
  rw [Iso.cut_eq_map, h.split_iff, hD.reg, e.surjective.forall]
  simp only [← h.map_back]
  simp only [← Iso.cut_eq_map, reg_cut he]

include hq

private lemma val_eq {V : X'.Cut} (hV : D'.reg V) :
    ∑ j, (E.d (n.back j (g.cut V)) - E.d (n.net.lo j) -
      q j * (len (n.back j (g.cut V)) - len (n.net.lo j))) = D'.d V := by
  rw [hD.d hV]
  symm
  refine Fintype.sum_equiv e.toEquiv _ _ fun i => ?_
  rw [OrderIso.coe_toEquiv, Iso.cut_eq_map, ← h.map_back, ← h.lo,
    ← Iso.cut_eq_map, ← Iso.cut_eq_map, Iso.len_cut, Iso.len_cut, hq,
    d_cut he (((hD.reg _).mp hV).2 i), d_cut he (hD.flat.reg_lo _)]

lemma extd_grades (hE : E.Grades E' n q) (V) : E'.extd (g.cut V) = D'.extd V := by
  have r := (hE.reg _).trans (h.reg_iff he hD V)
  by_cases hv : D'.reg V
  · rw [D'.extd_eq hv, E'.extd_eq (r.mpr hv), hE.d (r.mpr hv), h.val_eq he hq hD hv]
  · rw [D'.extd_eq_bot.mpr hv, E'.extd_eq_bot.mpr (r.not.mpr hv)]

lemma grades (he' : ∀ V, E'.extd (g.cut V) = D'.extd V) : E.Grades E' n q where
  flat := h.flat_extd he hD.flat
  reg W := by
    obtain ⟨V, rfl⟩ := g.cut.surjective W
    rw [reg_cut he', h.reg_iff he hD]
  d {W} hW := by
    obtain ⟨V, rfl⟩ := g.cut.surjective W
    have hV := (reg_cut he' _).mp hW
    rw [d_cut he' hV, h.val_eq he hq hD hV]

end OAI.NumberTheory.BSD.Mural.Matches
