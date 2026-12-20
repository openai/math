module

public import OAI.NumberTheory.BSD.C02.Entropy.FullPages

/-!
# Operations on full pages

Basic movement between duration pages. In particular, image under a label map is
monotone on cuts across duration windows.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.C02.FullPages

open HeckeWeil.AR HeckeWeil.Ent

variable {s : HeckeWeil.Ent.Scale} {K : NF} (P : FullPages s K) {A B : Reg s}
variable {v : K.Pl} {d e : ℝ}

theorem loc_mono : Monotone (P.loc (A := A) (v := v) (d := d)) :=
  fun _ _ h ↦ P.loc_le_loc.mpr h

theorem loc_injective : Function.Injective (P.loc (A := A) (v := v) (d := d)) :=
  fun _ _ h ↦ (P.loc_le_loc.mp h.le).antisymm (P.loc_le_loc.mp h.ge)

theorem loc_bot (A : Reg s) (v : K.Pl) (d : ℝ) :
    P.loc (⊥ : (P.L v d).Cut A) = anchor 0 := by
  obtain ⟨X,h⟩ := P.exists_loc (A := A) (v := v) d (anchor 0)
    ⟨le_rfl, monotone_shift _ (le_max_right ..)⟩
  exact ((P.loc_mono bot_le).trans_eq h).antisymm (P.cap_loc _).1

theorem loc_top (A : Reg s) (v : K.Pl) (d : ℝ) :
    P.loc (⊤ : (P.L v d).Cut A) = anchor (max d 0) := by
  obtain ⟨X,h⟩ := P.exists_loc (A := A) (v := v) d (anchor (max d 0))
    ⟨monotone_shift _ (le_max_right ..), le_rfl⟩
  exact (P.cap_loc _).2.antisymm (h.ge.trans (P.loc_mono le_top))

theorem gap_loc (X Y : (P.L v d).Cut A) :
    gap (P.loc X) (P.loc Y) = gap X Y := by
  rw [gap, gap, ← P.loc_inf, P.len_loc, P.len_loc]

theorem loc_map_congr (f : Value A B) {X : (P.L v d).Cut B}
    {X' : (P.L v e).Cut B} (h : P.loc X = P.loc X') :
    P.loc (((P.L v d).map f).map X) = P.loc (((P.L v e).map f).map X') := by
  simpa only [shift_zero, sup_eq_left.mpr (P.cap_loc _).1] using
    P.map_suffix f X X' 0 le_rfl (by rw [shift_zero, sup_eq_left.mpr (P.cap_loc _).1, h])

theorem loc_map_mono (f : Value A B) {X : (P.L v d).Cut B}
    {X' : (P.L v e).Cut B} (h : P.loc X ≤ P.loc X') :
    P.loc (((P.L v d).map f).map X) ≤ P.loc (((P.L v e).map f).map X') := by
  obtain ⟨Y,hY⟩ := P.exists_loc e (P.loc X) ⟨(P.cap_loc X).1, h.trans (P.cap_loc X').2⟩
  rw [P.loc_map_congr f hY.symm]
  exact P.loc_mono (((P.L v e).map f).map_mono (P.loc_le_loc.mp (hY.le.trans h)))

end OAI.NumberTheory.BSD.C02.FullPages
