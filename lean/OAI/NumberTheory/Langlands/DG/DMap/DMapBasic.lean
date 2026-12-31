module

public import OAI.NumberTheory.Langlands.DG.DMap.DMap
public import OAI.NumberTheory.Langlands.DG.DMap.DMapExact
public import OAI.NumberTheory.Langlands.ScaleDef
public import OAI.NumberTheory.Langlands.Price.Distance
import OAI.NumberTheory.Langlands.Price.Compare
import OAI.NumberTheory.Langlands.MassBasic

/-! # Basic price transport -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.DG.DMap

open CategoryTheory

variable {A B C : DGCat.{0}} [Stable A] [Stable B] [Stable C]
  {P : Price A.triCat} {Q : Price B.triCat} {R : Price C.triCat}
  {F : A ⟶ B} {G : B ⟶ C} {r s d e : ℝ}

theorem shows_one : F.Shows P Q 1 ↔ P.Display Q F.h := by
  constructor
  · exact fun a => ⟨F.exact, fun X => by simpa using a.charge X, a.high, a.low⟩
  · exact fun a => ⟨one_pos, fun X => by simpa using a.charge X, a.high, a.low⟩

theorem Shows.refl (P : Price A.triCat) : Shows (𝟙 A) P P 1 :=
  shows_one.mpr ((Price.Display.refl P).of_iso (hId A).symm)

theorem Shows.trans (a : F.Shows P Q r) (b : G.Shows Q R s) :
    (F ≫ G).Shows P R (r * s) where
  pos := mul_pos a.pos b.pos
  charge X := by
    rw [R.Z_iso (F.objComp G _), b.charge, a.charge, Complex.ofReal_mul]
    ring
  high _ _ h := R.high_iso (b.high (a.high h)) (F.objComp G _).symm
  low _ _ h := R.low_iso (b.low (a.low h)) (F.objComp G _).symm

theorem Shows.strict (a : F.Shows P Q r) : P.Strict Q F.h 0 where
  high _ _ h := by rw [sub_zero]; exact a.high h
  low _ _ h := by rw [add_zero]; exact a.low h


theorem Shows.sends (a : F.Shows P Q r) : P.Sends Q F.h 0 := a.strict.sends

theorem Shows.display (a : F.Shows P Q r) : (P.scale r 0).Display Q F.h where
  exact := F.exact
  charge X := by rw [P.scale_Z a.pos]; simpa using a.charge X
  high _ _ h := a.high (by simpa only [Price.scale_high, sub_zero] using h)
  low _ _ h := a.low (by simpa only [Price.scale_low, sub_zero] using h)

theorem shows_of_display (r0 : 0 < r) (a : (P.scale r 0).Display Q F.h) : F.Shows P Q r where
  pos := r0
  charge X := (a.charge X).trans (by rw [P.scale_Z r0]; simp)
  high _ _ h := a.high (by simpa only [Price.scale_high, sub_zero])
  low _ _ h := a.low (by simpa only [Price.scale_low, sub_zero])

theorem toll_id_of_close {P' : Price A.triCat} (a : P.Close P' d) : Toll (𝟙 A) P P' d where
  sends := a.disp.sends.of_iso (hId A).symm
  mass X := (P'.mass_iso (objId A X)).trans_le (a.mass X)

theorem Toll.refl (P : Price A.triCat) : Toll (𝟙 A) P P 0 :=
  toll_id_of_close (.refl P)

theorem Toll.mono (a : F.Toll P Q d) (le : d ≤ e) : F.Toll P Q e where
  sends := a.sends.mono le
  mass X := (a.mass X).trans
    (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr le) (P.mass_nonneg _))


theorem Toll.trans (a : F.Toll P Q d) (b : G.Toll Q R e) :
    (F ≫ G).Toll P R (d + e) where
  sends := (a.sends.trans b.sends).of_iso (hComp F G).symm
  mass X := by
    rw [R.mass_iso (objComp ..), Real.exp_add, mul_comm (Real.exp d), mul_assoc]
    exact (b.mass _).trans (mul_le_mul_of_nonneg_left (a.mass _) (Real.exp_pos _).le)

theorem Toll.bounded (a : F.Toll P Q d) : P.MapBounded Q F.h :=
  ⟨⟨_,a.sends⟩,⟨_,a.mass⟩⟩

theorem exists_toll (a : P.MapBounded Q F.h) : ∃ d, F.Toll P Q d := by
  obtain ⟨⟨d,h⟩,⟨k,hk⟩⟩ := a
  refine ⟨max d k, h.mono (le_max_left ..), fun X => (hk X).trans ?_⟩
  exact mul_le_mul_of_nonneg_right ((le_max_right d k).trans
    (by linarith [Real.add_one_le_exp (max d k)])) (P.mass_nonneg _)

end OAI.NumberTheory.Langlands.DG.DMap
