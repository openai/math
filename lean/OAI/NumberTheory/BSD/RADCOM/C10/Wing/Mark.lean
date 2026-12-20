module

public import OAI.NumberTheory.BSD.RADCOM.C10.Wing.Loss
import OAI.NumberTheory.BSD.RADCOM.C10.PP.Transit
import OAI.NumberTheory.BSD.RADCOM.C10.PP.Critical

/-!
# Conditioning a term by an external arrow

`mark U V C f` on coefficient A B : impose V, also imposing U
after projecting along f. Its rank has an exact formula, and bounds
relative to rank(U) × rank(C).
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.C10.Term
open Sheet

variable {s : Kit} {I : Type} [Fintype I] {P : Pins I}
  {A B C : s.N.Ob} {f : s.N.Arr} {X : HMat I}

def mark (U : Term s P A) (V : Term s P B) (C : s.N.Ob) (f : s.N.Arr) :
    Term s P (A * B) :=
  V.lamp A ⊓ (U.amp C).comap _ (A.id * f)

theorem zip_le_mark (U : Term s P A) (V : Term s P B) (hf : f :ₒ B ⟶ C) :
    U.zip V ≤ U.mark V C f := by
  apply le_inf (zip_le_lamp U V)
  rw [← map_le_iff_le_comap]
  exact (map_mono (zip_le_amp U V) _ _).trans (map_id_mul_amp_le _ hf)

theorem mark_mono {U U' : Term s P A} (h : U ≤ U') (V : Term s P B)
    (C : s.N.Ob) (f : s.N.Arr) :
    U.mark V C f ≤ U'.mark V C f :=
  inf_le_inf le_rfl (comap_mono (amp_mono h C) _ _)

theorem mark_le (U : Term s P A) (V : Term s P B) (C : s.N.Ob) (f : s.N.Arr) :
    U.mark V C f ≤ V.lamp A :=
  inf_le_left

theorem lift_mark {I' : Type} [Fintype I'] {P' : Pins I'}
    (e : PinEmb P P') (U : Term s P A) (V : Term s P B) (C : s.N.Ob) (f : s.N.Arr) :
    (U.mark V C f).lift e = (U.lift e).mark (V.lift e) C f :=
  rfl

variable [s.PPRank] (hx : P.Legal X)
include hx

theorem rk_inf_comap (U : Term s P A) (V : Term s P B) (f : s.N.Arr) :
    (U ⊓ V.comap A f).rk X =
      (U.map B f ⊓ V).rk X + (U.lost B f).rk X := by
  rw [← balance hx (U ⊓ V.comap A f) B f, map_inf_comap, lost, inf_assoc,
    inf_of_le_right (comap_mono bot_le _ _)]
  rfl

theorem rk_inf_comap_upper (U : Term s P A) (V : Term s P B) (f : s.N.Arr) :
    (U ⊓ V.comap A f).rk X ≤ V.rk X + (U.lost B f).rk X := by
  rw [rk_inf_comap hx]
  exact add_le_add (rk_mono hx inf_le_right) le_rfl

theorem rk_inf_comap_lower {U : Term s P A} {V W : Term s P B}
    (h : U.map B f ≤ W) (h' : V ≤ W) :
    U.rk X - (W.rk X - V.rk X) ≤ (U ⊓ V.comap A f).rk X := by
  rw [rk_inf_comap hx]
  linarith only [rk_val hx (U.map B f) V, balance hx U B f, rk_mono hx (sup_le h h')]

theorem rk_lost_lamp (V : Term s P B) (hf : f :ₒ B ⟶ C) (A : s.N.Ob) :
    ((V.lamp A).lost (A * C) (A.id * f)).rk X = A.rk * (V.lost C f).rk X := by
  apply add_left_cancel (a := ((V.lamp A).map (A * C) (A.id * f)).rk X)
  rw [balance hx, ← lamp_map V hf, rk_lamp hx, rk_lamp hx, ← mul_add, balance hx]

theorem rk_mark (U : Term s P A) (V : Term s P B) (hf : f :ₒ B ⟶ C) :
    (U.mark V C f).rk X =
      (U.zip (V.map C f)).rk X + A.rk * (V.lost C f).rk X := by
  rw [mark, rk_inf_comap hx, ← lamp_map V hf, inf_comm, rk_lost_lamp hx V hf]; rfl

theorem rk_mark_upper (U : Term s P A) (V : Term s P B) (hf : f :ₒ B ⟶ C) :
    (U.mark V C f).rk X ≤ U.rk X * C.rk + A.rk * (V.lost C f).rk X := by
  rw [mark, ← rk_lost_lamp hx V hf, ← rk_amp hx]
  exact rk_inf_comap_upper hx ..

theorem rk_mark_lower (U : Term s P A) (V : Term s P B) (C : s.N.Ob) (f : s.N.Arr) :
    U.rk X * C.rk - A.rk * (C.rk - V.rk X) ≤ (U.mark V C f).rk X := by
  unfold mark
  refine le_trans ?_ (rk_inf_comap_lower hx le_top le_top)
  rw [rk_top hx, s.rk_mul, rk_lamp hx, rk_amp hx]
  exact le_of_eq (by ring)

end OAI.NumberTheory.BSD.RADCOM.C10.Term
