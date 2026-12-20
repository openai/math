module

public import OAI.NumberTheory.BSD.RADCOM.C10.PP.Ops
public import OAI.NumberTheory.BSD.RADCOM.Cat.Tensor.Basic
import OAI.NumberTheory.BSD.RADCOM.C10.PP.Transit
import OAI.NumberTheory.BSD.RADCOM.C10.Qry.Product
import OAI.NumberTheory.BSD.RADCOM.Cat.Tensor.Exact
import OAI.NumberTheory.BSD.RADCOM.Cat.Tensor.Reg

/-!
# Cylindrical conjunction

Combine terms on a common geometry and different external objects.
(Thus `Term.box` would be `zip` of lifts.) Formal rules for this operation
and amplification, especially on mapping one factor along a mono.
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.C10.Term
open Sheet Ob Arr

variable {s : Kit} {I : Type} [Fintype I] {P : Pins I}
    {A B C : s.N.Ob} {f : s.N.Arr}

section Transport

theorem cast_le_cast_iff {U V : Term s P A} (e : A = B) :
    U.cast e ≤ V.cast e ↔ U ≤ V := Iff.rfl

theorem cast_mono {U V : Term s P A} (h : U ≤ V) (e : A = B) :
    U.cast e ≤ V.cast e := h

theorem cast_le_iff {U : Term s P A} {V : Term s P B} (e : A = B) :
    U.cast e ≤ V ↔ U ≤ V.cast e.symm := Iff.rfl

theorem cast_inf (U V : Term s P A) (e : A = B) :
    (U ⊓ V).cast e = U.cast e ⊓ V.cast e := by cases e; rfl

theorem cast_top (e : A = B) :
    (⊤ : Term s P A).cast e = ⊤ := by cases e; rfl

theorem cast_bot (e : A = B) :
    (⊥ : Term s P A).cast e = ⊥ := by cases e; rfl


theorem cast_eq_iff {U : Term s P A} {V : Term s P B} (e : A = B) :
    U.cast e = V ↔ U = V.cast e.symm := by cases e; rfl

theorem amp_cast (U : Term s P A) (e : A = B) (C : s.N.Ob) :
    (U.cast e).amp C = (U.amp C).cast (by rw [e]) := rfl

theorem lamp_cast (U : Term s P A) (e : A = B) (C : s.N.Ob) :
    (U.cast e).lamp C = (U.lamp C).cast (by rw [e]) := by cases e; rfl

theorem amp_congr_arg (U : Term s P A) (e : B = C) :
    U.amp B = (U.amp C).cast (by rw [e]) := by cases e; rfl

theorem lamp_congr_arg (U : Term s P A) (e : B = C) :
    U.lamp B = (U.lamp C).cast (by rw [e]) := by cases e; rfl

theorem map_id_cast (U : Term s P A) (e : A = B) :
    U.map B A.id = U.cast e := by cases e; rw [map_id, cast_refl]

end Transport

theorem lamp_apart (U : Term s P A) (h : A.Apart B) :
    U.lamp B = (U.amp B).cast h.eq := by
  rw [lamp, h.swap, map_id_cast _ h.eq]

theorem lamp_one (U : Term s P A) :
    U.lamp 1 = U.cast (one_mul _).symm := by
  rw [lamp_apart _ (by wt), amp_one, cast_cast]

section Map

theorem comap_swap (U : Term s P (B * A)) :
    U.comap (A * B) (A.swap B) = U.map (A * B) (B.swap A) := by
  rw [← comap_map_of_mono (U.map (A * B) (B.swap A)) (swap_on A B) (mono_swap ..)]
  rwₒ [map_map (Y := A * B), swap_swap, map_id]

theorem lamp_eq_comap (U : Term s P A) (B : s.N.Ob) :
    U.lamp B = (U.amp B).comap (B * A) (B.swap A) := by
  rw [lamp, comap_swap]

theorem lamp_comap (U : Term s P B) (hf : f :ₒ A ⟶ B) (C : s.N.Ob) :
    (U.comap A f).lamp C = (U.lamp C).comap (C * A) (C.id * f) := by
  rwₒ [lamp_eq_comap, lamp_eq_comap, amp_comap _ hf, comap_comap (Y := A * C),
    comap_comap (Y := C * B), swap_nat_on (show C.id :ₒ C ⟶ C by wt) hf]

theorem map_id_mul_amp_le (U : Term s P C) (hf : f :ₒ A ⟶ B) :
    (U.amp A).map (C * B) (C.id * f) ≤ U.amp B := by
  intro d
  have h := U.eval_le_full d
  rwₒ [eval_map, eval_amp, eval_amp, ← mul_assoc, ← id_mul, map_id_mul]
  exact PP.rectangle_mono le_rfl (by wt)


private theorem comap_rect_mono {g : s.N.Arr} (hg : g :ₒ A ⟶ B) (hm : g.Mono)
    {U : s.N.Cut} (h : U ≤ C.full) :
    (C.id * g).comap (U * B.full) = U * A.full := by
  rwₒ [Arr.comap_mul_mul, ((mono_id C).mul hm).ker, bot_sup_eq, Ob.comap_id,
    Arr.comap_full, hg.src, inf_eq_left.mpr h]

theorem comap_id_mul_amp (U : Term s P C) (hf : f :ₒ A ⟶ B) (hm : f.Mono) :
    (U.amp B).comap (C * A) (C.id * f) = U.amp A := by
  apply ext; intro d
  rwₒ [eval_comap, eval_amp, ← mul_assoc, ← id_mul,
    comap_rect_mono hf hm (U.eval_le_full d), ← eval_amp]
  exact inf_eq_right.mpr ((U.amp A).eval_le d)

theorem comap_mul_id_lamp (U : Term s P C) (hf : f :ₒ A ⟶ B) (hm : f.Mono) :
    (U.lamp B).comap (A * C) (f * C.id) = U.lamp A := by
  rwₒ [lamp_eq_comap, comap_comap (Y := B * C),
    swap_nat_on hf (show C.id :ₒ C ⟶ C by wt), ← comap_comap (Y := C * A),
    comap_id_mul_amp _ hf hm, ← lamp_eq_comap]

end Map

/-- Conjunction after amplifying. -/
def zip (U : Term s P A) (V : Term s P B) : Term s P (A * B) :=
  U.amp B ⊓ V.lamp A

variable (U : Term s P A) (V : Term s P B)

theorem lift_zip {I' : Type} [Fintype I'] {P' : Pins I'} (e : PinEmb P P') :
    (U.zip V).lift e = (U.lift e).zip (V.lift e) := rfl

theorem zip_le_amp : U.zip V ≤ U.amp B := inf_le_left
theorem zip_le_lamp : U.zip V ≤ V.lamp A := inf_le_right

theorem zip_top (B : s.N.Ob) :
    U.zip (⊤ : Term s P B) = U.amp B := by simp [zip]

theorem top_zip (A : s.N.Ob) :
    (⊤ : Term s P A).zip V = V.lamp A := by simp [zip]

theorem zip_bot (B : s.N.Ob) :
    U.zip (⊥ : Term s P B) = ⊥ := by simp [zip]

theorem bot_zip (A : s.N.Ob) :
    (⊥ : Term s P A).zip V = ⊥ := by simp [zip]

theorem zip_cast {A' B' : s.N.Ob} (e : A = A') (g : B = B') :
    (U.cast e).zip (V.cast g) = (U.zip V).cast (by rw [e,g]) := by
  cases e; cases g; rfl

theorem zip_mono {U U' : Term s P A} {V V' : Term s P B} (hu : U ≤ U') (hv : V ≤ V') :
    U.zip V ≤ U'.zip V' :=
  inf_le_inf (amp_mono hu _) (lamp_mono hv _)


theorem zip_inf_inf (U' : Term s P A) (V' : Term s P B) :
    (U ⊓ U').zip (V ⊓ V') = U.zip V ⊓ U'.zip V' := by
  rw [zip, zip, zip, amp_inf, lamp_inf, inf_inf_inf_comm]

theorem inf_zip (U' : Term s P A) :
    (U ⊓ U').zip V = U.zip V ⊓ U'.zip V := by
  rw [← zip_inf_inf, inf_idem V]

theorem zip_inf (V' : Term s P B) :
    U.zip (V ⊓ V') = U.zip V ⊓ U.zip V' := by
  rw [← zip_inf_inf, inf_idem U]

theorem zip_assoc (W : Term s P C) :
    (U.zip V).zip W = (U.zip (V.zip W)).cast (mul_assoc ..).symm := by
  unfold zip
  rw [amp_inf, lamp_inf, amp_amp, amp_lamp, lamp_lamp,
    cast_inf, cast_inf, cast_cast, cast_refl, inf_assoc]

theorem map_swap_zip :
    (U.zip V).map (B * A) (A.swap B) = V.zip U := by
  unfold zip lamp
  rwₒ [map_inf_of_mono, map_map (Y := A * B), swap_swap, map_id, inf_comm]

theorem zip_apart (h : A.Apart B) :
    U.zip V = (V.zip U).cast h.eq.symm := by
  rw [← map_swap_zip U V, h.swap, cast_map, map_id]

theorem map_left_zip_le (hf : f :ₒ A ⟶ C) :
    (U.zip V).map (C * B) (f * B.id) ≤ (U.map C f).zip V := by
  refine le_inf ?_ ((map_mono (zip_le_lamp U V) _ _).trans (lamp_image_le V hf))
  rw [amp_map _ hf]; exact map_mono (zip_le_amp U V) _ _

theorem map_right_zip_le (hf : f :ₒ B ⟶ C) :
    (U.zip V).map (A * C) (A.id * f) ≤ U.zip (V.map C f) := by
  refine le_inf ((map_mono (zip_le_amp U V) _ _).trans (map_id_mul_amp_le U hf)) ?_
  rw [lamp_map _ hf]; exact map_mono (zip_le_lamp U V) _ _

theorem map_left_zip_of_mono (hf : f :ₒ A ⟶ C) (hm : f.Mono) :
    (U.zip V).map (C * B) (f * B.id) = (U.map C f).zip V := by
  rw [zip, zip, amp_map _ hf, ← map_inf_comap, comap_mul_id_lamp _ hf hm]

theorem map_right_zip_of_mono (hf : f :ₒ B ⟶ C) (hm : f.Mono) :
    (U.zip V).map (A * C) (A.id * f) = U.zip (V.map C f) := by
  rw [zip, zip, lamp_map _ hf, inf_comm (U.amp C), ← map_inf_comap,
    comap_id_mul_amp _ hf hm, inf_comm (U.amp B)]


theorem comap_left_zip (hf : f :ₒ C ⟶ A) (hm : f.Mono) :
    (U.zip V).comap (C * B) (f * B.id) = (U.comap C f).zip V := by
  rw [zip, zip, comap_inf, amp_comap _ hf, comap_mul_id_lamp _ hf hm]

theorem comap_right_zip (hf : f :ₒ C ⟶ B) (hm : f.Mono) :
    (U.zip V).comap (A * C) (A.id * f) = U.zip (V.comap C f) := by
  rw [zip, zip, comap_inf, lamp_comap _ hf, comap_id_mul_amp _ hf hm]

/-- Part killed by an external map. -/
def lost (U : Term s P A) (B : s.N.Ob) (f : s.N.Arr) : Term s P A :=
  U ⊓ (⊥ : Term s P B).comap A f

theorem lost_le (B : s.N.Ob) (f : s.N.Arr) : U.lost B f ≤ U :=
  inf_le_left

theorem lost_mono {U U' : Term s P A} (hu : U ≤ U') (B : s.N.Ob) (f : s.N.Arr) :
    U.lost B f ≤ U'.lost B f :=
  inf_le_inf hu le_rfl

theorem inf_lost (U' : Term s P A) (B : s.N.Ob) (f : s.N.Arr) :
    U ⊓ U'.lost B f = (U ⊓ U').lost B f :=
  (inf_assoc ..).symm

theorem lost_inf (B : s.N.Ob) (f : s.N.Arr) (U' : Term s P A) :
    U.lost B f ⊓ U' = (U ⊓ U').lost B f := by
  rw [inf_comm, inf_lost, inf_comm U]


theorem amp_lost (hf : f :ₒ A ⟶ B) (C : s.N.Ob) :
    (U.lost B f).amp C = (U.amp C).lost (B * C) (f * C.id) := by
  rw [lost, amp_inf, amp_comap _ hf, amp_bot]; rfl

theorem lamp_lost (hf : f :ₒ A ⟶ B) (C : s.N.Ob) :
    (U.lost B f).lamp C = (U.lamp C).lost (C * B) (C.id * f) := by
  rw [lost, lamp_inf, lamp_comap _ hf, lamp_bot]; rfl

theorem lost_left_zip (hf : f :ₒ A ⟶ C) :
    (U.zip V).lost (C * B) (f * B.id) = (U.lost C f).zip V := by
  rw [zip, zip, amp_lost _ hf, lost_inf]

theorem lost_right_zip (hf : f :ₒ B ⟶ C) :
    (U.zip V).lost (A * C) (A.id * f) = U.zip (V.lost C f) := by
  rw [zip, zip, lamp_lost _ hf, inf_lost]

theorem cast_lost (h : A = B) (C : s.N.Ob) (f : s.N.Arr) :
    (U.lost C f).cast h = (U.cast h).lost C f := by cases h; rfl


theorem map_comap_exact {g : s.N.Arr} (hg : g :ₒ C ⟶ A)
    (hf : f :ₒ A ⟶ B) (he : Exact g f) :
    (U.comap C g).map A g = U.lost B f := by
  rw [map_comap, map_top hg, he.eq, lost, comap_bot hf, inf_comm]

theorem map_lost_comp {g : s.N.Arr} (hf : f :ₒ A ⟶ B) (hg : g :ₒ B ⟶ C) :
    (U.lost C (g ⊚ f)).map B f = (U.map B f).lost C g := by
  rw [lost, ← comap_comap _ hf hg, map_inf_comap]; rfl

theorem lost_lost_comp {g : s.N.Arr} (hf : f :ₒ A ⟶ B) (hg : g :ₒ B ⟶ C) :
    (U.lost C (g ⊚ f)).lost B f = U.lost B f := by
  rw [lost, lost, lost, ← comap_comap _ hf hg, inf_assoc,
    inf_eq_right.mpr (comap_mono bot_le _ f)]

end OAI.NumberTheory.BSD.RADCOM.C10.Term
