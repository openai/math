module
public import OAI.NumberTheory.BSD.RADCOM.Cat.Quotient.Defs
public import OAI.NumberTheory.BSD.RADCOM.Cat.Length.Product
public import OAI.NumberTheory.BSD.RADCOM.Cat.Tensor.Cross

/-!
# Quotient ranks

The codimension is the rank (resp. charge) of the quotient.
In pure rectangles with product length, it multiplies on crosses;
the corresponding gap formulas control change in either variable.
-/

public section
namespace OAI.NumberTheory.BSD.RADCOM.Sheet
open OAI.NumberTheory.HeckeWeil.AR

variable {C : Sheet} {X Y : C.Ob} {U V U' V' : C.Cut}

namespace Charge
variable (q : C.Charge)

lemma codim_bot (X : C.Ob) : q.codim X ⊥ = q.obj X := by simp [codim]

lemma codim_full (X : C.Ob) : q.codim X X.full = 0 := sub_self _

lemma add_codim (X : C.Ob) (U : C.Cut) : q U + q.codim X U = q.obj X := by
  unfold codim; ring

lemma codim_val (X : C.Ob) (U V : C.Cut) :
    q.codim X (U ⊓ V) + q.codim X (U ⊔ V) = q.codim X U + q.codim X V := by
  unfold codim
  rw [← add_sub_add_comm, ← add_sub_add_comm _ _ (q.eval U) (q.eval V), val]

lemma codim_sup (X : C.Ob) (U V : C.Cut) :
    q.codim X (U ⊔ V) = q.codim X U - q.gap V U := by
  rw [codim, codim, gap_eq_sup, sup_comm V]; ring

lemma codim_eq_gap (h : U ≤ X.full) : q.codim X U = q.gap X.full U := by
  rw [gap_eq_sup, sup_of_le_left h]; rfl

lemma codim_comap (f : C.Arr) (U : C.Cut) :
    q.codim f.src (f.comap U) = q.gap f.im U := by
  rw [q.codim_eq_gap (f.comap_le_full U), ← q.gap_map f le_rfl, f.map_full (by rfl)]

lemma codim_comap_epi {f : C.Arr} (he : f.Epi) (hu : U ≤ f.tgt.full) :
    q.codim f.src (f.comap U) = q.codim f.tgt U := by
  rw [codim_comap, codim_eq_gap q hu, he]

lemma codim_box (hu : U ≤ X.full) (hv : V ≤ Y.full) :
    q.codim (X ⊞ Y) (X.box Y U V) = q.codim X U + q.codim Y V := by
  rw [codim, obj_plus, box q hu hv, codim, codim]; ring

lemma codim_eq_quot [C.Coker] (hu : U ≤ X.full) :
    q.codim X U = q.obj (X.quot U) :=
  (q.obj_quot hu).symm

end Charge

namespace Ob
lemma qprod_eq_cross [C.Tensor] [C.Rectangle] (X : C.Ob) (U : C.Cut) (Y : C.Ob)
    (V : C.Cut) : X.qprod U Y V = X.cross Y U V := rfl

variable [C.Length]

lemma codim_bot (X : C.Ob) : X.codim ⊥ = X.rk := (Length.charge C).codim_bot X

lemma codim_full (X : C.Ob) : X.codim X.full = 0 := sub_self _

lemma codim_anti (X : C.Ob) : Antitone X.codim :=
  fun _ _ h => sub_le_sub_left (len_mono h) _

lemma codim_nonneg (hu : U ≤ X.full) : 0 ≤ X.codim U :=
  (codim_full X).symm.trans_le (X.codim_anti hu)

lemma codim_le (X : C.Ob) (U : C.Cut) : X.codim U ≤ X.rk :=
  (X.codim_anti bot_le).trans_eq (codim_bot X)

lemma codim_eq_zero_iff [C.Ranked] (hu : U ≤ X.full) :
    X.codim U = 0 ↔ U = X.full :=
  ⟨fun h => eq_of_len_eq hu (sub_eq_zero.mp h).symm, fun h => h.symm ▸ codim_full X⟩

lemma continuous_codim (X : C.Ob) : Continuous X.codim :=
  continuous_const.sub Cut.len_lipschitz.continuous

lemma len_add_codim (X : C.Ob) (U : C.Cut) : len U + X.codim U = X.rk :=
  (Length.charge C).add_codim X U

lemma codim_val (X : C.Ob) (U V : C.Cut) :
    X.codim (U ⊓ V) + X.codim (U ⊔ V) = X.codim U + X.codim V :=
  (Length.charge C).codim_val X U V

lemma codim_sup (X : C.Ob) (U V : C.Cut) :
    X.codim (U ⊔ V) = X.codim U - gap V U :=
  (Length.charge C).codim_sup X U V

lemma codim_eq_gap (hu : U ≤ X.full) : X.codim U = gap X.full U :=
  (Length.charge C).codim_eq_gap hu

lemma codim_comap (f : C.Arr) (U : C.Cut) :
    f.src.codim (f.comap U) = gap f.im U :=
  (Length.charge C).codim_comap f U

lemma codim_comap_epi {f : C.Arr} (he : f.Epi) (hu : U ≤ f.tgt.full) :
    f.src.codim (f.comap U) = f.tgt.codim U :=
  (Length.charge C).codim_comap_epi he hu

lemma codim_box (hu : U ≤ X.full) (hv : V ≤ Y.full) :
    (X ⊞ Y).codim (X.box Y U V) = X.codim U + Y.codim V :=
  (Length.charge C).codim_box hu hv

lemma codim_eq_quot [C.Coker] (hu : U ≤ X.full) :
    X.codim U = (X.quot U).rk :=
  (Length.charge C).codim_eq_quot hu

variable [C.Tensor] [C.Rectangle] [C.PureRects] [C.ProductLength]

lemma len_cross (hu : U ≤ X.full) (hv : V ≤ Y.full) :
    len (X.cross Y U V) = len U * Y.rk + X.rk * len V - len U * len V := by
  rw [cross, eq_sub_iff_add_eq, add_comm]
  rw [← len_full, ← len_full, ← Cut.len_mul hu hv, ← Cut.len_mul hu le_rfl,
    ← Cut.len_mul le_rfl hv, ← PureRects.exchange hu hv]
  exact len_val _ _

lemma codim_cross (hu : U ≤ X.full) (hv : V ≤ Y.full) :
    (X * Y).codim (X.cross Y U V) = X.codim U * Y.codim V := by
  rw [codim, len_cross hu hv, rk_mul, codim, codim]
  ring

lemma gap_cross_cross (hu : U ≤ X.full) (hu' : U' ≤ X.full)
    (hv : V ≤ Y.full) (hv' : V' ≤ Y.full) :
    gap (X.cross Y U V) (X.cross Y U' V') =
      X.codim U' * Y.codim V' - X.codim (U ⊔ U') * Y.codim (V ⊔ V') := by
  rw [← codim_cross hu' hv', ← codim_cross (sup_le hu hu') (sup_le hv hv'),
    cross_sup_sup, sup_comm, codim_sup]
  ring

lemma gap_cross_right (hu : U ≤ X.full) (hu' : U' ≤ X.full) (hv : V ≤ Y.full) :
    gap (X.cross Y U V) (X.cross Y U' V) = gap U U' * Y.codim V := by
  rw [gap_cross_cross hu hu' hv hv, sup_idem, sup_comm U, codim_sup]
  ring

lemma gap_cross_left (hu : U ≤ X.full) (hv : V ≤ Y.full) (hv' : V' ≤ Y.full) :
    gap (X.cross Y U V) (X.cross Y U V') = X.codim U * gap V V' := by
  rw [gap_cross_cross hu hu hv hv', sup_idem, sup_comm V, codim_sup]
  ring

lemma dist_cross_right (hu : U ≤ X.full) (hu' : U' ≤ X.full) (hv : V ≤ Y.full) :
    dist (X.cross Y U V) (X.cross Y U' V) = dist U U' * Y.codim V := by
  rw [Cut.dist_eq, d1_eq, Cut.dist_eq, d1_eq, gap_cross_right hu hu' hv,
    gap_cross_right hu' hu hv, add_mul]

lemma dist_cross_left (hu : U ≤ X.full) (hv : V ≤ Y.full) (hv' : V' ≤ Y.full) :
    dist (X.cross Y U V) (X.cross Y U V') = X.codim U * dist V V' := by
  rw [Cut.dist_eq, d1_eq, Cut.dist_eq, d1_eq, gap_cross_left hu hv hv',
    gap_cross_left hu hv' hv, mul_add]

end Ob
end OAI.NumberTheory.BSD.RADCOM.Sheet
