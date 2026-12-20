module
public import OAI.NumberTheory.BSD.RADCOM.Cat.Linear.Map
public import OAI.NumberTheory.BSD.RADCOM.Cat.Maps.Tensor

/-!
# Compatible linearity for tensor sheets

* Unit endomorphisms form a commutative ring. They act centrally
  provided the action is cut-stable (`UnitStable`, automatic in
  a regular sheet or with rectangle products).
* Thus field action on unit gives compatible linearity
  (`C.linearOfUnit`).
* Symmetric map is linear iff so on unit. Push compatible
  linearity to targets. Also reflect compatibility.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Sheet

open Ob Arr
universe u v
variable {C D : Sheet} [C.Tensor] [D.Tensor]

/-! ## Unit endomorphisms -/

abbrev UnitEnd (C : Sheet) [C.Tensor] := (1 : C.Ob).End

namespace Arr
variable {a b : C.Arr}

theorem commute_unit (h : a :ₒ 1 ⟶ 1) (f : C.Arr) : Commute a f :=
  commute_of_apart (by simp [h.src]) (by simp [h.tgt])

theorem mul_eq_comp_unit (h : a :ₒ 1 ⟶ 1) (k : b :ₒ 1 ⟶ 1) :
    a * b = a ⊚ b := by
  rw [mul_eq_comp, k.tgt, h.src, id_one, mul_one, one_mul]

theorem unit_natural (h : a :ₒ 1 ⟶ 1) (f : C.Arr) :
    f ⊚ a * f.src.id = a * f.tgt.id ⊚ f := by
  have k := mul_eq_comp' a f
  rw [h.tgt, id_one, one_mul] at k
  rw [← k, mul_eq_comp, h.src, id_one, one_mul]

end Arr

instance : CommRing ((1 : C.Ob).Hom 1) where
  mul_comm a b := Hom.ext (by
    rwₒ [Hom.arr_mul, Hom.arr_mul, ← mul_eq_comp_unit, ← mul_eq_comp_unit]
    exact commute_unit a.on b.arr)

/-- Unit endomorphisms act cut-stably. -/
class UnitStable (C : Sheet) [C.Tensor] : Prop where
  stable {a : C.Arr} : (a :ₒ 1 ⟶ 1) → ∀ (X : C.Ob) U, U ≤ X.full → (a * X.id).map U ≤ U

instance [C.Reg] : C.UnitStable where
  stable {a} h X U u := by
    have k := unit_natural h (X.incl U)
    rw [tgt_incl] at k
    simpa only [k, im_comp, im_incl u] using
      (X.incl U).im_comp_le_im (a * (X.incl U).src.id)

instance (priority := 100) [C.Rectangle] : C.UnitStable where
  stable {a} h X U u := by
    have k : a.im ≤ 1 := by rw [← full_one]; wt
    calc
      _ = (a * X.id).map ((1 : C.Ob).full * U) := by rw [full_one, one_mul]
      _ = a.im * U := by rwₒ [map_mul_id, map_full]
      _ ≤ 1 * U := mul_le_mul_left k _
      _ = U := one_mul U

section
variable [C.UnitStable]

def UnitEnd.toCenter (a : C.UnitEnd) : C.Center where
  app X := a.arr * X.id
  on X := by wt
  natural := unit_natural a.on
  stable := UnitStable.stable a.on

@[simp] theorem UnitEnd.app_toCenter (a : C.UnitEnd) (X) :
    a.toCenter.app X = a.arr * X.id := rfl

variable (C)
def unitCenter : C.UnitEnd →+* C.Center where
  toFun := UnitEnd.toCenter
  map_zero' := Center.ext fun _ => by simp
  map_one' := Center.ext fun _ => by simp [id_one]
  map_add' _ _ := Center.ext fun _ => by
    simp only [UnitEnd.app_toCenter, Center.add_app, Hom.arr_add]
    rwₒ [add_mul_arr]
  map_mul' _ _ := Center.ext fun _ => by
    simp only [UnitEnd.app_toCenter, Center.mul_app, Hom.arr_mul]
    rwₒ [comp_mul_id]

theorem unitCenter_one (a : C.UnitEnd) : (C.unitCenter a).app 1 = a.arr := by
  change a.arr * (1 : C.Ob).id = _
  rw [id_one, mul_one]

end

/-! ## Compatibility -/

variable {K : Type u} [Field K] {L : Type v} [Field L]

section
variable [C.Linear K] [C.Compatible K]

theorem Ob.sca_tensor (X Y : C.Ob) (a : K) : (X * Y).sca a = X.sca a * Y.id :=
  Compatible.tensor X Y a

theorem Ob.sca_eq (X : C.Ob) (a : K) : X.sca a = (1 : C.Ob).sca a * X.id := by
  rw [← sca_tensor, one_mul]

theorem Ob.sca_tensor' (X Y : C.Ob) (a : K) : (X * Y).sca a = X.id * Y.sca a := by
  rw [sca_tensor, X.sca_eq, Y.sca_eq, (commute_unit (sca_on ..) X.id).eq, mul_assoc]

theorem Arr.smul_eq_unit (f : C.Arr) (a : K) : a • f = (1 : C.Ob).sca a * f := by
  rwₒ [mul_eq_comp, src_sca, id_one, one_mul, ← Ob.sca_eq, sca_comp]

theorem Arr.smul_mul_arr (a : K) (f g : C.Arr) : (a • f) * g = a • (f * g) := by
  rw [smul_eq_unit, smul_eq_unit, mul_assoc]
theorem Arr.mul_smul_arr (f : C.Arr) (a : K) (g : C.Arr) : f * (a • g) = a • (f * g) := by
  rw [smul_eq_unit, smul_eq_unit, ← mul_assoc,
    ← (commute_unit (sca_on ..) f).eq, mul_assoc]

end

section
variable (C) [C.UnitStable]

@[instance_reducible] def linearOfUnit (s : K →+* C.UnitEnd) : C.Linear K :=
  Linear.ofScalar (C.unitCenter.comp s)

theorem sca_linearOfUnit (s : K →+* C.UnitEnd) (X : C.Ob) (a : K) :
    letI := C.linearOfUnit s
    X.sca a = (s a).arr * X.id := rfl

theorem sca_linearOfUnit_one (s : K →+* C.UnitEnd) (a : K) :
    letI := C.linearOfUnit s
    (1 : C.Ob).sca a = (s a).arr := C.unitCenter_one _

theorem compatible_linearOfUnit (s : K →+* C.UnitEnd) :
    letI := C.linearOfUnit s
    C.Compatible K :=
  let := C.linearOfUnit s
  ⟨fun X Y a => by rw [sca_linearOfUnit, sca_linearOfUnit, id_mul, mul_assoc]⟩

end

/-! ## Symmetric monoidal maps -/

namespace Map
variable (F : C.Map D) [F.Sym]

/-- Transport endomorphisms of the unit object. -/
def mapUnit : C.UnitEnd →+* D.UnitEnd := (1 : F.Link).mapEnd

theorem arr_mapUnit (a : C.UnitEnd) :
    (F.mapUnit a).arr = (1 : F.Link).arr 1 a.arr := rfl

variable {F} in
theorem Link.arr_unit_mul (l m : F.Link) {f : C.Arr} (t : f :ₒ l.src ⟶ m.src) (a : C.UnitEnd) :
    l.arr m (a.arr * f) = (F.mapUnit a).arr * l.arr m f := by
  rwₒ [arr_mapUnit, ← Link.arr_mul, one_mul, one_mul]

theorem arr_unit_mul {f : C.Arr} (d : F.Dom f.src) (e : F.Dom f.tgt) (a : C.UnitEnd) :
    F.arr (a.arr * f) = (F.mapUnit a).arr * F.arr f := by
  have h := (F.link f.src).arr_unit_mul (F.link f.tgt) (f := f) (by wt) a
  rwₒ [link_arr, link_arr] at h
  exact h

theorem arr_unitCenter [C.UnitStable] [D.UnitStable] {X : C.Ob} (d : F.Dom X) (a : C.UnitEnd) :
    F.arr ((C.unitCenter a).app X) = (D.unitCenter (F.mapUnit a)).app (F.ob X) := by
  change F.arr (a.arr * X.id) = (F.mapUnit a).arr * (F.ob X).id
  rwₒ [arr_unit_mul, arr_id]

section
variable [C.Linear K] [C.Compatible K]

theorem arr_sca_unit {X : C.Ob} (d : F.Dom X) (a : K) :
    F.arr (X.sca a) = (F.mapUnit (algebraMap K C.UnitEnd a)).arr * (F.ob X).id := by
  rw [Ob.sca_eq]
  change F.arr ((algebraMap K C.UnitEnd a).arr * X.id) = _
  rwₒ [arr_unit_mul, arr_id]

theorem semiLinear_iff_unit [D.Linear L] [D.Compatible L] (σ : K →+* L) :
    F.SemiLinear σ ↔
      ∀ a : K, F.mapUnit (algebraMap K C.UnitEnd a) = algebraMap L D.UnitEnd (σ a) := by
  constructor
  · intro h a
    exact Hom.ext (h.link_sca 1 a)
  · intro h X d a
    rw [F.arr_sca_unit d, h, Hom.arr_algebraMap, ← Ob.sca_eq]

theorem linear_iff_unit [D.Linear K] [D.Compatible K] :
    F.Linear K ↔ ∀ a : K, F.mapUnit (algebraMap K C.UnitEnd a) = algebraMap K D.UnitEnd a :=
  F.linear_iff.trans (F.semiLinear_iff_unit _)

variable [D.UnitStable] (K)

@[instance_reducible] def pushLinear : D.Linear K :=
  D.linearOfUnit (F.mapUnit.comp (algebraMap K C.UnitEnd))

omit [C.Compatible K] in
theorem compatible_push :
    letI := F.pushLinear K
    D.Compatible K := D.compatible_linearOfUnit _

theorem linear_push :
    letI := F.pushLinear K
    F.Linear K := by
  let := F.pushLinear K
  exact ⟨fun _ d a => F.arr_sca_unit d a⟩

end

include F in
theorem reflect_compatible [C.Linear K] [D.Linear K] [F.Linear K]
    [F.Total] [F.Faithful] [D.Compatible K] : C.Compatible K where
  tensor X Y a := by
    rwₒ [← Link.arr_inj (F.link X * F.link Y) (F.link X * F.link Y),
      Link.arr_sca_of, Link.arr_mul, Link.arr_sca_of, Link.arr_id_of, Link.tgt_mul, sca_tensor]

variable (K) in
theorem compatible_pull [F.PP] [F.Total] [F.Reflects] [F.Full]
    [D.Linear K] [D.Compatible K] :
    letI := F.pullLinear K
    C.Compatible K := by
  let := F.pullLinear K
  let : F.Linear K := F.linear_pull K
  exact F.reflect_compatible

end Map

end OAI.NumberTheory.BSD.RADCOM.Sheet
