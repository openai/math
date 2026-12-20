module

public import OAI.NumberTheory.BSD.C03.Maps
public import OAI.NumberTheory.BSD.C03.Degree
public import OAI.NumberTheory.BSD.Cat.Arrow.Rank

/-!
# Arrow ranks and faithfulness
-/

@[expose] public section
noncomputable section

open OAI.NumberTheory.ShaFiniteness Stage Obj Function OAI.NumberTheory.HeckeWeil.AR

namespace OAI.NumberTheory.BSD

namespace TF

variable {C : Stage} {X Y : C.Obj}

theorem rk_eq_src (h : TF X) {f : X ⟶ₒ Y} : f.rk = X.vol ↔ Injective f := by
  refine ⟨fun e => Hom.ker_eq_bot.mp (h _ ?_), Hom.rk_of_injective⟩
  rw [Hom.len_ker_eq_sub, e, sub_self]

theorem rk_eq_zero (h : TF Y) {f : X ⟶ₒ Y} : f.rk = 0 ↔ f = 0 := by
  refine ⟨fun e => Hom.ext fun x => ?_, by rintro rfl; exact Hom.rk_zero⟩
  exact Cut.mem_bot.mp (h f.range e ▸ f.range_mem x)

end TF

namespace AC

section generic

variable (A : AC) {X Y : A.C.Obj}

@[simp] theorem rk_η (f : X ⟶ₒ Y) : (A.η.map f).rk = f.rk := by
  obtain ⟨hinj, he⟩ := A.η.map_lexact (show f.ker.incl.LExact f from
    ⟨f.ker.incl_injective, f.ker.range_incl⟩)
  have he' : len (A.η.map f).ker = len f.ker :=
    (congrArg len (Eq.symm he)).trans ((Hom.rk_of_injective hinj).trans
      ((A.vol_η _).trans f.ker.vol_sub))
  rw [Hom.rk_eq_sub, A.vol_η, he', f.rk_eq_sub]

theorem η_injective (h : TF Y) : Injective (A.η.map (X := X) (Y := Y)) := by
  intro f g e
  have he : A.η.map (f - g) = 0 := by
    apply add_right_cancel (b := A.η.map g)
    rw [← A.η.map_add, sub_add_cancel, zero_add, e]
  rw [← sub_eq_zero, ← h.rk_eq_zero, ← A.rk_η, he, Hom.rk_zero]

theorem injective_η_iff (h : TF X) (f : X ⟶ₒ Y) : Injective (A.η.map f) ↔ Injective f := by
  rw [← Hom.rk_eq_src, A.rk_η, A.vol_η, h.rk_eq_src]

@[simp] theorem len_η (U : X.Cut) : len (A.η.cut U) = len U :=
  (A.rk_η U.incl).trans U.rk_incl

variable {x y : A.G.Obj} (l : A.η.Link X x) (m : A.η.Link Y y)

theorem rk_η_link (f : X ⟶ₒ Y) : (l.map m f).rk = f.rk := by
  rw [AddFun.Link.map, Iso.rk_post, Iso.rk_pre, A.rk_η]

theorem len_η_link (U : X.Cut) : len (l.cut U) = len U := by
  rw [AddFun.Link.cut, Hom.len_map_of_injective l.iso.bijective.1, A.len_η]

end generic

namespace Bundle

section gen

variable {A : AC} (B D : A.Bundle)

@[simp] theorem len_generic (U : B.obj.Cut) : len (B.generic U) = len U :=
  A.len_η_link B.link U

@[simp] theorem rk_gen (f : B.obj ⟶ₒ D.obj) : (B.gen D f).rk = f.rk :=
  A.rk_η_link B.link D.link f

theorem gen_injective : Injective (B.gen D) := by
  intro f g e
  rw [← sub_eq_zero, ← D.free.rk_eq_zero, ← B.rk_gen D, gen_sub, e, sub_self,
    Obj.Hom.rk_zero]

@[simp] theorem gen_eq_gen (f g : B.obj ⟶ₒ D.obj) :
    B.gen D f = B.gen D g ↔ f = g := (B.gen_injective D).eq_iff

@[simp] theorem gen_eq_zero (f : B.obj ⟶ₒ D.obj) : B.gen D f = 0 ↔ f = 0 := by
  rw [← B.gen_zero D, gen_eq_gen]

theorem injective_gen_iff (f : B.obj ⟶ₒ D.obj) :
    Injective (B.gen D f) ↔ Injective f := by
  rw [← Obj.Hom.rk_eq_src, rk_gen, ← B.free.rk_eq_src, B.vol_obj]
  rfl

end gen

variable {A : AC} {B D : A.Bundle}

namespace Hom

theorem ext_fiber {f g : B ⟶ᵦ D} (h : f.fiber = g.fiber) : f = g :=
  ext (B.gen_injective D (by rw [gen_obj, gen_obj, h]))

@[simp] theorem fiber_inj (f g : B ⟶ᵦ D) : f.fiber = g.fiber ↔ f = g :=
  ⟨ext_fiber, congrArg fiber⟩

@[simp] theorem fiber_eq_zero (f : B ⟶ᵦ D) : f.fiber = 0 ↔ f = 0 :=
  fiber_inj f 0

variable (f : B ⟶ᵦ D)

theorem rk_fiber : f.fiber.rk = f.obj.rk := by rw [← f.gen_obj, rk_gen]

theorem injective_iff : Injective f.fiber ↔ Injective f.obj := by
  rw [← f.gen_obj, injective_gen_iff]

theorem surjective_fiber (h : Surjective f.obj) : Surjective f.fiber := by
  rw [← Obj.Hom.rk_eq_tgt, rk_fiber, Obj.Hom.rk_of_surjective h, vol_obj]
  rfl

theorem bijective_fiber (h : Bijective f.obj) : Bijective f.fiber :=
  ⟨f.injective_iff.mpr h.1, f.surjective_fiber h.2⟩

theorem mass_le (h : Bijective f.fiber) : B.mass ≤ D.mass :=
  A.degree_le_of_injective (f.injective_iff.mp h.1)
    (by rw [vol_obj, vol_obj]; exact Obj.Hom.vol_eq h)

theorem bijective_obj (h : Bijective f.fiber) (hd : D.mass ≤ B.mass) :
    Bijective f.obj := by
  have hi := f.injective_iff.mp h.1
  exact ⟨hi, A.surjective_of_degree hi (by rw [vol_obj, vol_obj]; exact Obj.Hom.vol_eq h) hd⟩

def toIso (h : Bijective f.obj) : B ≅ᵦ D where
  obj := ⟨f.obj, h⟩
  fiber := ⟨f.fiber, f.bijective_fiber h⟩
  comm := f.comm

@[simp] theorem toIso_hom (h : Bijective f.obj) : (f.toIso h).hom = f := rfl

@[simp] theorem toIso_obj_hom (h : Bijective f.obj) : (f.toIso h).obj.hom = f.obj := rfl

@[simp] theorem toIso_fiber_hom (h : Bijective f.obj) :
    (f.toIso h).fiber.hom = f.fiber := rfl

/-- Strictness: saturated image in the target. -/
def IsStrict : Prop := TF f.obj.range.quot

end Hom

theorem Iso.ext_fiber {e f : B ≅ᵦ D} (h : e.fiber = f.fiber) : e = f := by
  have he : e.obj.hom = f.obj.hom :=
    B.gen_injective D (by rw [Iso.gen_obj, Iso.gen_obj, h])
  exact Iso.ext (Obj.Iso.ext fun x => DFunLike.congr_fun he x)

@[simp] theorem Iso.fiber_inj (e f : B ≅ᵦ D) : e.fiber = f.fiber ↔ e = f :=
  ⟨ext_fiber, congrArg fiber⟩

theorem Integral.mass_le {g} (h : B.Integral D g) (hg : Bijective g) :
    B.mass ≤ D.mass :=
  h.lift.mass_le hg

def Integral.toIso {e : B.fiber ≅ₒ D.fiber} (h : B.Integral D e.hom)
    (hd : D.mass ≤ B.mass) : B ≅ᵦ D :=
  h.lift.toIso (h.lift.bijective_obj e.bijective hd)

@[simp] theorem Integral.toIso_fiber {e : B.fiber ≅ₒ D.fiber} (h : B.Integral D e.hom)
    (hd : D.mass ≤ B.mass) : (h.toIso hd).fiber = e := rfl

theorem Integral.symm {e : B.fiber ≅ₒ D.fiber} (h : B.Integral D e.hom)
    (hd : D.mass ≤ B.mass) : D.Integral B e.symm.hom :=
  (h.toIso hd).symm.hom.integral

variable (B D)

def ofIntegralIso (e : B.fiber ≅ₒ D.fiber) (h : B.Integral D e.hom)
    (h' : D.Integral B e.symm.hom) : B ≅ᵦ D :=
  h.toIso (h'.mass_le e.symm.bijective)

@[simp] theorem ofIntegralIso_fiber (e : B.fiber ≅ₒ D.fiber) (h : B.Integral D e.hom)
    (h' : D.Integral B e.symm.hom) : (B.ofIntegralIso D e h h').fiber = e := rfl

end Bundle
end AC
end OAI.NumberTheory.BSD
