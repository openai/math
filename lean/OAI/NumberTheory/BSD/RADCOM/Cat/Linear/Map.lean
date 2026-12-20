module
public import OAI.NumberTheory.BSD.RADCOM.Cat.Linear.Basic
public import OAI.NumberTheory.BSD.RADCOM.Cat.Maps.Hom
public import Mathlib.Algebra.Algebra.Hom

/-!
# Linear and semilinear maps

Also pullback of center actions and linearity along embeddings.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Sheet

open Ob Arr

attribute [wt] Center.src_app Center.tgt_app src_sca tgt_sca src_smul tgt_smul

universe u v w
variable {K : Type u} [Field K] {L : Type v} [Field L] {R : Type w} [Field R]
variable {C D E : Sheet}

namespace Map
variable {X Y : C.Ob} {f : C.Arr}

namespace SemiLinear
variable {F : C.Map D} [C.Linear K] [D.Linear L]
variable {σ : K →+* L}

theorem arr_sca (h : F.SemiLinear σ) (d : F.Dom X) (a : K) :
    F.arr (X.sca a) = (F.ob X).sca (σ a) := h X d a

theorem arr_smul (h : F.SemiLinear σ) (a : K) (d : F.Dom f.src) (e : F.Dom f.tgt) :
    F.arr (a • f) = σ a • F.arr f := by
  rwₒ [← sca_comp a (rfl : f.tgt = _), arr_comp, h.arr_sca, sca_comp]

theorem link_sca (h : F.SemiLinear σ) (l : F.Link) (a : K) :
    l.arr l (l.src.sca a) = l.tgt.sca (σ a) := by
  apply Link.arr_eq _ _ (by wt) (by wt)
  rwₒ [h.arr_sca, sca_comp, comp_sca]

theorem link_smul (h : F.SemiLinear σ) (l m : F.Link) (a : K)
    (t : f :ₒ l.src ⟶ m.src) :
    l.arr m (a • f) = σ a • l.arr m f := by
  rwₒ [← sca_comp a t.tgt, Link.arr_comp _ m, h.link_sca, sca_comp]

theorem comp [E.Linear R] {G : D.Map E} {τ : L →+* R}
    (k : G.SemiLinear τ) (h : F.SemiLinear σ) :
    (G.comp F).SemiLinear (τ.comp σ) := by
  intro X d a
  rwₒ [comp_arr, h.arr_sca, k.arr_sca, comp_ob, RingHom.comp_apply]

end SemiLinear

section
variable (F : C.Map D) [C.Linear K] [D.Linear K]

theorem linear_iff : F.Linear K ↔ F.SemiLinear (RingHom.id K) :=
  ⟨fun h => h.sca, fun h => ⟨h⟩⟩

variable (K) in
theorem semiLinear_id [F.Linear K] :
    F.SemiLinear (RingHom.id K) := F.linear_iff.mp inferInstance

variable [F.Linear K]

theorem arr_sca (d : F.Dom X) (a : K) :
    F.arr (X.sca a) = (F.ob X).sca a := Linear.sca X d a

theorem arr_smul (a : K) (d : F.Dom f.src) (e : F.Dom f.tgt) :
    F.arr (a • f) = a • F.arr f := (F.semiLinear_id K).arr_smul a d e

variable {F}
theorem Link.arr_sca (l : F.Link) (a : K) :
    l.arr l (l.src.sca a) = l.tgt.sca a := (F.semiLinear_id K).link_sca l a
theorem Link.arr_sca_of (l : F.Link) (h : X = l.src) (a : K) :
    l.arr l (X.sca a) = l.tgt.sca a := by subst X; exact l.arr_sca a
theorem Link.arr_smul (l m : F.Link) (a : K) (t : f :ₒ l.src ⟶ m.src) :
    l.arr m (a • f) = a • l.arr m f := (F.semiLinear_id K).link_smul l m a t

variable (K F)

def linearHom (d : F.Dom X) (e : F.Dom Y) :
    X.Hom Y →ₗ[K] (F.ob X).Hom (F.ob Y) where
  __ := F.hom d e
  map_smul' a f := Hom.ext (F.arr_smul a (by wt) (by wt))

def mapEndAlg (d : F.Dom X) : X.End →ₐ[K] (F.ob X).End where
  __ := F.mapEnd d
  commutes' a := Hom.ext (F.arr_sca d a)

@[simp] theorem arr_linearHom (d : F.Dom X) (e : F.Dom Y) (f : X.Hom Y) :
    (F.linearHom K d e f).arr = F.arr f.arr := rfl

@[simp] theorem arr_mapEndAlg (d : F.Dom X) (f : X.End) :
    (F.mapEndAlg K d f).arr = F.arr f.arr := rfl

namespace Link
variable {F}

def linearHom (l m : F.Link) : l.src.Hom m.src →ₗ[K] l.tgt.Hom m.tgt where
  __ := l.hom m
  map_smul' a f := Hom.ext (l.arr_smul m a f.on)
def mapEndAlg (l : F.Link) : l.src.End →ₐ[K] l.tgt.End where
  __ := l.mapEnd
  commutes' a := Hom.ext (l.arr_sca a)

@[simp] theorem arr_linearHom (l m : F.Link) (f : l.src.Hom m.src) :
    (l.linearHom K m f).arr = l.arr m f.arr := rfl
@[simp] theorem arr_mapEndAlg (l : F.Link) (f : l.src.End) :
    (l.mapEndAlg K f).arr = l.arr l f.arr := rfl

end Link

instance [E.Linear K] (G : D.Map E) [G.Linear K] : (G.comp F).Linear K where
  sca _ _ _ := by rwₒ [comp_arr, F.arr_sca, G.arr_sca, comp_ob]

end

instance [C.Linear K] (P : C.Ob → Prop) [AdditiveDomain P] : (inclusion P).Linear K where
  sca _ _ _ := rfl

instance [C.Linear ℚ] [D.Linear ℚ] (F : C.Map D) : F.Linear ℚ where
  sca X d a := by
    have h : (F.mapEnd d).comp (algebraMap ℚ X.End) =
        algebraMap ℚ (F.ob X).End := Subsingleton.elim _ _
    exact congrArg (fun r : ℚ →+* (F.ob X).End => (r a).arr) h

/-! ## Pullback along embeddings -/

variable (F : C.Map D) [F.PP] [F.Total] [F.Reflects] [F.Full]

def pullCenterOne (z : D.Center) : C.Center where
  app X := F.liftArr X X (z.app (F.ob X))
  on _ := by wt
  natural f := by
    rwₒ [← F.arr_inj, arr_comp, arr_comp, arr_liftArr, arr_liftArr, z.natural_on
      (F.arr_on f.on_self)]
  stable X U u := by
    rwₒ [← F.cut_le_cut (F.dom_all X), cut_map, arr_liftArr]
    exact z.stable _ _ (by wt)

theorem arr_pullCenterOne (z : D.Center) (X : C.Ob) :
    F.arr ((F.pullCenterOne z).app X) = z.app (F.ob X) :=
  F.arr_liftArr (by wt) (by wt) (by wt)

def pullCenter : D.Center →+* C.Center where
  toFun := F.pullCenterOne
  map_zero' := Center.ext fun _ => by
    rwₒ [← F.arr_inj, arr_pullCenterOne, Center.zero_app, Center.zero_app, arr_zero]
  map_one' := Center.ext fun _ => by
    rwₒ [← F.arr_inj, arr_pullCenterOne, Center.one_app, Center.one_app, arr_id]
  map_add' _ _ := Center.ext fun _ => by
    rwₒ [← F.arr_inj, arr_pullCenterOne, Center.add_app, Center.add_app, arr_add,
      arr_pullCenterOne, arr_pullCenterOne]
  map_mul' _ _ := Center.ext fun _ => by
    rwₒ [← F.arr_inj, arr_pullCenterOne, Center.mul_app, Center.mul_app, arr_comp,
      arr_pullCenterOne, arr_pullCenterOne]

theorem arr_pullCenter (z : D.Center) (X : C.Ob) :
    F.arr ((F.pullCenter z).app X) = z.app (F.ob X) := F.arr_pullCenterOne ..

variable {F} in
theorem Link.arr_pullCenter (l : F.Link) (z : D.Center) :
    l.arr l ((F.pullCenter z).app l.src) = z.app l.tgt := by
  apply Link.arr_eq _ _ (by wt) (by wt)
  rw [F.arr_pullCenter, z.natural_on l.iso_on]

variable (K) [D.Linear K]

@[instance_reducible] def pullLinear : C.Linear K :=
  Sheet.Linear.ofScalar (F.pullCenter.comp (D.scalar K))

theorem linear_pull : let := F.pullLinear K; F.Linear K :=
  let := F.pullLinear K
  ⟨fun X _ a => F.arr_pullCenter (D.scalar K a) X⟩

end Map

end OAI.NumberTheory.BSD.RADCOM.Sheet
