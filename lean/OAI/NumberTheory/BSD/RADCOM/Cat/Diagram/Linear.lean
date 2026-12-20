module
public import OAI.NumberTheory.BSD.RADCOM.Cat.Diagram.RackMap
public import OAI.NumberTheory.BSD.RADCOM.Cat.Linear.Basic

/-!
# Linearity for diagram categories

The `Linear` instance on a rack is defined from that of the
vertex category. Thus in constructing racks one should take care
there is no competing instance.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Sheet

variable {C : Sheet} {N : Net} {K : Type*} [Field K]

namespace Table
variable {X Y : C.Table N}

theorem Valid.app (hx : X.Valid) (z : C.Center) :
    X.IsHom X fun i => z.app (X.obj i) where
  on _ := z.on _
  comm e := (z.natural_on (hx e)).symm

variable [C.Linear K]

theorem Valid.sca (hx : X.Valid) (a : K) :
    X.IsHom X fun i => (X.obj i).sca a :=
  hx.app (Linear.scalar a)

theorem IsHom.smul {f} (hf : X.IsHom Y f) (a : K) :
    X.IsHom Y fun i => a • f i where
  on i := (hf.on i).smul a
  comm e := by rw [Arr.smul_comp, Arr.comp_smul, hf.comm]

end Table

namespace Rack
variable [C.Ab] {P : C.Table N → Prop} (R : Rack P)

def app (z : C.Center) (X : R.cat.Ob) : R.cat.Arr :=
  R.liftArr X X fun i => z.app ((R.pt i).ob X)

@[wt] theorem src_app (z : C.Center) (X : R.cat.Ob) : (R.app z X).src = X := R.src_liftArr ..
@[wt] theorem tgt_app (z : C.Center) (X : R.cat.Ob) : (R.app z X).tgt = X := R.tgt_liftArr ..

theorem pt_app (z : C.Center) (X : R.cat.Ob) (i) :
    (R.pt i).arr (R.app z X) = z.app ((R.pt i).ob X) :=
  R.arr_liftArr ((R.valid X).app z) i

def center (z : C.Center) : R.cat.Center where
  app := R.app z
  on _ := by wt
  natural f := R.faithful (by wt) fun i => by
    rwₒ [Map.arr_comp, Map.arr_comp, pt_app, pt_app]
    exact z.natural_on (by wt)
  stable X U hu := R.le_cut (by wt) hu fun i => by
    rwₒ [Map.cut_map, pt_app]
    exact z.stable _ _ (by wt)

variable [C.Linear K]

instance : R.cat.Linear K where
  scalar a := R.center (Linear.scalar a)
  add X a b := by
    change R.app _ X = R.app _ X + R.app _ X
    exact R.faithful (by wt) fun i => by
      rwₒ [Map.arr_add, pt_app, pt_app, pt_app, Linear.add]
  mul X a b := by
    change R.app _ X = R.app _ X ⊚ R.app _ X
    exact R.faithful (by wt) fun i => by
      rwₒ [Map.arr_comp, pt_app, pt_app, pt_app, Linear.mul]
  one X := by
    change R.app _ X = _
    exact R.faithful (by wt) fun i => by rwₒ [Map.arr_id, pt_app, Linear.one]

theorem pt_sca (X : R.cat.Ob) (a : K) (i) :
    (R.pt i).arr (X.sca a) = ((R.pt i).ob X).sca a :=
  R.pt_app (Linear.scalar a) X i

instance (i) : (R.pt i).Linear K where
  sca X _ a := R.pt_sca X a i

attribute [local wt] Ob.src_sca Ob.tgt_sca

instance {D : Sheet} [D.Ab] [D.Linear K] {Q : D.Table N → Prop}
    (S : Rack Q) (F : C.Map D) [F.Total] [F.Linear K]
    (h : R.Allows S F) : h.map.Linear K where
  sca X _ a := S.faithful (by wt) fun i => by
    rw [h.pt_map_arr, pt_sca, pt_sca, h.pt_map_ob]
    exact Map.Linear.sca _ (by wt) _

end Rack
end OAI.NumberTheory.BSD.RADCOM.Sheet
