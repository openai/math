module

public import OAI.NumberTheory.BSD.RADCOM.C14.NFlag.Push
public import OAI.NumberTheory.BSD.RADCOM.Cat.Length.Basic
public import OAI.NumberTheory.BSD.RADCOM.Cat.Wt

/-!
# Action on normalized flags by isos

For `i : f.Iso`, use `i.push.add`, `i.push.d₂`, `i.push.mean` etc.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Sheet.Arr

open OAI.NumberTheory.HeckeWeil.AR OAI.NumberTheory.ShaFiniteness

variable {C : Sheet}

def ncMap (f : C.Arr) (U : NC f.src) : NC f.tgt :=
  ⟨f.map U.val, by wt⟩

variable [C.Length] [C.Complete] {X Y : C.Ob} {f g : C.Arr} {x : C.NFlag}

namespace Iso

theorem ncEmbed (i : f.Iso) : Embed 1 f.ncMap where
  nonneg := zero_le_one
  top := NC.ext i.2
  mono _ _ h := f.map_mono h
  len_eq U := by
    rw [one_mul, NC.len_eq, NC.len_eq, i.rk_eq]
    exact congrArg (· / _) (i.1.len_map U.le)
  inf _ _ := NC.ext (i.1.map_inf ..)

theorem push (i : f.Iso) : NFlag.Push 1 f.ncMap f.act :=
  .of_flag i.ncEmbed (by
    intro x hx
    unfold Arr.act
    apply congrArg
    funext t
    rw [NFlag.cut_at _ hx]
    rfl)

theorem cut_act (i : f.Iso) (hx : x.host = f.src) (t : ℝ) :
    (f.act x).cut t = f.map (x.cut t) := by
  rw [i.push.cut hx]
  change f.map (f.src.nc _).val = _
  rwₒ [val_nc]

theorem act_indic (i : f.Iso) (h : X = f.src) {U : C.Cut} (hu : U ≤ X.full) :
    f.act (X.indic U) = f.tgt.indic (f.map U) := by
  rw [i.push.indic h]
  change f.tgt.indic (f.map (f.src.nc _).val) = _
  subst X
  rw [val_nc hu]

end Iso

theorem act_id (hx : x.host = X) : X.id.act x = x := by
  apply NFlag.ext (by wt)
  intro t
  rwₒ [Iso.cut_act, Ob.map_id, inf_eq_left]
  wt

theorem act_comp (i : g.Iso) (j : f.Iso) (h : f.tgt = g.src) (hx : x.host = f.src) :
    (g ⊚ f).act x = g.act (f.act x) := by
  apply NFlag.ext (by wt)
  intro t
  rwₒ [Iso.cut_act, Iso.cut_act, Iso.cut_act, map_comp]

theorem Iso.act_inv_act (i : f.Iso) (hx : x.host = f.src) :
    f.inv.act (f.act x) = x := by
  rwₒ [← act_comp, i.inv_comp, act_id]

theorem Iso.act_act_inv (i : f.Iso) (hx : x.host = f.tgt) :
    f.act (f.inv.act x) = x := by
  rwₒ [← act_comp, i.comp_inv, act_id]

end OAI.NumberTheory.BSD.RADCOM.Sheet.Arr
