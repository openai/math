module

public import OAI.NumberTheory.Langlands.BlochKato.Price.Ultra.Sustainable.Fiber
public import OAI.NumberTheory.Langlands.BlochKato.Price.UltraAPI

/-!
# Sketch of the limit
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.Price

namespace Ultra

open Filter Topology
open scoped Classical

variable {k I J : Type} [NormedField k] [IsUltrametricDist k]
  {s : Set I} {U : Ultrafilter J} {C : J → Room k s}
  {x y : ∀ j, (C j).V}

namespace Sustainable
variable (h : Sustainable U C)

def sketch : Sketch U C h.base where
  site _ := cls (o k) U.toFilter
  site_surj _ := cls_surj _ _
  site_eq _ _ _ := cls_eq _ _
  mul i a b := (times_mul U.toFilter (fun j => ((C j).S i).toDraft) a b).symm
  obj i a := obj_cls U.toFilter (fun j => ((C j).S i).toDraft) a
  e _ := rfl
  t i a b := (lift₂_cls U.toFilter (fun j => ((C j).S i).t) a b).symm
  L i a := (lift₁_cls U.toFilter (fun j => ((C j).S i).L) a).symm
  Rho i a := (lift₁_cls U.toFilter (fun j => ((C j).S i).Rho) a).symm
  A i a b c := (lift₃_cls U.toFilter (fun j => ((C j).S i).A) a b c).symm
  B i a b := (lift₂_cls U.toFilter (fun j => ((C j).S i).B) a b).symm
  rep x v := cls k U.toFilter x = v.val
  repr v := cls_surj _ _ v.val
  lift {x} p hp b := ⟨⟨_, x, ⟨⟨p, hp⟩, b⟩, rfl⟩, rfl⟩
  congr hx he := ((cls_eq k U.toFilter).mpr he).symm.trans hx
  eq {x y v w} hx hy := by
    rw [← cls_eq k, hx, hy]
    exact Subtype.ext_iff
  zero := map_zero (cls k U.toFilter)
  add hx hy := by rw [map_add, hx, hy]; rfl
  smul hx c := by rw [map_smul, hx]; rfl
  unit := rfl
  tensor {x y v w} hx hy := by
    change _ = tensor0 v.val w.val
    rw [← hx, ← hy, tensor0, lift₂_cls]
  act {x v} hx i a := by
    change _ = act0 i (cls _ _ a) v.val
    rw [← hx, act0, lift₂_cls]

theorem small {v : h.base.V} (hx : h.sketch.rep x v) : Small U C x :=
  h.criterion v hx

end Sustainable
end Ultra

end OAI.NumberTheory.Langlands.BlochKato.Price
