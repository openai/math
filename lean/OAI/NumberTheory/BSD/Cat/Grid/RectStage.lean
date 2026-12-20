module
public import OAI.NumberTheory.BSD.Cat.Grid.CutFlat
public import OAI.NumberTheory.BSD.Cat.Grid.RectDefs
public import OAI.NumberTheory.BSD.Cat.Grid.NetProd

/-!
# The grid from a tensor category

`X.rect Y`: rank lattice rectangle with boxes given by tensor product
(of cuts). `Obj.rectOfIso` permits choosing a model for the target.

`N.tens M`: product of finite-poset filtration nets on objects of
the stage. Defeq the abstract `Rect.net` when both are available.
-/

@[expose] public section
noncomputable section

open OAI.NumberTheory.ShaFiniteness Stage Obj OAI.NumberTheory.BSD

namespace OAI.NumberTheory.ShaFiniteness.Stage.Obj

variable {C : Stage}

instance (X : C.Obj) : IsModularLattice X.Cut where
  sup_inf_le_assoc_of_le {U} V {W} h := by
    intro x hx
    obtain ⟨a,ha,b,hb,rfl⟩ := Cut.mem_sup.mp hx.1
    refine Cut.mem_sup.mpr ⟨a,ha,b,⟨hb, ?_⟩,rfl⟩
    simpa using W.sub_mem hx.2 (h ha)

variable [C.Tensor] [C.TensorFlat] (X Y : C.Obj)

theorem boxLaw : Net.BoxLaw (fun (U : X.Cut) (V : Y.Cut) => U ⊗ₛ V) where
  bot_left := Cut.bot_tens
  bot_right := Cut.tens_bot
  sup_left := Cut.sup_tens
  sup_right := Cut.tens_sup
  top := Cut.top_tens_top
  sep U V A B := (U.tens_inf_cross A V B).le

variable [C.TensorVol]

/-- Independent rectangle structure from tensor products. -/
def rect : Rect X.Cut Y.Cut (X ⊗ₒ Y).Cut where
  left := {
    toFun U := U ⊗ₛ ⊤
    map_top' := Cut.top_tens_top
    map_bot' := Cut.bot_tens _
    map_sup' _ _ := Cut.sup_tens ..
    map_inf' _ _ := Cut.inf_tens ..
  }
  right := {
    toFun V := ⊤ ⊗ₛ V
    map_top' := Cut.top_tens_top
    map_bot' := Cut.tens_bot _
    map_sup' _ _ := Cut.tens_sup ..
    map_inf' _ _ := Cut.tens_inf ..
  }
  box := Cut.tens
  box_eq_inf := Cut.tens_eq_inf
  len_box := Cut.len_tens
  len_bot_left := Cut.len_bot
  len_bot_right := Cut.len_bot

@[simp] theorem rect_left (U : X.Cut) : (X.rect Y).left U = U ⊗ₛ ⊤ := rfl
@[simp] theorem rect_right (V : Y.Cut) : (X.rect Y).right V = ⊤ ⊗ₛ V := rfl
@[simp] theorem rect_box (U V) : (X.rect Y).box U V = U ⊗ₛ V := rfl
@[simp] theorem rect_cross (U V) : (X.rect Y).cross U V = U.cross V := rfl

variable {X Y} {Z : C.Obj} (e : Z ≅ₒ X ⊗ₒ Y)

/-- Rectangle structure via a model for the tensor product. -/
def rectOfIso : Rect X.Cut Y.Cut Z.Cut :=
  let m : BoundedLatticeHom (X ⊗ₒ Y).Cut Z.Cut := {
    toFun := e.symm.hom.map
    map_top' := e.symm.range_hom
    map_bot' := e.symm.hom.map_bot
    map_sup' := e.symm.hom.map_sup
    map_inf' U V := by
      rw [← Hom.map_inf_comap, Hom.comap_map_of_injective e.symm.injective]
  }
  { left := m.comp (X.rect Y).left
    right := m.comp (X.rect Y).right
    box U V := e.symm.hom.map (U ⊗ₛ V)
    box_eq_inf U V := by rw [Cut.tens_eq_inf]; exact map_inf m _ _
    len_box U V := by rw [Hom.len_map_of_injective e.symm.injective, Cut.len_tens]
    len_bot_left := Cut.len_bot
    len_bot_right := Cut.len_bot }

@[simp] theorem rectOfIso_left (U) :
    (rectOfIso e).left U = e.symm.hom.map (U ⊗ₛ ⊤) := rfl

@[simp] theorem rectOfIso_right (V) :
    (rectOfIso e).right V = e.symm.hom.map (⊤ ⊗ₛ V) := rfl

@[simp] theorem rectOfIso_box (U V) :
    (rectOfIso e).box U V = e.symm.hom.map (U ⊗ₛ V) := rfl

@[simp] theorem rectOfIso_cross (U V) :
    (rectOfIso e).cross U V = e.symm.hom.map (U.cross V) :=
  (Hom.map_sup ..).symm

end OAI.NumberTheory.ShaFiniteness.Stage.Obj

namespace OAI.NumberTheory.BSD.Net

variable {C : Stage} [C.Tensor] [C.TensorFlat] {X Y : C.Obj}
variable {ι κ : Type*} [PartialOrder ι] [PartialOrder κ] [Finite ι] [Finite κ]
  (N : Net ι X.Cut) (M : Net κ Y.Cut)

/-- Product net on the tensor product. -/
def tens : Net (ι × κ) (X ⊗ₒ Y).Cut :=
  N.prod M (X.boxLaw Y)

theorem tens_apply (s) :
    N.tens M s = span (fun p : ι × κ => N.hi p.1 ⊗ₛ M.hi p.2) s := rfl

@[simp] theorem tens_prod (s t) :
    N.tens M (s ×ˢ t) = N s ⊗ₛ M t :=
  N.prod_prod M (X.boxLaw Y) s t

@[simp] theorem tens_hi (p : ι × κ) :
    (N.tens M).hi p = N.hi p.1 ⊗ₛ M.hi p.2 :=
  N.prod_hi M (X.boxLaw Y) p

@[simp] theorem tens_lo (p : ι × κ) :
    (N.tens M).lo p = N.lo p.1 ⊗ₛ M.hi p.2 ⊔ N.hi p.1 ⊗ₛ M.lo p.2 :=
  N.prod_lo M (X.boxLaw Y) p

@[simp] theorem tens_avoid (p : ι × κ) :
    N.tens M (LowerSet.avoid p) =
      (N (LowerSet.avoid p.1)).cross (M (LowerSet.avoid p.2)) := by
  rw [LowerSet.avoid_prod, map_sup, tens_prod, tens_prod, map_top, map_top]
  rfl

theorem push_tens {ι' κ' : Type*} [PartialOrder ι'] [PartialOrder κ'] [Finite ι'] [Finite κ']
    (f : ι → ι') (hf : Monotone f) (g : κ → κ') (hg : Monotone g) :
    (N.tens M).push (Prod.map f g)
      (fun _ _ h => show Prod.map f g _ ≤ Prod.map f g _ from ⟨hf h.1, hg h.2⟩) =
      (N.push f hf).tens (M.push g hg) :=
  N.push_prod M (X.boxLaw Y) f hf g hg

theorem wt_eq_gap_avoid {J L : Type*} [PartialOrder J] [HeckeWeil.AR.ValLat L] [BoundedOrder L]
    (T : Net J L) (j : J) :
    T.wt j = HeckeWeil.AR.gap (T.hi j) (T (LowerSet.avoid j)) := by
  rw [wt, HeckeWeil.AR.gap_eq, hi, ← map_inf, LowerSet.Iic_inf_avoid]
  rfl

@[simp] theorem tens_wt [C.TensorVol] (p : ι × κ) :
    (N.tens M).wt p = N.wt p.1 * M.wt p.2 := by
  simp [wt_eq_gap_avoid]

end OAI.NumberTheory.BSD.Net
