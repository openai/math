module
public import OAI.NumberTheory.BSD.RADCOM.C05.Coupling.PaddedBasic
public import OAI.NumberTheory.BSD.RADCOM.C04.Wall.Map
public import OAI.NumberTheory.BSD.RADCOM.Cat.Maps.TotalTensor
import OAI.NumberTheory.BSD.RADCOM.Cat.Length.Map

/-!
# Transport of tensor wall and padded systems

We use strict monoidal functors **injective on objects**, as sufficient
for transport along extension and flattening. This has the useful property
that composition is preserved even without matching endpoints. As a result,
for instance, transport of the right-action laws is independent of wall
laws and of closure properties of domains.
-/

public section
namespace OAI.NumberTheory.BSD.RADCOM

open Sheet

variable {C C' : Sheet} (F : C.Map C')

theorem Sheet.Map.arr_comp_of_injective [F.Total] (hi : Function.Injective F.ob)
    (g f : C.Arr) : F.arr (g ⊚ f) = F.arr g ⊚ F.arr f := by
  by_cases he : g.src = f.tgt
  · exact F.arr_compT he.symm
  have he' : (F.arr g).src ≠ (F.arr f).tgt := by
    rw [F.src_arr, F.tgt_arr]
    exact fun e => he (hi e)
  rw [Arr.comp_of_ne he, Arr.comp_of_ne he', F.arr_zeroT, F.src_arr, F.tgt_arr]

namespace TensorWalls

variable (W : TensorWalls C)

/-! ## Data -/

@[simp] theorem map_wall (s) :
    (W.map F).wall s = (W.wall s).map F := rfl

theorem map_X (s A) : (W.map F).X s A = F.ob (W.X s A) := rfl

theorem map_d (s p A) : (W.map F).d s p A = F.arr (W.d s p A) := rfl

@[simp] theorem map_mul (s t A B) : (W.map F).mul s t A B = F.arr (W.mul s t A B) := rfl

theorem map_map {C'' : Sheet} (G : C'.Map C'') :
    (W.map F).map G = W.map (G.comp F) := rfl

theorem map_congr {F G : C.Map C'}
    (ho : ∀ X, F.ob X = G.ob X) (ha : ∀ f, F.arr f = G.arr f) :
    W.map F = W.map G := by
  simp [map, ho, ha]

/-! ## Transport -/

variable {W} {pool : Set ℕ} {D E : Finset ℕ → WallDom} {Y : TensorWalls C}

theorem Agree.map (h : W.Agree pool D Y) :
    (W.map F).Agree pool D (Y.map F) where
  wall hs := (h.wall hs).map F
  mul hs ht st ha hb := congrArg F.arr (h.mul hs ht st ha hb)

variable [F.Total]

theorem Triangle.map [F.PP] (h : W.Triangle pool) : (W.map F).Triangle pool :=
  fun _ _ hi hj hij => (h hi hj hij).map F

variable [C.Tensor] [C'.Tensor] [F.Sym] [F.StrictMul]

theorem RightAction.map (h : W.RightAction pool D E Y) (hi : Function.Injective F.ob) :
    (W.map F).RightAction pool D E (Y.map F) where
  on hs ht st ha hb := by
    rw [map_X, map_X, map_X, ← F.ob_mulT]
    exact F.arr_on (h.on hs ht st ha hb)
  iso hs ht st ha hb := F.iso_arrT (h.iso hs ht st ha hb)
  mul_unit hs ha := by rw [map_mul, h.mul_unit hs ha, F.arr_idT, map_X]

  assoc hs ht hu st su tu ha hb hc := by
    simpa only [F.arr_comp_of_injective hi, F.arr_mulT, F.arr_idT]
      using! congrArg F.arr (h.assoc hs ht hu st su tu ha hb hc)
  d_left hs ht st ha hb hp := by
    simpa only [F.arr_comp_of_injective hi, F.arr_mulT, F.arr_idT]
      using! congrArg F.arr (h.d_left hs ht st ha hb hp)
  d_right hs ht st ha hb hp := by
    simpa only [F.arr_comp_of_injective hi, F.arr_mulT, F.arr_idT]
      using! congrArg F.arr (h.d_right hs ht st ha hb hp)

theorem Coherent.map (h : W.Coherent pool D) (hi : Function.Injective F.ob) :
    (W.map F).Coherent pool D where
  toRightAction := h.toRightAction.map F hi
  unit := by rw [map_X, h.unit, F.ob_one]
  comm hs ht st ha hb := by
    simpa only [F.arr_comp_of_injective hi, F.arr_swapT]
      using! congrArg F.arr (h.comm hs ht st ha hb)

theorem IsStd.map [C.Length] [C'.Length] [F.PP] [F.LengthPreserving]
    {rw} (h : W.IsStd pool rw) (hi : Function.Injective F.ob) :
    (W.map F).IsStd pool rw where
  coherent := h.coherent.map F hi
  std hs := (h.std hs).map F

end TensorWalls

namespace WallRep

variable [F.Total] {J : Type} {W : WallRep C J} {D : WallDom}

theorem Laws.map_of_injective (h : W.Laws D) (hi : Function.Injective F.ob) :
    (W.map F).Laws D where
  on := (h.typed.map F).on
  zero ha hp he := (congrArg F.arr (h.zero ha hp he)).trans (F.arr_idT _)
  add ha hp hq he := (congrArg F.arr (h.add ha hp hq he)).trans
    (F.arr_comp_of_injective hi ..)
  comm ha hp hq := by
    simpa only [F.arr_comp_of_injective hi] using! congrArg F.arr (h.comm ha hp hq)

theorem MarkLaws.map_of_injective {T : Tower} {m : MarkMap T C} {P}
    (h : W.MarkLaws D P m) (hi : Function.Injective F.ob) :
    (W.map F).MarkLaws D P (m.map F) where
  on := (h.typed.map F).on
  one ha := (congrArg F.arr (h.one ha)).trans (F.arr_idT _)
  add ha hv hs ht := (congrArg F.arr (h.add ha hv hs ht)).trans
    (F.arr_addT ((h.on ha hv hs).par (h.on ha hv ht)))
  mul ha hv hk hs ht := (congrArg F.arr (h.mul ha hv hk hs ht)).trans
    (F.arr_comp_of_injective hi ..)
  comm ha hv hs hp := by
    simpa only [F.arr_comp_of_injective hi] using! congrArg F.arr (h.comm ha hv hs hp)

end WallRep

namespace C05

theorem TensorTriangles.map [F.Total] [F.PP]
    {Y : TensorWalls C} {k pool} (h : TensorTriangles Y k pool) :
    TensorTriangles (Y.map F) k pool :=
  fun c => (h c).map F

namespace Padded

variable {T : Tower} (W : Padded T C)

@[simp]
theorem map_toTensorWalls : (W.map F).toTensorWalls = W.toTensorWalls.map F := rfl

@[simp]
theorem map_mark (s) : (W.map F).mark s = (W.mark s).map F := rfl

theorem map_map {C'' : Sheet} (G : C'.Map C'') :
    (W.map F).map G = W.map (G.comp F) := rfl

theorem map_congr {F G : C.Map C'}
    (ho : ∀ X, F.ob X = G.ob X) (ha : ∀ f, F.arr f = G.arr f) :
    W.map F = W.map G := by
  simp [map, W.toTensorWalls.map_congr ho ha, ha]

variable {W} {pool : Set ℕ} {D E : Finset ℕ → WallDom}
variable {P : Finset ℕ → HMat ℕ → Prop} {Y : TensorWalls C}
variable [C.Tensor] [C'.Tensor] [F.Sym] [F.StrictMul] [F.Total]

theorem MarkCompat.map (h : W.MarkCompat pool D E P Y)
    (hi : Function.Injective F.ob) :
    (W.map F).MarkCompat pool D E P (Y.map F) := by
  intro s t A B H u hs ht st ha hb hv hu
  simpa only [F.arr_comp_of_injective hi, F.arr_mulT, F.arr_idT]
    using! congrArg F.arr (h hs ht st ha hb hv hu)

variable [C.Linear KB] [C'.Linear KB] [F.Linear KB]

theorem Laws.map (h : W.Laws pool D E P Y) (hi : Function.Injective F.ob) :
    (W.map F).Laws pool D E P (Y.map F) where
  action := h.action.map F hi
  compat := h.compat.map F hi
  laws hs := (h.laws hs).map_of_injective F hi
  markLaws hs := (h.markLaws hs).map_of_injective F hi
  linear hs := (h.linear hs).map F

variable [F.PP]

theorem CoverLaws.map (h : W.CoverLaws pool D E P Y) (hi : Function.Injective F.ob) :
    (W.map F).CoverLaws pool D E P (Y.map F) where
  toLaws := h.toLaws.map F hi
  cover hs := (h.cover hs).map F
  markCover hs := (h.markCover hs).map F

theorem LexLaws.map (h : W.LexLaws pool D E P Y) (hi : Function.Injective F.ob) :
    (W.map F).LexLaws pool D E P (Y.map F) where
  toLaws := h.toLaws.map F hi
  lex hs := (h.lex hs).map F
  markLex hs := (h.markLex hs).map F

variable [C.Length] [C'.Length] [F.LengthPreserving]

theorem IsExtension.map {z p} (h : W.IsExtension z p Y) (hi : Function.Injective F.ob) :
    (W.map F).IsExtension z p (Y.map F) where
  toCoverLaws := h.toCoverLaws.map F hi
  rk hs ha := (F.rk_ob (F.dom_all _)).trans (h.rk hs ha)

theorem IsTwo.map {k rw} (h : W.IsTwo k pool rw) (hi : Function.Injective F.ob) :
    (W.map F).IsTwo k pool rw where
  toCoverLaws := h.toCoverLaws.map F hi
  coherent := h.coherent.map F hi
  rk hs ha := (F.rk_ob (F.dom_all _)).trans (h.rk hs ha)

theorem CoupledLimit.map {Ws : ℕ → Padded T C} {k p b U r c}
    (h : CoupledLimit Ws k p b Y U r c) (hi : Function.Injective F.ob) :
    CoupledLimit (fun n => (Ws n).map F) k p b (Y.map F) U r c where
  laws n := (h.laws n).map F hi
  pos := h.pos
  scale := h.scale
  tendsto hs ha := by
    simpa only [map_toTensorWalls, TensorWalls.map_X, F.rk_ob (F.dom_all _)] using h.tendsto hs ha

end Padded
end C05
end OAI.NumberTheory.BSD.RADCOM
