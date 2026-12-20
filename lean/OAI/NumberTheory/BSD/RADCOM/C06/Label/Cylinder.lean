module
public import OAI.NumberTheory.BSD.RADCOM.C06.Label.Stable
public import OAI.NumberTheory.BSD.RADCOM.C06.Label.Post
public import OAI.NumberTheory.BSD.RADCOM.Cat.ArrContTensor

/-!
# Cylinder labels: tensoring by passive factors
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM

open Filter MeasureTheory Set
open scoped ENNReal Topology
open scoped Classical


namespace Sheet.Ob
open Arr
variable {C : Sheet} [C.Tensor]

def whiskerEndRight (X Y : C.Ob) : X.End →+* (X * Y).End where
  toFun f := ⟨f.arr * Y.id, f.on.mul ⟨rfl,rfl⟩⟩
  map_one' := Hom.ext (id_mul ..).symm
  map_mul' f g := Hom.ext (comp_mul_id (by simp) _)
  map_zero' := Hom.ext (zero_mul_arr ..)
  map_add' f g := Hom.ext (add_mul_arr (f.par g) _)

@[simp] lemma arr_whiskerEndRight (X Y : C.Ob) (f : X.End) :
    (X.whiskerEndRight Y f).arr = f.arr * Y.id := rfl


def whiskerEndLeft (X Y : C.Ob) : X.End →+* (Y * X).End where
  toFun f := ⟨Y.id * f.arr, On.mul ⟨rfl,rfl⟩ f.on⟩
  map_one' := Hom.ext (id_mul ..).symm
  map_mul' f g := Hom.ext (id_mul_comp _ (by simp))
  map_zero' := Hom.ext (mul_zero_arr ..)
  map_add' f g := Hom.ext (mul_add_arr _ (f.par g))

@[simp] lemma arr_whiskerEndLeft (X Y : C.Ob) (f : X.End) :
    (X.whiskerEndLeft Y f).arr = Y.id * f.arr := rfl

variable [C.Rectangle] [C.Length] [C.ProductLength]

@[fun_prop] lemma continuous_whiskerEndRight (X Y : C.Ob) :
    Continuous (X.whiskerEndRight Y) :=
  Hom.isClosedEmbedding_arr.isInducing.continuous_iff.mpr
    (Hom.continuous_arr.mul continuous_const)


@[fun_prop] lemma continuous_whiskerEndLeft (X Y : C.Ob) :
    Continuous (X.whiskerEndLeft Y) :=
  Hom.isClosedEmbedding_arr.isInducing.continuous_iff.mpr
    (continuous_const.mul Hom.continuous_arr)

end Sheet.Ob

namespace Label
open Sheet OAI.NumberTheory.HeckeWeil.AR
variable {C : Sheet} [C.Tensor] [C.Rectangle] [C.Length] [C.Ranked] [C.ProductLength]
  {X Y Z W : C.Ob}
  {α β : Type*} [MeasurableSpace α] [MeasurableSpace β] [Nonempty α]
  (L : Label X.End α)

@[simp] lemma proj_tensorRight (Y : C.Ob) :
    ∀ s, (L.tensorRight Y).proj s = L.proj s * Y.id := by
  refine pick_spec (p := fun M ↦ ∀ s, M.proj s = L.proj s * Y.id)
    ⟨L.post (X.whiskerEndRight Y), fun s ↦ ?_⟩
  rw [proj, L.event_post (Ob.continuous_whiskerEndRight _ _)]
  rfl

@[simp] lemma cut_tensorRight (Y : C.Ob) (s) :
    (L.tensorRight Y).cut s = L.cut s * Y.full := by
  rw [cut, proj_tensorRight, Arr.im_mul]
  simp

lemma tensorRight_eq_post (Y : C.Ob) :
    L.tensorRight Y = L.post (X.whiskerEndRight Y) :=
  (post_eq fun s ↦ Ob.Hom.ext (L.proj_tensorRight Y s)).symm


@[simp] lemma proj_tensorLeft (Y : C.Ob) :
    ∀ s, (L.tensorLeft Y).proj s = Y.id * L.proj s := by
  refine pick_spec (p := fun M ↦ ∀ s, M.proj s = Y.id * L.proj s)
    ⟨L.post (X.whiskerEndLeft Y), fun s ↦ ?_⟩
  rw [proj, L.event_post (Ob.continuous_whiskerEndLeft _ _)]
  rfl

@[simp] lemma cut_tensorLeft (Y : C.Ob) (s) :
    (L.tensorLeft Y).cut s = Y.full * L.cut s := by
  rw [cut, proj_tensorLeft, Arr.im_mul]
  simp

lemma tensorLeft_eq_post (Y : C.Ob) :
    L.tensorLeft Y = L.post (X.whiskerEndLeft Y) :=
  (post_eq fun s ↦ Ob.Hom.ext (L.proj_tensorLeft Y s)).symm

lemma law_tensorRight (Y : C.Ob) :
    (L.tensorRight Y).law = ENNReal.ofReal Y.rk • L.law :=
  law_smul_of_rr _ (fun s ↦ by simp [rr_event, Arr.len_mul, mul_comm])

lemma ae_tensorRight (Y : C.Ob) :
    ae (L.tensorRight Y).law ≤ ae L.law := by
  rw [tensorRight_eq_post]
  exact (L.law_post_ac (Ob.continuous_whiskerEndRight _ _)).ae_le

lemma map_tensorRight [Nonempty β] (Y : C.Ob) {f : α → β} (hf : Measurable f) :
    (L.tensorRight Y).map f = (L.map f).tensorRight Y := by
  rw [tensorRight_eq_post, tensorRight_eq_post,
    post_map _ (Ob.continuous_whiskerEndRight _ _) hf]

lemma const_tensorRight (X Y : C.Ob) (x : α) :
    (const X.End x).tensorRight Y = const (X * Y).End x := by
  rw [tensorRight_eq_post, post_const]


lemma law_tensorLeft (Y : C.Ob) :
    (L.tensorLeft Y).law = ENNReal.ofReal Y.rk • L.law :=
  law_smul_of_rr _ (fun s ↦ by simp [rr_event, Arr.len_mul])

lemma ae_tensorLeft (Y : C.Ob) :
    ae (L.tensorLeft Y).law ≤ ae L.law := by
  rw [tensorLeft_eq_post]
  exact (L.law_post_ac (Ob.continuous_whiskerEndLeft _ _)).ae_le

lemma map_tensorLeft [Nonempty β] (Y : C.Ob) {f : α → β} (hf : Measurable f) :
    (L.tensorLeft Y).map f = (L.map f).tensorLeft Y := by
  rw [tensorLeft_eq_post, tensorLeft_eq_post,
    post_map _ (Ob.continuous_whiskerEndLeft _ _) hf]

lemma const_tensorLeft (X Y : C.Ob) (x : α) :
    (const X.End x).tensorLeft Y = const (Y * X).End x := by
  rw [tensorLeft_eq_post, post_const]

variable {L} {f g : C.Arr} {U V : C.Cut}
open Arr

lemma Commutes.tensorRight [Nonempty β] {M : Label X.End β}
    (h : L.Commutes M) (Y : C.Ob) :
    (L.tensorRight Y).Commutes (M.tensorRight Y) := by
  rw [tensorRight_eq_post, tensorRight_eq_post]
  exact h.post (Ob.continuous_whiskerEndRight _ _)

lemma Intertwines.tensorRight {M : Label Z.End α} (h : L.Intertwines M f)
    (hg : g :ₒ Y ⟶ W) :
    (L.tensorRight Y).Intertwines (M.tensorRight W) (f * g) := by
  have hf := h.on
  refine ⟨hf.mul hg, fun s ↦ ?_⟩
  rw [proj_tensorRight, proj_tensorRight, ← comp_mul_comp (by wt) (by wt),
    ← comp_mul_comp (by wt) (by wt), h.comm]
  simp [← hg.src, ← hg.tgt]

lemma Stable.tensorRight (h : L.Stable U) (k : V ≤ Y.full) :
    (L.tensorRight Y).Stable (U * V) := by
  refine ⟨Cut.mul_le_full h.le_full k, fun s ↦ ?_⟩
  rw [proj_tensorRight, map_mul_cut, Ob.map_id, inf_of_le_left k]
  · exact mul_le_mul' (h.map_le s) le_rfl
  · rw [src_proj]; exact h.le_full
  · exact k


lemma Commutes.tensorLeft [Nonempty β] {M : Label X.End β}
    (h : L.Commutes M) (Y : C.Ob) :
    (L.tensorLeft Y).Commutes (M.tensorLeft Y) := by
  rw [tensorLeft_eq_post, tensorLeft_eq_post]
  exact h.post (Ob.continuous_whiskerEndLeft _ _)

lemma Intertwines.tensorLeft {M : Label Z.End α} (h : L.Intertwines M f)
    (hg : g :ₒ Y ⟶ W) :
    (L.tensorLeft Y).Intertwines (M.tensorLeft W) (g * f) := by
  have hf := h.on
  refine ⟨hg.mul hf, fun s ↦ ?_⟩
  rw [proj_tensorLeft, proj_tensorLeft, ← comp_mul_comp (by wt) (by wt),
    ← comp_mul_comp (by wt) (by wt), h.comm]
  simp [← hg.src, ← hg.tgt]

lemma Stable.tensorLeft (h : L.Stable U) (k : V ≤ Y.full) :
    (L.tensorLeft Y).Stable (V * U) := by
  refine ⟨Cut.mul_le_full k h.le_full, fun s ↦ ?_⟩
  rw [proj_tensorLeft, map_mul_cut, Ob.map_id, inf_of_le_left k]
  · exact mul_le_mul' le_rfl (h.map_le s)
  · exact k
  · rw [src_proj]; exact h.le_full

variable (L)

lemma commutes_cylinders [Nonempty β] (M : Label Y.End β) :
    (L.tensorRight Y).Commutes (M.tensorLeft X) := by
  refine (commutes_iff _ _).mpr fun s t ↦ ?_
  rw [proj_tensorRight, proj_tensorLeft, ← comp_mul_comp (by wt) (by wt),
    ← comp_mul_comp (by wt) (by wt)]
  simp

lemma tensorRight_one : (L.tensorRight 1).Same L :=
  Same.mk' fun s _ ↦ by rw [proj_tensorRight, Ob.id_one, mul_one]

lemma tensorLeft_one : (L.tensorLeft 1).Same L :=
  Same.mk' fun s _ ↦ by rw [proj_tensorLeft, Ob.id_one, one_mul]

lemma tensorRight_mul (Y Z : C.Ob) :
    ((L.tensorRight Y).tensorRight Z).Same (L.tensorRight (Y * Z)) :=
  Same.mk' fun s _ ↦ by simp [Ob.id_mul, mul_assoc]

lemma tensorLeft_mul (Y Z : C.Ob) :
    ((L.tensorLeft Z).tensorLeft Y).Same (L.tensorLeft (Y * Z)) :=
  Same.mk' fun s _ ↦ by simp [Ob.id_mul, mul_assoc]

lemma tensorLeft_tensorRight (Y Z : C.Ob) :
    ((L.tensorLeft Y).tensorRight Z).Same ((L.tensorRight Z).tensorLeft Y) :=
  Same.mk' fun s _ ↦ by simp [mul_assoc]

lemma swap_tensorRight (Y : C.Ob) :
    (L.tensorRight Y).Intertwines (L.tensorLeft Y) (X.swap Y) :=
  ⟨Ob.swap_on _ _, fun s ↦ by
    rw [proj_tensorRight, proj_tensorLeft]
    exact Ob.swap_nat_on (L.on_proj _) (by wt)⟩

lemma swap_tensorLeft (Y : C.Ob) :
    (L.tensorLeft Y).Intertwines (L.tensorRight Y) (Y.swap X) :=
  ⟨Ob.swap_on _ _, fun s ↦ by
    rw [proj_tensorRight, proj_tensorLeft]
    exact Ob.swap_nat_on (by wt) (L.on_proj _)⟩

lemma tensor_same_apart (h : X.Apart Y) :
    (L.tensorRight Y).Same (L.tensorLeft Y) := by
  refine Same.mk' fun s _ ↦ ?_
  have hc := (L.swap_tensorRight Y).comm s
  rw [h.swap] at hc
  rwa [id_comp (by wt), comp_id (by simp [h.eq])] at hc
variable {L}

lemma tensorRight_injective (hy : Y.rk ≠ 0) :
    Function.Injective (fun L : Label X.End α ↦ L.tensorRight Y) := by
  intro L M h
  apply ext_proj'
  intro s
  have hh : L.proj s * Y.id = M.proj s * Y.id := by
    rw [← proj_tensorRight, ← proj_tensorRight]
    exact congrArg (fun J ↦ J.proj s) h
  have p : (L.proj s).Par (M.proj s) := by wt
  have := dist_eq_zero.mpr hh
  rw [Arr.dist_mul_right p] at this
  simpa [hy] using this


lemma tensorLeft_injective (hy : Y.rk ≠ 0) :
    Function.Injective (fun L : Label X.End α ↦ L.tensorLeft Y) := by
  intro L M h
  apply ext_proj'
  intro s
  have hh : Y.id * L.proj s = Y.id * M.proj s := by
    rw [← proj_tensorLeft, ← proj_tensorLeft]
    exact congrArg (fun J ↦ J.proj s) h
  have p : (L.proj s).Par (M.proj s) := by wt
  have := dist_eq_zero.mpr hh
  rw [Arr.dist_mul_left _ p] at this
  simpa [hy] using this

end Label
end OAI.NumberTheory.BSD.RADCOM
