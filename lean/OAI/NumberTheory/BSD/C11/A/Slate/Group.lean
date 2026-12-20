module

public import OAI.NumberTheory.BSD.C11.A.Slate.Blue
import OAI.NumberTheory.BSD.C09.Quaternion.Basic

/-!
# Grouping words preserves Blue
-/

public section

namespace OAI.NumberTheory.BSD

open ShaFiniteness QHerm

lemma Biform.ext_rankOne {ι : Type*} [Fintype ι] {e e' : Biform ι}
    (h : ∀ x y, e (rankOne x) (rankOne y) = e' (rankOne x) (rankOne y)) : e = e' := by
  apply LinearMap.ext_on span_range_rankOne
  rintro _ ⟨x,rfl⟩
  apply LinearMap.ext_on span_range_rankOne
  rintro _ ⟨y,rfl⟩
  exact h x y

namespace C11.Slate

variable {G : Stage} [G.Tensor] [G.Full] [G.TensorFlat] [G.TensorVol] {X : G.Obj} {ι : Type}
variable {S : Slate X ι} {β : Set.Ioc (0:ℝ) 1}

lemma LawSpec.group [Word.Coherence] (h : S.LawSpec β) (hw : S.Warps)
    (w : Word X ι) : (S.group w).LawSpec β where
  model v x := h.model (w.bind v) x
  perm := h.group_perm w
  tensor u v x y {a b c d} ha hb hab hc hd hcd := by
    have hg := hw.grid (w.bind u) (w.bind v) x y
    rw [h.group_add hw.toCovariant]
    · exact h.tensor (w.bind u) (w.bind v) x y ha hb hab hc hd hcd
    · exact hg.reg_corner ha hb hc hd
    · exact hg.reg_box hb hd
    · exact (u.obj.rect v.obj).corner_le_box hab hcd

namespace Blue

variable [Fintype ι] [DecidableEq ι] (h : S.Blue β)
include h

lemma e_eq_blocks (w : Word X ι) : S.e w = Biform.blocks w.coord fun _ => S.e (.one ..) :=
  Biform.ext_rankOne fun x y => by rw [Biform.blocks_apply]; exact h.e_split w x y

lemma e_split_all (w : Word X ι) (A B : QHerm w.axis) :
    S.e w A B = ∑ i, S.e (.one ..) (A.submatrix (w.pick i)) (B.submatrix (w.pick i)) := by
  rw [h.e_eq_blocks w]
  exact Biform.blocks_apply ..

lemma e_of_localize (w v : Word X ι) (p : w.idx ≃ v.idx)
    {x y : QCol w.axis} {x' y' : QCol v.axis}
    (hx : ∀ i, w.localize x i = v.localize x' (p i))
    (hy : ∀ i, w.localize y i = v.localize y' (p i)) :
    S.e w (rankOne x) (rankOne y) = S.e v (rankOne x') (rankOne y') := by
  rw [h.e_split w, h.e_split v]
  exact Fintype.sum_equiv p _ _ fun i => by rw [hx, hy]

lemma group_e_one (w : Word X ι) : (S.group w).e (.one ..) = S.e w :=
  Biform.ext_rankOne fun _ _ => h.e_of_localize (w.bind (.one ..)) w
    (Equiv.punitProd _) (fun _ => rfl) (fun _ => rfl)

lemma group_base [Word.Coherence] (w : Word X ι) :
    (S.group w).toScript.base = S.col w :=
  h.warps.toCovariant.group_base w

lemma group_bLaw_one [Word.Coherence] (w : Word X ι) (x : QCol w.axis)
    {a b} (ha : (S.col w).base.reg a) (hb : (S.col w).base.reg b) (hab : a ≤ b) :
    (S.group w).bLaw (.one ..) x a b = S.bLaw w x a b :=
  h.law_spec.group_one h.warps.toCovariant w x ha hb hab

lemma word_vol (w : Word X ι) : w.obj.vol = 1 :=
  w.obj_vol_one h.vol

lemma group [Word.Coherence] (w : Word X ι) : (S.group w).Blue β where
  law_spec := h.law_spec.group h.warps w
  warps := h.warps.group w
  vol := h.word_vol w
  top v s := h.top (w.bind v) s
  bonus v s := h.bonus (w.bind v) s
  closed v s := h.closed (w.bind v) s
  e_split v x y := by
    rw [h.group_e_one]
    change S.e (w.bind v) _ _ = _
    rw [h.e_split, Fintype.sum_prod_type]
    exact Finset.sum_congr rfl fun i _ => (h.e_split w (v.localize x i) (v.localize y i)).symm

end Blue
end C11.Slate
end OAI.NumberTheory.BSD
