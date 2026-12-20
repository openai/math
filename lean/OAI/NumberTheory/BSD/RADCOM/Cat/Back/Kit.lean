module
public import OAI.NumberTheory.BSD.RADCOM.Cat.Back.Defs
import OAI.NumberTheory.BSD.RADCOM.Cat.Back.Mirror
import OAI.NumberTheory.BSD.RADCOM.Cat.Length.Build
import OAI.NumberTheory.BSD.RADCOM.Cat.Length.Product
import OAI.NumberTheory.BSD.RADCOM.Cat.Tensor.Reg
import Mathlib.Algebra.Group.TransferInstance
import Mathlib.Tactic.LinearCombination
import Mathlib.Topology.MetricSpace.Isometry

namespace OAI.NumberTheory.BSD.RADCOM.Sheet
noncomputable section
open OAI.NumberTheory.HeckeWeil.AR

namespace Mirror
variable {C : Sheet} (m : C.Mirror)

abbrev laws [Fact m.Laws] : m.Laws := Fact.out

section Ab
variable [C.Ab] [Fact m.Laws]

local instance abInst : m.cat.Ab where
  incl X V _ := m.arr <| (m.ob.symm X).proj (m.orth (m.ob.symm X) V)
  incl_tgt X V _ := by rw [m.laws.tgt_back, Ob.src_proj, Equiv.apply_symm_apply]
  incl_mono X V _ := (m.laws.mono_back _).mpr (Ob.epi_proj ..)
  incl_im X V h := by rw [← m.laws.perp_ker, Ob.src_proj, Ob.ker_proj (m.laws.orth_le ..),
    m.laws.perp_orth, Equiv.apply_symm_apply, inf_of_le_left h]
  proj X V _ := m.arr <| (m.ob.symm X).incl (m.orth (m.ob.symm X) V)
  proj_src X V _ := by rw [m.laws.src_back, Ob.tgt_incl, Equiv.apply_symm_apply]
  proj_epi X V _ := (m.laws.epi_back _).mpr (Ob.mono_incl ..)
  proj_ker X V h := by rw [← m.laws.perp_im, Ob.tgt_incl, Ob.im_incl (m.laws.orth_le ..),
    m.laws.perp_orth, Equiv.apply_symm_apply, inf_of_le_left h]

lemma arr_incl (X U) : m.arr (X.incl U) = (m.ob X).proj (m.perp X U) := by
  change _ = m.arr ((m.ob.symm (m.ob X)).incl (m.orth _ (_ ⊓ _)))
  rw [Equiv.symm_apply_apply, m.laws.orth_inf_full, m.laws.orth_perp, Ob.incl_inf]

lemma arr_proj (X U) : m.arr (X.proj U) = (m.ob X).incl (m.perp X U) := by
  change _ = m.arr ((m.ob.symm (m.ob X)).proj (m.orth _ (_ ⊓ _)))
  rw [Equiv.symm_apply_apply, m.laws.orth_inf_full, m.laws.orth_perp, Ob.proj_inf]

end Ab

section Tensor
variable [C.Tensor]

section Monoid
local instance obMonoid : Monoid m.cat.Ob := m.ob.symm.monoid
local instance arrMonoid : Monoid m.cat.Arr := m.arr.symm.monoid

lemma one_ob : 1 = m.ob 1 := rfl
lemma one_arr : 1 = m.arr 1 := rfl

lemma mul_ob (X Y) : m.ob X * m.ob Y = m.ob (X * Y) := by
  change m.ob (m.ob.symm _ * m.ob.symm _) = _
  rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply]
lemma mul_arr (f g) : m.arr f * m.arr g = m.arr (f * g) := by
  change m.arr (m.arr.symm _ * m.arr.symm _) = _
  rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply]

def braid (X Y) := m.arr <| (m.ob.symm Y).swap (m.ob.symm X)
lemma braid_ob (X Y) : m.braid (m.ob X) (m.ob Y) = m.arr (Y.swap X) := by simp [braid]

variable [Fact m.Laws]

local instance tensorInst : m.cat.Tensor where
  braid := m.braid
  src_mul f g := by
    obtain ⟨f, rfl⟩ := m.arr.surjective f
    obtain ⟨g, rfl⟩ := m.arr.surjective g
    rw [mul_arr, m.laws.src_back, m.laws.src_back, m.laws.src_back, Tensor.tgt_mul, mul_ob]
  tgt_mul f g := by
    obtain ⟨f, rfl⟩ := m.arr.surjective f
    obtain ⟨g, rfl⟩ := m.arr.surjective g
    rw [mul_arr, m.laws.tgt_back, m.laws.tgt_back, m.laws.tgt_back, Tensor.src_mul, mul_ob]
  id_one := by rw [m.one_ob, ← m.laws.arr_id, Tensor.id_one, m.one_arr]
  id_mul X Y := by
    obtain ⟨X, rfl⟩ := m.ob.surjective X
    obtain ⟨Y, rfl⟩ := m.ob.surjective Y
    rw [mul_ob, ← m.laws.arr_id, ← m.laws.arr_id, ← m.laws.arr_id, mul_arr, Tensor.id_mul]
  comp_mul_comp {f g h k} e e' := by
    obtain ⟨f, rfl⟩ := m.arr.surjective f
    obtain ⟨g, rfl⟩ := m.arr.surjective g
    obtain ⟨h, rfl⟩ := m.arr.surjective h
    obtain ⟨k, rfl⟩ := m.arr.surjective k
    rw [m.laws.tgt_back, m.laws.src_back] at e e'
    rw [← m.laws.back_comp, ← m.laws.back_comp, mul_arr, mul_arr, mul_arr, ← m.laws.back_comp,
      Tensor.comp_mul_comp (m.ob.injective e.symm) (m.ob.injective e'.symm)]
  add_mul {f g} p h := by
    obtain ⟨f, rfl⟩ := m.arr.surjective f
    obtain ⟨g, rfl⟩ := m.arr.surjective g
    obtain ⟨h, rfl⟩ := m.arr.surjective h
    have pf := (m.laws.back_par ..).mp p
    rw [← m.laws.arr_add pf, mul_arr, mul_arr, mul_arr, Tensor.add_mul pf,
      m.laws.arr_add (pf.mul (.refl _))]
  braid_on X Y := by
    obtain ⟨X, rfl⟩ := m.ob.surjective X
    obtain ⟨Y, rfl⟩ := m.ob.surjective Y
    rw [braid_ob, mul_ob, mul_ob]
    simpa only [Ob.tgt_swap, Ob.src_swap] using m.laws.arr_on (Y.swap X)
  braid_braid X Y := by
    obtain ⟨X, rfl⟩ := m.ob.surjective X
    obtain ⟨Y, rfl⟩ := m.ob.surjective Y
    rw [braid_ob, braid_ob, ← m.laws.back_comp, Ob.swap_swap, m.laws.arr_id, mul_ob]
  braid_nat f g := by
    obtain ⟨f, rfl⟩ := m.arr.surjective f
    obtain ⟨g, rfl⟩ := m.arr.surjective g
    rw [m.laws.tgt_back, m.laws.tgt_back, m.laws.src_back, m.laws.src_back,
      braid_ob, braid_ob, mul_arr, mul_arr, ← m.laws.back_comp, ← m.laws.back_comp, Ob.swap_nat]
  braid_mul X Y Z := by
    obtain ⟨X, rfl⟩ := m.ob.surjective X
    obtain ⟨Y, rfl⟩ := m.ob.surjective Y
    obtain ⟨Z, rfl⟩ := m.ob.surjective Z
    rw [mul_ob, braid_ob, braid_ob, braid_ob, ← m.laws.arr_id, ← m.laws.arr_id,
      mul_arr, mul_arr, ← m.laws.back_comp, Ob.swap_mul_right]

end Monoid
end Tensor

attribute [local instance] abInst tensorInst

variable [Fact m.Laws]

local instance biInst [C.Tensor] [C.Biexact] : m.cat.Biexact where
  flat X f g h := by
    obtain ⟨X, rfl⟩ := m.ob.surjective X
    obtain ⟨f, rfl⟩ := m.arr.surjective f
    obtain ⟨g, rfl⟩ := m.arr.surjective g
    rw [← m.laws.arr_id, mul_arr, mul_arr, m.laws.exact_back]
    exact Biexact.flat X ((m.laws.exact_back ..).mp h)

local instance rectInst [C.Tensor] [C.Ab] [C.Biexact] : m.cat.Rectangle :=
  regRectangle _

section Charge
variable (q : C.Charge)

def price (X V) :=
  q.obj (m.ob.symm X) - q (m.orth (m.ob.symm X) V)

def charge : m.cat.Charge :=
  Charge.ofFiber (m.price q)
    (by
      intro X U V _ _
      unfold price
      rw [m.laws.orth_inf, m.laws.orth_sup]
      linear_combination -q.val (m.orth (m.ob.symm X) U) (m.orth (m.ob.symm X) V))
    (by
      intro f U _
      obtain ⟨f, rfl⟩ := m.arr.surjective f
      unfold price
      rw [m.laws.src_back, m.laws.tgt_back, Equiv.symm_apply_apply, Equiv.symm_apply_apply,
        m.laws.orth_map, m.laws.orth_inf, m.laws.orth_ker,
        q.comap, sup_comm _ f.im]
      have e := q.arr_add_ker f
      rw [Charge.arr] at e
      linear_combination -q.val f.im (m.orth f.tgt U) - e)

lemma charge_eval {X V} (h : V ≤ (m.ob X).full) :
    m.charge q V = q.obj X - q (m.orth X V) := by
  rw [charge, Charge.ofFiber_eval h, price, Equiv.symm_apply_apply]

lemma charge_perp {X U} (h : U ≤ X.full) :
    m.charge q (m.perp X U) = q.obj X - q U := by
  rw [charge_eval _ _ (m.laws.perp_le ..), m.laws.orth_perp_eq h]

end Charge

section Length
variable [C.Length]

local instance lengthInst : m.cat.Length :=
  (m.charge (Length.charge C)).toLength (Charge.mono_of_fiber _ (by
    intro X U V h hV
    obtain ⟨X, rfl⟩ := m.ob.surjective X
    rw [m.charge_eval _ (h.trans hV), m.charge_eval _ hV]
    exact sub_le_sub_left (Length.mono (m.laws.orth_anti _ h)) _))

lemma len_eval {X V} (h : V ≤ (m.ob X).full) :
    len V = X.rk - len (m.orth X V) := m.charge_eval (Length.charge C) h

lemma len_perp {X U} (h : U ≤ X.full) :
    len (m.perp X U) = X.rk - len U := m.charge_perp (Length.charge C) h

lemma len_arr (f : C.Arr) : len (m.arr f) = len f := by
  rw [← Arr.len_im, ← m.laws.perp_ker, len_perp _ f.ker_le_full, ← f.len_add_ker,
    add_sub_cancel_right]

local instance rankedInst [C.Ranked] : m.cat.Ranked :=
  Ranked.ofFiber (by
    intro X U V h hV
    obtain ⟨X, rfl⟩ := m.ob.surjective X
    rw [m.len_eval (h.le.trans hV), m.len_eval hV]
    exact sub_lt_sub_left (Ranked.strict <| lt_of_le_not_ge (m.laws.orth_anti _ h.le)
      (mt (m.laws.orth_le_orth_iff hV).mp h.not_ge)) _)

lemma dist_perp {X U U'} (h : U ≤ X.full) (h' : U' ≤ X.full) :
    dist (m.perp X U) (m.perp X U') = dist U U' := by
  simp only [Cut.dist_eq, d1, gap]
  rw [inf_comm (m.perp X U'), ← m.laws.perp_sup, inf_comm U' U, m.len_perp h,
    m.len_perp h', m.len_perp (sup_le h h')]
  linear_combination 2 * len_val U U'

local instance completeInst [C.Complete] : m.cat.Complete :=
  Complete.ofFiber (by
    intro X
    obtain ⟨X, rfl⟩ := m.ob.surjective X
    let f (U : Set.Iic X.full) := m.perp X U
    have iso : Isometry f :=
      Isometry.of_dist_eq fun U U' ↦ m.dist_perp U.prop U'.prop
    have := Complete.complete X.full
    have r : Set.range f = Set.Iic (m.ob X).full :=
      Set.Subset.antisymm
        (Set.range_subset_iff.mpr fun _ => m.laws.perp_le ..)
        (fun V h => ⟨⟨_, m.laws.orth_le X V⟩, m.laws.perp_orth_eq h⟩)
    exact r ▸ iso.isUniformInducing.isComplete_range)

local instance prodInst [C.Tensor] [C.Ab] [C.Biexact] [C.Rectangle] [C.ProductLength] :
    m.cat.ProductLength := by
  refine ProductLength.ofArr ?_ ?_
  · rw [m.one_arr, m.len_arr, Arr.len_one]
  · intro f g
    obtain ⟨f, rfl⟩ := m.arr.surjective f
    obtain ⟨g, rfl⟩ := m.arr.surjective g
    rw [mul_arr, len_arr, len_arr, len_arr, Arr.len_mul]

end Length

def kit : C.BackKit where
  toMirror := m
  ab := m.abInst
  tens := m.tensorInst
  rect := m.rectInst
  bi := m.biInst
  charge := m.charge
  length := m.lengthInst
  ranked := m.rankedInst
  complete := m.completeInst
  prod := m.prodInst

theorem kit_laws : m.kit.Laws where
  toLaws := m.laws
  arr_incl := m.arr_incl
  arr_proj := m.arr_proj
  ob_one := m.one_ob.symm
  ob_mul X Y := (m.mul_ob X Y).symm
  arr_mul f g := (m.mul_arr f g).symm
  arr_swap X Y := (m.braid_ob Y X).symm
  charge_perp := m.charge_perp
  len_perp := m.len_perp

end Mirror

/-- Equipping the strict mirror. -/
public theorem BackAPI.proved [MirrorExists] : BackAPI where
  laws C := (BackKit.pick C).property (by
    obtain ⟨m, h⟩ := MirrorExists.mirror C
    let : Fact m.Laws := ⟨h⟩
    exact ⟨_, m.kit_laws⟩)

end
end OAI.NumberTheory.BSD.RADCOM.Sheet
