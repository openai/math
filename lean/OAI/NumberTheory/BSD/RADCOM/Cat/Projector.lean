module
public import OAI.NumberTheory.BSD.RADCOM.Cat.ProjectorDefs
public import OAI.NumberTheory.BSD.RADCOM.Cat.Wt
import Mathlib.Tactic.Abel

/-!
# Projectors

`p.Proj X` says p is an idempotent endomorphism of X.
`p.ProjOn X U` specifies also its image U.
Use `hp.toOn`, `hp.idem`, `hp.im`. `wt` extracts typing.

A projector is specified equally well by a pair of complementary cuts
(image and kernel), with `p.rest` exchanging them.
`p.sign` negates the image summand and fixes the kernel summand.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Sheet
open Arr Ob
variable {C : Sheet} {p q f : C.Arr} {X Y : C.Ob} {U V : C.Cut} {x : C.El}

namespace Arr

@[wt] theorem proj_iff : p.Proj X ↔ (p :ₒ X ⟶ X) ∧ p ⊚ p = p :=
  ⟨fun h => ⟨h.toOn, h.idem⟩, fun h => ⟨h.1, h.2⟩⟩

@[wt] theorem projOn_iff :
    p.ProjOn X U ↔ (p.src = X ∧ p.tgt = X) ∧ p ⊚ p = p ∧ p.im = U :=
  ⟨fun h => ⟨⟨h.src, h.tgt⟩, h.idem, h.im⟩,
   fun h => ⟨⟨⟨h.1.1, h.1.2⟩, h.2.1⟩, h.2.2⟩⟩

@[simp, wt] theorem src_rest (p : C.Arr) : (p.rest).src = p.src := rfl
@[simp, wt] theorem tgt_rest (p : C.Arr) : (p.rest).tgt = p.src := rfl
@[simp, wt] theorem src_sign (p : C.Arr) : (p.sign).src = p.src := rfl
@[simp, wt] theorem tgt_sign (p : C.Arr) : (p.sign).tgt = p.src := rfl

theorem On.rest (hp : p :ₒ X ⟶ X) : p.rest :ₒ X ⟶ X := by wt
theorem On.sign (hp : p :ₒ X ⟶ X) : p.sign :ₒ X ⟶ X := by wt

theorem On.rest_apply (hp : p :ₒ X ⟶ X) (x : C.El) :
    p.rest x = X.id x - p x := by rwₒ [Arr.rest, hp.src, sub_apply]

theorem On.sign_apply (hp : p :ₒ X ⟶ X) (x : C.El) :
    p.sign x = X.id x - (p x + p x) := by rwₒ [Arr.sign, hp.src, sub_apply, add_apply]

theorem On.add_rest (hp : p :ₒ X ⟶ X) : p + p.rest = X.id :=
  Arr.ext (by wt) (by wt) fun x => by
    rwₒ [add_apply, hp.rest_apply, add_sub_cancel]

theorem On.rest_rest (hp : p :ₒ X ⟶ X) : p.rest.rest = p :=
  Arr.ext (by wt) (by wt) fun x => by
    rw [hp.rest.rest_apply, hp.rest_apply, sub_sub_cancel]

namespace Proj
variable (hp : p.Proj X)
include hp

theorem on_im : p.ProjOn X p.im := ⟨hp, rfl⟩

theorem apply_apply (x : C.El) : p (p x) = p x :=
  congr_apply hp.idem x

theorem fix (hx : x ∈ p.im) : p x = x := by
  obtain ⟨y, _, rfl⟩ := mem_im.mp hx
  exact hp.apply_apply y

theorem mem_im : x ∈ p.im ↔ p x = x :=
  ⟨hp.fix, fun e => e ▸ p.apply_mem_im x⟩

theorem map_of_le (h : U ≤ p.im) : p.map U = U :=
  le_antisymm
    (map_le_iff.mpr fun _ hx => by rwa [hp.fix (h hx)])
    (fun x hx => mem_map.mpr ⟨x, hx, hp.fix (h hx)⟩)

theorem comp_eq_iff (mid : f.tgt = X) :
    p ⊚ f = f ↔ f.im ≤ p.im := by
  constructor
  · intro h
    exact h ▸ im_comp_le_im p f
  · intro h
    exact Arr.ext rfl (by wt) fun x => hp.fix (h (f.apply_mem_im x))

theorem disjoint : Disjoint p.im p.ker := by
  rw [disjoint_iff, ← le_bot_iff]
  intro x hx
  exact (hp.fix hx.1).symm.trans (mem_ker.mp hx.2).2

theorem ker_rest : p.rest.ker = p.im := by
  ext x
  rw [mem_ker, src_rest, hp.src, hp.toOn.rest_apply, sub_eq_zero, hp.mem_im]
  constructor
  · rintro ⟨hx, e⟩
    exact e.symm.trans (id_apply hx)
  · intro h
    have hx : x ∈ X.full := h ▸ hp.toOn.apply_mem x
    exact ⟨hx, (id_apply hx).trans h.symm⟩

theorem apply_rest (x : C.El) : p (p.rest x) = 0 := by
  rwₒ [hp.toOn.rest_apply, map_sub, apply_id, hp.apply_apply, sub_self]

theorem rest : p.rest.Proj X :=
  ⟨hp.toOn.rest, Arr.ext rfl rfl fun x => by
    rwₒ [comp_apply, hp.toOn.rest_apply _, hp.apply_rest, sub_zero, id_apply_apply]⟩

theorem im_rest : p.rest.im = p.ker := by
  rw [← hp.rest.ker_rest, hp.toOn.rest_rest]

theorem rest_ker : p.rest.ProjOn X p.ker := ⟨hp.rest, hp.im_rest⟩

theorem split (hx : x ∈ X.full) : p x + p.rest x = x := by
  rw [hp.toOn.rest_apply, id_apply hx, add_sub_cancel]

theorem sup : p.im ⊔ p.ker = X.full := by
  refine le_antisymm (by wt) ?_
  rw [← hp.im_rest]
  intro x hx
  exact hp.split hx ▸ Cut.add_mem_sup (p.apply_mem_im x) (p.rest.apply_mem_im x)

theorem exact_rest : Exact p p.rest := ⟨by wt, hp.ker_rest.symm⟩
theorem rest_exact : Exact p.rest p := ⟨by wt, hp.im_rest⟩

theorem eq_comp_iff (mid : f.src = X) :
    f ⊚ p = f ↔ p.ker ≤ f.ker := by
  constructor
  · intro h
    exact h ▸ ker_le_ker_comp f p
  · intro h
    refine Arr.ext (by wt) rfl fun x => ?_
    rw [comp_apply]
    have hz := (mem_ker.mp (h (hp.im_rest ▸ p.rest.apply_mem_im x))).2
    rwₒ [hp.toOn.rest_apply, map_sub, apply_id, sub_eq_zero] at hz
    exact hz.symm

theorem uniq (hq : q.Proj X) (hi : q.im ≤ p.im) (hk : q.ker ≤ p.ker) :
    p = q :=
  ((hq.eq_comp_iff hp.src).mpr hk).symm.trans ((hp.comp_eq_iff hq.tgt).mpr hi)

theorem map_eq_inf (h : p.map U ≤ U) : p.map U = U ⊓ p.im :=
  le_antisymm (le_inf h (map_le_im ..))
    ((hp.map_of_le inf_le_right).ge.trans (map_mono _ inf_le_left))

theorem rest_map_le (h : p.map U ≤ U) : p.rest.map U ≤ U := by
  apply map_le_iff.mpr
  intro x hx
  rw [hp.toOn.rest_apply]
  exact U.sub_mem (X.id_mem_of_mem hx) (h (p.mem_map_of_mem hx))

theorem map_sup_rest (hu : U ≤ X.full) (h : p.map U ≤ U) :
    p.map U ⊔ p.rest.map U = U := by
  refine le_antisymm (sup_le h (hp.rest_map_le h)) ?_
  intro x hx
  exact hp.split (hu hx) ▸ Cut.add_mem_sup (mem_map_of_mem _ hx) (mem_map_of_mem _ hx)

theorem stable_iff (hu : U ≤ X.full) :
    p.map U ≤ U ↔ U ⊓ p.im ⊔ U ⊓ p.ker = U := by
  constructor
  · intro h
    rw [← hp.im_rest, ← hp.map_eq_inf h, ← hp.rest.map_eq_inf (hp.rest_map_le h),
      hp.map_sup_rest hu h]
  · intro h
    conv => lhs; rw [← h]
    rw [map_sup, hp.map_of_le inf_le_right,
      (map_eq_bot_iff (inf_le_right.trans p.ker_le_full)).mpr inf_le_right, sup_bot_eq]
    exact inf_le_left

theorem intertwine_iff (hq : q.Proj Y) (hf : f :ₒ X ⟶ Y) :
    f ⊚ p = q ⊚ f ↔ f.map p.im ≤ q.im ∧ f.map p.ker ≤ q.ker := by
  constructor
  · intro h
    constructor
    · rw [← im_comp, h]; exact im_comp_le_im ..
    · rw [map_le_iff_le_comap (by wt), ← ker_comp, ← h]
      · exact ker_le_ker_comp ..
      · wt
  · rintro ⟨hi, hk⟩
    rw [← im_comp] at hi
    rw [map_le_iff_le_comap (by wt), ← ker_comp (show f.tgt = q.src by wt)] at hk
    rw [← (hq.comp_eq_iff (by wt : (f ⊚ p).tgt = Y)).mpr hi, ← comp_assoc,
      (hp.eq_comp_iff (by wt : (q ⊚ f).src = X)).mpr hk]

theorem sign_apply_im (hx : x ∈ p.im) : p.sign x = -x := by
  rwₒ [hp.toOn.sign_apply, id_apply, hp.fix hx]
  abel

theorem sign_apply_ker (hx : x ∈ p.ker) : p.sign x = x := by
  rwₒ [hp.toOn.sign_apply, id_apply, (mem_ker.mp hx).2, add_zero, sub_zero]

theorem apply_sign (x : C.El) : p (p.sign x) = -(p x) := by
  rwₒ [hp.toOn.sign_apply, map_sub, map_add, apply_id, hp.apply_apply]
  abel

theorem sign_sign : p.sign ⊚ p.sign = X.id :=
  Arr.ext (by wt) (by wt) fun x => by
    rwₒ [comp_apply, hp.toOn.sign_apply, hp.apply_sign, id_apply_apply, hp.toOn.sign_apply]
    abel

theorem iso_sign : p.sign.Iso := by
  have h := hp.sign_sign
  rw [← hp.src] at h
  exact ⟨mono_of_left_inv h, epi_of_right_inv h⟩

theorem sign_map_le (h : p.map U ≤ U) : p.sign.map U ≤ U := by
  apply map_le_iff.mpr
  intro x hx
  have hx' := h (p.mem_map_of_mem hx)
  rw [hp.toOn.sign_apply]
  exact U.sub_mem (X.id_mem_of_mem hx) (U.add_mem hx' hx')

theorem sign_map_eq (hu : U ≤ X.full) (h : p.map U ≤ U) : p.sign.map U = U := by
  have h' := hp.sign_map_le h
  refine le_antisymm h' ?_
  have hh := p.sign.map_mono h'
  rwa [← map_comp, hp.sign_sign, map_id, inf_eq_left.mpr hu] at hh

end Proj

namespace ProjOn
variable (hp : p.ProjOn X U)
include hp

theorem fix (hx : x ∈ U) : p x = x := hp.toProj.fix (hp.im.symm ▸ hx)

theorem mem (x : C.El) : p x ∈ U := hp.im ▸ p.apply_mem_im x

theorem mem_iff : x ∈ U ↔ p x = x := hp.im ▸ hp.toProj.mem_im

theorem le_full : U ≤ X.full := hp.im ▸ hp.tgt ▸ p.im_le_full

theorem absorb (hq : q.ProjOn X V) (h : V ≤ U) : p ⊚ q = q :=
  (hp.toProj.comp_eq_iff hq.tgt).mpr (hq.im.le.trans (h.trans hp.im.ge))

omit hp in
theorem mk_of_el (t : p :ₒ X ⟶ X)
    (mem : ∀ x, p x ∈ U) (fix : ∀ x ∈ U, p x = x) : p.ProjOn X U := by
  refine ⟨⟨t, Arr.ext rfl rfl fun x => fix _ (mem x)⟩, le_antisymm ?_ ?_⟩
  · exact map_le_iff.mpr fun x _ => mem x
  · intro x hx; exact fix x hx ▸ p.apply_mem_im x

theorem comp (hq : q.ProjOn X V) (h : p.map V ≤ V) : (p ⊚ q).ProjOn X (U ⊓ V) :=
  mk_of_el (by wt)
    (fun x => ⟨hp.mem _, h (mem_map_of_mem _ (hq.mem x))⟩)
    fun x hx => by rw [comp_apply, hq.fix hx.2, hp.fix hx.1]

theorem comp_of_le (hq : q.ProjOn X V) (h : U ≤ V) : (p ⊚ q).ProjOn X U := by
  have t : p.map V ≤ V := (p.map_le_im V).trans (hp.im.le.trans h)
  simpa only [inf_eq_left.mpr h] using hp.comp hq t

theorem sdiff (hq : q.ProjOn X V) (h : V ≤ U) (hqp : q ⊚ p = q) :
    (p - q).ProjOn X (U ⊓ q.ker) := by
  refine mk_of_el (by wt) ?_ ?_
  · intro x
    rwₒ [sub_apply]
    have hu := U.sub_mem (hp.mem x) (h (hq.mem x))
    refine ⟨hu, mem_ker.mpr ⟨hq.src.symm ▸ hp.le_full hu, ?_⟩⟩
    rw [map_sub, hq.fix (hq.mem x), ← comp_apply, hqp, sub_self]
  · intro x hx
    rwₒ [sub_apply, hp.fix hx.1, (mem_ker.mp hx.2).2, sub_zero]

theorem add (hq : q.ProjOn X V) (hpq : V ≤ p.ker) (hqp : U ≤ q.ker) :
    (p + q).ProjOn X (U ⊔ V) := by
  refine mk_of_el (by wt) ?_ ?_
  · intro x
    rwₒ [add_apply]
    exact Cut.add_mem_sup (hp.mem x) (hq.mem x)
  · intro x hx
    obtain ⟨u, hu, v, hv, rfl⟩ := Cut.mem_sup.mp hx
    rwₒ [add_apply, map_add, map_add, hp.fix hu, hq.fix hv, (mem_ker.mp (hpq hv)).2,
      (mem_ker.mp (hqp hu)).2, add_zero, zero_add]

theorem plus (hq : q.ProjOn Y V) :
    (p ⊞ q).ProjOn (X ⊞ Y) (X.box Y U V) := by
  refine ⟨⟨by wt, ?_⟩, ?_⟩
  · rwₒ [plus_comp_plus, hp.idem, hq.idem]
  · rw [im_plus, hp.im, hq.im, hp.tgt, hq.tgt]

end ProjOn

theorem projOn_of_retract {i r : C.Arr} (hi : i :ₒ X ⟶ Y) (hr : r :ₒ Y ⟶ X)
    (h : r ⊚ i = X.id) : (i ⊚ r).ProjOn Y i.im := by
  refine ⟨⟨by wt, ?_⟩, ?_⟩
  · rwₒ [comp_assoc, ← comp_assoc r, h, id_comp]
  · have e : r.Epi := epi_of_right_inv (hr.tgt ▸ h)
    rwₒ [e.im_comp]

end Arr

namespace Ob

theorem projOn_id (X : C.Ob) : X.id.ProjOn X X.full :=
  ⟨⟨by wt, id_comp rfl⟩, im_id X⟩

theorem projOn_zero (X : C.Ob) : (X.zero X).ProjOn X ⊥ :=
  ⟨⟨by wt, zero_comp ..⟩, im_zero X X⟩

/-- Projection onto U along V. -/
def project (X : C.Ob) (U V : C.Cut) : C.Arr :=
  X.ofGraph X ((X.id.pair X.id).map U ⊔ (X.inl X).map V)

@[simp, wt] theorem src_project (X : C.Ob) (U V : C.Cut) : (X.project U V).src = X :=
  src_ofGraph ..

@[simp, wt] theorem tgt_project (X : C.Ob) (U V : C.Cut) : (X.project U V).tgt = X :=
  tgt_ofGraph ..

private theorem project_spec (hd : Disjoint U V) (hs : U ⊔ V = X.full) :
    (X.project U V).ProjOn X U ∧ (X.project U V).ker = V := by
  have hu : U ≤ X.full := hs ▸ le_sup_left
  have hv : V ≤ X.full := hs ▸ le_sup_right
  let W := (X.id.pair X.id).map U ⊔ (X.inl X).map V
  have reduce {x y : C.El} (hx : x ∈ X.full) (hy : y ∈ X.full)
      (h : X.zip X x y ∈ W) : y ∈ U ∧ x - y ∈ V := by
    obtain ⟨_, h₁, _, h₂, e⟩ := Cut.mem_sup.mp h
    obtain ⟨u, hu', rfl⟩ := mem_map.mp h₁
    obtain ⟨v, hv', rfl⟩ := mem_map.mp h₂
    rwₒ [pair_apply, tgt_id, zip_id_left, zip_id_right,
      ← zip_zero_right, ← zip_add, add_zero] at e
    obtain ⟨rfl, rfl⟩ := (zip_eq_iff (X.full.add_mem (hu hu') (hv hv')) (hu hu') hx hy).mp e
    rw [add_sub_cancel_left]
    exact ⟨hu', hv'⟩

  have hg : X.IsGraph X W := by
    refine ⟨sup_le (by wt) (by wt), ?_, bot_unique ?_⟩
    · unfold W
      rwₒ [map_sup, ← map_comp, ← map_comp,
        fst_inl, fst_comp_pair, map_id, map_id, inf_eq_left.mpr hu, inf_eq_left.mpr hv, hs]
    · intro y hy
      obtain ⟨hy, hy'⟩ := mem_comap.mp hy
      rw [← zip_zero_left] at hy'
      obtain ⟨u, v⟩ := reduce X.full.zero_mem hy hy'
      rw [zero_sub, Cut.neg_mem_iff] at v
      exact (disjoint_iff.mp hd).le (show y ∈ U ⊓ V from ⟨u, v⟩)
  let p := X.project U V
  have hp : p :ₒ X ⟶ X := on_ofGraph ..
  have g : p.graph = W := graph_ofGraph hg
  have red (x : C.El) : p x ∈ U ∧ X.id x - p x ∈ V :=
    reduce (by wt) (by wt) (by rw [← g, zip_id_left]; exact hp.mem_graph_apply x)

  refine ⟨ProjOn.mk_of_el hp (fun x => (red x).1) ?_, ?_⟩
  · intro x hx
    rw [← hp.zip_mem_graph (hu hx), g]
    apply Cut.mem_sup_left
    refine mem_map.mpr ⟨x, hx, ?_⟩
    rwₒ [pair_apply, tgt_id, zip_id_left, zip_id_right]
  · change p.ker = V
    refine le_antisymm ?_ ?_
    · intro x hx
      obtain ⟨hx, e⟩ := mem_ker.mp hx
      have := (red x).2
      rwa [id_apply (hp.src ▸ hx), e, sub_zero] at this
    · intro x hx
      rw [mem_ker, hp.src, and_iff_right (hv hx), ← hp.zip_mem_graph X.full.zero_mem,
        g, zip_zero_right]
      exact Cut.mem_sup_right (mem_map_of_mem _ hx)

theorem projOn_project (hd : Disjoint U V) (hs : U ⊔ V = X.full) :
    (X.project U V).ProjOn X U := (project_spec hd hs).1

theorem ker_project (hd : Disjoint U V) (hs : U ⊔ V = X.full) :
    (X.project U V).ker = V := (project_spec hd hs).2

theorem project_im_ker (hp : p.Proj X) : X.project p.im p.ker = p := by
  have h := projOn_project hp.disjoint hp.sup
  exact h.toProj.uniq hp h.im.ge (ker_project hp.disjoint hp.sup).ge

end Ob
end OAI.NumberTheory.BSD.RADCOM.Sheet
