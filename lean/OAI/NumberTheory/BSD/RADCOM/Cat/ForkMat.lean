module
public import OAI.NumberTheory.BSD.RADCOM.Cat.Fork

/-!
# Two-by-two block matrices

`s.mat t a b c d` with source s.total, target t.total, four blocks in reading order.
`s.Fits t a b c d` asserts correct types (`wt` knows).
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Sheet
open Arr Ob

namespace Fork

variable {C : Sheet} {s t u : C.Fork} {a b c d f g : C.Arr} {x y z : C.El}

def mat (s t : C.Fork) (a b c d : C.Arr) : C.Arr :=
  t.i0 ⊚ a ⊚ s.p0 + t.i0 ⊚ b ⊚ s.p1 + (t.i1 ⊚ c ⊚ s.p0 + t.i1 ⊚ d ⊚ s.p1)

structure Fits (s t : C.Fork) (a b c d : C.Arr) : Prop where
  A : a :ₒ s.left ⟶ t.left
  B : b :ₒ s.right ⟶ t.left
  C' : c :ₒ s.left ⟶ t.right
  D : d :ₒ s.right ⟶ t.right

@[wt] theorem fits_iff :
    s.Fits t a b c d ↔
      ((a :ₒ s.left ⟶ t.left) ∧ (b :ₒ s.right ⟶ t.left)) ∧
      (c :ₒ s.left ⟶ t.right) ∧ (d :ₒ s.right ⟶ t.right) :=
  ⟨fun h => ⟨⟨h.A, h.B⟩, h.C', h.D⟩,
    fun h => ⟨h.1.1, h.1.2, h.2.1, h.2.2⟩⟩

section
variable (s t : C.Fork) (a b c d : C.Arr)

@[simp, wt] theorem src_mat : (s.mat t a b c d).src = s.total := s.on_p0.src
@[simp, wt] theorem tgt_mat : (s.mat t a b c d).tgt = t.total := t.on_i0.tgt

theorem mat_apply (z : C.El) :
    s.mat t a b c d z =
      t.zip (a (s.p0 z) + b (s.p1 z)) (c (s.p0 z) + d (s.p1 z)) := by
  rwₒ [mat, add_apply, add_apply, add_apply]
  simp only [comp_apply, zip, map_add]


end

theorem mat_zip (h : s.Fits t a b c d) (x y : C.El) :
    s.mat t a b c d (s.zip x y) =
      t.zip (a x + b y) (c x + d y) := by
  rwₒ [mat_apply, p0_zip, p1_zip, apply_id, apply_id, apply_id, apply_id]

theorem mat_i0 (h : s.Fits t a b c d) :
    s.mat t a b c d ⊚ s.i0 = t.i0 ⊚ a + t.i1 ⊚ c := by
  refine Arr.ext (by wt) (by wt) fun x => ?_
  rwₒ [comp_apply, ← zip_zero_right, mat_zip h,
    map_zero, map_zero, add_zero, add_zero, add_apply, comp_apply, comp_apply, zip]

theorem p0_mat (h : s.Fits t a b c d) :
    t.p0 ⊚ s.mat t a b c d = a ⊚ s.p0 + b ⊚ s.p1 := by
  refine Arr.ext (by wt) (by wt) fun z => ?_
  rwₒ [comp_apply, mat_apply, p0_zip, id_apply, add_apply, comp_apply, comp_apply]

theorem mat_i1 (h : s.Fits t a b c d) :
    s.mat t a b c d ⊚ s.i1 = t.i0 ⊚ b + t.i1 ⊚ d := by
  refine Arr.ext (by wt) (by wt) fun x => ?_
  rwₒ [comp_apply, ← zip_zero_left, mat_zip h,
    map_zero, map_zero, zero_add, zero_add, add_apply, comp_apply, comp_apply, zip]

theorem p1_mat (h : s.Fits t a b c d) :
    t.p1 ⊚ s.mat t a b c d = c ⊚ s.p0 + d ⊚ s.p1 := by
  refine Arr.ext (by wt) (by wt) fun z => ?_
  rwₒ [comp_apply, mat_apply, p1_zip, id_apply, add_apply, comp_apply, comp_apply]

variable {a' b' c' d' : C.Arr}

theorem mat_comp (h : t.Fits u a b c d) (h' : s.Fits t a' b' c' d') :
    t.mat u a b c d ⊚ s.mat t a' b' c' d' =
      s.mat u (a ⊚ a' + b ⊚ c') (a ⊚ b' + b ⊚ d')
              (c ⊚ a' + d ⊚ c') (c ⊚ b' + d ⊚ d') := by
  refine Arr.ext (by wt) (by wt) fun z => ?_
  rwₒ [comp_apply, mat_apply s t, mat_zip h, mat_apply, add_apply, add_apply, add_apply, add_apply]
  simp only [comp_apply, map_add]
  exact congrArg₂ _ (add_add_add_comm ..) (add_add_add_comm ..)

theorem mat_add (h : s.Fits t a b c d) (h' : s.Fits t a' b' c' d') :
    s.mat t a b c d + s.mat t a' b' c' d' =
      s.mat t (a+a') (b+b') (c+c') (d+d') := by
  refine Arr.ext (by wt) (by wt) fun z => ?_
  rwₒ [add_apply, mat_apply, mat_apply, ← zip_add, mat_apply,
    add_apply, add_apply, add_apply, add_apply]
  exact congrArg₂ _ (add_add_add_comm ..) (add_add_add_comm ..)

theorem neg_mat (s t : C.Fork) (a b c d : C.Arr) :
    -(s.mat t a b c d) = s.mat t (-a) (-b) (-c) (-d) := by
  refine Arr.ext (by wt) (by wt) fun z => ?_
  rw [neg_apply, mat_apply, mat_apply, ← zip_neg, neg_add, neg_add]
  simp only [neg_apply]

theorem mat_sub (h : s.Fits t a b c d) (h' : s.Fits t a' b' c' d') :
    s.mat t a b c d - s.mat t a' b' c' d' =
      s.mat t (a-a') (b-b') (c-c') (d-d') := by
  change s.mat t a b c d + -_ = _
  rwₒ [neg_mat, mat_add h]
  rfl

theorem mat_zero (s t : C.Fork) :
    s.mat t (s.left.zero t.left) (s.right.zero t.left)
      (s.left.zero t.right) (s.right.zero t.right) = s.total.zero t.total := by
  refine Arr.ext (by wt) (by wt) ?_
  simp [mat_apply]

def diag (s t : C.Fork) (a d : C.Arr) : C.Arr :=
  s.mat t a (s.right.zero t.left) (s.left.zero t.right) d

section
variable (s t : C.Fork) (a d : C.Arr)

@[simp, wt] theorem src_diag : (s.diag t a d).src = s.total := src_mat ..
@[simp, wt] theorem tgt_diag : (s.diag t a d).tgt = t.total := tgt_mat ..

theorem diag_apply (z : C.El) :
    s.diag t a d z = t.zip (a (s.p0 z)) (d (s.p1 z)) := by simp [diag, mat_apply]

end

@[simp] theorem diag_id (s : C.Fork) :
    s.diag s s.left.id s.right.id = s.total.id := by
  refine Arr.ext (by wt) (by wt) fun z => ?_
  rwₒ [diag_apply, id_apply, id_apply, zip_p]

section
variable (ha : a :ₒ s.left ⟶ t.left) (hd : d :ₒ s.right ⟶ t.right)
include ha hd

theorem diag_zip (x y : C.El) :
    s.diag t a d (s.zip x y) = t.zip (a x) (d y) := by
  rwₒ [diag_apply, p0_zip, p1_zip, apply_id, apply_id]

theorem diag_i0 : s.diag t a d ⊚ s.i0 = t.i0 ⊚ a := by
  refine Arr.ext (by wt) (by wt) fun x => ?_
  rw [comp_apply, ← zip_zero_right, diag_zip ha hd, map_zero, zip_zero_right, comp_apply]

set_option linter.unusedSectionVars false in
theorem p0_diag : t.p0 ⊚ s.diag t a d = a ⊚ s.p0 := by
  refine Arr.ext (by wt) (by wt) fun x => ?_
  rwₒ [comp_apply, diag_apply, p0_zip, id_apply, comp_apply]

theorem diag_i1 : s.diag t a d ⊚ s.i1 = t.i1 ⊚ d := by
  refine Arr.ext (by wt) (by wt) fun x => ?_
  rw [comp_apply, ← zip_zero_left, diag_zip ha hd, map_zero, zip_zero_left, comp_apply]

set_option linter.unusedSectionVars false in
theorem p1_diag : t.p1 ⊚ s.diag t a d = d ⊚ s.p1 := by
  refine Arr.ext (by wt) (by wt) fun x => ?_
  rwₒ [comp_apply, diag_apply, p1_zip, id_apply, comp_apply]

theorem diag_comp (r : C.Fork) (a' d' : C.Arr) :
    s.diag t a d ⊚ r.diag s a' d' = r.diag t (a ⊚ a') (d ⊚ d') := by
  refine Arr.ext (by wt) (by wt) fun x => ?_
  rw [comp_apply, diag_apply r, diag_zip ha hd, diag_apply, comp_apply, comp_apply]

theorem diag_mat (r : C.Fork) (a' b' c' d' : C.Arr) :
    s.diag t a d ⊚ r.mat s a' b' c' d' =
      r.mat t (a ⊚ a') (a ⊚ b') (d ⊚ c') (d ⊚ d') := by
  refine Arr.ext (by wt) (by wt) fun x => ?_
  rw [comp_apply, mat_apply, diag_zip ha hd, mat_apply]
  simp only [map_add, comp_apply]

theorem mat_diag (u : C.Fork) (a' b' c' d' : C.Arr) :
    t.mat u a' b' c' d' ⊚ s.diag t a d =
      s.mat u (a' ⊚ a) (b' ⊚ d) (c' ⊚ a) (d' ⊚ d) := by
  refine Arr.ext (by wt) (by wt) fun x => ?_
  rw [comp_apply, mat_apply, ← comp_apply t.p0, ← comp_apply t.p1,
    p0_diag ha hd, p1_diag ha hd, mat_apply]
  simp only [comp_apply]

theorem map_diag_box (U V : C.Cut) :
    (s.diag t a d).map (s.box U V) = t.box (a.map U) (d.map V) := by
  rw [box_eq, map_sup, ← map_comp, ← map_comp, diag_i0 ha hd, diag_i1 ha hd,
    map_comp, map_comp, box_eq]

theorem comap_diag_box (U V : C.Cut) :
    (s.diag t a d).comap (t.box U V) = s.box (a.comap U) (d.comap V) := by
  rwₒ [box, comap_inf, ← comap_comp, ← comap_comp, p0_diag ha hd, p1_diag ha hd,
    comap_comp, comap_comp, box]

theorem im_diag : (s.diag t a d).im = t.box a.im d.im := by
  rwₒ [im, src_diag, ← box_full, map_diag_box ha hd, map_full, map_full]

theorem ker_diag : (s.diag t a d).ker = s.box a.ker d.ker := by
  rw [ker, ← t.box_bot, comap_diag_box ha hd, comap_bot, comap_bot]

theorem mono_diag (ma : a.Mono) (md : d.Mono) : (s.diag t a d).Mono := by
  rw [Mono, ker_diag ha hd, ma.ker, md.ker, box_bot]

theorem epi_diag (ea : a.Epi) (ed : d.Epi) : (s.diag t a d).Epi := by
  rw [Epi, im_diag ha hd, ea.im, ed.im, ha.tgt, hd.tgt, box_full, tgt_diag]

theorem iso_diag (ia : a.Iso) (id : d.Iso) : (s.diag t a d).Iso :=
  ⟨mono_diag ha hd ia.mono id.mono, epi_diag ha hd ia.epi id.epi⟩

end

theorem mat_eta (hf : f :ₒ s.total ⟶ t.total) :
    s.mat t (t.p0 ⊚ f ⊚ s.i0) (t.p0 ⊚ f ⊚ s.i1)
      (t.p1 ⊚ f ⊚ s.i0) (t.p1 ⊚ f ⊚ s.i1) = f := by
  refine Arr.ext (by wt) (by wt) fun z => ?_
  simp only [mat_apply, comp_apply]
  rwₒ [← map_add, ← map_add t.p1.run, ← map_add, ← zip, zip_p, zip_p, apply_id, id_apply]

theorem entry00 (h : s.Fits t a b c d) :
    t.p0 ⊚ s.mat t a b c d ⊚ s.i0 = a := by
  refine Arr.ext (by wt) (by wt) fun x => ?_
  rwₒ [comp_apply, comp_apply, ← zip_zero_right, mat_zip h, p0_zip,
    map_zero, add_zero, id_apply]

theorem entry01 (h : s.Fits t a b c d) :
    t.p0 ⊚ s.mat t a b c d ⊚ s.i1 = b := by
  refine Arr.ext (by wt) (by wt) fun x => ?_
  rwₒ [comp_apply, comp_apply, ← zip_zero_left, mat_zip h, p0_zip,
    map_zero, zero_add, id_apply]

theorem entry10 (h : s.Fits t a b c d) :
    t.p1 ⊚ s.mat t a b c d ⊚ s.i0 = c := by
  refine Arr.ext (by wt) (by wt) fun x => ?_
  rwₒ [comp_apply, comp_apply, ← zip_zero_right, mat_zip h, p1_zip,
    map_zero, add_zero, id_apply]

theorem entry11 (h : s.Fits t a b c d) :
    t.p1 ⊚ s.mat t a b c d ⊚ s.i1 = d := by
  refine Arr.ext (by wt) (by wt) fun x => ?_
  rwₒ [comp_apply, comp_apply, ← zip_zero_left, mat_zip h, p1_zip,
    map_zero, zero_add, id_apply]

theorem eq_mat_iff (hf : f :ₒ s.total ⟶ t.total) (h : s.Fits t a b c d) :
    f = s.mat t a b c d ↔
      t.p0 ⊚ f ⊚ s.i0 = a ∧ t.p0 ⊚ f ⊚ s.i1 = b ∧
      t.p1 ⊚ f ⊚ s.i0 = c ∧ t.p1 ⊚ f ⊚ s.i1 = d := by
  constructor
  · rintro rfl; exact ⟨entry00 h, entry01 h, entry10 h, entry11 h⟩
  · rintro ⟨rfl, rfl, rfl, rfl⟩; exact (mat_eta hf).symm

theorem mat_inj (h : s.Fits t a b c d) (h' : s.Fits t a' b' c' d') :
    s.mat t a b c d = s.mat t a' b' c' d' ↔ a = a' ∧ b = b' ∧ c = c' ∧ d = d' := by
  rwₒ [eq_mat_iff _ h', entry00 h, entry01 h, entry10 h, entry11 h]

end Fork
end OAI.NumberTheory.BSD.RADCOM.Sheet
