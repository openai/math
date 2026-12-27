module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Macro.Obj.Laws

public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.Filter Filter

namespace BSD.Ad.Macro.Obj

variable {I : Type} {e : Macro I}
variable {X Y Z : I → Type}
variable [∀ i, AddCommGroup (X i)] [∀ i, Finite (X i)]
variable [∀ i, AddCommGroup (Y i)] [∀ i, Finite (Y i)]
variable [∀ i, AddCommGroup (Z i)] [∀ i, Finite (Z i)]

variable {x x' : e.Obj X} {y y' : e.Obj Y} {z : e.Obj Z}
variable {f f' : Wire X Y} {g : Wire Y Z}

lemma Arrow.comp (hg : y.Arrow g z) (hf : x.Arrow f y) : x.Arrow (g.comp f) z := by
  unfold Arrow at *
  apply le_antisymm _ (defect_nonneg ..)
  exact (defect_comp ..).trans_eq (by rw [hf, hg, add_zero])

lemma Arrow.congr (hf : x.Arrow f y) (h : e.Same f f') : x.Arrow f' y :=
  (defect_congr x y h).symm.trans hf

lemma Arrow.change (hf : x.Arrow f y) (h : ∀ i v, f i v = f' i v) : x.Arrow f' y :=
  hf.congr (.ext h)

@[simp] lemma arrow_id : x.Arrow (Wire.id X) x' ↔ x' ≤ x := Iff.rfl

lemma arrow_of_le (h : x' ≤ x) : x.Arrow (Wire.id X) x' := h

instance : PartialOrder (e.Obj X) where
  le_refl := id_arrow
  le_trans _ _ _ h k := (arrow_of_le h).comp (arrow_of_le k)
  le_antisymm _ _ := antisymm

lemma D_nonneg (x x' : e.Obj X) : 0 ≤ x.D x' := defect_nonneg ..

@[simp] lemma D_eq_zero : x.D x' = 0 ↔ x ≤ x' := Iff.rfl

@[simp] lemma D_self (x : e.Obj X) : x.D x = 0 := D_eq_zero.mpr le_rfl

lemma D_triangle (x y z : e.Obj X) : x.D z ≤ x.D y + y.D z := by
  rw [add_comm]
  exact defect_comp _ _ _ (Wire.id _) (Wire.id _)

lemma D_of_ge (h : x' ≤ x) : x.D x' = x.len - x'.len := by
  rw [← D_sub, D_eq_zero.mpr h, sub_zero]

lemma len_mono (h : x ≤ x') : x.len ≤ x'.len := by
  rw [← sub_nonneg, ← D_of_ge h]
  exact D_nonneg ..

lemma eq_of_len (h : x ≤ x') (k : x'.len ≤ x.len) : x = x' := by
  apply le_antisymm h
  rw [← D_eq_zero, D_of_ge h, sub_eq_zero, le_antisymm (len_mono h) k]

lemma Arrow.mono (hf : x.Arrow f y) (h : x ≤ x') (k : y' ≤ y) :
    x'.Arrow f y' :=
  (arrow_of_le k).comp (hf.comp (arrow_of_le h))

@[simp] lemma arrow_zero (x : e.Obj X) (y : e.Obj Y) : x.Arrow 0 y := defect_zero ..

lemma Arrow.pair {g : Wire X Z} (hf : x.Arrow f y) (hg : x.Arrow g z) :
    x.Arrow (f.pair g) (y.tensor z) := by
  unfold Arrow at *
  apply le_antisymm _ (defect_nonneg ..)
  exact (defect_pair ..).trans_eq (by rw [hf, hg, add_zero])

@[simp] lemma arrow_inl (x : e.Obj X) (y : e.Obj Y) : x.Arrow Wire.inl (x.tensor y) :=
  (id_arrow x).pair (arrow_zero x y)

@[simp] lemma arrow_inr (x : e.Obj X) (y : e.Obj Y) : y.Arrow Wire.inr (x.tensor y) :=
  (arrow_zero y x).pair (id_arrow y)

lemma from_tensor {g : Wire (Pair X Y) Z} :
    (x.tensor y).Arrow g z ↔ x.Arrow (g.comp Wire.inl) z ∧ y.Arrow (g.comp Wire.inr) z := by
  refine ⟨fun h => ⟨h.comp (arrow_inl ..), h.comp (arrow_inr ..)⟩, ?_⟩
  unfold Arrow
  rintro ⟨h,k⟩
  apply le_antisymm _ (defect_nonneg ..)
  exact (defect_tensor ..).trans_eq (by rw [h,k,add_zero])

@[simp] lemma arrow_fst (x : e.Obj X) (y : e.Obj Y) : (x.tensor y).Arrow Wire.fst x :=
  from_tensor.mpr ⟨id_arrow x, arrow_zero y x⟩

@[simp] lemma arrow_snd (x : e.Obj X) (y : e.Obj Y) : (x.tensor y).Arrow Wire.snd y :=
  from_tensor.mpr ⟨arrow_zero x y, id_arrow y⟩

lemma to_tensor {g : Wire X (Pair Y Z)} :
    x.Arrow g (y.tensor z) ↔ x.Arrow (Wire.fst.comp g) y ∧ x.Arrow (Wire.snd.comp g) z :=
  ⟨fun h => ⟨(arrow_fst ..).comp h, (arrow_snd ..).comp h⟩, fun h => h.1.pair h.2⟩

lemma defect_neg (x : e.Obj X) (y : e.Obj Y) (f : Wire X Y) :
    x.defect (-f) y = x.defect f y := by
  have bound (g : Wire X Y) : x.defect (-g) y ≤ x.defect g y :=
    (x.defect_comp y y g (-Wire.id Y)).trans_eq (add_eq_left.mpr (neg_arrow y))
  exact le_antisymm (bound _) (by simpa using bound (-f))

@[simp] lemma arrow_neg : x.Arrow (-f) y ↔ x.Arrow f y := by
  unfold Arrow; rw [defect_neg]

lemma Arrow.neg (hf : x.Arrow f y) : x.Arrow (-f) y := arrow_neg.mpr hf

lemma Arrow.add (hf : x.Arrow f y) (hf' : x.Arrow f' y) : x.Arrow (f + f') y := by
  have h : (y.tensor y).Arrow (Wire.fst + Wire.snd) y := by
    apply from_tensor.mpr
    constructor <;> apply (id_arrow y).change <;> simp
  exact h.comp (hf.pair hf')

lemma Arrow.sub (hf : x.Arrow f y) (hf' : x.Arrow f' y) : x.Arrow (f - f') y := by
  rw [sub_eq_add_neg]; exact hf.add hf'.neg

lemma Arrow.prod {V : I → Type} [∀ i, AddCommGroup (V i)] [∀ i, Finite (V i)]
    {v : e.Obj V} {g : Wire Z V} (hf : x.Arrow f y) (hg : z.Arrow g v) :
    (x.tensor z).Arrow (f.prod g) (y.tensor v) :=
  (hf.comp (arrow_fst ..)).pair (hg.comp (arrow_snd ..))

lemma tensor_mono (h : x ≤ x') (k : y ≤ y') : x.tensor y ≤ x'.tensor y' :=
  (arrow_of_le h).prod (arrow_of_le k)

@[simp] lemma tensor_le_tensor : x.tensor y ≤ x'.tensor y' ↔ x ≤ x' ∧ y ≤ y' :=
  ⟨fun h =>
    ⟨(arrow_fst ..).comp ((arrow_of_le h).comp (arrow_inl ..)),
     (arrow_snd ..).comp ((arrow_of_le h).comp (arrow_inr ..))⟩,
   fun h => tensor_mono h.1 h.2⟩

@[simp] lemma tensor_inj : x.tensor y = x'.tensor y' ↔ x = x' ∧ y = y' := by
  rw [le_antisymm_iff, tensor_le_tensor, tensor_le_tensor,
    and_and_and_comm, ← le_antisymm_iff, ← le_antisymm_iff]

variable {a b s t : ℝ}

lemma anchor_mono (h : a ≤ b) : e.anchor X a ≤ e.anchor X b :=
  anchor_arrow e (Wire.id X) h

lemma anchor_caps (h : a ≤ t) (k : t ≤ b) : (e.anchor X t).Caps a b :=
  ⟨h.trans k, anchor_mono h, anchor_mono k⟩

lemma Caps.mono (hx : x.Caps a b) (h : s ≤ a) (k : b ≤ t) : x.Caps s t :=
  ⟨(h.trans hx.le).trans k, (anchor_mono h).trans hx.lo, hx.hi.trans (anchor_mono k)⟩

lemma anchor_pair (t : ℝ) :
    e.anchor (Pair X Y) t = (e.anchor X t).tensor (e.anchor Y t) :=
  le_antisymm
    (arrow_id.mp <| from_tensor.mpr ⟨anchor_arrow e _ le_rfl, anchor_arrow e _ le_rfl⟩)
    (arrow_id.mp <| to_tensor.mpr ⟨anchor_arrow e _ le_rfl, anchor_arrow e _ le_rfl⟩)

lemma Caps.tensor (hx : x.Caps a b) (hy : y.Caps a b) : (x.tensor y).Caps a b where
  le := hx.le
  lo := by rw [anchor_pair]; exact tensor_mono hx.lo hy.lo
  hi := by rw [anchor_pair]; exact tensor_mono hx.hi hy.hi

lemma Caps.len_lower (hx : x.Caps a b) : a • e.span X ≤ x.len := by
  rw [← len_anchor]; exact len_mono hx.lo

lemma Caps.len_upper (hx : x.Caps a b) : x.len ≤ b • e.span X := by
  rw [← len_anchor]; exact len_mono hx.hi

lemma len_small (x : e.Obj X) (h : (e.span X).Small) : x.len.Small := by
  obtain ⟨_,_,hx⟩ := x.exists_caps
  exact (h.smul _).between (h.smul _) hx.len_lower hx.len_upper

lemma D_shift (x x' : e.Obj X) (t : ℝ) :
    (x.shift t).D (x'.shift t) = x.D x' := defect_shift ..

@[simp] lemma arrow_shift : (x.shift t).Arrow f (y.shift t) ↔ x.Arrow f y := by
  unfold Arrow; rw [defect_shift]

lemma Arrow.shift (h : x.Arrow f y) (t : ℝ) : (x.shift t).Arrow f (y.shift t) :=
  arrow_shift.mpr h

@[simp] lemma shift_le_shift : x.shift t ≤ x'.shift t ↔ x ≤ x' :=
  arrow_shift

lemma Caps.shift (hx : x.Caps a b) (t : ℝ) : (x.shift t).Caps (a+t) (b+t) where
  le := add_le_add_left hx.le _
  lo := by rw [← anchor_shift]; exact shift_le_shift.mpr hx.lo
  hi := by rw [← anchor_shift]; exact shift_le_shift.mpr hx.hi

lemma D_chord (x x' : e.Obj X) (h : a ≤ t) (k : t ≤ b) :
    (b-a) • x.D (x'.shift t) ≤
      (b-t) • x.D (x'.shift a) + (t-a) • x.D (x'.shift b) := by
  rcases (h.trans k).eq_or_lt with rfl|hab
  · obtain rfl := h.antisymm k; simp
  let c := (t-a)/(b-a)
  have pos := sub_pos.mpr hab
  have hc : c ∈ Set.Icc (0:ℝ) 1 :=
    ⟨div_nonneg (sub_nonneg.mpr h) pos.le, (div_le_one pos).mpr (by linarith)⟩
  have r : c * (b-a) = t-a := div_mul_cancel₀ _ pos.ne'
  have cv := smul_le_smul_of_nonneg_left (D_convex x x' a b hc) pos.le
  rwa [show (1-c)*a+c*b = t by linarith, smul_add, smul_smul, smul_smul,
    show (b-a)*(1-c) = b-t by linarith, mul_comm _ c, r] at cv

lemma le_shift (x : e.Obj X) (h : 0 ≤ t) : x ≤ x.shift t := by
  obtain ⟨a,b,hx⟩ := x.exists_caps
  let u := t + (b-a) + 1
  have tu : t < u := by unfold u; linarith [hx.le]
  have hi : x ≤ x.shift u :=
    (hx.hi.trans (anchor_mono (by show b ≤ a+u; unfold u; linarith))).trans (hx.shift u).lo
  have cv := D_chord x x h tu.le
  rw [shift_zero, D_self, D_eq_zero.mpr hi, smul_zero, smul_zero, add_zero] at cv
  by_contra hh
  have ht := lt_of_le_of_ne (D_nonneg x (x.shift t)) (Ne.symm hh)
  exact cv.not_gt (smul_pos (by linarith) ht)

lemma shift_mono (h : x ≤ x') (k : s ≤ t) : x.shift s ≤ x'.shift t := by
  have H := (x'.shift s).le_shift (sub_nonneg.mpr k)
  rw [shift_shift, add_sub_cancel] at H
  exact (shift_le_shift.mpr h).trans H

lemma tensor_shift (x : e.Obj X) (y : e.Obj Y) (t : ℝ) :
    (x.tensor y).shift t = (x.shift t).tensor (y.shift t) :=
  le_antisymm
    (arrow_id.mp <| from_tensor.mpr ⟨(arrow_inl x y).shift t, (arrow_inr x y).shift t⟩)
    (arrow_id.mp <| to_tensor.mpr ⟨(arrow_fst x y).shift t, (arrow_snd x y).shift t⟩)

/-! ## Flag universal properties -/

lemma from_out (hf : e.Surj f) :
    (x.out f).Arrow g z ↔ x.Arrow (g.comp f) z := by
  unfold Arrow; rw [defect_out x z hf]

lemma to_ins (hg : e.Inj g) : x.Arrow f (z.ins g) ↔ x.Arrow (g.comp f) z := by
  unfold Arrow; rw [defect_ins x z hg]

lemma le_out (hf : e.Surj f) : y ≤ x.out f ↔ x.Arrow f y :=
  from_out (g := Wire.id Y) hf

lemma ins_le (hf : e.Inj f) : y.ins f ≤ x ↔ x.Arrow f y :=
  to_ins (f := Wire.id X) hf

lemma arrow_out (x : e.Obj X) (hf : e.Surj f) : x.Arrow f (x.out f) :=
  (le_out hf).mp le_rfl

lemma arrow_ins (y : e.Obj Y) (hf : e.Inj f) : (y.ins f).Arrow f y :=
  (ins_le hf).mp le_rfl

lemma out_mono (hf : e.Surj f) (h : x ≤ x') : x.out f ≤ x'.out f :=
  (le_out hf).mpr ((x.arrow_out hf).mono h le_rfl)

lemma ins_mono (hf : e.Inj f) (h : y ≤ y') : y.ins f ≤ y'.ins f :=
  (ins_le hf).mpr ((y'.arrow_ins hf).mono le_rfl h)

lemma out_comp (x : e.Obj X) (hf : e.Surj f) (hg : e.Surj g) :
    x.out (g.comp f) = (x.out f).out g :=
  eq_of_forall_le_iff fun z => by rw [le_out (hg.comp hf), le_out hg, from_out hf]

lemma ins_comp (z : e.Obj Z) (hf : e.Inj f) (hg : e.Inj g) :
    z.ins (g.comp f) = (z.ins g).ins f :=
  eq_of_forall_ge_iff fun x => by rw [ins_le (hg.comp hf), ins_le hf, to_ins hg]

@[simp] lemma out_id (x : e.Obj X) : x.out (Wire.id X) = x :=
  eq_of_forall_le_iff fun _ => le_out e.surj_id

@[simp] lemma ins_id (x : e.Obj X) : x.ins (Wire.id X) = x :=
  eq_of_forall_ge_iff fun _ => ins_le e.inj_id

lemma out_congr (x : e.Obj X) (hf : e.Surj f) (h : e.Same f f') :
    x.out f = x.out f' := by
  have hf' : e.Surj f' := by
    filter_upwards [hf,h] with i hi hi'
    rwa [← hi']
  exact eq_of_forall_le_iff fun _ => by rw [le_out hf, le_out hf', Arrow, Arrow, defect_congr _ _ h]

lemma ins_congr (y : e.Obj Y) (hf : e.Inj f) (h : e.Same f f') :
    y.ins f = y.ins f' := by
  have hf' : e.Inj f' := by
    filter_upwards [hf,h] with i hi hi'
    rwa [← hi']
  exact eq_of_forall_ge_iff fun _ => by rw [ins_le hf, ins_le hf', Arrow, Arrow, defect_congr _ _ h]

lemma shift_surjective (t : ℝ) : Function.Surjective (fun x : e.Obj X => x.shift t) :=
  fun x => ⟨x.shift (-t), by simp [shift_shift]⟩

lemma out_shift (x : e.Obj X) (hf : e.Surj f) (t : ℝ) :
    (x.shift t).out f = (x.out f).shift t := by
  apply eq_of_forall_le_iff
  intro y
  obtain ⟨_,rfl⟩ := shift_surjective t y
  rw [le_out hf, shift_le_shift, le_out hf, arrow_shift]

lemma ins_shift (y : e.Obj Y) (hf : e.Inj f) (t : ℝ) :
    (y.shift t).ins f = (y.ins f).shift t := by
  apply eq_of_forall_ge_iff
  intro x
  obtain ⟨_,rfl⟩ := shift_surjective t x
  rw [ins_le hf, shift_le_shift, ins_le hf, arrow_shift]

lemma Caps.out (hx : x.Caps a b) (hf : e.Surj f) : (x.out f).Caps a b where
  le := hx.le
  lo := by rw [← anchor_out hf]; exact out_mono hf hx.lo
  hi := by rw [← anchor_out hf]; exact out_mono hf hx.hi

lemma Caps.ins (hy : y.Caps a b) (hf : e.Inj f) : (y.ins f).Caps a b where
  le := hy.le
  lo := by rw [← anchor_ins hf]; exact ins_mono hf hy.lo
  hi := by rw [← anchor_ins hf]; exact ins_mono hf hy.hi

lemma span_ses (h : e.SES f g) : e.span X + e.span Z = e.span Y := by
  simpa only [anchor_ins h.inj, anchor_out h.surj, len_anchor, one_smul]
    using (e.anchor Y 1).len_ses h

lemma d2_out_le (x x' : e.Obj X) (hf : e.Surj f) :
    (x.out f).d2 (x'.out f) ≤ x.d2 x' :=
  (le_add_of_nonneg_left (d2_nonneg ..)).trans (d2_ses _ _ hf.ses)

lemma d2_ins_le (y y' : e.Obj Y) (hf : e.Inj f) :
    (y.ins f).d2 (y'.ins f) ≤ y.d2 y' :=
  (le_add_of_nonneg_right (d2_nonneg ..)).trans (d2_ses _ _ hf.ses)

/-! ## Relabeling

Not a separate primitive; just use out along a weightwise (eventual) bijection.
This is an isomorphism and preserves everything. -/

lemma out_inv (x : e.Obj X) (hf : e.Bij f) : (x.out f).out f.inv = x := by
  rw [← out_comp x hf.surj hf.inv.surj,
    out_congr _ (hf.inv.surj.comp hf.surj) hf.inv_comp, out_id]

lemma out_inv' (y : e.Obj Y) (hf : e.Bij f) : (y.out f.inv).out f = y := by
  rw [← out_comp y hf.inv.surj hf.surj,
    out_congr _ (hf.surj.comp hf.inv.surj) hf.comp_inv, out_id]

lemma ins_eq_out (y : e.Obj Y) (hf : e.Bij f) : y.ins f = y.out f.inv := by
  apply eq_of_forall_ge_iff
  intro x
  rw [ins_le hf.inj, ← le_out hf.surj]
  exact ⟨fun h => (out_mono hf.inv.surj h).trans_eq (x.out_inv hf),
    fun h => (out_inv' y hf).symm.trans_le (out_mono hf.surj h)⟩

lemma len_eq_zero_of_span (x : e.Obj X) (h : e.span X = 0) : x.len = 0 := by
  obtain ⟨_,_,hx⟩ := x.exists_caps
  exact le_antisymm (by simpa [h] using hx.len_upper) (by simpa [h] using hx.len_lower)

lemma len_out_bij (x : e.Obj X) (hf : e.Bij f) : (x.out f).len = x.len := by
  have h := span_ses hf.surj.ses
  rw [hf.span_eq, add_eq_right] at h
  simpa only [len_eq_zero_of_span _ h, zero_add] using x.len_ses hf.surj.ses

lemma d2_out_bij (x x' : e.Obj X) (hf : e.Bij f) :
    (x.out f).d2 (x'.out f) = x.d2 x' :=
  le_antisymm (d2_out_le _ _ hf.surj)
    (by simpa only [out_inv _ hf] using d2_out_le (x.out f) (x'.out f) hf.inv.surj)

lemma Arrow.iso (hf : e.Bij f) (h : x.Arrow f y) (k : x.len ≤ y.len) :
    y = x.out f :=
  eq_of_len ((le_out hf.surj).mpr h) (by rw [len_out_bij _ hf]; exact k)

end BSD.Ad.Macro.Obj

end OAI.NumberTheory.BirchSwinnertonDyer
