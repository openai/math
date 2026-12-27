module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Macro.Obj.Lattice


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

/-- Soft properties: monotone contraction. -/
structure Focus (F : e.Obj X → e.Obj Y) : Prop where
  mono : Monotone F
  anchor : ∀ t, F (e.anchor X t) = e.anchor Y t
  shift : ∀ x t, F (x.shift t) = (F x).shift t
  len_le {x y} : x ≤ y → (F y).len - (F x).len ≤ y.len - x.len
  d2_le : ∀ x y, (F x).d2 (F y) ≤ x.d2 y

/-- No length lost in passage through F, on this interval. -/
structure Sharp (F : e.Obj X → e.Obj Y) (l r : e.Obj X) : Prop where
  le : l ≤ r
  len : (F r).len - (F l).len = r.len - l.len

/-- A residue-like lens: isometric on sharp intervals. -/
structure Lens (F : e.Obj X → e.Obj Y) : Prop extends Focus F where
  Dsharp {l r x y} {t : ℝ} : Sharp F l r → x ∈ Set.Icc l r → y ∈ Set.Icc l r → 0 ≤ t →
    (F x).D ((F y).shift t) = x.D (y.shift t)
  square {l r} : Sharp F l r → (F l).d2 (F r) = l.d2 r

variable {F : e.Obj X → e.Obj Y} {G : e.Obj Y → e.Obj Z}
variable {l r x y : e.Obj X} {s t : ℝ}

namespace Focus

variable (hF : Focus F)
include hF

lemma caps (hx : x.Caps s t) : (F x).Caps s t where
  le := hx.le
  lo := by rw [← hF.anchor]; exact hF.mono hx.lo
  hi := by rw [← hF.anchor]; exact hF.mono hx.hi

lemma D_le (x y : e.Obj X) : (F x).D (F y) ≤ x.D y := by
  refine (D_mono le_rfl (hF.mono (show x ⊓ y ≤ y from inf_le_right))).trans ?_
  rw [D_of_ge (hF.mono inf_le_left), D_len_inf]
  exact hF.len_le inf_le_left

lemma sub (h : Sharp F l r) (hx : l ≤ x) (hxy : x ≤ y) (hy : y ≤ r) : Sharp F x y where
  le := hxy
  len := by dlinarith [hF.len_le hx, hF.len_le hxy, hF.len_le hy, h.len]

lemma length (h : Sharp F l r) (hx : x ∈ Set.Icc l r) (hy : y ∈ Set.Icc l r) :
    (F x).len - (F y).len = x.len - y.len := by
  dlinarith [(hF.sub h le_rfl hx.1 hx.2).len, (hF.sub h le_rfl hy.1 hy.2).len]

lemma span_le : e.span Y ≤ e.span X := by
  simpa [hF.anchor, len_anchor] using
    hF.len_le (anchor_mono (show (0:ℝ) ≤ 1 from zero_le_one))

lemma mem (hx : x ∈ Set.Icc l r) : F x ∈ Set.Icc (F l) (F r) :=
  ⟨hF.mono hx.1, hF.mono hx.2⟩

lemma then_focus (hG : Focus G) : Focus (G ∘ F) where
  mono := hG.mono.comp hF.mono
  anchor := by simp [hF.anchor, hG.anchor]
  shift := by simp [hF.shift, hG.shift]
  len_le h := (hG.len_le (hF.mono h)).trans (hF.len_le h)
  d2_le x y := (hG.d2_le ..).trans (hF.d2_le x y)

lemma sharp_comp (hG : Focus G) :
    Sharp (G ∘ F) l r ↔ Sharp F l r ∧ Sharp G (F l) (F r) := by
  constructor
  · intro h
    have a := hG.len_le (hF.mono h.le)
    have b := hF.len_le h.le
    exact ⟨⟨h.le,b.antisymm (h.len.symm.trans_le a)⟩,
      ⟨hF.mono h.le,a.antisymm (b.trans_eq h.len.symm)⟩⟩
  · rintro ⟨h,k⟩
    exact ⟨h.le,k.len.trans h.len⟩

end Focus

lemma Lens.comp (hG : Lens G) (hF : Lens F) : Lens (G ∘ F) where
  toFocus := hF.then_focus hG.toFocus
  Dsharp h hx hy ht := by
    obtain ⟨hh,hk⟩ := (hF.sharp_comp hG.toFocus).mp h
    exact (hG.Dsharp hk (hF.mem hx) (hF.mem hy) ht).trans (hF.Dsharp hh hx hy ht)
  square h := by
    obtain ⟨hh,hk⟩ := (hF.sharp_comp hG.toFocus).mp h
    exact (hG.square hk).trans (hF.square hh)

namespace Lens

lemma identity : Lens (fun x : e.Obj X => x) where
  mono := monotone_id
  anchor _ := rfl
  shift _ _ := rfl
  len_le _ := le_rfl
  d2_le _ _ := le_rfl
  Dsharp _ _ _ _ := rfl
  square _ := rfl

variable (hF : Lens F) (h : Sharp F l r) (hx : x ∈ Set.Icc l r) (hy : y ∈ Set.Icc l r)
include hF h hx hy

lemma D_eq : (F x).D (F y) = x.D y := by
  simpa using hF.Dsharp h hx hy (le_refl 0)

lemma inf : F (x ⊓ y) = F x ⊓ F y := by
  apply eq_of_len (le_inf (hF.mono inf_le_left) (hF.mono inf_le_right))
  have hm : x ⊓ y ∈ Set.Icc l r := ⟨le_inf hx.1 hy.1, inf_le_left.trans hx.2⟩
  dlinarith [hF.length h hx hm, hF.D_eq h hx hy, D_len_inf x y, D_len_inf (F x) (F y)]

lemma sup : F (x ⊔ y) = F x ⊔ F y := by
  symm
  apply eq_of_len (sup_le (hF.mono le_sup_left) (hF.mono le_sup_right))
  have hm : x ⊔ y ∈ Set.Icc l r := ⟨hx.1.trans le_sup_left, sup_le hx.2 hy.2⟩
  dlinarith [hF.length h hy hm, hF.D_eq h hx hy, D_len_sup x y, D_len_sup (F x) (F y)]

lemma d2_eq : (F x).d2 (F y) = x.d2 y := by
  rw [← d2_diamond, ← hF.inf h hx hy, ← hF.sup h hx hy, ← d2_diamond x]
  exact hF.square (hF.sub h (le_inf hx.1 hy.1) (inf_le_left.trans le_sup_left)
    (sup_le hx.2 hy.2))

end Lens

/-- Shifted Dsharp for inf-preserving maps. -/
lemma Focus.Dsharp_inf (hF : Focus F) (hf : ∀ x y, F (x ⊓ y) = F x ⊓ F y)
    (h : Sharp F l r) (hx : x ∈ Set.Icc l r) (hy : y ∈ Set.Icc l r) (ht : 0 ≤ t) :
    (F x).D ((F y).shift t) = x.D (y.shift t) := by
  rw [← hF.shift, D_len_inf, ← hf, D_len_inf]
  exact hF.length h hx ⟨le_inf hx.1 (hy.1.trans (y.le_shift ht)), inf_le_left.trans hx.2⟩

lemma D_neg_shift (x y : e.Obj X) (t : ℝ) :
    (x.shift (-t)).D y = x.D (y.shift t) := by
  rw [← D_shift _ _ t]
  simp [shift_shift]

lemma neg_shift_le (x : e.Obj X) (ht : 0 ≤ t) : x.shift (-t) ≤ x := by
  simpa using shift_mono (le_refl x) (neg_nonpos.mpr ht)

lemma Focus.Dsharp_sup (hF : Focus F) (hf : ∀ x y, F (x ⊔ y) = F x ⊔ F y)
    (h : Sharp F l r) (hx : x ∈ Set.Icc l r) (hy : y ∈ Set.Icc l r) (ht : 0 ≤ t) :
    (F x).D ((F y).shift t) = x.D (y.shift t) := by
  rw [← D_neg_shift, ← hF.shift, D_len_sup, ← hf, ← D_neg_shift x, D_len_sup]
  exact hF.length h ⟨hy.1.trans le_sup_right, sup_le ((x.neg_shift_le ht).trans hx.2) hy.2⟩ hy

variable {f : Wire X Y}

lemma out_focus (hf : e.Surj f) : Focus (fun x : e.Obj X => x.out f) where
  mono := fun _ _ => out_mono hf
  anchor := anchor_out hf
  shift x := out_shift x hf
  d2_le x y := d2_out_le x y hf
  len_le {x y} h := by
    dlinarith [len_ses x hf.ses, len_ses y hf.ses, len_mono (ins_mono hf.ses.inj h)]

lemma ins_focus (hf : e.Inj f) : Focus (fun y : e.Obj Y => y.ins f) where
  mono := fun _ _ => ins_mono hf
  anchor := anchor_ins hf
  shift y := ins_shift y hf
  d2_le u v := d2_ins_le u v hf
  len_le {u v} h := by
    dlinarith [len_ses u hf.ses, len_ses v hf.ses, len_mono (out_mono hf.ses.surj h)]

/-! ## Shear diamonds

The key observation for global (no locality) interval preservation. If a lens
preserves the length increment between the endpoints, it preserves lattice
operations and squared distances throughout the interval. We use a shear
composed with reflection, for involutivity. -/

variable {u v : e.Obj Y}

omit [∀ i, Finite (X i)] [∀ i, Finite (Y i)] in
@[expose] def reflection (f : Wire X Y) : Wire (Pair X Y) (Pair X Y) :=
  Wire.fst.pair (f.comp Wire.fst - Wire.snd)

omit [∀ i, Finite (X i)] [∀ i, Finite (Y i)] in
@[simp] lemma reflection_apply (i) (a) :
    reflection f i a = (a.1, f i a.1 - a.2) := rfl

omit [∀ i, Finite (X i)] [∀ i, Finite (Y i)] in
lemma bij_reflection (e : Macro I) (f : Wire X Y) : e.Bij (reflection f) :=
  Eventually.of_forall fun i =>
    Function.Involutive.bijective (f := reflection f i) (by simp [Function.Involutive])

@[expose] def reflect (f : Wire X Y) (p : e.Obj (Pair X Y)) := p.out (reflection f)

lemma reflect_mono (f : Wire X Y) : Monotone (reflect (e := e) f) :=
  fun _ _ => out_mono (bij_reflection e f).surj

lemma reflection_arrow (f : Wire X Y) (p : e.Obj (Pair X Y)) :
    p.Arrow (reflection f) (reflect f p) := arrow_out _ (bij_reflection e f).surj

lemma reflection_arrow' (f : Wire X Y) (p : e.Obj (Pair X Y)) :
    (reflect f p).Arrow (reflection f) p :=
  (from_out (bij_reflection e f).surj).mpr ((id_arrow p).change (by simp))

lemma Arrow.reflect_eq (h : x.Arrow f u) : reflect f (x.tensor u) = x.tensor u := by
  have a : (x.tensor u).Arrow (reflection f) (x.tensor u) :=
    (arrow_fst ..).pair ((h.comp (arrow_fst ..)).sub (arrow_snd ..))
  exact (a.iso (bij_reflection e f) le_rfl).symm

private lemma diamond (ha : x.Arrow f u) (hd : y.Arrow f v)
    (hx : x ≤ y) (hu : u ≤ v) (he : v.len - u.len = y.len - x.len)
    (hor :
      (x.tensor v ⊓ reflect f (x.tensor v) ≤ x.tensor u) ∨
      (y.tensor v ≤ x.tensor v ⊔ reflect f (x.tensor v))) :
    u.d2 v = x.d2 y := by
  let a := x.tensor u
  let b := x.tensor v
  let c := reflect f b
  let d := y.tensor v
  have h1 : a ≤ b ⊓ c :=
    le_inf (tensor_mono le_rfl hu)
      (ha.reflect_eq.symm.trans_le (reflect_mono f (tensor_mono le_rfl hu)))
  have h2 : b ⊔ c ≤ d :=
    sup_le (tensor_mono hx le_rfl)
      ((reflect_mono f (tensor_mono hx le_rfl)).trans_eq hd.reflect_eq)
  have add : (b ⊔ c).len + (b ⊓ c).len = d.len + a.len := by
    rw [valuation, show c.len = b.len from len_out_bij _ (bij_reflection e f)]
    simp only [a,b,d,len_tensor]
    dlinarith [he]
  obtain ⟨me,je⟩ : b ⊓ c = a ∧ b ⊔ c = d := by
    rcases hor with m|j
    · refine ⟨h1.antisymm' m, eq_of_len h2 ?_⟩
      rw [h1.antisymm' m, add_left_inj] at add
      exact add.ge
    · refine ⟨(eq_of_len h1 ?_).symm, h2.antisymm j⟩
      rw [h2.antisymm j, add_right_inj] at add
      exact add.le
  calc
    _ = a.d2 b := by simp [a,b,d2_tensor]
    _ = c.d2 d := by rw [← me, ← je, d2_opposite]
    _ = c.d2 (reflect f d) := congrArg _ hd.reflect_eq.symm
    _ = b.d2 d := d2_out_bij _ _ (bij_reflection e f)
    _ = _ := by simp [b,d,d2_tensor]

private lemma reflect_inf (hf : e.Surj f) (x : e.Obj X) (v : e.Obj Y) :
    x.tensor v ⊓ reflect f (x.tensor v) ≤ x.tensor (x.out f) := by
  let m := x.tensor v ⊓ reflect f (x.tensor v)
  have i : x.Arrow Wire.inl m := (arrow_inl x v).mono le_rfl inf_le_left
  have g : x.Arrow ((reflection f).comp Wire.inl) m :=
    ((reflection_arrow f _).comp (arrow_inl x v)).mono le_rfl inf_le_right
  have j : (x.out f).Arrow Wire.inr m :=
    (from_out hf).mpr ((g.sub i).change (by simp [Prod.mk_sub_mk]))
  exact arrow_id.mp (from_tensor.mpr ⟨i,j⟩)

private lemma reflect_sup (hf : e.Inj f) (x : e.Obj X) (v : e.Obj Y) :
    (v.ins f).tensor v ≤ x.tensor v ⊔ reflect f (x.tensor v) := by
  let p := x.tensor v ⊔ reflect f (x.tensor v)
  have j : p.Arrow Wire.snd v := (arrow_snd x v).mono le_sup_left le_rfl
  have g : p.Arrow (Wire.snd.comp (reflection f)) v :=
    ((arrow_snd x v).comp (reflection_arrow' f _)).mono le_sup_right le_rfl
  have i : p.Arrow Wire.fst (v.ins f) :=
    (to_ins hf).mpr ((g.add j).change (by simp))
  exact i.pair j

lemma out_lens (hf : e.Surj f) : Lens (fun x : e.Obj X => x.out f) where
  toFocus := out_focus hf
  Dsharp := (out_focus hf).Dsharp_inf (fun x y => out_inf x y hf)
  square h := diamond (arrow_out _ hf) (arrow_out _ hf) h.le
    (out_mono hf h.le) h.len (.inl (reflect_inf hf _ _))

lemma ins_lens (hf : e.Inj f) : Lens (fun u : e.Obj Y => u.ins f) where
  toFocus := ins_focus hf
  Dsharp := (ins_focus hf).Dsharp_sup (fun u v => ins_sup u v hf)
  square h := (diamond (arrow_ins _ hf) (arrow_ins _ hf)
    (ins_mono hf h.le) h.le h.len.symm (.inr (reflect_sup hf _ _))).symm

/-! ## Breaking an interval along a subgroup -/

variable {j : Wire Y X} {q : Wire X Z}

lemma sharp_out_iff (h : e.SES j q) (hxy : x ≤ y) :
    Sharp (·.out q) x y ↔ x.ins j = y.ins j := by
  constructor
  · intro h'
    apply eq_of_len (ins_mono h.inj hxy)
    dlinarith [x.len_ses h, y.len_ses h, h'.len]
  · intro hi
    exact ⟨hxy, by dlinarith [x.len_ses h, y.len_ses h, congrArg len hi]⟩

lemma sharp_ins_iff (h : e.SES j q) (hxy : x ≤ y) :
    Sharp (·.ins j) x y ↔ x.out q = y.out q := by
  constructor
  · intro h'
    apply eq_of_len (out_mono h.surj hxy)
    dlinarith [x.len_ses h, y.len_ses h, h'.len]
  · intro hi
    exact ⟨hxy, by dlinarith [x.len_ses h, y.len_ses h, congrArg len hi]⟩

omit [∀ i, Finite (X i)] [∀ i, Finite (Y i)] in
private def row (j : Wire Y X) : Wire (Pair X Y) X := Wire.fst + j.comp Wire.snd

omit [∀ i, Finite (X i)] [∀ i, Finite (Y i)] in
private lemma row_surj (e : Macro I) (j : Wire Y X) : e.Surj (row j) :=
  Eventually.of_forall fun _ a => ⟨(a,0), by simp [row]⟩

/-- Concentrate a length difference in the quotient, then in the subgroup. -/
lemma exists_split (h : e.SES j q) (hxy : x ≤ y) :
    ∃ z : e.Obj X, x ≤ z ∧ z ≤ y ∧ z.ins j = x.ins j ∧ z.out q = y.out q := by
  let p := y.tensor (x.ins j)
  let z := p.out (row j)
  have zr := p.arrow_out (row_surj e j)
  have xz : x ≤ z :=
    (le_out (row_surj e j)).mpr (from_tensor.mpr
      ⟨(arrow_of_le hxy).change (by simp [row]), (x.arrow_ins h.inj).change (by simp [row])⟩)
  have zy : z ≤ y :=
    arrow_id.mp ((from_tensor.mp zr).1.change (by simp [row]))
  have zi : z.ins j ≤ x.ins j :=
    (ins_le h.inj).mpr ((from_tensor.mp zr).2.change (by simp [row]))
  refine ⟨z, xz, zy, zi.antisymm (ins_mono h.inj xz), (out_mono h.surj zy).antisymm ?_⟩
  apply (le_out h.surj).mpr
  apply (from_out (row_surj e j)).mpr
  refine ((y.arrow_out h.surj).comp (arrow_fst ..)).congr ?_
  filter_upwards [h.exact] with i hi
  apply AddMonoidHom.ext
  rintro ⟨a,b⟩
  simp [row, (hi (j i b)).mpr ⟨b,rfl⟩]

lemma d2_ses_bound (h : e.SES j q) (hxy : x ≤ y) :
    x.d2 y ≤ (2:ℝ) • ((x.out q).d2 (y.out q) + (x.ins j).d2 (y.ins j)) := by
  obtain ⟨z,xz,zy,hi,ho⟩ := exists_split h hxy
  have a := (out_lens h.surj).square ((sharp_out_iff h xz).mpr hi.symm)
  have b := (ins_lens h.inj).square ((sharp_ins_iff h zy).mpr ho)
  rw [← ho, ← hi, a, b]
  exact d2_triangle' x z y

end BSD.Ad.Macro.Obj

end OAI.NumberTheory.BirchSwinnertonDyer
