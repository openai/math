module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Macro.Residue
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Band

/-! Wires between binary bands. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.Filter Filter

namespace BSD.Ad.Macro

/-- A family of bands, possibly different at each coordinate. -/
abbrev Strip (I α : Type) := I → α → Band

variable {I α : Type}

namespace Strip

abbrev L (A : Strip I α) := fun i => Labels (A i)

open Classical in
/-- Pass from A to B by extracting or padding with 0.
Zero wire as fallback when not known additive. -/
def toWire (A B : Strip I α) : Wire A.L B.L := fun i =>
  if h : (∀ j, (B i j).lo ≤ (A i j).lo) ∧ (∀ j, (B i j).hi ≤ (A i j).hi)
  then {
    toFun := Labels.extract (B i) (A i)
    map_zero' := Labels.extract_zero ..
    map_add' := Labels.extract_add h.1 h.2
  } else 0

lemma toWire_eq (A B : Strip I α) (i : I)
    (l : ∀ j, (B i j).lo ≤ (A i j).lo) (h : ∀ j, (B i j).hi ≤ (A i j).hi) (x) :
    A.toWire B i x = Labels.extract (B i) (A i) x := by
  rw [toWire,_root_.dite_eq_left ⟨l,h⟩]
  rfl

@[simp] lemma toWire_self (A : Strip I α) : A.toWire A = Wire.id _ :=
  Wire.ext fun i x => (toWire_eq _ _ i (fun _ => le_rfl) (fun _ => le_rfl) x).trans
    (Labels.extract_self ..)

/-- The intermediate band for taking B inside A: high part of A
with lower endpoint that of B. -/
def via (A B : Strip I α) : Strip I α := fun i j => (A i j).upper (B i j).lo

end Strip

variable (e : Macro I) {A B C : Strip I α}

/-- B fits in A. -/
abbrev Fits (B A : Strip I α) : Prop := ∀ᶠ i in e.filter, B i ≤ A i
abbrev Split (A B C : Strip I α) : Prop := ∀ᶠ i in e.filter, Labels.Split (A i) (B i) (C i)

abbrev Low (B A : Strip I α) : Prop :=
  ∀ᶠ i in e.filter, B i ≤ A i ∧ ∀ j, (B i j).lo = (A i j).lo

abbrev High (B A : Strip I α) : Prop :=
  ∀ᶠ i in e.filter, B i ≤ A i ∧ ∀ j, (B i j).hi = (A i j).hi

variable {e}

lemma Fits.refl (A : Strip I α) : e.Fits A A := Eventually.of_forall fun _ => le_rfl

lemma Fits.trans (h : e.Fits C B) (k : e.Fits B A) : e.Fits C A :=
  (h.and k).mono fun _ hi => hi.1.trans hi.2

lemma Low.fits (h : e.Low B A) : e.Fits B A := h.mono fun _ => And.left
lemma High.fits (h : e.High B A) : e.Fits B A := h.mono fun _ => And.left

lemma Low.refl (A : Strip I α) : e.Low A A :=
  Eventually.of_forall fun _ => ⟨le_rfl,fun _ => rfl⟩

lemma Low.trans (h : e.Low C B) (k : e.Low B A) : e.Low C A :=
  (h.and k).mono fun _ hi =>
    ⟨hi.1.1.trans hi.2.1, fun j => (hi.1.2 j).trans (hi.2.2 j)⟩

lemma High.refl (A : Strip I α) : e.High A A :=
  Eventually.of_forall fun _ => ⟨le_rfl,fun _ => rfl⟩

lemma High.trans (h : e.High C B) (k : e.High B A) : e.High C A :=
  (h.and k).mono fun _ hi =>
    ⟨hi.1.1.trans hi.2.1, fun j => (hi.1.2 j).trans (hi.2.2 j)⟩

lemma Split.low (h : e.Split A B C) : e.Low B A :=
  h.mono fun _ hi => ⟨hi.left, fun j => (hi j).lo.symm⟩

lemma Split.high (h : e.Split A B C) : e.High C A :=
  h.mono fun _ hi => ⟨hi.right, fun j => (hi j).hi.symm⟩

lemma Low.toWire (h : e.Low B A) :
    ∀ᶠ i in e.filter, ∀ x, A.toWire B i x = Labels.extract (B i) (A i) x :=
  h.mono fun i hi => A.toWire_eq B i (fun j => (hi.2 j).le) (fun j => (hi.1 j).2)

lemma High.toWire (h : e.High B A) :
    ∀ᶠ i in e.filter, ∀ x, B.toWire A i x = Labels.extract (A i) (B i) x :=
  h.mono fun i hi => B.toWire_eq A i (fun j => (hi.1 j).1) (fun j => (hi.2 j).ge)

lemma Low.surj (h : e.Low B A) : e.Surj (A.toWire B) := by
  filter_upwards [h.fits,h.toWire] with i hi f
  intro y
  exact ⟨Labels.extract _ _ y, by rw [f,Labels.extract_comp hi,Labels.extract_self]⟩

lemma High.inj (h : e.High B A) : e.Inj (B.toWire A) := by
  filter_upwards [h.fits,h.toWire] with i hi f
  refine Function.LeftInverse.injective (g := Labels.extract _ _) ?_
  intro y
  rw [f,Labels.extract_comp hi,Labels.extract_self]

lemma Low.comp (h : e.Low C B) (k : e.Low B A) :
    e.Same ((B.toWire C).comp (A.toWire B)) (A.toWire C) := by
  filter_upwards [h.toWire,k.toWire,(h.trans k).toWire,h.fits] with i g f l hi
  apply AddMonoidHom.ext
  intro x
  rw [Wire.comp_apply,g,f,l,Labels.extract_comp hi]

lemma High.comp (h : e.High C B) (k : e.High B A) :
    e.Same ((B.toWire A).comp (C.toWire B)) (C.toWire A) := by
  filter_upwards [h.toWire,k.toWire,(h.trans k).toWire,h.fits] with i f g l hi
  apply AddMonoidHom.ext
  intro x
  rw [Wire.comp_apply,g,f,l,Labels.extract_comp' hi]

lemma Split.ses (h : e.Split A B C) : e.SES (C.toWire A) (A.toWire B) where
  inj := h.high.inj
  surj := h.low.surj
  exact := by
    filter_upwards [h,h.high.toWire,h.low.toWire] with i hi g f
    intro x
    rw [f]
    constructor
    · intro hx
      exact ⟨Labels.extract _ _ x, by rw [g]; simpa [hx] using hi.glue x⟩
    · rintro ⟨y,rfl⟩
      rw [g, Labels.extract_comp hi.left]
      exact Labels.extract_below (fun j => (hi j).seam.le) _

lemma Fits.via_high (h : e.Fits B A) : e.High (A.via B) A :=
  h.mono fun _ _ => ⟨fun _ => (Band.split _ _).right, fun _ => rfl⟩

lemma Fits.via_low (h : e.Fits B A) : e.Low B (A.via B) := by
  filter_upwards [h] with i hi
  have l (j) : (B i j).lo = (A.via B i j).lo := by
    simp [Strip.via, min_eq_left ((B i j).le.trans (hi j).2), (hi j).1]
  exact ⟨fun j => ⟨(l j).ge,(hi j).2⟩, l⟩

lemma strip_pull {W : Strip I α}
    (j : e.High W A) (k : e.High C B) (p : e.Low C W) (q : e.Low B A) :
    e.Pull (W.toWire A) (C.toWire B) (W.toWire C) (A.toWire B) where
  top := j.inj
  bot := k.inj
  left := p.surj
  right := q.surj
  comm := by
    filter_upwards [k,p,q,j.toWire,k.toWire,p.toWire,q.toWire] with i ki pi qi J K P Q
    apply AddMonoidHom.ext
    intro x
    rw [Wire.comp_apply,Wire.comp_apply,Q,J,K,P,Labels.extract_comp qi.1]
    funext t
    apply Band.encode_congr
    have m : (W i t).decode (x t) ∈ dyGrid (C i t).lo := by
      rw [pi.2 t]; exact Band.decode_grid ..
    rw [← ki.2 t]
    exact Band.decode_encode_grid _ m
  kernel := by
    filter_upwards [j,k,p,q,j.toWire,q.toWire] with i ji ki pi qi J Q
    intro x hx
    refine ⟨Labels.extract _ _ x, ?_⟩
    rw [J]
    rw [Q] at hx
    funext t
    have d := (A i t).decode_grid (x t)
    rw [← qi.2 t] at d
    have v := ((B i t).encode_eq_zero d).mp (congrFun hx t)
    have m : (A i t).decode (x t) ∈ dyGrid (W i t).lo := by
      rw [← pi.2 t]
      exact dyGrid_anti ((C i t).le.trans (ki.1 t).2) v
    rw [Labels.extract_apply,Labels.extract_apply,Band.extract,Band.extract,
      Band.decode_encode_box _ m (by rw [ji.2 t]; exact Band.decode_box ..),Band.encode_decode]

namespace Obj

variable [Finite α]

/-- Digits retained on B: pass to the high subgroup then to the low quotient. -/
def digits (x : e.Obj A.L) (B : Strip I α) : e.Obj B.L :=
  (x.ins ((A.via B).toWire A)).out ((A.via B).toWire B)

lemma digits_lens (h : e.Fits B A) : Lens (fun x : e.Obj A.L => x.digits B) :=
  (out_lens h.via_low.surj).comp (ins_lens h.via_high.inj)

lemma digits_mono (h : e.Fits B A) {x y : e.Obj A.L} (le : x ≤ y) :
    x.digits B ≤ y.digits B :=
  (digits_lens h).mono le

lemma Caps.digits (h : e.Fits B A) {x : e.Obj A.L} {a b : ℝ} (hx : x.Caps a b) :
    (x.digits B).Caps a b :=
  (digits_lens h).caps hx

lemma anchor_digits (h : e.Fits B A) (t : ℝ) : (e.anchor A.L t).digits B = e.anchor B.L t :=
  (digits_lens h).anchor t

lemma D_digits_le (h : e.Fits B A) (x y : e.Obj A.L) :
    (x.digits B).D (y.digits B) ≤ x.D y :=
  (digits_lens h).D_le x y

lemma d2_digits_le (h : e.Fits B A) (x y : e.Obj A.L) :
    (x.digits B).d2 (y.digits B) ≤ x.d2 y :=
  (digits_lens h).d2_le x y

lemma digits_low (x : e.Obj A.L) (h : e.Low B A) :
    x.digits B = x.out (A.toWire B) := by
  simpa only [digits,Strip.toWire_self,ins_id] using
    residue x (strip_pull h.fits.via_high (.refl _) h.fits.via_low h)

lemma digits_high (x : e.Obj A.L) (h : e.High B A) :
    x.digits B = x.ins (B.toWire A) := by
  simpa only [digits,Strip.toWire_self,out_id] using
    residue x (strip_pull h.fits.via_high h h.fits.via_low (.refl _))

@[simp] lemma digits_self (x : e.Obj A.L) : x.digits A = x := by
  rw [digits_low x (.refl _),Strip.toWire_self,out_id]

lemma digits_comp (x : e.Obj A.L) (h : e.Fits B A) (k : e.Fits C B) :
    (x.digits B).digits C = x.digits C := by
  have j : e.High (A.via C) (A.via B) := by
    filter_upwards [k,h.via_low,(k.trans h).via_low] with i ki b c
    refine ⟨fun t => ⟨?_,le_rfl⟩, fun _ => rfl⟩
    rw [← b.2 t, ← c.2 t]
    exact (ki t).1
  have p : e.Low (B.via C) (A.via C) := by
    filter_upwards [h,k.via_low,(k.trans h).via_low] with i hi b c
    have l (t) := (b.2 t).symm.trans (c.2 t)
    exact ⟨fun t => ⟨(l t).ge,(hi t).2⟩,l⟩
  rw [digits,digits,
    ← residue _ (strip_pull j k.via_high p h.via_low),
    ← ins_comp x j.inj h.via_high.inj,
    ins_congr x (h.via_high.inj.comp j.inj) (j.comp h.via_high),
    ← out_comp _ p.surj k.via_low.surj,
    out_congr _ (k.via_low.surj.comp p.surj) (k.via_low.comp p)]
  rfl

lemma sharp_digits_of_smaller {x y : e.Obj A.L} (h : e.Fits B A) (k : e.Fits C B)
    (s : Sharp (·.digits C) x y) : Sharp (·.digits B) x y := by
  have e' : (fun x : e.Obj A.L => x.digits C) =
      (·.digits C) ∘ (·.digits B) :=
    funext fun x => (x.digits_comp h k).symm
  rw [e'] at s
  exact (((digits_lens h).sharp_comp (digits_lens k).toFocus).mp s).1

lemma len_split (x : e.Obj A.L) (h : e.Split A B C) :
    (x.digits B).len + (x.digits C).len = x.len := by
  rw [digits_low x h.low,digits_high x h.high,add_comm,len_ses _ h.ses]

lemma size_split (x : e.Obj A.L) (h : e.Split A B C) (a b : ℝ) :
    (x.digits B).size a b + (x.digits C).size a b = x.size a b := by
  rw [digits_low x h.low,digits_high x h.high,add_comm,size_ses _ h.ses]

lemma d2_split (x y : e.Obj A.L) (h : e.Split A B C) :
    (x.digits B).d2 (y.digits B) + (x.digits C).d2 (y.digits C) ≤ x.d2 y := by
  simp only [digits_low _ h.low,digits_high _ h.high]
  rw [add_comm]
  exact d2_ses x y h.ses

lemma D_split (x y : e.Obj A.L) (h : e.Split A B C) :
    (x.digits B).D (y.digits B) + (x.digits C).D (y.digits C) ≤ x.D y := by
  have m {R : Strip I α} (k : e.Fits R A) :
      (x ⊓ y).digits R ≤ x.digits R ⊓ y.digits R :=
    le_inf (digits_mono k inf_le_left) (digits_mono k inf_le_right)
  simp only [D_len_inf]
  dlinarith [len_split x h,len_split (x ⊓ y) h,
    len_mono (m h.low.fits),len_mono (m h.high.fits)]

lemma d2_split_bound {x y : e.Obj A.L} (h : e.Split A B C) (le : x ≤ y) :
    x.d2 y ≤ (2:ℝ) • ((x.digits B).d2 (y.digits B) + (x.digits C).d2 (y.digits C)) := by
  simp only [digits_low _ h.low,digits_high _ h.high]
  exact d2_ses_bound h.ses le

lemma rank_tail (x : e.Obj A.L) (h : e.High C A) (a b : ℝ) :
    x.rank a b (C.toWire A).range = (x.digits C).size a b := by
  rw [digits_high x h, rank_range _ _ _ h.inj]

end Obj

lemma span_strip (e : Macro I) [Fintype α] (A : Strip I α) :
    e.span A.L = ∑ t, e.scale (fun i => ((A i t).hi - (A i t).lo : ℝ) * Real.log 2) := by
  rw [← scale_sum]
  apply e.scale_congr (Eventually.of_forall ?_)
  intro i
  rw [Strip.L,Labels,Nat.card_pi,Nat.cast_prod,Real.log_prod
    (fun _ _ => by exact_mod_cast Nat.card_pos.ne')]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [Band.Label,Nat.card_eq_fintype_card,ZMod.card,Band.size,
    Nat.cast_pow,Nat.cast_ofNat,Real.log_pow]
  congr 1
  exact_mod_cast (A i t).width_cast

lemma span_band (e : Macro I) (α : Type) [Fintype α] (b : I → Band) :
    e.span (fun i => Labels (fun _ : α => b i)) =
      Fintype.card α • e.scale (fun i => ((b i).hi - (b i).lo : ℝ) * Real.log 2) := by
  simpa using e.span_strip (fun i (_ : α) => b i)

lemma split_strip (e : Macro I) (A : Strip I α) (k : I → α → ℤ) :
    e.Split A (fun i t => (A i t).lower (k i t)) (fun i t => (A i t).upper (k i t)) :=
  Eventually.of_forall fun _ _ => Band.split ..

end BSD.Ad.Macro

end OAI.NumberTheory.BirchSwinnertonDyer
