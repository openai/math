module
public import OAI.NumberTheory.HeckeWeil.EN.Twist

@[expose] public section
set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.HeckeWeil.Ent.ENProof

open AR

variable {s : Scale} {G : Geo s} {A B : Reg s}

variable [EA G] [EmAPI] [ProjLaw G] {f : Value A B}

lemma emit_twist (hf : Quasi f) {C : Reg s} {z : G C} {a} (hz : Lower z a)
    (g : Value C (B ×ₑ A)) (x : Em G A) (y : Em G B) :
    Emit z g (twist f x y).val ↔
      Emit z (Value.snd _ _ ∘ₑ g) x.val ∧
      Emit z ((Value.fst _ _ + f ∘ₑ Value.snd _ _) ∘ₑ g) y.val :=
  twist_in hf (bottomed hz) g x y

lemma emit_pull (hf : Quasi f) {C : Reg s} {x : G C} {a} (hx : Lower x a)
    (g : Value C A) (y : Em G B) :
    Emit x g (pull a f y).val ↔ Emit x (f ∘ₑ g) y.val := by
  rw [pull, tk hf (bottomed hx), Em.val_anchor, and_iff_right (hx.emit_anchor _)]

lemma pull_le (hf : Quasi f) (a) (x : Em G A) (y : Em G B) :
    pull a f y ≤ x ↔ anchor a ≤ x ∧ Emit x.val f y.val :=
  tk_le hf ..

lemma le_push (hf : Quasi f) (b) (x : Em G A) (y : Em G B) :
    y ≤ push b f x ↔ y ≤ anchor b ∧ Emit x.val f y.val :=
  le_tp hf ..

lemma pull_le_iff (hf : Quasi f) {a} {x : Em G A} (hx : anchor a ≤ x) (y : Em G B) :
    pull a f y ≤ x ↔ Emit x.val f y.val := by rw [pull_le hf, and_iff_right hx]

lemma le_push_iff (hf : Quasi f) {b} {y : Em G B} (hy : y ≤ anchor b) (x : Em G A) :
    y ≤ push b f x ↔ Emit x.val f y.val := by rw [le_push hf, and_iff_right hy]

lemma pull_emit (hf : Quasi f) (a) (y : Em G B) :
    Emit (pull a f y).val f y.val :=
  ((pull_le hf a _ y).mp le_rfl).2

lemma emit_push (hf : Quasi f) (b) (x : Em G A) :
    Emit x.val f (push b f x).val :=
  ((le_push hf b x _).mp le_rfl).2

lemma pull_lower (hf : Quasi f) (a) (y : Em G B) :
    anchor a ≤ pull a f y :=
  ((pull_le hf a _ y).mp le_rfl).1

lemma push_upper (hf : Quasi f) (b) (x : Em G A) :
    push b f x ≤ anchor b :=
  ((le_push hf b x _).mp le_rfl).1

lemma ker_twist (hf : Quasi f) {a} {x : Em G A} (hx : anchor a ≤ x) (y : Em G B) :
    (twist f x y).ker = x ⊔ pull a f y := by
  refine eq_of_forall_ge_iff (fun z => ?_)
  rw [tk_le hf, sup_le_iff, pull_le hf]
  exact ⟨fun p => ⟨p.1, hx.trans p.1, p.2⟩, fun p => ⟨p.1, p.2.2⟩⟩

lemma port_twist (hf : Quasi f) (x : Em G A) {b} {y : Em G B} (hy : y ≤ anchor b) :
    (twist f x y).port = y ⊓ push b f x := by
  refine eq_of_forall_le_iff (fun z => ?_)
  rw [le_tp hf, le_inf_iff, le_push hf]
  exact ⟨fun p => ⟨p.1, p.1.trans hy, p.2⟩, fun p => ⟨p.1, p.2.2⟩⟩

lemma val_pull (hf : Quasi f) (a) (y : Em G B) :
    (pull a f y).val = promote (anchor a) f y.val := by
  rw [pull, val_ker, val_twist hf, Em.val_anchor]; rfl

lemma pull_upper (hf : Quasi f) {a b} (h : a ≤ b)
    {y : Em G B} (hy : y ≤ anchor b) :
    pull a f y ≤ anchor b := by
  rw [pull_le_iff hf (anchor_mono h), Em.val_anchor]
  exact ((Em.upper_iff ..).mpr hy).emit _

lemma push_lower (hf : Quasi f) {a b} (h : a ≤ b)
    {x : Em G A} (hx : anchor a ≤ x) :
    anchor a ≤ push b f x := by
  rw [le_push_iff hf (anchor_mono h), Em.val_anchor]
  exact ((Em.lower_iff ..).mpr hx).emit_anchor _

lemma pull_cap (hf : Quasi f) {a b} (h : a ≤ b)
    {y : Em G B} (hy : InCap a b y) :
    InCap a b (pull a f y) :=
  ⟨pull_lower hf .., pull_upper hf h hy.2⟩

lemma push_cap (hf : Quasi f) {a b} (h : a ≤ b)
    {x : Em G A} (hx : InCap a b x) :
    InCap a b (push b f x) :=
  ⟨push_lower hf h hx.1, push_upper hf ..⟩

lemma pull_anchor (hf : Quasi f) (a) :
    pull a f (anchor a : Em G B) = anchor a :=
  (pull_upper hf le_rfl le_rfl).antisymm (pull_lower hf ..)

lemma push_anchor (hf : Quasi f) (b) :
    push b f (anchor b : Em G A) = anchor b :=
  (push_upper hf ..).antisymm (push_lower hf le_rfl le_rfl)

lemma pull_sup (hf : Quasi f) (a) (y z : Em G B) :
    pull a f (y ⊔ z) = pull a f y ⊔ pull a f z := by
  refine eq_of_forall_ge_iff (fun x => ?_)
  rw [sup_le_iff, pull_le hf, pull_le hf, pull_le hf, emit_sup_iff]
  tauto

lemma push_inf (hf : Quasi f) (b) (x z : Em G A) :
    push b f (x ⊓ z) = push b f x ⊓ push b f z := by
  refine eq_of_forall_le_iff (fun y => ?_)
  rw [le_inf_iff, le_push hf, le_push hf, le_push hf, emit_inf hf]
  tauto

lemma pull_mono (hf : Quasi f) (a) :
    Monotone (pull (G := G) a f) := by
  intro y z h; rw [← sup_eq_right, ← pull_sup hf, sup_eq_right.mpr h]

lemma push_mono (hf : Quasi f) (b) :
    Monotone (push (G := G) b f) := by
  intro x z h; rw [← inf_eq_left, ← push_inf hf, inf_eq_left.mpr h]

lemma pull_raise (hf : Quasi f) {a b} (h : a ≤ b) (y : Em G B) :
    pull a f y ⊔ anchor b = pull b f y := by
  refine eq_of_forall_ge_iff (fun x => ?_)
  rw [sup_le_iff, pull_le hf, pull_le hf]
  exact ⟨fun p => ⟨p.2, p.1.2⟩, fun p => ⟨⟨(anchor_mono h).trans p.1, p.2⟩, p.1⟩⟩

lemma push_lowering (hf : Quasi f) {a b} (h : a ≤ b) (x : Em G A) :
    push b f x ⊓ anchor a = push a f x := by
  refine eq_of_forall_le_iff (fun y => ?_)
  rw [le_inf_iff, le_push hf, le_push hf]
  exact ⟨fun p => ⟨p.2, p.1.2⟩, fun p => ⟨⟨p.1.trans (anchor_mono h), p.2⟩, p.1⟩⟩

lemma pull_clip (hf : Quasi f) {a c d} (h : a ≤ c) (h' : c ≤ d)
    (y : Em G B) :
    pull c f (clip y c d) ≤ clip (pull a f y) c d := by
  unfold clip
  rw [pull_sup hf, pull_anchor hf, ← pull_raise hf h]
  exact sup_le (sup_le (le_sup_of_le_left (le_inf (pull_mono hf _ inf_le_left)
    (pull_upper hf (h.trans h') inf_le_right))) le_sup_right) le_sup_right

lemma shift_pull (hf : Quasi f) (a) (y : Em G B) (t) :
    shift (pull a f y) t = pull (a + t) f (shift y t) := by
  refine eq_of_forall_ge_iff (fun x => ?_)
  rw [shift_le_iff, pull_le hf, pull_le hf, ← shift_le_iff, shift_anchor,
    ← emit_shift_iff _ _ _ t, Em.val_shift, shift_shift, neg_add_cancel, shift_zero,
    Em.val_shift]

lemma shift_push (hf : Quasi f) (b) (x : Em G A) (t) :
    shift (push b f x) t = push (b + t) f (shift x t) := by
  refine eq_of_forall_le_iff (fun y => ?_)
  rw [le_shift_iff, le_push hf, le_push hf, ← le_shift_iff, shift_anchor,
    ← emit_shift_iff _ _ _ t, Em.val_shift, shift_shift, neg_add_cancel, shift_zero,
    Em.val_shift]

lemma pull_shift (hf : Quasi f) (a) (y : Em G B) (t) :
    pull a f (shift y t) = shift (pull (a - t) f y) t := by rw [shift_pull hf, sub_add_cancel]

lemma push_shift (hf : Quasi f) (b) (x : Em G A) (t) :
    push b f (shift x t) = shift (push (b - t) f x) t := by rw [shift_push hf, sub_add_cancel]

end OAI.NumberTheory.HeckeWeil.Ent.ENProof
