module
public import OAI.NumberTheory.HeckeWeil.EN.Adjunction
public import OAI.NumberTheory.HeckeWeil.EN.LargeHeat

/-!
# Functoriality and additive operations on images

Again by arrow test. For product of label maps applied to product
of emitters, the most transparent way to see compatibility is directly
by grading of products, here using the version (`grade_inter_em`)
with only ProjLaw needed instead of GroupLaw.
-/

@[expose] public section
set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.HeckeWeil.Ent.ENProof

open AR

variable {s : Scale} {G : Geo s} {A B C D : Reg s}

variable [EA G] [EmAPI] [ProjLaw G] {f : Value A B}

lemma push_out (hf : Quasi f) (x : Em G A) {g : Value B C} (hg : Quasi g)
    {z : Em G C} {b} (h : z ≤ anchor b) :
    Emit (push b f x).val g z.val ↔ Emit x.val (g ∘ₑ f) z.val := by
  rw [push, tp hf _ _ hg, Em.val_anchor]
  exact and_iff_right (((Em.upper_iff ..).mpr h).emit _)

lemma pull_comp (hf : Quasi f) {C : Reg s} {g : Value C A} (hg : Quasi g)
    (a) (y : Em G B) :
    pull a (f ∘ₑ g) y = pull a g (pull a f y) := by
  refine eq_of_forall_ge_iff (fun x => ?_)
  rw [pull_le (hf.comp hg), pull_le hg]
  exact and_congr_right fun h => (emit_pull hf ((Em.lower_iff ..).mpr h) g y).symm

lemma push_comp (hf : Quasi f) {C : Reg s} {g : Value C A} (hg : Quasi g)
    (b) (x : Em G C) :
    push b (f ∘ₑ g) x = push b f (push b g x) := by
  refine eq_of_forall_le_iff (fun y => ?_)
  rw [le_push (hf.comp hg), le_push hf]
  exact and_congr_right fun h => (push_out hg x hf h).symm

lemma pull_pull (hf : Quasi f) {C : Reg s} {g : Value B C} (hg : Quasi g)
    (a) (z : Em G C) :
    pull a f (pull a g z) = pull a (g ∘ₑ f) z := (pull_comp hg hf ..).symm

lemma pull_pair (hf : Quasi f) {C : Reg s} {g : Value A C} (hg : Quasi g)
    (a) (y : Em G B) (z : Em G C) :
    pull a (f.pair g) (y ⊞ₑ z) = pull a f y ⊔ pull a g z := by
  refine eq_of_forall_ge_iff (fun x => ?_)
  rw [pull_le (hf.pair hg), sup_le_iff, pull_le hf, pull_le hg, val_box,
    tensor_in y.mem z.mem, and_and_and_comm, and_self]
  rfl

lemma push_row (hf : Quasi f) {C : Reg s} {g : Value C B} (hg : Quasi g)
    (b) (x : Em G A) (z : Em G C) :
    push b (f.row g) (x ⊞ₑ z) = push b f x ⊓ push b g z := by
  refine eq_of_forall_le_iff (fun y => ?_)
  rw [le_push (hf.row hg), le_inf_iff, le_push hf, le_push hg, qrow hf hg]
  tauto

lemma twist_prod (hf : Quasi f) {g : Value C D} (hg : Quasi g)
    (x : Em G A) (u : Em G C) (y : Em G B) (v : Em G D) :
    (twist (f.prod g) (x ⊞ₑ u) (y ⊞ₑ v)).val =
      (Gate.inter _ _ _ _).act ((twist f x y).val ⊗ₑ (twist g u v).val) := by
  have e : Gate.difference (f.prod g) =
      ((Gate.inter A C B D).trans ((Gate.difference f).prod (Gate.difference g))).trans
        (Gate.inter _ _ _ _) := Gate.ext fun _ _ => rfl
  rw [val_twist (hf.prod hg), val_twist hf, val_twist hg, val_box, val_box, e]
  simp

lemma pull_prod (hf : Quasi f) {C D : Reg s} {g : Value C D} (hg : Quasi g)
    (a) (y : Em G B) (z : Em G D) :
    pull a (f.prod g) (y ⊞ₑ z) = pull a f y ⊞ₑ pull a g z := by
  apply Em.ext
  rw [pull, pull, pull, val_box, val_ker, val_ker, val_ker, ← box_anchor,
    twist_prod hf hg, grade_inter_em]

lemma push_prod (hf : Quasi f) {C D : Reg s} {g : Value C D} (hg : Quasi g)
    (b) (x : Em G A) (z : Em G C) :
    push b (f.prod g) (x ⊞ₑ z) = push b f x ⊞ₑ push b g z := by
  apply Em.ext
  rw [push, push, push, val_box, val_port, val_port, val_port, ← box_anchor,
    twist_prod hf hg, grade_inter_em]

lemma emit_inf_inf (hf : Quasi f) {x x' : Em G A} {y y' : Em G B}
    (h : Emit x.val f y.val) (h' : Emit x'.val f y'.val) :
    Emit (x ⊓ x').val f (y ⊓ y').val := by
  rw [emit_inf hf]
  exact ⟨h.trans ((Em.emit_iff ..).mpr inf_le_left), h'.trans ((Em.emit_iff ..).mpr inf_le_right)⟩

lemma emit_sup_sup (hf : Quasi f) {x x' : Em G A} {y y' : Em G B}
    (h : Emit x.val f y.val) (h' : Emit x'.val f y'.val) :
    Emit (x ⊔ x').val f (y ⊔ y').val := by
  rw [emit_sup_iff]
  exact ⟨eqcomp hf ((Em.emit_iff ..).mpr le_sup_left) h,
    eqcomp hf ((Em.emit_iff ..).mpr le_sup_right) h'⟩

lemma pull_neg (hf : Quasi f) (a) (y : Em G B) :
    pull a (-f) y = pull a f y := by
  refine eq_of_forall_ge_iff (fun x => ?_)
  rw [pull_le hf.neg, pull_le hf, ← disp_eq_zero, disp_neg, disp_eq_zero]

lemma pull_add (hf : Quasi f) {g : Value A B} (hg : Quasi g)
    (a) (y : Em G B) :
    pull a (f + g) y ≤ pull a f y ⊔ pull a g y := by
  have l := (pull_le hf a _ y).mp (le_sup_left (b := pull a g y))
  have r := (pull_le hg a _ y).mp (le_sup_right (a := pull a f y))
  exact (pull_le (hf.add hg) ..).mpr ⟨l.1, l.2.add r.2⟩

lemma pull_sub (hf : Quasi f) {g : Value A B} (hg : Quasi g)
    (a) (y : Em G B) :
    pull a (f - g) y ≤ pull a f y ⊔ pull a g y := by
  simpa only [sub_eq_add_neg, pull_neg hg] using pull_add hf hg.neg a y

lemma pull_eq (hf : Quasi f) {g : Value A B} (hg : Quasi g)
    {a} {y : Em G B} (h : pull a (f - g) y = anchor a) :
    pull a f y = pull a g y := by
  apply le_antisymm
  · simpa [h, sup_of_le_right (pull_lower hg ..)] using pull_add (hf.sub hg) hg a y
  · simpa [h, sup_of_le_left (pull_lower hf ..)] using pull_sub hf (hf.sub hg) a y

lemma pull_tiny (hf : Quasi f) {g : Value A B} (h : Tiny (f - g))
    (a) (y : Em G B) :
    pull a f y = pull a g y := by
  refine eq_of_forall_ge_iff (fun x => ?_)
  rw [pull_le hf, pull_le (hf.of_tiny h), emit_congr (emBot _) (emTop _) h]

lemma push_tiny (hf : Quasi f) {g : Value A B} (h : Tiny (f - g))
    (b) (x : Em G A) :
    push b f x = push b g x := by
  refine eq_of_forall_le_iff (fun y => ?_)
  rw [le_push hf, le_push (hf.of_tiny h), emit_congr (emBot _) (emTop _) h]

lemma pull_id {A : Reg s} (a) (y : Em G A) :
    pull a (Value.id _) y = y ⊔ anchor a := by
  refine eq_of_forall_ge_iff (fun x => ?_)
  rw [pull_le Quasi.id, sup_le_iff, Em.emit_iff, and_comm]

lemma push_id {A : Reg s} (b) (x : Em G A) :
    push b (Value.id _) x = x ⊓ anchor b := by
  refine eq_of_forall_le_iff (fun y => ?_)
  rw [le_push Quasi.id, le_inf_iff, Em.emit_iff, and_comm]

lemma pull_eq_anchor {A B : Reg s} {f : Value A B} (hf : Tiny f)
    (a) (y : Em G B) :
    pull a f y = anchor a := by
  refine le_antisymm ?_ (pull_lower hf.quasi ..)
  rw [pull_le_iff hf.quasi le_rfl]
  exact tiny_emit hf (emBot _) (emTop _)

lemma pull_zero {A B : Reg s} (a) (y : Em G B) :
    pull a (0 : Value A B) y = anchor a := pull_eq_anchor Tiny.zero ..

lemma push_zero {A B : Reg s} (b) (x : Em G A) :
    push b (0 : Value A B) x = anchor b := by
  refine le_antisymm (push_upper Quasi.zero ..) ?_
  rw [le_push_iff Quasi.zero le_rfl]
  exact emit_zero ..

lemma pull_act {A B : Reg s} (g : RIso A B) (a) (x : Em G A) :
    pull a g.hom.val (g.act x) = x ⊔ anchor a := by
  refine eq_of_forall_ge_iff (fun y => ?_)
  rw [pull_le g.hom.quasi, sup_le_iff, val_act, emit_iso_rev,
    show g.gate.symm.val ∘ₑ g.hom.val = Value.id _ by
      funext; exact Equiv.symm_apply_apply (g.gate _) _,
    Em.emit_iff, and_comm]

lemma push_apply {A B : Reg s} (g : RIso A B) (b) (x : Em G A) :
    push b g.hom.val x = g.act x ⊓ anchor b := by
  refine eq_of_forall_le_iff (fun y => ?_)
  rw [le_push g.hom.quasi, le_inf_iff, and_comm,
    ← Em.emit_iff (g.act x), val_act, emit_act_iff]
  rfl

lemma pull_fst {A B : Reg s} (a) (x : Em G A) :
    pull a (Value.fst A B) x = (x ⊔ anchor a) ⊞ₑ anchor a := by
  refine eq_of_forall_ge_iff (fun y => ?_)
  rw [pull_le Quasi.fst, ← box_anchor, box_le, box_le, emit_sup_iff]
  tauto

lemma pull_snd {A B : Reg s} (a) (x : Em G B) :
    pull a (Value.snd A B) x = anchor a ⊞ₑ (x ⊔ anchor a) := by
  refine eq_of_forall_ge_iff (fun y => ?_)
  rw [pull_le Quasi.snd, ← box_anchor, box_le, box_le, emit_sup_iff]
  tauto

end OAI.NumberTheory.HeckeWeil.Ent.ENProof
