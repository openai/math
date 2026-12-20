module
public import OAI.NumberTheory.BSD.RADCOM.C02.PP.Copies
public import OAI.NumberTheory.BSD.RADCOM.C02.PP.OnForms

/-! # Stacks of predicates -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.PP

open OAI.NumberTheory.HeckeWeil.G Layout

variable {ι : Type 1} {τ : Type} {X : Tile ι τ}
variable {A B C Z : Rows ι} {L M N : Layout τ}
variable (I J : Slots)

namespace Form
open Mat

/-- External direct sum. -/
def stack (P : I → Form X A L) : Form X (arrayRows I A) L where
  eval m := {
    carrier := {a | ∀ j, take I j ⋄ a ∈ P j m}
    zero_mem' := by intro j; simp
    add_mem' := by intro a b ha hb j; rw [comp_add]; exact Submodule.add_mem _ (ha j) (hb j)
    smul_mem' := by intro c a ha j; rw [comp_smul]; exact Submodule.smul_mem _ c (ha j) }
  nat := by
    intro _ _ m n u h a ha j
    rw [← assoc]
    exact (P j).nat h (ha j)

lemma mem_stack {P : I → Form X A L} {m : Model X L Z} {a} :
    a ∈ stack I P m ↔ ∀ j, take I j ⋄ a ∈ P j m := Iff.rfl

variable (P : I → Form X A L)

lemma slot_stack (j : I) : P j ≤ pre (slot I j) (stack I P) := by
  classical
  intro _ m a ha
  rw [mem_pre, mem_stack]
  intro k
  rw [take_slot_comp]
  split
  · subst k; exact ha
  · exact Submodule.zero_mem _

lemma stack_le {Q} :
    stack I P ≤ Q ↔ ∀ j, im (slot I j) (P j) ≤ Q := by
  constructor
  · exact fun h j => (im_le.mpr (slot_stack I P j)).trans h
  · intro h _ m a ha
    rw [← decompose I a]
    exact Submodule.sum_mem _ (fun j _ => im_le.mp (h j) m (ha j))

lemma im_stack_le (f : Mat (arrayRows I A) B) {R} :
    im f (stack I P) ≤ R ↔ ∀ j, im (f ⋄ slot I j) (P j) ≤ R := by
  rw [im_le, stack_le]
  exact forall_congr' fun j => by rw [im_comp, ← im_le]

lemma stack_base (e : Unit ≃ I) :
    stack I P = im (gate (arrayBase I A e)) (P (e ())) := by
  refine eq_of_forall_ge_iff fun R => ?_
  rw [stack_le, gate_arrayBase, ← e.forall_congr_right]
  exact ⟨fun h => h (), fun h _ => h⟩

lemma stack_step (e : J ⊕ Unit ≃ I) :
    stack I P = im (gate (arrayStep I J A e))
      (sum (stack J (fun j => P (e (.inl j)))) (P (e (.inr ())))) := by
  refine eq_of_forall_ge_iff fun R => ?_
  rw [stack_le, ← e.forall_congr_right, sum_eq_sup, im_sup, sup_le_iff,
    ← im_comp, ← im_comp, im_stack_le]
  simp only [gate_arrayStep_inl, gate_arrayStep_inr, Sum.forall]
  exact and_congr_right fun _ => ⟨fun h => h (), fun h _ => h⟩

lemma stack_inf (Q : I → Form X A L) :
    stack I (fun j => P j ⊓ Q j) = stack I P ⊓ stack I Q :=
  ext_mem fun _ _ => forall_and

lemma stack_sup (Q : I → Form X A L) :
    stack I (fun j => P j ⊔ Q j) = stack I P ⊔ stack I Q := by
  refine eq_of_forall_ge_iff fun R => ?_
  simp only [stack_le, im_sup, sup_le_iff, forall_and]

lemma stack_atom (x : I → X A L) :
    stack I (fun j => atom (x j)) = atom (X.stack I x) := by
  induction I using slots_induction with
  | base I e =>
    rw [stack_base I _ e, X.stack_base I _ e]
    exact im_iso_atom (.gate _) _
  | step I J e ih =>
    rw [stack_step I J _ e, ih, sum_atom, X.stack_step I J _ e]
    exact im_iso_atom (.gate _) _

lemma gate_eq (g : A.Gate B) {p : Form X A L} {q : Form X B L}
    (h : ∀ {Z} (m : Model X L Z) a, a ∈ p m ↔ gate g ⋄ a ∈ q m) :
    im (gate g) p = q := by
  refine ext_mem fun m b => ?_
  let e := Iso.gate g
  rw [← e.hom_inv_assoc b]
  exact (im_iso_mem e).trans (h m _)

lemma ctrl_stack (g : I → A.Gate B) :
    im (gate (.ctrl I g)) (stack I P) =
      stack I (fun j => im (gate (g j)) (P j)) := by
  refine gate_eq _ fun m a => ?_
  simp only [mem_stack, take_ctrl]
  exact forall_congr' fun j => (im_iso_mem (.gate (g j))).symm

lemma perm_stack (e : I ≃ J) :
    im (gate (permGate I J A e)) (stack I P) =
      stack J (fun k => P (e.symm k)) := by
  refine gate_eq _ fun m a => ?_
  simp only [mem_stack, take_perm]
  rw [← e.symm.forall_congr_right]

lemma fuse_stack (P : I → J → Form X A L) :
    im (gate (fuseGate I J A)) (stack I (fun i => stack J (P i))) =
      stack (I.prod J) (fun p => P p.1 p.2) := by
  refine gate_eq _ fun m a => ?_
  simp only [mem_stack, take_fuse]
  exact ⟨fun h _ => h .., fun h i j => h (i,j)⟩

lemma stack_ten (Q : Form X B M) :
    im (gate (assocGate I A B)) (ten (stack I P) Q) =
      stack I (fun j => ten (P j) Q) := by
  apply le_antisymm
  · rw [im_le]
    intro _ m a ha
    rw [mem_pre, mem_stack]
    intro j
    rw [← assoc, take_assoc]
    exact ten_map (P := stack I P) (take I j) .id (fun _ _ _ hb => hb j) (by rw [pre_id]) m ha
  · rw [stack_le]
    intro j
    rw [← assoc_slot I, im_comp]
    exact im_mono _ (im_le.mpr (ten_map _ _ (slot_stack I P j) (by rw [pre_id])))

lemma mix_stack_const (g : I.GLQ) (P : Form X A L) :
    im (mix I g) (stack I (fun _ => P)) = stack I (fun _ => P) := by
  let S := stack I (fun _ => P)
  have h (g : I.GLQ) : S ≤ pre (mix I g) S := by
    intro _ m a ha j
    rw [post_apply, take_mix]
    exact Submodule.sum_mem _ (fun k _ => Submodule.smul_mem _ _ (ha k))
  exact le_antisymm (im_le.mpr (h g))
    ((h g.symm).trans_eq (im_iso_eq_pre (.mix I g) S).symm)

end Form

namespace Obj

variable [Nonempty ι] {E : Env X} [E.Laws]

lemma vStack (P : I → Obj E A L) :
    Valid E.topic (Form.stack I (fun j => (P j).val)) := by
  induction I using slots_induction with
  | base I e =>
    rw [Form.stack_base I _ e]
    exact (P _).valid.iso (.gate _)
  | step I J e ih =>
    rw [Form.stack_step I J _ e]
    exact ((ih _).sum (P _).valid E.kit (bal_array J A)).iso (.gate _)

def stack (P : I → Obj E A L) : Obj E (arrayRows I A) L :=
  ⟨_, vStack I P⟩

variable (P : I → Obj E A L)

@[simp] lemma stack_val : (stack I P).val = Form.stack I (fun j => (P j).val) := rfl

lemma stack_base (e : Unit ≃ I) :
    stack I P = gate (arrayBase I A e) (.refl _) (P (e ())) :=
  ext (by simp [Form.stack_base I _ e, Form.rel_id])

lemma stack_step (e : J ⊕ Unit ≃ I) :
    stack I P = gate (arrayStep I J A e) (.refl _)
      (sum (bal_array J A) (stack J (fun j => P (e (.inl j)))) (P (e (.inr ())))) :=
  ext (by simp [Form.stack_step I J _ e, Form.rel_id])

lemma stack_atom (x : I → X A L) (hx : ∀ j, E.Gen (x j)) :
    stack I (fun j => atom (hx j)) = atom (E.gen_stack I x hx) :=
  ext (Form.stack_atom ..)

lemma stack_zero : stack I (fun _ => (0 : Obj E A L)) = 0 :=
  ext (by simp [Form.stack_atom, X.stack_o])

lemma stack_inf (Q : I → Obj E A L) :
    stack I (fun j => P j ⊓ Q j) = stack I P ⊓ stack I Q :=
  ext (Form.stack_inf ..)

lemma stack_sup (Q : I → Obj E A L) :
    stack I (fun j => P j ⊔ Q j) = stack I P ⊔ stack I Q :=
  ext (Form.stack_sup ..)

lemma stack_lift (t) :
    stack I (fun j => lift (P j) t) = lift (stack I P) t := rfl

lemma ctrl_stack (g : I → A.Gate B) (r : L.Hom M) :
    gate (.ctrl I g) r (stack I P) = stack I (fun j => gate (g j) r (P j)) :=
  ext (congrArg (Form.rel r) (Form.ctrl_stack ..))

lemma perm_stack (e : I ≃ J) :
    gate (permGate I J A e) (.refl _) (stack I P) =
      stack J (fun k => P (e.symm k)) :=
  ext (by simp [Form.rel_id, Form.perm_stack])

lemma fuse_stack (P : I → J → Obj E A L) :
    gate (fuseGate I J A) (.refl _) (stack I (fun i => stack J (P i))) =
      stack (I.prod J) (fun p => P p.1 p.2) :=
  ext (by simp [Form.rel_id, Form.fuse_stack])

lemma stack_ten (Q : Obj E B M) :
    gate (assocGate I A B) (.refl _) (ten (stack I P) Q) =
      stack I (fun j => ten (P j) Q) :=
  ext (by simp [Form.rel_id, Form.stack_ten])

lemma mix_stack_const (g : I.GLQ) (P : Obj E A L) :
    move (.mix I g) (.refl _) (stack I (fun _ => P)) = stack I (fun _ => P) := by
  rw [move_refl_right]
  exact ext (Form.mix_stack_const ..)

lemma stack_const (P : Obj E A L) :
    stack I (fun _ => P) = gate (.refl _) (.left L) (ten 0 P) := by
  conv_lhs => rw [← left_unit P]
  rw [← ctrl_stack, ← stack_ten, stack_zero, ← gate_trans]
  let c := Rows.copy ι I
  have e := gate_prod (.runit c) (.refl _) (.refl _) (.refl _)
    (0 : Obj E _ .empty) P
  rw [gate_id, show gate _ _ (0 : Obj E _ .empty) = _ from move_zero ..] at e
  rw [← e, ← gate_trans]
  rw [show (Hom.refl empty).append (Hom.refl L) = .refl _ by ext i; cases i <;> rfl]
  rfl

end Obj
end OAI.NumberTheory.BSD.RADCOM.PP
