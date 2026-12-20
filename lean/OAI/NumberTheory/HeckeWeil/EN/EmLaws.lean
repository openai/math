module
public import OAI.NumberTheory.HeckeWeil.EN.Ops
public import OAI.NumberTheory.HeckeWeil.EN.Sorter
public import OAI.NumberTheory.HeckeWeil.AR.WBT

@[expose] public section
set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.HeckeWeil.Ent.ENProof

open AR

variable {s : Scale} {G : Geo s} {A B : Reg s}

variable [EmAPI] [ProjLaw G]

lemma val_act (g : RIso A B) (x : Em G A) :
    (g.act x).val = g.gate.act x.val :=
  Em.val_ofState (member_iso x.mem _)

lemma val_box (x : Em G A) (y : Em G B) :
    (x ⊞ₑ y).val = x.val ⊗ₑ y.val :=
  Em.val_ofState (member_tensor x.mem y.mem)

lemma val_port (x : Em G (A ×ₑ B)) :
    x.port.val = (grade x.val).1 :=
  Em.val_ofState (member_grade1 x.mem)

lemma val_ker (x : Em G (A ×ₑ B)) :
    x.ker.val = (grade x.val).2 :=
  Em.val_ofState (member_grade2 x.mem)

lemma val_inf (x y : Em G A) :
    (x ⊓ y).val = (sorter x.val y.val).1 := by
  let m : Em G A := ⟨_, member_meet x.mem y.mem⟩
  suffices x ⊓ y = m by rw [this]
  refine eq_of_forall_le_iff (fun z => ?_)
  rw [le_inf_iff, ← Em.emit_iff, ← Em.emit_iff, ← Em.emit_iff]
  exact (meet_out x.mem y.mem (linear_id _) _).symm

lemma val_sup (x y : Em G A) :
    (x ⊔ y).val = (sorter x.val y.val).2 := by
  let m : Em G A := ⟨_, member_join x.mem y.mem⟩
  suffices x ⊔ y = m by rw [this]
  refine eq_of_forall_ge_iff (fun z => ?_)
  rw [sup_le_iff, ← Em.emit_iff, ← Em.emit_iff, ← Em.emit_iff]
  exact (join_in x.mem y.mem _ _).symm

lemma grade_sort (x y : Em G A) :
    grade ((Gate.difference (Value.id _)).act (x.val ⊗ₑ y.val)) =
      ((x ⊓ y).val, (x ⊔ y).val) := by
  rw [val_inf, val_sup]; rfl

/-- Extended sort inequality. `x` needn't be emitter — just emits;
grading `x, y` in difference coordinates returns `(y, x)`. -/
lemma sort {x y : G A} (h : Emit x (Value.id _) y)
    {v w : Em G A} (hvw : v ≤ w) :
    dist x w.val ^ 2 + dist y v.val ^ 2 ≤ dist x v.val ^ 2 + dist y w.val ^ 2 := by
  rw [add_comm]
  have e : sorter x y = (y, x) := by
    rw [sorter, delta_eq, difference_emit h, grade_tensor]
  simpa only [← val_inf, ← val_sup, e, inf_eq_left.mpr hvw, sup_eq_right.mpr hvw] using
    sorter_dist x y v.val w.val

lemma fresh {x : G A} {y : Em G A} (h : Emit x (Value.id _) y.val) (hy : 0 ≤ y) :
    size y ^ 2 + dist x y.val ^ 2 ≤ size x ^ 2 := by
  rw [add_comm, ← Em.size_val]
  simpa [size] using sort h hy

lemma disp_sup (x : G A) (f : Value A B) (y z : Em G B) :
    disp x f (y ⊔ z).val ≤ disp x f y.val + disp x f z.val := by
  rw [val_sup]
  exact disp_join ..

lemma emit_sup_iff (x : G A) (f : Value A B) (y z : Em G B) :
    Emit x f (y ⊔ z).val ↔ Emit x f y.val ∧ Emit x f z.val := by
  rw [val_sup]
  exact join_in y.mem z.mem ..

lemma inf_emit_iff (x y : Em G A) {f : Value A B} (hf : Linear f) (z : G B) :
    Emit (x ⊓ y).val f z ↔ Emit x.val f z ∧ Emit y.val f z := by
  rw [val_inf]
  exact meet_out x.mem y.mem hf z

lemma act_le (g : RIso A B) (x y : Em G A) :
    g.act x ≤ g.act y ↔ x ≤ y := by
  rw [← Em.emit_iff, val_act, val_act, emit_iso_id, Em.emit_iff]

lemma act_inf (g : RIso A B) (x y : Em G A) :
    g.act (x ⊓ y) = g.act x ⊓ g.act y := by
  refine eq_of_forall_le_iff (fun z => ?_)
  simp only [le_inf_iff, ← Em.emit_iff, val_act, emit_act_iff, Value.id_comp]
  exact inf_emit_iff x y (fun _ _ _ => map_add (g _) _ _) _

lemma act_sup (g : RIso A B) (x y : Em G A) :
    g.act (x ⊔ y) = g.act x ⊔ g.act y := by
  refine eq_of_forall_ge_iff (fun z => ?_)
  simp only [sup_le_iff, ← Em.emit_iff, val_act, emit_iso_rev, emit_sup_iff]

lemma port_emit (x : Em G (A ×ₑ B)) : Emit x.val (Value.fst _ _) x.port.val := by
  rw [val_port]; exact emit_quotient x.mem

lemma ker_emit (x : Em G (A ×ₑ B)) : Emit x.ker.val (Value.inr _ _) x.val := by
  rw [val_ker]; exact emit_kernel x.mem

lemma le_port (x : Em G (A ×ₑ B)) (z : Em G A) :
    z ≤ x.port ↔ Emit x.val (Value.fst _ _) z.val := by
  rw [← Em.emit_iff, val_port]
  exact port_out x.mem (linear_id _) _

lemma ker_le (x : Em G (A ×ₑ B)) (z : Em G B) :
    x.ker ≤ z ↔ Emit z.val (Value.inr _ _) x.val := by
  rw [← Em.emit_iff, val_ker]
  exact ker_in x.mem ..

lemma port_inf (x y : Em G (A ×ₑ B)) : (x ⊓ y).port = x.port ⊓ y.port := by
  refine eq_of_forall_le_iff (fun z => ?_)
  rw [le_inf_iff, le_port, le_port, le_port, inf_emit_iff _ _ (by intro; intros; rfl)]

lemma ker_sup (x y : Em G (A ×ₑ B)) : (x ⊔ y).ker = x.ker ⊔ y.ker := by
  refine eq_of_forall_ge_iff (fun z => ?_)
  rw [sup_le_iff, ker_le, ker_le, ker_le, emit_sup_iff]

lemma port_mono : Monotone (Em.port : Em G (A ×ₑ B) → _) := by
  intro x y h
  rw [← inf_eq_left, ← port_inf, inf_eq_left.mpr h]

lemma ker_mono : Monotone (Em.ker : Em G (A ×ₑ B) → _) := by
  intro x y h
  rw [← sup_eq_right, ← ker_sup, sup_eq_right.mpr h]

lemma port_box (x : Em G A) (y : Em G B) : (x ⊞ₑ y).port = x :=
  Em.ext (by rw [val_port, val_box, grade_tensor])

lemma ker_box (x : Em G A) (y : Em G B) : (x ⊞ₑ y).ker = y :=
  Em.ext (by rw [val_ker, val_box, grade_tensor])

lemma box_le_box (x y : Em G A) (z w : Em G B) :
    x ⊞ₑ z ≤ y ⊞ₑ w ↔ x ≤ y ∧ z ≤ w := by
  constructor
  · intro h
    exact ⟨by simpa [port_box] using port_mono h, by simpa [ker_box] using ker_mono h⟩
  · rw [← Em.emit_iff, ← Em.emit_iff, ← Em.emit_iff, val_box, val_box]
    exact fun h => h.1.prod h.2

lemma box_le (x : Em G A) (y : Em G B) (z : Em G (A ×ₑ B)) :
    x ⊞ₑ y ≤ z ↔ Emit z.val (Value.fst _ _) x.val ∧ Emit z.val (Value.snd _ _) y.val := by
  rw [← Em.emit_iff, val_box]
  exact tensor_in x.mem y.mem ..

lemma le_box (x : Em G A) (y : Em G B) (z : Em G (A ×ₑ B)) :
    z ≤ x ⊞ₑ y ↔ Emit x.val (Value.inl _ _) z.val ∧ Emit y.val (Value.inr _ _) z.val := by
  rw [← Em.emit_iff, val_box]
  exact tensor_out x.mem y.mem (linear_id _) _

lemma box_inf (x y : Em G A) (z w : Em G B) :
    (x ⊞ₑ z) ⊓ (y ⊞ₑ w) = (x ⊓ y) ⊞ₑ (z ⊓ w) := by
  refine eq_of_forall_le_iff (fun _ => ?_)
  rw [le_inf_iff, le_box, le_box, le_box, inf_emit_iff _ _ (by simp [Linear]),
    inf_emit_iff _ _ (by simp [Linear]), and_and_and_comm]

lemma box_sup (x y : Em G A) (z w : Em G B) :
    (x ⊞ₑ z) ⊔ (y ⊞ₑ w) = (x ⊔ y) ⊞ₑ (z ⊔ w) := by
  refine eq_of_forall_ge_iff (fun _ => ?_)
  rw [sup_le_iff, box_le, box_le, box_le, emit_sup_iff, emit_sup_iff, and_and_and_comm]

end OAI.NumberTheory.HeckeWeil.Ent.ENProof
