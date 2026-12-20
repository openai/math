module
public import OAI.NumberTheory.HeckeWeil.EN.QuasiEmit
public import OAI.NumberTheory.HeckeWeil.EN.Image

@[expose] public section
set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.HeckeWeil.Ent.ENProof

open AR

variable {s : Scale} {G : Geo s} {A B C : Reg s}

variable [EA G] {f : Value A B} (hf : Quasi f)
include hf

section
variable {x : G A} {y : G B}

lemma diff_emit_in {z : G C} (hz : Bottomed z) (hx : Bottomed x) (hy : Topped y)
    (g : Value C (B ×ₑ A))
    (l : Emit z (Value.snd _ _ ∘ₑ g) x)
    (r : Emit z ((Value.fst _ _ + f ∘ₑ Value.snd _ _) ∘ₑ g) y) :
    Emit z g (diff x f y) := by
  apply (disp_nonpos ..).mp
  apply (incoming_diff x f y z (Value.snd _ _ ∘ₑ g) (Value.fst _ _ ∘ₑ g)).trans
  rw [l.disp, zero_add, disp_nonpos]
  apply (emit_congr (hz.tensor hx) hy _).mpr (r.fst x)
  convert hf.add_mod (Value.snd C A) (Value.snd _ _ ∘ₑ g ∘ₑ Value.fst C A) using 1
  funext
  simp
  abel

lemma diff_upper (hx : Bottomed x) {a} (u : Upper x a) (v : Upper y a) :
    Upper (diff x f y) a :=
  diff_emit_in hf (bottomed (lower_anchor_self _)) hx (topped v) _ (u.emit _) (v.emit _)

omit [EA G] hf in
lemma decodeX (hx : Member x) (y : G B) :
    Emit (diff x f y) (Value.snd _ _) x := by
  rw [diff, emit_act_iff]
  exact (member_self hx).fst _

omit [EA G] hf in
lemma decodeY (x : G A) (hy : Member y) :
    Emit (diff x f y) (Value.fst _ _ + f ∘ₑ Value.snd _ _) y := by
  rw [diff, emit_act_iff,
    show (Value.fst _ _ + f ∘ₑ Value.snd _ _) ∘ₑ (Gate.difference f).val =
      Value.snd _ _ by funext; simp]
  exact (member_self hy).snd _

lemma member_diff (hx : Member x) (hy : Member y) :
    Member (diff x f y) := by
  apply map_member₂ hx hy (fun x y => diff x f y) (by unfold Function.uncurry diff; fun_prop)
  intro x y hx hy
  have p : Member x := subset_closure hx
  have q : Member y := subset_closure hy
  obtain ⟨_, a, b, l, u⟩ := hx
  obtain ⟨_, c, d, m, v⟩ := hy
  have k : Lower (diff x f y) (min a c) :=
    ((l.mono (min_le_left ..)).tensor (m.mono (min_le_right ..))).act _
  exact ⟨diff_emit_in hf (bottomed k) (bottomed l) (topped v) _ (decodeX p _) (decodeY _ q),
    _, _, k, diff_upper hf (bottomed l) (u.mono (le_max_left ..)) (v.mono (le_max_right ..))⟩

end

variable [EmAPI] [ProjLaw G]

lemma val_twist (x : Em G A) (y : Em G B) :
    (twist f x y).val = (Gate.difference f).act (x.val ⊗ₑ y.val) :=
  Em.val_ofState (member_diff hf x.mem y.mem)

lemma twist_cap {a b} {x : Em G A} {y : Em G B}
    (hx : InCap a b x) (hy : InCap a b y) :
    InCap a b (twist f x y) := by
  rw [InCap, ← Em.lower_iff, ← Em.upper_iff] at hx hy ⊢
  rw [val_twist hf]
  exact ⟨(hx.1.tensor hy.1).act _, diff_upper hf (emBot _) hx.2 hy.2⟩

lemma twist_in {z : G C} (hz : Bottomed z)
    (g : Value C (B ×ₑ A)) (x : Em G A) (y : Em G B) :
    Emit z g (twist f x y).val ↔
      Emit z (Value.snd _ _ ∘ₑ g) x.val ∧
      Emit z ((Value.fst _ _ + f ∘ₑ Value.snd _ _) ∘ₑ g) y.val := by
  rw [val_twist hf]
  constructor
  · intro h
    exact ⟨h.comp (decodeX x.mem y.val) (by intros; rfl),
      qcomp (Quasi.fst.add (hf.comp .snd)) hz (member_bottomed (member_diff hf x.mem y.mem))
        (emTop _) h (decodeY _ y.mem)⟩
  · exact fun h => diff_emit_in hf hz (emBot _) (emTop _) _ h.1 h.2

/-- Kernel test. -/
lemma tk {z : G C} (hz : Bottomed z) (g : Value C A) (x : Em G A) (y : Em G B) :
    Emit z g (twist f x y).ker.val ↔ Emit z g x.val ∧ Emit z (f ∘ₑ g) y.val := by
  rw [val_ker, ker_in (twist f x y).mem, twist_in hf hz,
    show (Value.fst _ _ + f ∘ₑ Value.snd _ _) ∘ₑ Value.inr _ _ ∘ₑ g =
      f ∘ₑ g by funext; simp]
  rfl

/-- Port test. -/
lemma tp (x : Em G A) (y : Em G B) {g : Value B C} (hg : Quasi g) (z : Em G C) :
    Emit (twist f x y).port.val g z.val ↔
      Emit y.val g z.val ∧ Emit x.val (g ∘ₑ f) z.val := by
  rw [qport _ hg, val_twist hf, ← val_box, emit_act_iff]
  have t : Tiny ((g ∘ₑ Value.fst _ _) ∘ₑ (Gate.difference f).val - (-(g ∘ₑ f)).row g) := by
    convert hg.sub_mod (Value.snd A B) (f ∘ₑ Value.fst A B) using 1
    funext
    simp [sub_eq_add_neg, add_comm]
  rw [emit_congr (emBot _) (emTop _) t, qrow (hg.comp hf).neg hg,
    ← disp_eq_zero, disp_neg, disp_eq_zero, and_comm]

lemma tk_le (x : Em G A) (y : Em G B) (z : Em G A) :
    (twist f x y).ker ≤ z ↔ x ≤ z ∧ Emit z.val f y.val := by
  rw [← Em.emit_iff, tk hf (emBot _), Em.emit_iff, Value.comp_id]

lemma le_tp (x : Em G A) (y : Em G B) (z : Em G B) :
    z ≤ (twist f x y).port ↔ z ≤ y ∧ Emit x.val f z.val := by
  rw [← Em.emit_iff, tp hf _ _ Quasi.id, Em.emit_iff, Value.id_comp]

lemma emit_inf (x x' : Em G A) (y : Em G B) :
    Emit (x ⊓ x').val f y.val ↔ Emit x.val f y.val ∧ Emit x'.val f y.val := by
  have e : (x ⊓ x').val = (twist (Value.id _) x x').port.val := by
    rw [val_port, val_twist Quasi.id, grade_sort]
  rw [e, tp Quasi.id _ _ hf, Value.comp_id, and_comm]

end OAI.NumberTheory.HeckeWeil.Ent.ENProof
