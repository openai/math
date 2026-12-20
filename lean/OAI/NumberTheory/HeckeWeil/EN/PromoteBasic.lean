module
public import OAI.NumberTheory.HeckeWeil.EN.EmLaws

@[expose] public section
set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.HeckeWeil.Ent.ENProof

open AR

variable {s : Scale} {G : Geo s} {A B C : Reg s}

/-- Difference input. -/
def diff (x : G A) (f : Value A B) (y : G B) : G (B ×ₑ A) :=
  (Gate.difference f).act (x ⊗ₑ y)

/-- Complementary grade for promotion, used to compute costs. -/
def residue (x : G A) (f : Value A B) (y : G B) : G B :=
  (grade (diff x f y)).1

section
variable (x : G A) (f : Value A B) (y : G B)

lemma residue_promote :
    grade (diff x f y) = (residue x f y, promote x f y) := rfl

lemma residue_len : len (residue x f y) + len (promote x f y) = len x + len y := by
  exact (grade_len (diff x f y)).trans (by rw [diff, Gate.len_act, len_tensor])

lemma defect_eq : defect x f y = len y - len (residue x f y) := by
  unfold defect
  rw [grade_entropy]
  exact neg_add_eq_sub ..

lemma promote_len : len (promote x f y) - len x = defect x f y := by
  rw [defect_eq]; linarith [residue_len x f y]

lemma residue_size :
    size (residue x f y) ^ 2 + size (promote x f y) ^ 2 ≤ size x ^ 2 + size y ^ 2 :=
  (grade_size (diff x f y)).trans (by rw [diff, Gate.size_act, size_sq_tensor])

lemma residue_dist (u : G B) :
    dist (residue x f y) u ^ 2 + dist (promote x f y) x ^ 2 ≤
      dist (diff x f y) (u ⊗ₑ x) ^ 2 := by
  simpa only [residue_promote, grade_tensor] using grade_dist (diff x f y) (u ⊗ₑ x)

lemma residue_disp :
    dist (residue x f y) y ^ 2 + dist (promote x f y) x ^ 2 ≤ disp x f y ^ 2 :=
  (residue_dist ..).trans (by rw [dist_comm, diff, difference_dist])

lemma promote_dist : dist (promote x f y) x ≤ disp x f y :=
  le_of_sq_le_sq ((le_add_of_nonneg_left (sq_nonneg _)).trans (residue_disp ..)) (disp_nonneg ..)

lemma promote_size :
    size (promote x f y) ^ 2 - size x ^ 2 ≤ 2 * disp x f y * size y := by
  have h : dist (residue x f y) y ≤ disp x f y :=
    le_of_sq_le_sq ((le_add_of_nonneg_right (sq_nonneg _)).trans (residue_disp ..))
      (disp_nonneg ..)
  have e : size y ≤ dist (residue x f y) y + size (residue x f y) := by
    rw [dist_comm]; exact dist_triangle ..
  nlinarith [residue_size x f y, size_nonneg y, sq_nonneg (size y - size (residue x f y))]

/-- Incoming test by carry. The added value on the old second
factor depends also on the current first label. -/
lemma incoming_diff (z : G C) (g : Value C A) (h : Value C B) :
    disp z (h.pair g) (diff x f y) ≤ disp z g x +
      disp (z ⊗ₑ x) (fun i p => h i p.1 + f i (p.2 + g i p.1) - f i p.2) y := by
  let k : Value (C ×ₑ A) B := fun i p => h i p.1 + f i (p.2 + g i p.1) - f i p.2
  have d := Trip.assoc ≫ₑ (Trip.act (Gate.difference f) (x ⊗ₑ y)).right z
  apply (d.symm ≫ₑ Trip.shear _ k _ ≫ₑ (Trip.shear z g x).left _ ≫ₑ d).finish
  · dsimp [k]; exact le_of_eq (by ring)
  · apply Gate.ext
    intro i p
    ext <;> simp [k, -Equiv.addRight_add]; abel

variable [ProjLaw G]

lemma incoming_promote (g : Value C A) (z : G C) :
    disp z g (promote x f y) ≤
      disp z g x + disp (z ⊗ₑ x) (fun i p => f i (p.2 + g i p.1) - f i p.2) y :=
  (disp_target2 z g (diff x f y)).trans (by simpa using! incoming_diff x f y z g 0)

lemma disp_promote (g : Value A C) (z : G C) :
    disp (promote x f y) g z ≤ disp x g z := by
  apply (disp_grade2 (diff x f y) g z).trans
  rw [diff, disp_act]
  exact (disp_fst ..).le

end

lemma after_promote [ProjLaw G] {x : G A} (f : Value A B) (y : G B)
    {g : Value A C} {z : G C} (h : Emit x g z) : Emit (promote x f y) g z :=
  (disp_nonpos ..).mp ((disp_promote ..).trans h.disp.le)

lemma entropy_sub_ker (x : G (A ×ₑ B ×ₑ C)) :
    entropy (grade x).2 ≤
      entropy ((Gate.assoc _ _ _).act ((Gate.swap _ _).act x)) := by
  rw [← entropy_pad (grade x).2 (grade x).1]
  refine entropy_le _ _ (fun t => ?_)
  rw [show reading G B (C ×ₑ A) t =
    (Gate.assoc _ _ _).act (reading G B C t ⊗ₑ 0) by simp [reading],
    Gate.dist_act, Gate.dist_act, ← Gate.act_swap, ← Gate.act_swap (grade x).1,
    Gate.dist_act, Gate.dist_act]
  exact dist_grade_left ..

/-- Test defect for `g` with probe `z` can only decrease after promotion.
Adjoin `z` as spectator on kernel side; the difference reading for `g` is
there, so its entropy can only decrease on grading. -/
lemma defect_promote [ProjLaw G] (x : G A) (f : Value A B) (y : G B)
    (g : Value A C) (z : G C) :
    defect (promote x f y) g z ≤ defect x g z := by
  have h := entropy_sub_ker (((Gate.refl _).prod (Gate.difference g)).act
    ((Gate.assoc _ _ _).act (diff x f y ⊗ₑ z)))
  rw [grade_pair, grade_spectator, residue_promote] at h
  unfold defect
  apply add_le_add _ le_rfl
  apply h.trans
  rw [diff, show (Gate.difference f).act (x ⊗ₑ y) ⊗ₑ z =
    ((Gate.difference f).prod (.refl _)).act ((x ⊗ₑ y) ⊗ₑ z) by simp]
  simp only [← Gate.act_trans]
  let p := ((Gate.last A B C).trans ((Gate.difference g).prod (.refl _))).trans
    (.assoc _ _ _)
  rw [entropy_congr _ _ p (by simp [p, Gate.last])]
  simp [p, entropy_pad]

/-- Success of promotion. Use row: `b` can be emitted to `y`,
and equals `(b - f(a)) + f(a)`. -/
lemma emit_promote [ProjLaw G] [EA G]
    {x : G A} {a} (hx : Lower x a) (f : Value A B) {y : G B} (hy : Lower y a)
    {b} (hi : Upper y b) (he : Emit y (Value.id _) y) :
    Emit (promote x f y) f y := by
  have l : Lower (diff x f y) a := (hx.tensor hy).act _
  apply row_grade l (Value.id B) f hi
  rw [diff, emit_act_iff, show (Value.id B).row f ∘ₑ (Gate.difference f).val =
      Value.snd _ _ by funext; simp]
  exact he.snd _

lemma residue_out [ProjLaw G] {x : G A} {f : Value A B} {y u : G B}
    (h : Emit x f u) (k : Emit y (Value.id _) u) :
    Emit (residue x f y) (Value.id _) u := by
  apply grade1
  rw [diff, emit_act_iff,
    show (Value.id _ ∘ₑ Value.fst _ _) ∘ₑ (Gate.difference f).val =
      (-f).row (Value.id _) by funext; simp [add_comm]]
  exact h.neg.row k

lemma residue_in [ProjLaw G] (x : G A) (f : Value A B) {y : G B}
    (he : Emit y (Value.id _) y) : Emit y (Value.id _) (residue x f y) := by
  apply target1
  apply (disp_nonpos ..).mp
  apply (incoming_diff x f y y 0 (Value.id _)).trans
  have h := he.fst x
  simp only [Value.id_comp] at h
  simp only [Pi.zero_apply, add_zero, add_sub_cancel_right, Value.id_apply, disp_zero, zero_add]
  exact h.disp.le

end OAI.NumberTheory.HeckeWeil.Ent.ENProof
