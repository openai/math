module
public import OAI.NumberTheory.HeckeWeil.EN.LargeHeat

@[expose] public section
set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.HeckeWeil.Ent.ENProof

open AR

variable {s : Scale} {G : Geo s} {A B C D : Reg s}

/-- Label convention: input (a,b,c); output (d,a,c) with d=b-f(a). -/
def script (f : Value A B) (C : Reg s) :
    Gate (A ×ₑ B ×ₑ C) (B ×ₑ A ×ₑ C) :=
  ((Gate.assoc _ _ _).symm.trans ((Gate.difference f).prod (Gate.refl C))).trans
    (Gate.assoc _ _ _)

/-- Complementary grade. -/
def offset (x : G A) (f : Value A B) (y : G (B ×ₑ C)) : G B :=
  (grade ((script f C).act (x ⊗ₑ y))).1

lemma offset_witness (x : G A) (f : Value A B) (y : G (B ×ₑ C)) :
    grade ((script f C).act (x ⊗ₑ y)) = (offset x f y, witness x f y) := rfl

lemma offset_len (x : G A) (f : Value A B) (y : G (B ×ₑ C)) :
    len (offset x f y) + len (witness x f y) = len x + len y :=
  (grade_len ((script f C).act (x ⊗ₑ y))).trans (by rw [Gate.len_act, len_tensor])

lemma offset_size (x : G A) (f : Value A B) (y : G (B ×ₑ C)) :
    size (offset x f y) ^ 2 + size (witness x f y) ^ 2 ≤ size x ^ 2 + size y ^ 2 :=
  (grade_size ((script f C).act (x ⊗ₑ y))).trans (by rw [Gate.size_act, size_sq_tensor])

lemma offset_dist (x u : G A) (f : Value A B) (y v : G (B ×ₑ C)) :
    dist (offset x f y) (offset u f v) ^ 2 + dist (witness x f y) (witness u f v) ^ 2 ≤
      dist x u ^ 2 + dist y v ^ 2 := by
  simpa only [offset_witness, Gate.dist_act, dist_sq_tensor] using
    grade_dist ((script f C).act (x ⊗ₑ y)) ((script f C).act (u ⊗ₑ v))

lemma dist_witness (x z : G A) (f : Value A B) (y : G (B ×ₑ C)) :
    dist (witness x f y) (witness z f y) ≤ dist x z := by
  refine le_of_sq_le_sq ?_ dist_nonneg
  simpa using le_trans (le_add_of_nonneg_left (sq_nonneg _)) (offset_dist x z f y y)

lemma witness_split {x : G A} {f : Value A B} {y : G B} (h : Emit x f y) (z : G C) :
    offset x f (y ⊗ₑ z) = y ∧ witness x f (y ⊗ₑ z) = x ⊗ₑ z := by
  rw [← Prod.mk.injEq, ← offset_witness]
  simp [script, difference_emit h, grade_tensor]

variable [ProjLaw G]

lemma disp_witness (x : G A) (f : Value A B) (y : G (B ×ₑ C))
    (g : Value A D) (z : G D) :
    disp (witness x f y) (g ∘ₑ Value.fst _ _) z ≤ disp x g z := by
  apply (disp_grade2 ((script f C).act (x ⊗ₑ y)) _ z).trans
  rw [disp_act]
  exact (disp_fst ..).le

lemma after_witness {x : G A} (f : Value A B) (y : G (B ×ₑ C))
    {g : Value A D} {z : G D} (h : Emit x g z) :
    Emit (witness x f y) (g ∘ₑ Value.fst _ _) z :=
  (disp_nonpos ..).mp ((disp_witness ..).trans h.disp.le)

variable [EA G]

lemma witness_emit {x : G A} (f : Value A B) {y : G (B ×ₑ C)}
    {a b} (hl : Lower x a) (hy : Lower y a) (hu : Upper y b)
    (he : Emit y (Value.id _) y) :
    Lower (witness x f y) a ∧ Emit (witness x f y) (f.prod (Value.id _)) y := by
  have l := (hl.tensor hy).act (script f C)
  refine ⟨lower_grade2 l, row_grade l (Value.inl B C) _ hu ?_⟩
  rw [emit_act_iff,
    show (Value.inl B C).row (f.prod (Value.id _)) ∘ₑ (script f C).val =
      Value.snd _ _ by funext; simp [script]]
  exact he.snd _

/-- Extended test implies corresponding tests on grades, by row and column. -/
lemma witness_test {w : G (A ×ₑ C)} {f : Value A B} {y : G (B ×ₑ C)}
    {a b} (hl : Lower w a) (hu : Upper y b)
    (h : Emit w (f.prod (Value.id _)) y) :
    Emit (grade w).1 f (grade y).1 ∧ Emit (grade w).2 (Value.id _) (grade y).2 := by
  refine ⟨grade1 _ (col_grade hl hu h), target2 _ ?_⟩
  apply row_grade hl (Value.inl B C ∘ₑ f) _ hu
  rw [show (Value.inl B C ∘ₑ f).row (Value.inr _ _ ∘ₑ Value.id _) =
    f.prod (Value.id _) by funext; simp]
  exact h

variable [EmAPI]

/-- If the test `f` at the port probe is already satisfied, recover `x`
exactly as first grade of the witness output. In fact know all three outputs. -/
lemma witness_recovery {x : G A} {f : Value A B} {y : Em G (B ×ₑ C)}
    {a b} (hx : Lower x a) (hy : InCap a b y) (h : Emit x f y.port.val) :
    offset x f y.val = y.port.val ∧ grade (witness x f y.val) = (x, y.ker.val) := by
  let w := witness x f y.val
  have hi := (Em.upper_iff ..).mpr hy.2
  obtain ⟨l, e⟩ := witness_emit f hx ((Em.lower_iff ..).mpr hy.1) hi (member_self y.mem)
  have hlen : len y.ker.val ≤ len (grade w).2 := by
    rw [val_ker]
    exact len_le (witness_test l hi e).2
  have decr : len (offset x f y.val) + len (grade w).1 ≤ len y.port.val + len x := by
    have ly : len y.port.val + len y.ker.val = len y.val := by simpa using split_len y
    have lo : len (offset x f y.val) + len w = len x + len y.val := offset_len ..
    linarith [grade_len w]
  -- Comparison with a heated witness that splits explicitly.
  obtain ⟨t, ht, hw⟩ : ∃ t, 0 ≤ t ∧ b - a ≤ t := ⟨_, le_max_left .., le_max_right ..⟩
  have d := offset_dist x (shift x t) f y.val (heat y.val t)
  have ws := witness_split (h.shift t) y.ker.val
  rw [dist_comm y.val, dist_heat_self _ ht, heat_split hy ht hw, ws.1, ws.2] at d
  have d' := (add_le_add le_rfl (grade_dist w (shift x t ⊗ₑ y.ker.val))).trans d
  rw [grade_tensor] at d'
  simp only [dist_sq_shift_right, G.rate_eq, mul_pow, Real.sq_sqrt B.rate_nonneg, dist_self] at d'
  have q : dist (offset x f y.val) y.port.val ^ 2 +
      (dist (grade w).1 x ^ 2 + dist (grade w).2 y.ker.val ^ 2) = 0 := by
    apply le_antisymm _ (by positivity)
    linarith only [d', mul_le_mul_of_nonneg_left decr ht]
  rw [add_eq_zero_iff_of_nonneg (sq_nonneg _) (by positivity),
    add_eq_zero_iff_of_nonneg (sq_nonneg _) (sq_nonneg _)] at q
  simp only [sq_eq_zero_iff, dist_eq_zero] at q
  exact ⟨q.1, Prod.ext q.2.1 q.2.2⟩

end OAI.NumberTheory.HeckeWeil.Ent.ENProof
