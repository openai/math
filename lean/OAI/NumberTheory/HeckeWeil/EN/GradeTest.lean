module
public import OAI.NumberTheory.HeckeWeil.EN.GradeGeometry

@[expose] public section
set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.HeckeWeil.Ent.ENProof

open Filter Topology AR

variable {s : Scale} {G : Geo s} {A B C : Reg s}

lemma tendsto_disp {ι : Type*} {l : Filter ι} {x : ι → G A} {y : ι → G B}
    {a : G A} {b : G B} (hx : Tendsto x l (𝓝 a)) (f : Value A B) (hy : Tendsto y l (𝓝 b)) :
    Tendsto (fun i => disp (x i) f (y i)) l (𝓝 (disp a f b)) :=
  ((disp_continuous_both f).tendsto _).comp (hx.prodMk_nhds hy)

lemma lower_linear {x : G A} {a} (hx : Lower x a) (f : Value A B)
    (hf : ∀ i u v, f i (u + v) = f i u + f i v) : Emit x f (anchor a) :=
  hx.arrow.comp (emit_anchor f le_rfl) hf

variable [ProjLaw G]

lemma disp_grade1 (x : G (A ×ₑ B)) (f : Value A C) (y : G C) :
    disp (grade x).1 f y ≤ disp x (f ∘ₑ Value.fst _ _) y := by
  apply le_of_tendsto (tendsto_disp (tendsto_grade x).fst_nhds _ tendsto_const_nhds)
  filter_upwards [eventually_ge_atTop 0] with t ht
  rw [← disp_shift _ _ _ t]
  simp only [gradeApprox, shift_shift, neg_add_cancel, shift_zero]
  exact (disp_split_fst ..).trans (disp_heat_fst _ _ _ ht)

lemma disp_grade2 (x : G (A ×ₑ B)) (f : Value B C) (y : G C) :
    disp (grade x).2 f y ≤ disp x (f ∘ₑ Value.snd _ _) y := by
  apply le_of_tendsto' (tendsto_disp (tendsto_grade x).snd_nhds _ tendsto_const_nhds)
  intro t
  exact (disp_split_snd ..).trans (disp_heat_left ..)

lemma disp_target1 (x : G C) (f : Value C A) (y : G (A ×ₑ B)) :
    disp x f (grade y).1 ≤ disp x (Value.inl _ _ ∘ₑ f) y := by
  apply le_of_tendsto (tendsto_disp tendsto_const_nhds _ (tendsto_grade y).fst_nhds)
  filter_upwards [eventually_ge_atTop 0] with t ht
  rw [← disp_shift _ _ _ t]
  simp only [gradeApprox, shift_shift, neg_add_cancel, shift_zero]
  exact (disp_split_target_fst ..).trans (disp_heat_right _ _ _ ht)

lemma disp_target2 (x : G C) (f : Value C B) (y : G (A ×ₑ B)) :
    disp x f (grade y).2 ≤ disp x (Value.inr _ _ ∘ₑ f) y := by
  apply le_of_tendsto' (tendsto_disp tendsto_const_nhds _ (tendsto_grade y).snd_nhds)
  intro t
  exact (disp_split_target_snd ..).trans (disp_heat_inr ..)

lemma grade1 {x : G (A ×ₑ B)} (f : Value A C) {y : G C}
    (h : Emit x (f ∘ₑ Value.fst _ _) y) : Emit (grade x).1 f y :=
  (disp_nonpos ..).mp ((disp_grade1 ..).trans h.disp.le)

lemma target1 {x : G C} (f : Value C A) {y : G (A ×ₑ B)}
    (h : Emit x (Value.inl _ _ ∘ₑ f) y) : Emit x f (grade y).1 :=
  (disp_nonpos ..).mp ((disp_target1 ..).trans h.disp.le)

lemma lower_grade1 {x : G (A ×ₑ B)} {a} (hx : Lower x a) :
    Lower (grade x).1 a :=
  grade1 _ (lower_linear hx _ (by intros; rfl))

lemma upper_grade1 {x : G (A ×ₑ B)} {a} (hx : Upper x a) :
    Upper (grade x).1 a :=
  target1 _ (hx.emit _)

lemma grade2 {x : G (A ×ₑ B)} (f : Value B C) {y : G C}
    (h : Emit x (f ∘ₑ Value.snd _ _) y) : Emit (grade x).2 f y :=
  (disp_nonpos ..).mp ((disp_grade2 ..).trans h.disp.le)

lemma target2 {x : G C} (f : Value C B) {y : G (A ×ₑ B)}
    (h : Emit x (Value.inr _ _ ∘ₑ f) y) : Emit x f (grade y).2 :=
  (disp_nonpos ..).mp ((disp_target2 ..).trans h.disp.le)

lemma lower_grade2 {x : G (A ×ₑ B)} {a} (hx : Lower x a) :
    Lower (grade x).2 a :=
  grade2 _ (lower_linear hx _ (by intros; rfl))

lemma upper_grade2 {x : G (A ×ₑ B)} {a} (hx : Upper x a) :
    Upper (grade x).2 a :=
  target2 _ (hx.emit _)

/-! ## Sums -/

/-- Row test bound for grading the source. Upon heating the first part,
its row contribution `f` becomes free to emit by `hx` and `hy`. -/
lemma disp_row_grade' {x : G (A ×ₑ B)} (f : Value A C) (g : Value B C)
    {a} (hx : Emit x (f ∘ₑ Value.fst _ _) (anchor a)) {y : G C} {b} (hy : Upper y b) :
    disp (grade x).2 g y ≤ disp x (f.row g) y := by
  apply le_of_tendsto (tendsto_disp (tendsto_grade x).snd_nhds _ tendsto_const_nhds)
  filter_upwards [eventually_ge_atTop 0, eventually_ge_atTop (b - a)] with t ht ht'
  apply (disp_split_snd (heat x t) g y).trans
  have hf : Emit (heat x t) (f ∘ₑ Value.fst _ _) (shift (anchor a) t) :=
    (disp_nonpos ..).mp ((disp_heat_fst _ _ _ ht).trans hx.disp.le)
  rw [shift_anchor] at hf
  rw [show g ∘ₑ Value.snd A B = f.row g - f ∘ₑ Value.fst _ _ by funext; simp]
  apply (disp_sub ..).trans
  rw [(hf.trans (hy.mono (by linarith))).disp, add_zero]
  exact disp_heat_left ..

/-- Dual column test bound for grading the target: heat all the source
and the first part of the target, making the second-part emission free. -/
lemma disp_col_grade' {x : G C} (f : Value C (A ×ₑ B))
    {a} (hx : Emit x (Value.snd _ _ ∘ₑ f) (anchor a)) {y : G (A ×ₑ B)} {b} (hy : Upper y b) :
    disp x (Value.fst _ _ ∘ₑ f) (grade y).1 ≤ disp x f y := by
  apply le_of_tendsto (tendsto_disp tendsto_const_nhds _ (tendsto_grade y).fst_nhds)
  filter_upwards [eventually_ge_atTop 0, eventually_ge_atTop (b - a)] with t ht ht'
  rw [← disp_shift _ _ _ t]
  simp only [gradeApprox, shift_shift, neg_add_cancel, shift_zero]
  apply (disp_split_target_fst ..).trans
  rw [show Value.inl A B ∘ₑ Value.fst _ _ ∘ₑ f =
      f - Value.inr A B ∘ₑ Value.snd _ _ ∘ₑ f by funext; ext <;> simp]
  apply (disp_sub ..).trans
  apply add_le_of_le_of_nonpos
  · exact disp_heat_right _ _ _ ht
  · apply (disp_heat_inr ..).trans
    have hh := hx.shift t
    rw [shift_anchor] at hh
    exact (hh.comp ((hy.mono (by linarith)).emit _) (by simp)).disp.le

variable [EA G]

lemma disp_row_grade {x : G (A ×ₑ B)} {a} (hx : Lower x a)
    (f : Value A C) (g : Value B C) {y : G C} {b} (hy : Upper y b) :
    disp (grade x).2 g y ≤ disp x (f.row g) y :=
  disp_row_grade' f g (hx.emit_anchor _) hy

lemma row_grade {x : G (A ×ₑ B)} {a} (hx : Lower x a)
    (f : Value A C) (g : Value B C) {y : G C} {b} (hy : Upper y b)
    (h : Emit x (f.row g) y) : Emit (grade x).2 g y :=
  (disp_nonpos ..).mp ((disp_row_grade hx f g hy).trans h.disp.le)

lemma disp_col_grade {x : G C} {a} (hx : Lower x a)
    (f : Value C (A ×ₑ B)) {y : G (A ×ₑ B)} {b} (hy : Upper y b) :
    disp x (Value.fst _ _ ∘ₑ f) (grade y).1 ≤ disp x f y :=
  disp_col_grade' f (hx.emit_anchor _) hy

lemma col_grade {x : G C} {a} (hx : Lower x a)
    {f : Value C (A ×ₑ B)} {y : G (A ×ₑ B)} {b} (hy : Upper y b)
    (h : Emit x f y) : Emit x (Value.fst _ _ ∘ₑ f) (grade y).1 :=
  (disp_nonpos ..).mp ((disp_col_grade hx f hy).trans h.disp.le)

end OAI.NumberTheory.HeckeWeil.Ent.ENProof
