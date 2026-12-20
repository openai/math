module
public import OAI.NumberTheory.HeckeWeil.EN.RankFusion

@[expose] public section
set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.HeckeWeil.Ent.ENProof

open AR

variable {s : Scale} {G : Geo s}

section
variable [EA G] [EmAPI] [ProjLaw G]

lemma fresh_balanced {A B : Reg s} {x : G A} (hx : Lower x 0)
    {f : Value A B} (hf : Balanced f) {y : Em G B} (hy : 0 ≤ y) (h : Emit x f y.val) :
    len y ≤ len x ∧ size y ≤ size x := by
  obtain ⟨K, e, rfl⟩ := hf.via_gate
  let z := e.act x
  have ez : Emit (grade z).1 (Value.id _) y.val :=
    grade1 _ ((emit_act_iff ..).mpr h)
  rw [← e.len_act, ← e.size_act]
  constructor
  · have hz := len_nonneg (lower_grade2 (hx.act e))
    rw [← grade_len, ← Em.len_val]
    exact le_add_of_le_of_nonneg (len_le ez) hz
  · exact le_of_sq_le_sq
      ((le_add_of_nonneg_right (sq_nonneg _)).trans (fresh ez hy) |>.trans
        ((le_add_of_nonneg_right (sq_nonneg _)).trans (grade_size z))) (size_nonneg _)

lemma fresh_chord {A B C : Reg s} {x : G A} (hx : Lower x 0)
    {f : Value A B} {g : Value B C} (hg : Quasi g) (hf : Balanced (g ∘ₑ f))
    {y : G B} (h : Emit x f y)
    {r : unitInterval} (hr : 0 < r) {z : Em G C} (hz : 0 ≤ z)
    (hc : chord 0 y r = (pull 0 g z).val) :
    len y ≤ len x ∧ size y ≤ size x := by
  have l := lower_zero.chord hx r
  have e := (emit_origin f).chord h r
  rw [hc, emit_pull hg l] at e
  obtain ⟨L, M⟩ := fresh_balanced l hf hz e
  have m : size (pull 0 g z) ≤ size z := by
    have m := dist_pull hg 0 z (anchor 0)
    rw [pull_anchor hg, anchor_zero, anchor_zero] at m
    exact m
  have r' : 0 < (r : ℝ) := hr
  constructor
  · have k := (len_pull_zero hg hz).trans L
    rw [← Em.len_val, ← hc, len_chord, len_chord, len_zero, len_zero] at k
    simpa [r'] using k
  · have k := m.trans M
    rw [← Em.size_val, ← hc] at k
    simpa [r'] using k

end

open Gate in
lemma defect_le_entropy {A D B K} (x : G A) (g : Value A D) (t : G D) (y : G B)
    (e : Gate B (D ×ₑ K)) (f : Value (A ×ₑ D) B)
    (h : ∀ i a d b, (e i (b + f i (a, d))).1 = (e i b).1 + (g i a - d)) :
    defect x g t ≤ len t + entropy (e.act y) + Real.sqrt D.rate * disp (x ⊗ₑ t) f y := by
  -- Joint reading (b, d-g(a)) on joint label ((a,d), b).
  let w := (x ⊗ₑ t) ⊗ₑ y
  let p := ((swap _ B).trans ((Gate.refl _).prod (difference g))).trans (assoc _ _ _).symm
  let r := (shear (Value.fst D K ∘ₑ e.val)).symm
  let q := p.trans (r.prod (.refl _))
  -- Same joint reading: (b, d-g(a) - π(b)).
  have hq := entropy_sub (q.act w)
  simp only [← act_trans] at hq
  rw [← entropy_congr_gate w p q r (by simp [q])] at hq
  -- On RHS, reading b and reading π(b+f) respectively.
  let read := ((swap (A ×ₑ D) B).trans (e.prod (.refl _))).trans (.assoc _ _ _)
  rw [entropy_congr w _ (swap _ _) (by simp [q, p, r]),
    entropy_congr_gate w _ ((shear f).trans read) (negGate D) (by
      intro i ad
      obtain ⟨⟨a, d⟩, b⟩ := ad
      simp [q, p, r, read, h]
      abel)] at hq
  have cost := (abs_le.mp
    (entropy_abs (read.act w) (read.act ((shear f).act w)))).1
  rw [Gate.dist_act] at cost
  simp [p, w, read, entropy_extend, entropy_pad] at hq cost
  unfold defect Ent.disp Gate.disp
  linarith

end OAI.NumberTheory.HeckeWeil.Ent.ENProof
