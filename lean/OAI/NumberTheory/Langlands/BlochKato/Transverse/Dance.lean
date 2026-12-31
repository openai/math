module

public import OAI.NumberTheory.Langlands.BlochKato.Transverse.Gram

/-!
# One finite simulation of a gesture
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.Transverse

open scoped RealInnerProductSpace

variable {m : Mesh} {E : Type} [CompleteLattice E] [Ranked E] [CutOK E]
variable {W T K J : Type} [Fintype W] [Fintype T] [Fintype K] [Fintype J]

def Hot (h : Curve m) (s : m.Index) := h.eval s.val ≠ 0 ∨ h.curv s ≠ 0

variable {a : J → Curve m} {h : Curve m}

structure Dance (E : Type) [CompleteLattice E] (a : J → Curve m) (h : Curve m)
    (W T K : Type) where
  w : W → K
  t : T → K
  B : CellFrame E W
  C : CellFrame E T
  common : B.push w = C.push t
  nn (s : m.Index) : 0 ≤ h.eval s.val
  /-- Slot values for the actual swing. -/
  x : J → W → ℝ
  /-- For cost approximation. -/
  fine : J → W → ℝ
  goal : W → Curve m
  echo : T → ℝ
  /-- Upper envelopes in common index. -/
  via : K → Curve m
  y : J → K → ℝ
  b : ℝ
  up (s : m.Index) (i) : (goal i).eval s.val ≤ (via (w i)).eval s.val
  top (j i) : x j i ≤ y j (w i)
  high (i) : echo i ≤ b
  aim (s) : Hot h s → ∀ i, (goal i).eval s.val = (via (w i)).eval s.val
  slot (j) : ⟪a j,h⟫ ≠ 0 → ∀ i, x j i = y j (w i)
  share (j) : ⟪a j,h⟫ ≠ 0 → ∃ u, fine j = u ∘ w

namespace Dance

variable (D : Dance E a h W T K)

def swing : Swing m E J where
  W := W
  T := T
  K := K
  w := D.w
  t := D.t
  west := D.B
  east := D.C
  common := D.common
  x := D.x
  y := D.y
  slots := D.top
  right s := decide (h.eval s.val ≠ 0)
  start i := D.goal i + D.b • h
  via i := D.via i + D.b • h
  finish i := D.via (D.t i) + D.echo i • h
  old s i := by simpa using D.up s i
  tighten s i := by simpa using mul_le_mul_of_nonneg_right (D.high i) (D.nn s)
  hold s hs i := by simpa using D.aim s (.inl (of_decide_eq_true hs)) i
  stay s hs i := by
    have e : h.eval s.val = 0 := by simpa using hs
    simp [e]

omit [Fintype J] in
lemma final (s : m.Index) :
    D.swing.final s = if h.eval s.val = 0 then D.B.point (viewRay D.goal s)
      else D.B.point (viewRay D.goal s) + (D.C.point D.echo).scale (h.eval s.val) := by
  simp only [Swing.final, swing, decide_eq_true_eq]
  by_cases e : h.eval s.val = 0
  · rw [ite_eq_right (not_not.mpr e), ite_eq_left e]
    apply congrArg; ext i; simp [viewRay,e]
  rw [ite_eq_left e, ite_eq_right e]
  have v : viewRay D.goal s = viewRay D.via s ∘ D.w := funext (D.aim s (.inl e))
  rw [v, ← CellFrame.point_push, D.common, CellFrame.point_push,
    ← D.C.point_scale _ (D.nn s), ← D.C.point_add]
  apply congrArg; ext i; simp [viewRay,mul_comm]

omit [Ranked E] [CutOK E] [Fintype W] [Fintype T] [Fintype K] in
lemma cross (i) :
    ⟪D.goal i - mixSlots a D.x i, h⟫ =
      ⟪D.via (D.w i) - mixSlots a D.y (D.w i), h⟫ := by
  rw [inner_sub_left, inner_sub_left]
  congr 1
  · rw [real_inner_comm, real_inner_comm h (D.via _),
      ← Curve.pair_eq_inner, ← Curve.pair_eq_inner]
    unfold Curve.pair
    apply Finset.sum_congr rfl; intro s _
    by_cases k : h.curv s = 0
    · simp [k]
    rw [D.aim s (.inr k)]
  · rw [mixSlots, mixSlots, sum_inner, sum_inner]
    apply Finset.sum_congr rfl; intro j _
    by_cases k : ⟪a j,h⟫ = 0
    · simp [real_inner_smul_left, k]
    rw [D.slot j k]

private lemma rect (x y z x' y' : Curve m) (b e : ℝ)
    (h : ⟪x-x',z⟫ = ⟪y-y',z⟫) :
    ‖x+b•z-x'‖^2 + ‖y+e•z-y'‖^2 - ‖y+b•z-y'‖^2 =
      ‖x-x'+e•z‖^2 := by
  rw [add_sub_right_comm x, add_sub_right_comm y, add_sub_right_comm y (b•z)]
  simp only [norm_add_sq_real, real_inner_smul_right, h]
  ring

def signal (x : J → W → ℝ) (p : W × T) :=
  D.goal p.1 - mixSlots a x p.1 + D.echo p.2 • h

omit [CutOK E] in
lemma cost {μ} (l : Linked D.B D.C D.w D.t μ) :
    D.swing.cost a = bill μ (D.signal D.x) := by
  unfold swing
  simp only [Swing.cost, Swing.leftMass, Swing.rightMass, bill, Pi.sub_apply,
    Function.comp_apply]
  rw [← l.west (fun i => ‖D.goal i + D.b • h - mixSlots a D.x i‖ ^ 2),
    ← l.east (fun i => ‖D.via (D.t i) + D.echo i • h - mixSlots a D.y (D.t i)‖ ^ 2),
    ← l.east (fun i => ‖D.via (D.t i) + D.b • h - mixSlots a D.y (D.t i)‖ ^ 2),
    ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl; intro p _
  by_cases k : μ p = 0
  · simp [k]
  rw [← l.eq p k, ← mul_add, ← mul_sub, rect _ _ _ _ _ _ _ (D.cross p.1)]
  rfl

lemma estimate :
    D.swing.cost a ≤
      (√(echoGram (script a) h
        (Sum.elim (fun s => D.B.point (viewRay D.goal s)) (fun j => D.B.point (D.fine j)))
        (D.C.point D.echo)) +
       ∑ j, ‖a j‖ * dist (D.B.point (D.fine j)) (D.B.point (D.x j)))^2 := by
  obtain ⟨μ,l⟩ := link_frames D.common
  let x := Sum.elim (viewRay D.goal) D.fine
  have gram : echoGram (script a) h (fun j => D.B.point (x j)) (D.C.point D.echo)
      = bill μ (D.signal D.fine) := by
    rw [l.echo]
    · simp only [x, mix_script]; rfl
    intro j hj
    obtain ⟨y,e⟩ : ∃ y, x j = y ∘ D.w := by
      cases j with
      | inl s =>
        have kn : h.curv s ≠ 0 := by simpa [script,inner_pick] using hj
        exact ⟨viewRay D.via s,funext (D.aim s (.inr kn))⟩
      | inr j => exact D.share j (by simpa [script] using hj)
    exact ⟨y ∘ D.t, by rw [e, ← CellFrame.point_push, ← CellFrame.point_push, D.common],
      fun _ _ k => by rw [e]; exact congrArg y k⟩
  have eq : Sum.elim (fun s => D.B.point (viewRay D.goal s)) (fun j => D.B.point (D.fine j)) =
      fun j => D.B.point (x j) := by funext j; cases j <;> rfl
  rw [eq, gram, D.cost l]
  have k := l.surcharge D.fine D.x a (D.signal D.x) (D.signal D.fine)
    (by intro p; simp only [signal,mixSlots,sub_smul, Finset.sum_sub_distrib]; abel)
  exact (Real.sqrt_le_iff.mp k).2

end Dance
end OAI.NumberTheory.Langlands.BlochKato.Transverse
