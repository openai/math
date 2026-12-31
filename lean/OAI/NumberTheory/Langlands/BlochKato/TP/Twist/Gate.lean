module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Twist.RotorMesh
public import OAI.NumberTheory.Langlands.BlochKato.TP.Twist.CollapseAnchor

/-!
# The two cutoff maps
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Twist

open Script Extra MPoly Grid

variable {C : Ac.{0}} [Abel C] [Measured C] {A : Anch} {μ : Type}
  {g : Grid C (Context A (Option μ))}
  (F : Frame g 1)

omit [Measured C] in
lemma image_fin (x : g.Actor) (J : Finset ℕ) (f : ℕ → g.Slice) :
    x.image (J.sup f) = J.sup (fun i => x.image (f i)) := by
  induction J using Finset.induction_on with
  | empty => simp [Actor.image_bot]
  | insert _ _ _ ih => rw [Finset.sup_insert, Finset.sup_insert, Actor.image_sup, ih]

namespace Frame
variable [Finite μ]

def gate (r : ℝ) : Part → g.Actor
  | .all => 1
  | .lhs => F.left r
  | .rhs => F.right r

lemma keeps_gate (r j) : Keeps (F.gate r j) := by
  cases j with
  | all => intro _ _ h; rwa [gate, Actor.one_apply]
  | lhs => exact F.keeps_left r
  | rhs => exact F.keeps_right r

lemma commute_gate (r j) {x} (h : F.level x) : Commute (F.gate r j) x := by
  cases j with
  | all => exact Commute.one_left _
  | lhs => exact F.commute_left r h
  | rhs => exact F.commute_right r h

lemma gate_lane (r j z I) :
    (F.gate r j).image (F.atMark (lane z I)) ≤ F.atMark (lane z I) := by
  cases j with
  | all => rw [gate, Actor.image_one]
  | lhs => exact (F.left_lane ..).trans (F.atMono (lane_mono _ (clipL_le ..)))
  | rhs => exact (F.right_lane ..).trans (F.atMono (lane_mono _ (clipR_le ..)))

variable {s : SplitSpec μ} {D : Setting}

lemma gate_kill (h : s.Thin D) (k z) {i} (hi : i < s.d + 2) {j} (hj : j ≠ Part.all)
    (hn : i ∉ (s.aim k).set j) :
    (F.gate (s.mid k) j).image (F.atMark (lane z (s.swatch D i))) = ⊥ := by
  apply le_bot_iff.mp (Actor.image_le_iff.mpr _)
  intro y hy
  cases j with
  | all => contradiction
  | lhs =>
    have hi : k < i := Nat.le_of_not_gt (fun e => hn (Finset.mem_range.mpr e))
    exact F.left_kill (F.lane_region _ (s.swatch_back D hi) hy)
  | rhs =>
    have hi : i < k := lt_of_not_ge (fun e => hn (Finset.mem_Icc.mpr ⟨e, by omega⟩))
    exact F.right_kill (F.lane_region _ (h.swatch_fore hi) hy)

lemma gate_hit (h : s.Thin D) (k j z) :
    (F.collapse D * F.gate (s.mid k) j).image
      (F.perch s D (z + post (s.firstFee D))) ≤
      ((s.aim k).set j).sup (fun i =>
        F.ledge D (z + post (s.budget D) + (s.aim k).mark j i)) := by
  by_cases hj : j = .all
  · rw [hj, gate, mul_one, Aim.set, Finset.sup_singleton]
    exact F.exit_perch h z
  have e : (s.aim k).mark j = s.cell := by cases j <;> first | rfl | contradiction
  rw [e]
  apply le_trans (Actor.image_mono _ (F.perch_mesh ..))
  rw [image_fin]
  refine Finset.sup_le fun i hi => ?_
  replace hi := Finset.mem_range.mp hi
  rw [Actor.image_mul]
  by_cases hm : i ∈ (s.aim k).set j
  · refine le_trans (le_trans ?_ (F.exit_lane h z (s.cell i))) (Finset.le_sup
      (f := fun i => F.ledge D (z + post (s.budget D) + s.cell i)) hm)
    exact (F.collapse D).image_mono ((F.gate_lane ..).trans (F.atMono (lane_mono _ (h.swatch_le hi))))
  · rw [F.gate_kill h k _ hi hj hm, Actor.image_bot]
    exact bot_le

end Frame
end OAI.NumberTheory.Langlands.BlochKato.TP.Twist
