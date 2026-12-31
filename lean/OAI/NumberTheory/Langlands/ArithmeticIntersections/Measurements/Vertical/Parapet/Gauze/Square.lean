module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.Stripe

/-!
Central squares.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical

namespace Parapet.Gauze

open scoped RealInnerProductSpace

abbrev Radius := {r : ℝ // 0 < r}
def box (r : Radius) : Cell Plane :=
  (Cell.halfCell 1 r.val r.prop.ne' ⊓ Cell.halfCell (-1) r.val r.prop.ne') ⊓
  stripe (neg_ne_zero.mpr r.prop.ne') r.prop.ne'

lemma box_mem (r : Radius) (q : Plane) : q ∈ box r ↔
    |q.re| < r.val ∧ |q.im| < r.val := by
  unfold box
  rw [abs_lt,abs_lt]
  simp
  intro _ _
  constructor <;> rintro ⟨_,_⟩ <;> constructor <;> linarith

lemma box_central (r : Radius) : (box r).IsCentral := (box_mem r _).mpr (by simp [r.prop])

lemma box_band (r : Radius) : (box r).CompactVert :=
  ⟨_,fun _ h => ((box_mem r _).mp h).2.le⟩

lemma box_mono : Monotone box := fun _ _ e _ h =>
  let ⟨x,y⟩ := (box_mem _ _).mp h
  (box_mem _ _).mpr ⟨x.trans_le e,y.trans_le e⟩

lemma box_refine (r : Radius) (ℓ : Plane) {d : ℝ} (hd : 0 < d) :
    ∃ s ≤ r, ∀ q ∈ box s, ⟪ℓ,q⟫ ≤ d := by
  have c : ContinuousAt (fun q => ⟪ℓ,q⟫) 0 := by fun_prop
  obtain ⟨t,tp,h⟩ := Metric.mem_nhds_iff.mp
    (c (Iic_mem_nhds (by change ⟪ℓ,0⟫ < d; simpa)))
  refine ⟨⟨min r.val (t/2), lt_min r.prop (half_pos tp)⟩, min_le_left r.val _,fun q hq => h ?_⟩
  rw [Metric.mem_ball,dist_zero_right]
  refine (Complex.norm_le_abs_re_add_abs_im q).trans_lt ?_
  obtain ⟨x,y⟩ := (box_mem _ _).mp hq
  exact (add_lt_add (lt_min_iff.mp x).2 (lt_min_iff.mp y).2).trans_eq (add_halves _)

end Parapet.Gauze

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical
