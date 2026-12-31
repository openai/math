module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Reel.Theater.Show
import OAI.NumberTheory.Langlands.LMS.Basic

/-!
# Padding a system of readings

This lets us work with literal arrows without pads, requiring
specific slack for terminal errors between charts: components
must agree unless the pole has the same color as that terminal.
Here we pad by the row of the input, with color the input value,
so these errors are absorbed by a small shift.
-/

public noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Reel

namespace Theater

open CategoryTheory.Langlands

open BLine Jensen Set Filter

variable {K : Type} [NontriviallyNormedField K] [IsUltrametricDist K]
open BL BF
open scoped Ac

variable {C : Ac.{0}} [Abel C] [TauDepth C] [Measured C] [LocalCore C]
  [SemTensor C] [TailTensor C] [LMS.CompletionTheory.{0}]
variable {A B D : Row (FB C)} {ι : Type}

section
omit [LMS.CompletionTheory]

lemma pad_seq (f : Wire A B) (g : Wire B D) (E : Row (FB C)) :
    pad f E ≫ₐ pad g E = pad (f ≫ₐ g) E :=
  ((tRight _).map_seq f g).symm

lemma pad_sub (f g : Wire A B) (E : Row (FB C)) :
    pad f E - pad g E = pad (f - g) E :=
  ((tRight _).map_sub f g).symm

/-- Typical target: jet origin tensored with input. -/
@[expose] def head (A : Row (FB C)) (L : BL D.obj) : BL (A * D).obj :=
  (base _).tensor L

lemma pad_sends_head (f : Wire A B) {ε} (h : Bound f ε) (L : BL D.obj) :
    Sends (pad f D) (head A L) ((head B L).move ε) := by
  unfold head
  rw [← tensor_move_left]
  exact ((bound_iff ..).mp h).tensor (by intro y hy; rwa [run_aid])

lemma pad_bound (f : Wire A B) {ε} (h : Bound f ε) (E : Row (FB C)) :
    Bound (pad f E) ε :=
  (bound_iff ..).mpr (by
    simpa only [head, tensor_base] using! pad_sends_head f h (base E.obj))

end

@[expose] def wiggle (d : ℝ) (f g : Wire A B) : ℝ :=
  gap (bring (f - g) (shift 0 d) (shift 0 (-d))) (shift 0 (-d))

lemma wiggle_pad (d : ℝ) (f g : Wire A B) (D : Row (FB C)) :
    wiggle d (pad f D) (pad g D) = wiggle d f g := by
  unfold wiggle
  rw [pad_sub]
  symm
  rw [← (FB.system C).gap_mul_left (y := (0 : FB.system C D)), bring_mul]
  simp only [LMS.shift_mul, LMS.mul_zero_zero]

lemma gap_le_wiggle (f g : Wire A B) {d} {Z} (h : Z ≤ top A d) :
    gap (bring f (A.point Z) (shift 0 (-d))) (bring g (A.point Z) (shift 0 (-d))) ≤
      wiggle d f g := by
  let L := top B (-d)
  let G := push g Z L
  let W := push (f - g) (top A d) L
  have u : Sends f Z (W ⊔ G) := by
    simpa using ((sends_push (f - g) (top A d) L).mono h le_sup_left).add
      ((sends_push g Z L).mono le_rfl le_sup_right)
  have p := (push_le ..).mpr ⟨u, (le_push g Z L).trans le_sup_right⟩
  unfold wiggle
  rw [← point_top, ← point_top, bring_point, bring_point, bring_point]
  rw [B.gap_point, B.gap_point, gap_eq_bGap, gap_eq_bGap]
  apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr B.dim_pos.le)
  refine ((len C).bGap_mono p le_rfl).trans ?_
  rw [Length.bGap_sup]
  exact (len C).bGap_mono le_rfl (le_push ..)

variable {α : Type}

/-- Jet reading kit (unpadded). -/
structure Jets (T : Theater K (FB.system C)) (b : Box K) (V : Set (BLine K)) (x : K)
    (spots exterior H : Set K) (color : K → α)
    (w : ι → K) (p : ι → Wire B A)
    (f : K → Wire A B) (d ε : ℝ) : Prop where
  terminal_spots : ∀ i, w i ∈ spots
  pins : ∀ i, Bound (p i) 0
  bound : ∀ z ∈ spots, Bound (f z) ε
  charts : ∀ y ∈ interior b.set, ∃ W, IsOpen W ∧ y ∈ W ∧ W ⊆ interior b.set ∧
    ∃ g, (T.onStage W).Plays g ∧ (∀ z, Bound (g z) ε) ∧
      ∀ z ∈ spots, pt z ∈ W → ∀ i, color z ≠ color (w i) →
        f z ≫ₐ p i = g z ≫ₐ p i
  performance (l : List exterior) :
    ∃ (D : Row (FB C)) (v : K → Wire D A),
      (T.onStage V).Plays v ∧ (∀ z, Bound (v z) 1) ∧
      (∃ i : Wire A D, Bound i 0 ∧ i ≫ₐ v x = aid _ ∧
        ∀ t, i ≫ₐ v (w t) = f x ≫ₐ p t) ∧
      (∀ a ∈ l, ∃ i : Wire A D, Bound i 0 ∧ i ≫ₐ v x = 0 ∧
        ∀ t, i ≫ₐ v (w t) = f a ≫ₐ p t) ∧
      ∀ z ∈ H, ∃ t, color z = color (w t) ∧ wiggle d (v z) (v (w t)) ≤ ε


variable {T : Theater K (FB.system C)} {b : Box K} {V : Set (BLine K)} {x : K}
  {spots exterior H : Set K} {L : K → BL D.obj} {w : ι → K} {p : ι → Wire B A}
  {f : K → Wire A B} {d ε : ℝ}

lemma Jets.kit (j : T.Jets b V x spots exterior H L w p f d ε)
    (e : 0 ≤ ε) (e1 : ε ≤ 1) :
    T.Kit b V x spots exterior H (fun z => head A (L z)) w (fun t => pad (p t) D)
      (fun t => shift (head A (L (w t))) ε) (fun z => pad (f z) D) d ε where
  terminal_spots := j.terminal_spots
  slack_lo i := (shift_zero _).symm.trans_le (shift_mono_right _ e)
  slack_hi i := by
    rw [Row.point_shift, gap_shift_self, max_eq_left e, LMS.mass, one_mul]
  bound z hz := (pad_bound _ (j.bound z hz) _).mono e1
  charts y hy := by
    obtain ⟨_, o, yv, s, g, plays, k, matchEq⟩ := j.charts y hy
    refine ⟨_, o, yv, s, _, plays.padded_right _, fun z => (pad_bound _ (k z) _).mono e1,
      fun z hz zw i => ?_⟩
    rw [Mor.sub_seq, pad_seq, pad_seq]
    by_cases a : L z = L (w i)
    · rw [a]
      exact (pad_sends_head _ (by simpa using (j.bound z hz).seq (j.pins i)) _).sub
        (pad_sends_head _ (by simpa using (k z).seq (j.pins i)) _)
    · rw [matchEq z hz zw i a, sub_self]
      intro y _
      rw [run_zero]
      exact BL.zero_mem _
  performance l := by
    obtain ⟨_, v, plays, k, ⟨i, h, q, r⟩, ext, near⟩ := j.performance l
    refine ⟨_, _, plays.padded_right D, fun z => pad_bound _ (k z) _,
      ⟨_, pad_bound _ h D, ?_, fun t => by rw [pad_seq, pad_seq, r]⟩,
      fun a ha => ?_, fun z hz => ?_⟩
    · rw [pad_seq, q]
      exact (tRight _).map_aid _
    · obtain ⟨i, h, q, r⟩ := ext a ha
      refine ⟨_, pad_bound _ h D, ?_, fun t => by rw [pad_seq, pad_seq, r]⟩
      rw [pad_seq, q]
      exact (tRight _).map_zero ..
    · obtain ⟨t, a, n⟩ := near z hz
      exact ⟨t, by rw [a], fun _ h => (gap_le_wiggle _ _ h).trans (by rwa [wiggle_pad])⟩

lemma point_head (A : Row (FB C)) (L : BL D.obj) :
    (A * D).point (head A L) = (FB.system C).mul 0 (D.point L) := by
  rw [head, Row.point_tensor, Row.point_base]

end Theater

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Reel
