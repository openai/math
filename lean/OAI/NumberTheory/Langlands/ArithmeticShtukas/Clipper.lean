module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Edges
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Mixer.MoodLimits

/-!
# The clipping principle

A long trial compatible on one edge has small *absolute* error
on the other short edge if its relative error decreases to zero.
This second edge inherits mood by subtraction. Thus on passage
to the limit we have the desired short-window mood.
-/

public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas

open CategoryTheory.Langlands

open scoped Ac
open Cyc Rack Filter Topology

variable {C : Ac.{0}} [Abel C] [TauDepth C] {A : FB C}

@[expose] def tip (j : Side) (a b : ℝ) (L : BL A) : BL A :=
  match j with
  | .pos => head L a
  | .neg => rear L b

private def rev : Side → Side
  | .pos => .neg
  | .neg => .pos

private lemma mono_tip (j : Side) (a b : ℝ) : Monotone (tip (A := A) j a b) := by
  cases j
  · exact head_mono
  · exact rear_mono

variable [Measured C]

private lemma rk_tip (j : Side) (a b : ℝ) (L : BL A) :
    rk (tip j a b L) + rk (tip (rev j) b a L) = rk L := by
  cases j
  · exact rk_edges L a
  · rw [add_comm]; exact rk_edges L b

private lemma gap_tip (j : Side) (a b : ℝ) (L M : BL A) :
    gap (tip j a b L) (tip j a b M) + gap (tip (rev j) b a L) (tip (rev j) b a M) ≤ gap L M := by
  unfold gap
  rw [sub_add_sub_comm,rk_tip, ← rk_tip j a b (L ⊓ M)]
  exact sub_le_sub_left (add_le_add (rk_mono ((mono_tip ..).map_inf_le ..))
    (rk_mono ((mono_tip ..).map_inf_le ..))) _

private lemma dist_tip (j : Side) (a b : ℝ) (L M : BL A) :
    rdist (tip j a b L) (tip j a b M) +
      rdist (tip (rev j) b a L) (tip (rev j) b a M) ≤ rdist L M := by
  rw [rdist,rdist,add_add_add_comm]
  exact add_le_add (gap_tip ..) (gap_tip ..)

variable {p : ℕ} [Fact p.Prime]

omit [Measured C] in
lemma modest_win {a : ℝ} (ha : 0 ≤ a) (W : ∀ z : K p, Sb (win (a*v z) A)) :
    Mixer.Modest (fun z => BL.ofSb (W z)) := by
  refine ⟨a, fun z hz => ?_⟩
  have u := mul_nonneg ha hz.vpos.le
  refine ⟨BL.le_ofSb u _,(BL.ofSb_le _).trans ?_⟩
  simpa using BL.move_mono (L := BL.base A) le_rfl u

section
variable [LocalCore C] [SemTensor C] [TailTensor C] [LMS.CompletionTheory.{0}]
    [Subsingleton (Eval C)]

private lemma cadence {M : Mixer p C} (vM : M.Valid) {x : K p → BL A}
    (h : M.Mood x) (j : Side) (a b : ℝ) :
    M.Cadence j (fun z => tip j (a*v z) (b*v z) (x z)) := by
  cases j
  · simp only [tip,head,← neg_mul]
    exact h.pos.sup (Mixer.Mood.base.move vM _).pos
  · exact Mixer.Mood.base.neg.inf (h.move vM b).neg

end

variable [LengthComplete C] [GenericKit.{0}]

private lemma tip_lamp (j : Side) {a b d : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hd : d = a+b)
    (x : Sb (gen C A)) : tip j a b (lamp x d) = lamp x a := by
  have h : a ≤ d := by linarith
  cases j
  · exact head_lamp x ha h
  · rw [show b = d-a by linarith]
    exact rear_lamp x h

variable [LocalCore C] [SemTensor C] [TailTensor C] [LMS.CompletionTheory.{0}]
    [Subsingleton (Eval C)] [NatTransferWorks.{0,0}]

theorem mood_clip {M : Mixer p C} (vM : M.Valid)
    {x : K p → Sb (gen C A)} (j : Side) (L : ℝ → K p → BL A)
    (mood : ∀ a : ℝ, 0 < a → M.Mood (L a))
    (slope : ∀ a : ℝ, 0 < a → ∃ c, ∀ z, Good z → rk (L a z) = c * v z)
    (compat : ∀ a b : ℝ, 0 < a → 0 ≤ b → ∀ z, Good z →
      tip j (a*v z) (b*v z) (L (a+b) z) = L a z)
    (r : ℝ → ℝ)
    (hr : ∀ a : ℝ, 0 < a → ∀ z, Good z →
      rdist (lamp (x z) (a*v z)) (L a z) = (r a * a) * v z)
    (dec : AntitoneOn r (Set.Ioi 0))
    (lim : Tendsto r atTop (𝓝 0))
    (b : ℝ) (hb : 0 ≤ b) :
    M.Mood (fun z => lamp (x z) (b*v z)) := by
  apply Mixer.Mood.of_approx vM (modest_win hb _)
  intro ε hε
  have e : ∀ᶠ a in atTop, r a * b < ε :=
    (lim.mul_const b).eventually (gt_mem_nhds (by rwa [zero_mul]))
  obtain ⟨a,small,ha⟩ := (e.and (eventually_gt_atTop 0)).exists
  have hd := add_pos_of_pos_of_nonneg ha hb
  obtain ⟨c,h⟩ := slope _ hd
  obtain ⟨c',h'⟩ := slope _ ha
  refine ⟨_,(cadence vM (mood _ hd) (rev j) b a).mood vM (c-c') ?_,fun z hz => ?_⟩
  · intro z hz
    rw [sub_mul, ← h z hz, ← h' z hz,eq_sub_iff_add_eq', ← compat a b ha hb z hz, rk_tip]
  · have k := dist_tip j (a*v z) (b*v z) (lamp (x z) ((a+b)*v z)) (L (a+b) z)
    have u := mul_nonneg ha.le hz.vpos.le
    have t := mul_nonneg hb hz.vpos.le
    rw [tip_lamp _ u t (add_mul ..),tip_lamp _ t u (d := (a+b)*v z) (by ring),
      compat _ _ ha hb z hz, hr _ ha z hz, hr _ hd z hz] at k
    apply le_of_add_le_add_left (k.trans _)
    rw [← add_mul]
    exact mul_le_mul_of_nonneg_right
      ((mul_le_mul_of_nonneg_right (dec ha hd (le_add_of_nonneg_right hb)) hd.le).trans
        (by rw [mul_add]; exact add_le_add le_rfl small.le)) hz.vpos.le

end OAI.NumberTheory.Langlands.ArithmeticShtukas
