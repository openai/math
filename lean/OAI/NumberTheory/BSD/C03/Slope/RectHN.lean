module
public import OAI.NumberTheory.BSD.Cat.Grid.RectDefs
public import OAI.NumberTheory.BSD.Prob.Degree.Basic
import OAI.NumberTheory.BSD.C03.Slope.Staircase
import OAI.NumberTheory.BSD.Prob.Degree.Opt

/-!
# Tensor prefix calculus

`Rect.HN` says a triple of closed degrees on a rectangle satisfies
the strict staircase formula: the strict prefix at `t` is the join
of boxes of strict prefixes at `s`, `t - s`.

Here are its consequences:

* A useful induction principle reduces any closed predicate of
  prefixes (strict and weak) in the output to that predicate on
  boxes of strict prefixes — provided the predicate is closed under
  joining when it also holds of the meet.
* Prefix inequalities: boxes of prefixes map below prefixes, crosses
  above. With sharp choices of strict/weak.
* If the left degree is semistable, output prefixes are right
  cylinders.

We prove the staircase formula itself separately.
-/

public section
noncomputable section
set_option autoImplicit false

open OAI.NumberTheory.HeckeWeil.AR Filter
open scoped Topology

namespace OAI.NumberTheory.BSD.Rect

variable {L M P : Type*} [RankLat L] [RankLat M] [RankLat P]

/-- The strict staircase formula (including closedness assumptions). -/
structure HN (R : Rect L M P) (D : Degree L) (E : Degree M) (F : Degree P) : Prop where
  left : D.Closed
  right : E.Closed
  out : F.Closed
  strict (t : ℝ) : F.strict t = ⨆ s, R.box (D.strict s) (E.strict (t - s))

namespace HN

variable {R : Rect L M P} {D : Degree L} {E : Degree M} {F : Degree P}
  (h : R.HN D E F)
include h

theorem swap : R.swap.HN E D F where
  left := h.right
  right := h.left
  out := h.out
  strict t := by
    rw [h.strict]
    let f (s : ℝ) := R.box (D.strict (t - s)) (E.strict s)
    have surj : Function.Surjective (t - ·) := fun s => ⟨t - s, sub_sub_cancel t s⟩
    simpa only [f, sub_sub_cancel, swap_box] using surj.iSup_comp f

theorem induction (Q : P → Prop)
    (bot : Q ⊥)
    (box : ∀ s t, Q (R.box (D.strict s) (E.strict t)))
    (step : ∀ x y, Q x → Q y → Q (x ⊓ y) → Q (x ⊔ y))
    (cl : IsClosed {x | Q x})
    (t : ℝ) : Q (F.strict t) ∧ Q (F.weak t) := by
  have one (u : ℝ) : Q (F.strict u) := by
    simp only [h.strict, box_eq_inf]
    simp only [box_eq_inf] at box
    exact Staircase.closed Q Q
      (R.left_mono.comp_antitone h.left.antitone_strict)
      (R.right_mono.comp (h.right.antitone_strict.comp
        (show Antitone (u - ·) from fun _ _ hab => sub_le_sub_left hab u)))
      bot (fun _ => box _ _) (fun _ _ _ => box _ _) step cl
  exact ⟨one _, cl.mem_of_tendsto (h.out.tendsto_strict_left t) (.of_forall one)⟩

omit h in
private theorem left_limit (R : Rect L M P) {ι : Type*} {l : Filter ι} {x : ι → L} {z}
    (hx : Tendsto x l (𝓝 z)) :
    Tendsto (fun i => R.left (x i)) l (𝓝 (R.left z)) := by
  rw [tendsto_iff_dist_tendsto_zero] at hx ⊢
  simpa only [dist_eq_d1, d1_left, zero_mul] using hx.mul_const (len (⊤ : M))

theorem box_strict (s t : ℝ) :
    R.box (D.strict s) (E.strict t) ≤ F.strict (s + t) := by
  rw [h.strict]
  exact le_iSup_of_le s (by rw [add_sub_cancel_left])

theorem box_strict_weak (s t : ℝ) :
    R.box (D.strict s) (E.weak t) ≤ F.strict (s + t) := by
  rw [box_eq_inf]
  refine le_of_tendsto ((left_limit R (h.left.tendsto_strict_right s)).inf_nhds
    tendsto_const_nhds) ?_
  filter_upwards [self_mem_nhdsWithin] with r (hr : s < r)
  rw [← box_eq_inf, h.strict]
  refine le_iSup_of_le r (R.box_mono le_rfl (h.right.weak_le_strict ?_))
  rwa [sub_lt_iff_lt_add', add_lt_add_iff_right]

theorem box_weak_strict (s t : ℝ) :
    R.box (D.weak s) (E.strict t) ≤ F.strict (s + t) := by
  rw [add_comm]
  exact h.swap.box_strict_weak t s

omit h in
private theorem left_strike (s t : ℝ) :
    Tendsto (· + t) (𝓝[<] s) (𝓝[<] (s + t)) := by
  refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
    (tendsto_nhdsWithin_of_tendsto_nhds (tendsto_id.add_const t)) ?_
  filter_upwards [self_mem_nhdsWithin] with r (hr : r < s)
  exact add_lt_add_left hr t

theorem box_weak (s t : ℝ) :
    R.box (D.weak s) (E.weak t) ≤ F.weak (s + t) := by
  rw [box_eq_inf]
  refine le_of_tendsto_of_tendsto
    ((left_limit R (h.left.tendsto_strict_left s)).inf_nhds tendsto_const_nhds)
    ((h.out.tendsto_strict_left (s + t)).comp (left_strike s t))
    (.of_forall fun r => ?_)
  simp only [Function.comp_apply, ← box_eq_inf]
  exact h.box_strict_weak r t

theorem cross_strict (s t : ℝ) :
    F.strict (s + t) ≤ R.cross (D.strict s) (E.strict t) := by
  rw [h.strict]
  refine iSup_le fun r => ?_
  rcases le_total s r with hsr | hrs
  · exact (R.box_le_left ..).trans
      ((R.left_mono (h.left.antitone_strict hsr)).trans (R.left_le_cross ..))
  · have : t ≤ s + t - r := by rwa [le_sub_iff_add_le', add_le_add_iff_right]
    exact (R.box_le_right ..).trans
      ((R.right_mono (h.right.antitone_strict this)).trans (R.right_le_cross ..))

theorem cross_weak_strict (s t : ℝ) :
    F.weak (s + t) ≤ R.cross (D.weak s) (E.strict t) :=
  le_of_tendsto_of_tendsto
    ((h.out.tendsto_strict_left (s + t)).comp (left_strike s t))
    ((left_limit R (h.left.tendsto_strict_left s)).sup_nhds tendsto_const_nhds)
    (.of_forall fun r => h.cross_strict r t)

theorem cross_strict_weak (s t : ℝ) :
    F.weak (s + t) ≤ R.cross (D.strict s) (E.weak t) := by
  rw [add_comm, ← swap_cross]
  exact h.swap.cross_weak_strict t s

theorem cross_weak (s t : ℝ) :
    F.weak (s + t) ≤ R.cross (D.weak s) (E.weak t) :=
  (h.cross_weak_strict s t).trans (R.cross_mono le_rfl (h.right.strict_le_weak t))

variable {s : ℝ}

theorem strict_le_right (hx : D.strict s = ⊥) (t : ℝ) :
    F.strict (s + t) ≤ R.right (E.strict t) := by
  simpa only [hx, cross_bot_left] using h.cross_strict s t

theorem weak_le_right (hx : D.strict s = ⊥) (t : ℝ) :
    F.weak (s + t) ≤ R.right (E.weak t) := by
  simpa only [hx, cross_bot_left] using h.cross_strict_weak s t

theorem right_le_strict (hx : D.weak s = ⊤) (t : ℝ) :
    R.right (E.strict t) ≤ F.strict (s + t) := by
  simpa only [hx, box_top_left] using h.box_weak_strict s t

theorem right_le_weak (hx : D.weak s = ⊤) (t : ℝ) :
    R.right (E.weak t) ≤ F.weak (s + t) := by
  simpa only [hx, box_top_left] using h.box_weak s t

theorem strict_right (hx : D.strict s = ⊥) (hy : D.weak s = ⊤) (t : ℝ) :
    F.strict t = R.right (E.strict (t - s)) := by
  simpa only [add_sub_cancel] using (h.strict_le_right hx (t - s)).antisymm
    (h.right_le_strict hy (t - s))

theorem weak_right (hx : D.strict s = ⊥) (hy : D.weak s = ⊤) (t : ℝ) :
    F.weak t = R.right (E.weak (t - s)) := by
  simpa only [add_sub_cancel] using (h.weak_le_right hx (t - s)).antisymm
    (h.right_le_weak hy (t - s))

end HN
end OAI.NumberTheory.BSD.Rect
