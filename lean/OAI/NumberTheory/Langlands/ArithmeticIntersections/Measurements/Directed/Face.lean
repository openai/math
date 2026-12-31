module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.Law
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.LawBasic
import OAI.NumberTheory.Langlands.Tensor.SoftContinuity

/-!
# Face inequality for directed prices

A face of a tensor costs no more than the tensor. We use the price rules to
apply a large local-score penalty off the face, then continuity of soft max.
-/

public section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed

open scoped Ac Topology
open Tensor (Format soft tendsto_soft soft_mono soft_of_injective soft_singleton)
open Filter

variable {C : Ac.{0}} [Tensor C] {A B : Ports C} {good : C → Prop}
  {H : Type} [Zero H] {L : Type} {F : Format (H × ℝ) L}

theorem exists_on_layout {X : Type} (A B : Ports X) (F : Format (H × ℝ) L) :
    ∃ w, w.Nonempty ∧ A.On w ∧ B.On w ∧ F.On w := by
  classical
  let s (A : Ports X) : Finset (H × ℝ) := (Set.finite_range (fun i => (0, A.time i))).toFinset
  let w := insert (0, 0) (s A ∪ s B ∪ F.support)
  refine ⟨w, Finset.insert_nonempty _ _, ?_, ?_, F.on_support.mono ?_⟩
  · intro i
    have : (0, A.time i) ∈ s A := Set.Finite.mem_toFinset _ |>.mpr ⟨i, rfl⟩
    simp [w, this]
  · intro i
    have : (0, B.time i) ∈ s B := Set.Finite.mem_toFinset _ |>.mpr ⟨i, rfl⟩
    simp [w, this]
  · intro x hx; simp [w, hx]

private theorem face_limit {x y z : WithBot ℝ} {w : ℝ}
    (h : ∀ c : ℝ, x ≤ soft w (fun b : Bool => if b then y else z + ↑c)) :
    x ≤ y := by
  let f (z') := fun b : Bool => if b then y else z'
  have he : soft w (f ⊥) = y :=
    (soft_of_injective w (f := fun _ : Unit => y) (g := f ⊥)
      (fun _ => true) (fun _ _ _ => rfl) (fun _ => rfl) (by
        intro b hb
        cases b
        · rfl
        · exact (hb ⟨(), rfl⟩).elim)).symm.trans (soft_singleton _ _ ())
  rw [← he]
  refine le_of_tendsto_of_tendsto' (b := (atBot : Filter ℝ))
    tendsto_const_nhds
    (tendsto_soft (g := fun c => f (z + ↑c)) tendsto_const_nhds ?_) h
  intro b
  cases b
  · change Tendsto (fun c : ℝ => z + ↑c) atBot (𝓝 ⊥)
    apply tendsto_order.2
    refine ⟨fun _ h => (not_lt_bot h).elim, ?_⟩
    intro a ha
    cases a
    · exact (lt_irrefl _ ha).elim
    rename_i a
    cases z
    · simp
    · rename_i z
      filter_upwards [eventually_lt_atBot (a - z)] with c hc
      exact WithBot.coe_lt_coe.mpr (show z + c < a by rwa [add_comm, ← lt_sub_iff_add_lt])
  · exact tendsto_const_nhds

variable [Finite L] {p : Price C H} {s e : L → ℝ} {f : L → Mor A.obj B.obj}

/-- Projecting to a face cannot increase price. -/
theorem Price.Law.face_le (hp : p.Law good) (h : Allowed good A B F s f)
    (he : F.LocalSum e) (r : ℝ) (hr : ∀ i, f i ≠ 0 → r ≤ e i) :
    p.val A B F s ({i | e i = r}.indicator f) ≤ p.val A B F s f := by
  classical
  let k := {i | e i = r}.indicator f
  let g := {i | e i ≠ r}.indicator (-f)
  have hk : ∀ i, Runs A B (k i) := by
    intro i
    unfold k Set.indicator
    split
    · exact h.runs i
    · exact .zero _ _
  have hg : Allowed good A B F s g := { h with
    runs := fun i => by
      unfold g Set.indicator
      split
      · exact (h.runs i).neg
      · exact .zero _ _ }
  let fg := fun b : Bool => if b then f else g
  have hk' : (fun i => ∑ᶠ b, fg b i) = k := by
    funext i
    by_cases hi : e i = r <;> simp [finsum_eq_sum_of_fintype, fg, k, g, hi]
  obtain ⟨w, _, hA, hB, hF⟩ := exists_on_layout A B F
  refine face_limit (z := p.val A B F s g) (w := p.width w) fun c => ?_
  -- Penalize positive e−r enough to obtain any desired price shift on g.
  obtain ⟨m, hm, hc⟩ : ∃ m : ℝ, 0 ≤ m ∧ ∀ i, g i ≠ 0 → -c ≤ m * (e i + -r) := by
    refine ((eventually_ge_atTop 0).and (eventually_all.mpr fun i => ?_)).exists
    apply eventually_all.mpr
    intro hi
    simp [g] at hi
    have hi' : 0 < e i + -r := sub_pos.mpr ((hr i hi.2).lt_of_ne (Ne.symm hi.1))
    exact (tendsto_id.atTop_mul_const hi').eventually (eventually_ge_atTop _)
  let t := fun i => s i + -(m * (e i + -r))
  have ht : F.LocalSum t := h.scores.add (((he.add (.const _)).mul m).neg)
  have hall : Allowed good A B F t k := ⟨h.source, h.target, ht, hk⟩
  calc
    _ ≤ p.val A B F t k := hp.relax hall h.scores (fun _ _ _ _ _ => id) (by
      intro i hi
      simp [k] at hi
      simp [t, hi.1])
    _ ≤ soft (p.width w) (fun b => p.val A B F t (fg b)) := by
      rw [← hk']
      refine hp.sum_le fg w h.source h.target ht ?_ hA hB hF
      rintro (_ | _)
      · exact hg.runs
      · exact h.runs
    _ ≤ _ := soft_mono (by
      rintro (_ | _)
      · simpa [fg] using hp.erase hg some (.total (q := id) (fun _ _ _ _ _ => id))
          ht c (by
            rintro i hi _ ⟨⟩
            simpa only [t, add_le_add_iff_left] using neg_le.mp (hc i hi))
      · exact hp.relax h ht (fun _ _ _ _ _ => id) fun i hi =>
          add_le_of_nonpos_right (neg_nonpos.mpr (mul_nonneg hm (sub_nonneg.mpr (hr i hi)))))

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed
