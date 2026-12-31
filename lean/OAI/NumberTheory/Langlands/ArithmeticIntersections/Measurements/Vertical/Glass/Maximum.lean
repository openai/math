module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.Glass.Hop
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.Glass.Fit
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.Glass.Memory
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Literal.Helpers
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.Glass.Movement
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.Glass.Pane.Absorb
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.Glass.Release
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.Glass.Edge
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Oscillator.QuoteCaps

/-!
Default bound (first with damping on all power indices), by a discrete maximum principle
on moving vertical gates.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.Glass

open OC Oscillator Literal Filter

variable {p : ℕ} [Fact p.Prime] {s : Scale} {N L : Type}

variable {M : Osc p L} {R : ℝ → L → L → Prop}

/-- Only cuts matter. -/
private def relevant (M : Osc p L) (R : ℝ → L → L → Prop) (t : ℝ) (l l' : L) :=
  t ∈ cuts M → R t l l'

private theorem relevant_good (hm : M.Good R) : M.Good (relevant M R) := by
  refine ⟨hm.toValid,?_⟩
  intro o l l' h
  by_cases ho : o ∈ M.dom
  · exact hm.control o (h (Finset.mem_image_of_mem _ ho))
  · simp [Osc.delta_outside ho]

variable [Finite L] [Process] {c : LocalScene p N} {A : State c.D.data L}
  {T : Stamp c.s p N L} {G : Gate c.s p L} {cost : ℝ}

private theorem hop (hm : M.Good R) (ht : T.Legal M)
    (hg : Fit M G c.frame (fun _ _ ↦ True) cost)
    (d : Penalty) (q : Caps) {y} (hy : Hop M G.time y) :
    ValidAt c M d q T (move G y) ∧
      ∃ H : Gate c.s p L, H.time = y ∧ Fit M H c.frame (R (min G.time y)) cost ∧
        c.frame.capGate c.reader M d q T (move G y) ≤ c.frame.dampGate c.reader M d T H := by
  let P : Pane := ⟨decide (y < G.time),bank M G.time y,0⟩
  have hs : P.bank ⊆ M.dom := Finset.filter_subset _ _
  have ha : P.At M y := fun _ h ↦ (Finset.mem_filter.mp h).2
  refine Pane.absorb (G := move G y) d q c.readerLaw hm.toValid ht hs ha
    (fun _ ↦ rfl) (fun _ ↦ rfl) hg.1.grade ?_ hg.1.tame (.base P M d hm.toValid hs)
    ((fitsChart_iff hm.toValid _ _).mpr hg.2.1) ?_
  · filter_upwards [hg.1.here] with i hi l t b a
    exact hy.uses hm.toValid (hi l t b a)
  · filter_upwards [hg.2.2] with i hi l l' h t b a
    exact (hy.control hm h _ _).mp (hi l l' trivial t b a)

variable [Nontrivial N] [Helpers] {d : Penalty} {r : L → L → Prop}

private theorem on_grid
    (hm : M.Good R) (ht : T.Legal M)
    (hd : ∀ o ∈ M.dom, (d o).isSome)
    (hg : Fit M G c.frame r cost)
    (ha : Realized A) (hk : Keeps c A G.time r)
    (g : Grid M) (hn : G.time ∈ g.nodes)
    (adj : ∀ x y, g.Adj x y → Keeps c A y (R (min x y))) :
    A.val * c.frame.dampGate c.reader M d T G ≤
      (A.val * c.frame.damp c.reader M d T).shift cost := by
  rw [← Probe.mul_shift]
  refine Probe.le_iff.mpr fun bg ↦ ?_
  obtain ⟨a,ea⟩ := ha.eval bg
  rw [ea,ea]
  let v (H) := (c.frame.dampGate c.reader M d T H).eval a
  let F (x : ℝ) := ⨆ H : Gate c.s p L,
    ⨆ (_ : H.time = x ∧ Fit M H c.frame (fun _ _ ↦ True) cost), v H
  have bound {H : Gate c.s p L} {x r} (e : H.time = x) (h : Fit M H c.frame r cost)
      (k : Keeps c A x r) : v H ≤ F x := by
    subst x
    obtain ⟨I,hi,hf,le⟩ := release d hm.toValid ht h k
    have : v H ≤ v I := by simpa only [ea] using Probe.eval_mono le bg
    exact this.trans (le_iSup₂_of_le I ⟨hi,hf⟩ le_rfl)
  refine (bound rfl hg hk).trans (g.maximum F _ ?_ ?_ ?_ hn)
  · intro x
    obtain ⟨z,hz⟩ := Process.growth c.readerLaw hm.toValid ht d hd x cost a
    exact lt_of_le_of_lt (iSup₂_le fun H h ↦ hz H h.1 h.2.1 h.2.2.1) (EReal.coe_lt_top z)
  · intro x hx
    refine iSup₂_le fun H h ↦ Probe.eval_mono
      (edge d hm.toValid ht h.2 (by rw [h.1,hx])) a
  · intro x W y hy hadj
    refine iSup₂_le ?_
    rintro H ⟨rfl,hH⟩
    simp only [v, Frame.dampGate, Probe.eval_iSup]
    refine iSup_le fun q ↦ ?_
    have got b := hop hm ht hH d q (g.hop (hadj b))
    refine (movement W hm.toValid ht hH.1 hy (fun b ↦ (got b).1) a).trans (W.mix_mono ?_)
    intro b
    obtain ⟨I,e,h,le⟩ := (got b).2
    exact (Probe.eval_mono le a).trans (bound e h (adj _ _ (hadj b)))

private theorem maximum
    (hm : M.Good R) (ht : T.Legal M)
    (hd : ∀ o ∈ M.dom, (d o).isSome)
    (hg : Fit M G c.frame r cost)
    (ha : Realized A) (hk : Keeps c A G.time r)
    (keys : ∀ x ∈ cuts M, Keeps c A x (R x)) :
    A.val * c.frame.dampGate c.reader M d T G ≤
      (A.val * c.frame.damp c.reader M d T).shift cost := by
  refine Probe.le_of_le_shift fun ε he ↦ ?_
  obtain ⟨δ,hδ,hd'⟩ := tiny (height L * (cuts M).card) he
  obtain ⟨g,hn,near⟩ := Grid.exists_fine M G.time hδ
  obtain ⟨B,hb,hab,noon,cheap⟩ := copy_many
    (cuts M) id g.after R ha keys (δ := δ) (by
      intro i hi
      obtain ⟨hl,hr⟩ := near i hi
      rw [id,abs_le]
      constructor <;> linarith)
  have adj x y (h : g.Adj x y) : Keeps c B y (relevant M R (min x y)) := by
    by_cases hc : min x y ∈ cuts M
    · have : Keeps c B y (R (min x y)) := by
        rcases le_total x y with hle|hle
        · have k := noon _ hc
          rwa [h.2,max_eq_right hle] at k
        · rw [min_eq_right hle] at hc ⊢
          exact (keys _ hc).mono hab
      obtain ⟨k,hk',h'⟩ := this
      exact ⟨k,fun l _ ↦ hk' l,h'⟩
    · exact keeps_free fun _ _ h' ↦ (hc h').elim
  have le : B.val ≤ A.val.shift ε :=
    cheap.trans (Probe.shift_mono le_rfl (EReal.coe_le_coe_iff.mpr hd'))
  calc
    _ ≤ B.val * c.frame.dampGate c.reader M d T G := by gcongr
    _ ≤ _ := (on_grid (relevant_good hm) ht hd hg hb (hk.mono hab) g hn adj).trans (by
      rw [Probe.shift_shift,add_comm, ← Probe.shift_shift, ← Probe.shift_mul A.val]
      gcongr)

/-- A gate at default grades. If a finite memory knows all oscillator
transitions and the gate (each in its own chart), adding the gate raises the
price by at most its default cost. -/
theorem at_default
    (hm : M.Good R) (ht : T.Legal M) (d : Penalty)
    (hg : Fit M G c.frame r cost)
    (ha : Realized A) (hk : Keeps c A G.time r)
    (keys : ∀ x ∈ cuts M, Keeps c A x (R x)) :
    A.val * c.frame.dampGate c.reader M d T G ≤
      (A.val * c.frame.damp c.reader M d T).shift cost := by
  rw [Frame.dampGate,Probe.mul_iSup]
  refine iSup_le fun q ↦ ?_
  rw [← Frame.capGate_fill c.readerLaw hm.toValid ht hg.1]
  calc
    _ ≤ A.val * c.frame.dampGate c.reader M (Penalty.fill d q) T G := by
      gcongr
      unfold Frame.dampGate
      exact le_iSup_of_le q le_rfl
    _ ≤ _ := (maximum hm ht (Penalty.full_fill d q M) hg ha hk keys).trans (by
      apply Probe.shift_mono _ le_rfl
      gcongr
      exact Frame.damp_lower c.readerLaw hm.toValid ht (Penalty.lower_fill hm.toValid q))

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.Glass
