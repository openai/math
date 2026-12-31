module

public import OAI.ArithmeticGeometry.Langlands.Viaduct.Badge.Spin.Dance
import OAI.ArithmeticGeometry.Langlands.Viaduct.Badge.Spin.Count.Tally
import OAI.ArithmeticGeometry.Langlands.Viaduct.Badge.Spin.Ticket

/-!
# Build a dance from a finite predictor
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.ArithmeticGeometry.Langlands.Viaduct.Badge

open scoped symmDiff
open Mosaic NumberTheory.Langlands.Grid MeasureTheory Function

namespace Spin

variable {r : Word → ℝ} {μ : Measure Pattern}

private def tail : Pattern → Pattern := Mosaic.read id Nat.succ

private def frozen (p : Word) := (p.inks.image Prod.fst).erase 0

private def key (p : Word) (z : Pattern) (e : p.inks) := z e.val.1 (e.val.2 - 1)

private lemma soap (M : ArrayLaw r μ) (p : Word) (k) :
    Washable μ (key p ⁻¹' {k}) := by
  have := M.prob
  have eq : key p ⁻¹' {k} = ⋂ e : p.inks, blink (e.val.1, e.val.2 - 1) (k e) := by
    ext
    simp [funext_iff, key, blink]
  rw [eq]
  exact Washable.iInter fun _ => Washable.bit M _ _

private lemma stable (p : Word) (avoid : (0, 0) ∉ p.inks)
    (g) (z) (h : key p (turn (frozen p) g (tail z)) = key p (tail z)) :
    z ∈ p.eval light → turn (frozen p) g z ∈ p.eval light := by
  apply p.eval_rel_inks (fun s t => z ∈ s → turn (frozen p) g z ∈ t)
    (fun _ => trivial) id (fun u v => Or.imp u v) (fun u v => And.imp u v)
  rintro ⟨i, _|j⟩ he hz
  · have hi : i ∈ frozen p :=
      Finset.mem_erase.mpr ⟨by rintro rfl; contradiction, Finset.mem_image_of_mem _ he⟩
    change z (shift _ _ i) 0 = true
    rw [shift_fixed _ _ hi]
    exact hz
  · exact (congrFun h ⟨_, he⟩).trans hz

private def mask (F g : Finset ℕ) (p : Word) : Word :=
  .inf p (twirl F g p)

private lemma even_mask (F g : Finset ℕ) (p : Word)
    {L : Type} [CompleteLattice L] (x : Edge → L) :
    (mask F g p).eval (x ∘ Prod.map (shift F g) id) =
    (mask F g p).eval x := by
  have twice : (fun i => (x ∘ Prod.map (shift F g) id) (Prod.map (shift F g) id i)) = x := by
    funext ⟨i, j⟩
    simp [shift_square F g i]
  simp only [mask, twirl, Expr.eval, Expr.eval_paint, twice]
  exact inf_comm ..

private lemma hit_event (F g : Finset ℕ) (p : Word) :
    (hit p (shift F g)).eval light =
      (tail ⁻¹' p.eval light) ∩ light (0, 0) ∩ (turn F g ⁻¹' light (0, 0)) := by
  rw [tail, preimage_word]
  rfl

/-- Use `p` predicting entry (0, 0). Choose a greedy script on tail
columns preserving enough bits for this predictor. The disjointness
ensures the error incurred before AND after the turn is still small
(`Count.win`). Approximate each event by a positive mask word,
symmetrized under its corresponding turn (`Washable.mirror`). -/
theorem dancing (M : ArrayLaw r μ) : Rhythm r := by
  have := M.prob
  intro a ha
  obtain ⟨p, avoid, err⟩ := M.recover (0, 0) true a ha
  let F := frozen p
  obtain ⟨s, small⟩ := greedy M F (soap M p) a ha
  let b := a / ((Fintype.card s.I : ℝ) + 1)
  have hb : 0 < b := by unfold b; positivity
  choose q hq using fun i => (s.clean i).mirror M F _ (s.inv i) b hb
  let w (i) := mask F (s.g i) (q i)
  have count : Count μ s.E (fun i => (w i).eval light) a := by
    refine ⟨s.disj, fun i => (s.clean i).meas, small, ?_⟩
    refine (Finset.sum_le_card_nsmul _ _ b (fun i _ => (hq i).le)).trans ?_
    rw [nsmul_eq_mul, Finset.card_univ]
    have eq : ((Fintype.card s.I : ℝ) + 1) * b = a := mul_div_cancel₀ _ (by positivity)
    linarith
  obtain ⟨l, r', hl, hr, mv⟩ := swatches F (Finset.notMem_erase _ _) s.A
  refine ⟨{
    I := s.I
    left := l
    right := r'
    red := hl
    blue := hr
    step := fun i => shift F (s.g i)
    square := fun _ => shift_square _ _
    move := fun i => mv _ (s.odd i)
    piece := w
    keep := fun _ => even_mask _ _ _
    budget := ?_
    fill := ?_
    win := ?_
  }⟩
  · simp_rw [← M.word]
    exact count.budget
  · rw [← M.word, eval_gather]
    exact count.fill
  · rw [← M.word, ← M.word, eval_gather]
    simp_rw [hit_event]
    have pre : MeasurePreserving tail μ μ :=
      M.exchange _ _ injective_id Nat.succ_injective
    have full := count.pre pre (fun _ => (word_clopen _).isOpen.measurableSet)
    refine full.win _ (fun _ => turn_preserving F M _) ?_ (light (0, 0)) _ ?_ ?_ err.le
    · intro i
      exact congrArg (tail ⁻¹' ·) (s.inv i)
    · intro i z hz
      exact stable p avoid _ _ (s.keep i (tail z) hz)
    · exact (word_clopen p).isOpen.measurableSet.symmDiff (light_clopen _).isOpen.measurableSet

end Spin

end OAI.ArithmeticGeometry.Langlands.Viaduct.Badge
