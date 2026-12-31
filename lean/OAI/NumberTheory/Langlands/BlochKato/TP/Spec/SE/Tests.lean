module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Spec.SE.Trials.Numerators

/-!
# From finite trials to spectral tests
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.BlochKato.TP.Spec.SE



open Filter

variable {ι T σ : Type} [Fintype ι] {K : ℝ} {B : T → Band ι} {E : Set (Word T)}
    {P : σ → Rect ι} (N : Trials K B E P)

namespace Trials

def solution : PreSolution N.R (Band ι) T σ where
  d := N.d
  shift := offset K
  cut := N.cut
  above b := N.hi.cell (-b)
  below := N.lo.cell
  box := N.boxGauge.cell
  atom := N.letter
  var := N.input

theorem valid : N.solution.Valid B E where
  sq := N.sq
  above_zero x := by
    change N.hi.Cap (-0) x
    rw [neg_zero]
    exact N.high_zero x
  above_anti _ h := N.hi.growing (neg_le_neg h)
  below_mono _ h := N.lo.growing h
  box_mono := N.boxGauge.growing
  box_inter h h' := N.boxed_inf h h'
  above_mul := by
    intro a b x y _ _ hx hy
    change N.hi.Cap (-(a+b)) _
    rw [neg_add]
    exact N.hi.prod hx hy
  below_mul _ _ := N.lo.prod
  box_mul := N.boxGauge.prod
  cut_nonpos := N.cut_nonpos
  cut_lo _ := N.cut_low _
  cut_hi _ := N.cut_high _
  cut_box a _ _ h := N.cut_box h a
  d_lo := N.d_spot.1
  d_box := N.d_spot.2
  atom_lo t := (N.letter_spot t).1
  atom_box t := (N.letter_spot t).2
  equation := N.equation
  clear_cut := N.clear_cut
  on_lo hb p k := (N.quiet_numer p k).on_lo hb
  on_hi hb p k := (N.quiet_numer p k).on_hi hb

theorem output (q : Rect ι) (p : Term T σ)
    (h : ∀ᶠ i in N.l, (N.s i).Hits K q p) (k : ℕ)
    (hin : N.solution.In (k+p.weight) q.lo q.hi q.box (N.d^k * N.numer p)) :
    N.d^k * N.numer p = 0 :=
  (N.fixes (shifted K q (k+p.weight)) ((N.packed_iff ..).mpr hin)).symm.trans (N.paid q p h k)

end Trials

/-- Choose trials also paying for finitely many degenerate guards at a time. -/
theorem net_exists (h : HasTrials K B E)
    [Fintype σ] {τ : Type} [Fintype τ]
    (Q : τ → Rect ι) (terms : τ → Term T σ)
    (hbudget : (∑ j, (Q j).mass) < ∑ i, (P i).mass) :
    ∃ n : Trials K B E P, ∀ j i, (n.s i).Hits K (Q j) (terms j) := by
  classical
  let I := ℕ × Finset ({q : Rect ι // q.lo = q.hi} × Term T σ)
  have haux (i : I) :
      ∃ s : Trial ι T σ, s.M = (i.1 : ℝ) + 1 ∧ s.Fits K B E P ∧
        (∀ j, s.Hits K (Q j) (terms j)) ∧
        ∀ z ∈ i.2, s.Hits K z.1.val z.2 := by
    let Q' : τ ⊕ i.2 → Rect ι := Sum.elim Q (fun z => z.val.1.val)
    let terms' : τ ⊕ i.2 → Term T σ := Sum.elim terms (fun z => z.val.2)
    have hb : (∑ j, (Q' j).mass) < ∑ i, (P i).mass := by
      have hz : (∑ z : i.2, (Q' (.inr z)).mass) = 0 := by
        apply Finset.sum_eq_zero
        intro z _
        change z.val.1.val.mass = 0
        simp [Rect.mass, z.val.1.property]
      rw [Fintype.sum_sum_type, hz, add_zero]
      exact hbudget
    obtain ⟨s,hM,hf,hits⟩ := h σ _ P Q' terms' hb ((i.1 : ℝ)+1) (by positivity)
    exact ⟨s,hM,hf,fun j => hits (.inl j), fun z hz => hits (.inr ⟨z,hz⟩)⟩
  choose s hM hf ho hg using haux
  refine ⟨⟨I,atTop,inferInstance,s,hf,?_,?_⟩,fun j i => ho i j⟩
  · intro m
    obtain ⟨n, hn⟩ := exists_nat_gt m
    filter_upwards [eventually_ge_atTop ((n,∅) : I)] with i hi
    rw [hM]
    exact lt_add_of_lt_of_nonneg (hn.trans_le (Nat.cast_le.mpr hi.1)) zero_le_one
  · intro q hq p
    filter_upwards [eventually_ge_atTop ((0,{(⟨q,hq⟩,p)}) : I)] with i hi
    exact hg i (⟨q,hq⟩,p) (hi.2 (Finset.mem_singleton_self _))

theorem HasTrials.tests (h : HasTrials K B E) : HasSpectralTests B E := by
  intro σ τ _ _ P Q p hb
  obtain ⟨N, ho⟩ := net_exists h Q p hb
  exact ⟨N.R,inferInstance,N.solution,N.valid,N.input_spot,
    fun j => N.output _ _ (Eventually.of_forall (ho j)),
    N.survives,N.box_empty,fun _ => add_neg_cancel _⟩

end OAI.NumberTheory.Langlands.BlochKato.TP.Spec.SE
