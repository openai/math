module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Concerto.Tail
public import OAI.NumberTheory.Langlands.BlochKato.TP.ACloud.Slope

/-! Compressed dynamics give finite rank. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP

namespace Concerto

open Set Filter
open scoped NNReal ENNReal Pointwise Topology

private theorem summable_debit {f : ℕ → ℝ≥0∞} (h : ∀ k, f k ≠ ∞)
    (b : ∀ᶠ k in atTop, f k ≤ debit k) : ∑' k, f k ≠ ∞ := by
  obtain ⟨n, hn⟩ := eventually_atTop.1 b
  let g k := if k < n then f k else 0
  have le (k) : f k ≤ g k + debit k := by
    rcases lt_or_ge k n with l|l
    · simp [g,l]
    · exact (hn k l).trans le_add_self
  refine ne_top_of_le_ne_top ?_ (ENNReal.tsum_le_tsum le)
  rw [ENNReal.tsum_add]
  refine ENNReal.add_ne_top.mpr ⟨?_,debit_fin⟩
  rw [tsum_eq_sum (s := Finset.range n) (fun k hk => ite_eq_right (mt Finset.mem_range.mpr hk))]
  exact ENNReal.sum_ne_top.mpr fun k hk => by simpa [g, Finset.mem_range.mp hk] using h k

theorem finite_of_fees {E : Point} {X : Type} [AddCommGroup X] [Module E.R X]
    (A : ACloud E X) (h : ∀ z ∈ A.ball 2, A.fee z 1 ≠ ∞) : A.rank ≠ ∞ := by
  rw [A.finite_iff one_lt_two, ACloud.H]
  have e : (A.ball 2).Nonempty := ⟨_,A.zero 2⟩
  obtain ⟨z,hz⟩ := (A.compact 2).resolve_left e.ne_empty
  rw [← hz,E.h_orbit]
  exact h z (hz ▸ MulAction.mem_orbit_self _)

variable {E : Point} {w : ℕ → ℝ≥0} (C : Concerto E w)

theorem finite_of {S t} (r : C.Ready S t) (h : C.Compressed S t)
    (fin : ∀ x ∈ S, ∀ k, (C.voice x k).rank ≠ ∞) : (C.hall S t).rank ≠ ∞ := by
  refine finite_of_fees _ fun z hz => ?_
  rw [r.ball] at hz
  have hb : (C.hall S t).fee z 1 ≤ C.stage.fee z 1 := by
    rw [ACloud.fee,r.ball]
    exact E.valid.anti fun m hm =>
      ⟨hm,ACloud.Cuts.move r (C.stage.bounded hz.1) hz.2 m⟩
  refine ne_top_of_le_ne_top ?_ (hb.trans (ACloud.pi_fee _ _ _))
  have off (x) (hx : x ∉ S) : (C.tune x).fee (z x) 1 = 0 := by
    rw [hz.2.1 x hx]
    exact (C.tune x).fee_free ((C.tune x).zero _)
  rw [tsum_eq_sum off]
  refine ENNReal.sum_ne_top.mpr fun x hx => ?_
  have hb : (C.tune x).fee (z x) 1 ≤ (C.line x).fee (z x) 1 :=
    E.valid.anti fun m hm => ⟨hm,((C.tune x).stable _ m (hz.1 x)).2⟩
  refine ne_top_of_le_ne_top ?_ (hb.trans (ACloud.pi_fee _ _ _))
  change ∑' k, (C.voice x k).fee (z x k) (w k*1) ≠ ∞
  simp_rw [mul_one]
  apply summable_debit
  · intro k
    refine ne_top_of_le_ne_top ?_ (E.le_h ((hz.1 x).1 k) _)
    change E.h ((C.voice x k).ball (w k*2)) _ ≠ ∞
    rw [(C.voice x k).h_mul (C.w_pos k)]
    exact (C.voice x k).H_fin (fin x hx k) _
  · exact (h x hx).mono fun _ g => g z hz

end Concerto

end OAI.NumberTheory.Langlands.BlochKato.TP
