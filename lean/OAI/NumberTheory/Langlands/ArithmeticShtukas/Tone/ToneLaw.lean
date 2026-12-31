module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Tone
public import OAI.NumberTheory.Langlands.Cyc.Sample
import OAI.NumberTheory.Langlands.BLine.Access

/-!
Chamber propagation of probe upper slope budget. Internal pulse jump.
-/

public section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Tone
open BLine Cyc Filter

variable {p : ℕ} [Fact p.Prime] {f : K p → ℝ → ℝ} {e : ℝ}

lemma budget (hf : Tone f e) (c : ℝ) {T b t : ℝ} (hb : 0 ≤ b) (z : K p) (ht : 0 < t) :
    WidthBudget (band p b) T (fun z t => f z t - c*t) z t (e*t) := by
  obtain ⟨C, hC⟩ := hf.linear
  have bound (z : K p) (hz : pt z ∈ band p b) (t : ℝ) (ht : t ∈ Set.Ioo 0 T) :
      |f z t - c*t| ≤ (|C| + |c|) * T := by
    refine (abs_sub _ _).trans ?_
    rw [abs_mul, abs_of_pos ht.1]
    refine (add_le_add (hC ((pt_mem_band hb).mp hz).1 ht.1) le_rfl).trans ?_
    rw [← add_mul]
    exact mul_le_mul (by simpa using le_abs_self C) ht.2.le ht.1.le (by positivity)
  refine ⟨mul_nonneg hf.fee ht.le,
    ⟨_, fun y hy d hd => le_trans (le_abs_self _) (bound y hy d hd)⟩, ?_⟩
  intro B hz hB w hw width wt h hh hbound
  subst t

  refine Box.compare_tests (f := fun y => f y (w y) - c * w y) ?_ hz ?_ hh
    (fun x hx => (hbound x hx).filter_mono x.access_le)
  · refine HasBound.of_abs_le fun y => bound y (hB y.property) _ ?_
    simpa [(hw _ y.property).extend_pt] using width _ y.property
  · intro Q hz'
    have H := hf.chamber B (hB.trans (band_subset hb)) w hw
      (fun x hx => (width _ hx).1) Q
    have W := Q.harmonic (Q.harm_mem hw)
    rw [hz'] at H W
    rw [Mean.sub, Mean.const_mul, W]
    linarith

/-- From a common upper slope on samples tending to infinity, obtain an
upper slope everywhere after paying twice the fee. -/
theorem rise [PotentialLaw p] (hf : Tone f e) (c : ℝ)
    (hc : ∀ A : ℝ, ∃ y, Good y ∧ A < v y ∧ ∀ t : ℝ, 0 < t → f y t ≤ c*t)
    (z : K p) (hz : Good z) (t : ℝ) (ht : 0 < t) :
    f z t ≤ (c + 2*e)*t := by
  apply le_of_forall_pos_le_add
  intro ε hε
  obtain ⟨C,hC,hold⟩ := hf.hold _ (div_pos hε ht)
  obtain ⟨b,hb,hb'⟩ := exists_between hz.vpos
  obtain ⟨J,hJ⟩ := exists_jumps (fun y => ∀ t : ℝ, 0 < t → f y t ≤ c*t) (by
    intro A
    obtain ⟨y,_,hy,h⟩ := hc A
    exact ⟨y,h,hy⟩) hb hb' (inv_pos.mpr hC) ht
  have hits : J.Hits (fun z t' => f z t' - (c + e + ε / t) * t') := by
    intro i x hx _ q _ cont r hr
    have near : C*r ≤ q := by
      rw [mul_comm]
      apply (le_div_iff₀ hC).mp
      simpa [div_eq_inv_mul] using hr.2.le
    have h := hold hx (J.good i) hr.1 (cont.mono near)
    linarith [hJ i r hr.1]
  have h := J.budget hits (z := z) le_rfl ⟨ht,le_rfl⟩ (hf.budget _ hb.le z ht)
  linarith [div_mul_cancel₀ ε ht.ne']

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Tone
