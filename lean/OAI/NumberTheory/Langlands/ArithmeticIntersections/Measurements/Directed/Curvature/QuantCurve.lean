module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.Curvature.Quantitative
import OAI.NumberTheory.Langlands.Tensor.Move
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-! # Curvature consequences -/

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.Curvature

open Filter Real Tensor
open scoped Topology

private theorem log_cosh {t : ℝ} (ht : 0 < t) :
    t^2 / (2+t^2) ≤ log (cosh t) := by
  have h := self_le_sinh_iff.mpr (show 0 ≤ t/2 by positivity)
  have sq := pow_le_pow_left₀ (by positivity : 0 ≤ t/2) h 2
  have h2 := cosh_add (t/2) (t/2)
  rw [add_halves] at h2
  have hc : 1 + t^2/2 ≤ cosh t := by linarith [cosh_sq_sub_sinh_sq (t/2)]
  calc
    _ = 1 - (1 + t^2/2)⁻¹ := by field_simp; ring
    _ ≤ 1 - (cosh t)⁻¹ := sub_le_sub_left (inv_anti₀ (by positivity) hc) _
    _ ≤ _ := one_sub_inv_le_log_of_pos (cosh_pos _)

public theorem excess_eventually {v k : ℝ} (hk : 0 ≤ k) (hv : 2*k < v) (M : ℝ) :
    ∀ᶠ h : ℝ in atTop, ∀ w e, h ≤ w → w ≤ h + M → Bound v w e → k < h*e := by
  obtain ⟨S,hS,hS'⟩ := exists_between hv
  have ps : 0 < S := by linarith
  have lt : k * (2 + 0^2) < S := by linarith
  have lt' : ((1 + 0) * √S)^2 < v := by simpa [ps.le] using hS'
  have tends (r : ℝ) : Tendsto (fun h => r / h) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_id
  filter_upwards [((tends (√S)).pow 2 |>.const_add 2 |>.const_mul k
    |>.eventually (gt_mem_nhds lt)),
    (((tends M).const_add 1 |>.mul_const (√S)).pow 2
      |>.eventually (gt_mem_nhds lt')),
    eventually_gt_atTop 0] with h h1 h2 hp
  let t := √S / h
  change k * (2+t^2) < S at h1
  change ((1+M/h)*√S)^2 < v at h2
  have ht : 0 < t := by unfold t; positivity
  have hk' : k ≤ h * (h * log (cosh t)) := calc
    _ ≤ S / (2+t^2) := (le_div_iff₀ (by positivity)).mpr h1.le
    _ = h * (h * (t^2 / (2+t^2))) := by
      have : h^2 * t^2 = S := by unfold t; rw [div_pow, sq_sqrt ps.le]; field_simp
      rw [← this]; ring
    _ ≤ _ := by gcongr; exact log_cosh ht
  intro w e hw hw' bd
  by_contra! hn
  apply h2.not_ge
  calc
    v ≤ (w*t)^2 := bd t ht (((mul_le_mul_iff_right₀ hp).mp (hn.trans hk')).trans
      (mul_le_mul_of_nonneg_right hw (Real.log_nonneg (one_le_cosh _))))
    _ ≤ ((h+M)*t)^2 := by have := hp.trans_le hw; gcongr
    _ = _ := by
      congr 1; unfold t; field_simp

variable {ι X : Type} {p : Price X ℚ}

section width
variable (w : p.Law .trivial)
include w

open Classical in
private theorem width_add {x : X} {s : Finset X} (hx : x ∈ s)
    (y : ι → X) {D : ℝ} (hd : ∀ i, p.gap .trivial x (y i) ≤ D) (t : Finset ι) :
    p.width .trivial (s ∪ t.image y) ≤ p.width .trivial s + t.card * D := by
  induction t using Finset.induction_on with
  | empty => simp
  | @insert i t h ih =>
    rw [Finset.image_insert, Finset.union_insert, Finset.card_insert_of_notMem h,
      Nat.cast_add, Nat.cast_one, add_mul, one_mul, ← add_assoc]
    refine (w.width_insert_le _ x _).trans ?_
    rw [Finset.insert_eq_of_mem (Finset.mem_union_left _ hx)]
    exact add_le_add ih (hd i)

variable [Finite ι]

public theorem width_bounds (f : ℝ → ι → X) (i : ι) {D h : ℝ}
    (vertical : p.gap .trivial (f 0 i) (f h i) = h)
    (hd' : ∀ t j, p.gap .trivial (f t i) (f t j) ≤ D) :
    let c := p.width .trivial (sites (f 0) (f h))
    h ≤ c ∧ c ≤ h + 2 * (Nat.card ι * D) := by
  classical
  let := Fintype.ofFinite ι
  intro c
  let s := ({f 0 i, f h i} : Finset X)
  have ws : p.width .trivial s = h := vertical
  have sub : s ⊆ sites (f 0) (f h) := by
    intro z hz
    simp [s] at hz
    rcases hz with rfl|rfl
    · exact Finset.mem_union_left _ ((Set.Finite.mem_toFinset _).mpr ⟨i,rfl⟩)
    · exact Finset.mem_union_right _ ((Set.Finite.mem_toFinset _).mpr ⟨i,rfl⟩)
  refine ⟨ws ▸ ?_, ?_⟩
  · exact w.width_mono (by rfl) sub
  · have eq : s ∪ Finset.univ.image (f 0) ∪ Finset.univ.image (f h) = sites (f 0) (f h) := by
      rw [Finset.union_assoc, show Finset.univ.image (f 0) ∪ _ = sites (f 0) (f h) by
        ext; simp [sites]]
      exact Finset.union_eq_right.mpr sub
    have a := width_add w (by simp [s] : f 0 i ∈ s) (f 0) (hd' 0) Finset.univ
    have b := width_add w
      (by simp [s] : f h i ∈ s ∪ Finset.univ.image (f 0)) (f h) (hd' h) Finset.univ
    rw [ws, Finset.card_univ] at a
    rw [eq, Finset.card_univ] at b
    rw [Nat.card_eq_fintype_card]
    unfold c
    linarith

end width

public lemma Bound.lower {v w e : ℝ} (b : Bound v w e) (hw : 0 < w) (he : 0 ≤ e) :
    w * log (cosh (√v / w)) ≤ e := by
  rcases le_or_gt v 0 with hv | hv
  · simpa [sqrt_eq_zero_of_nonpos hv]
  let t := √v / w
  have ht : 0 < t := by unfold t; positivity
  have hc : ContinuousAt (fun r => w * log (cosh r)) t := by
    fun_prop (disch := exact (cosh_pos t).ne')
  apply le_of_tendsto (hc.continuousWithinAt (s := Set.Iio t))
  filter_upwards [Ioo_mem_nhdsLT ht] with r hr
  by_contra! h
  have hlt : w * r < √v := by
    rw [mul_comm]
    exact (lt_div_iff₀ hw).mp hr.2
  exact (b r hr.1 h.le).not_gt (by
    rw [← sq_sqrt hv.le]
    gcongr
    exact mul_nonneg hw.le hr.1.le)

public theorem curvedTheorem : CurvedTheorem := by
  intro ι X _ d _ p g x v law i vert upper c
  choose u hu using upper
  obtain ⟨D, hD⟩ := (Set.finite_range u).bddAbove
  have hd t j := (hu j t).trans (hD (Set.mem_range_self j))
  have box h hp := width_bounds law x i (vert h hp) hd
  refine ⟨c, fun h hp => ?_, fun k hk => ?_⟩
  · have lo := (box h hp).1
    refine ⟨lo, (c h hp lo).2.lower (hp.trans_le lo) (c h hp lo).1⟩
  · rcases lt_or_ge k 0 with hk' | hk'
    · filter_upwards [eventually_gt_atTop 0] with h hp
      exact hk'.trans_le (mul_nonneg hp.le (c h hp (box h hp).1).1)
    · filter_upwards [eventually_gt_atTop 0,
        excess_eventually hk' (v := v) (by linarith) (2 * (Nat.card ι * D))]
        with h hp hb
      exact hb _ _ (box h hp).1 (box h hp).2 (c h hp (box h hp).1).2

variable [Finite ι]

public lemma ratCost_permMatrix (g : Gate ι) (x y : ι → X) :
    ratCost p (permMatrix g) x y = cost p g x y := by
  classical
  symm
  unfold cost ratCost
  congr 1
  refine p.eval_pad (fun a => (a, g a)) (fun _ _ _ => Iff.rfl) ?_ ?_
  · simp [permMatrix]
  · rintro ⟨a,b⟩ h
    have : b ≠ g a := by rintro rfl; exact h ⟨a,rfl⟩
    simp [permMatrix, this]

public lemma RatCurve.curve {g : Gate ι} {x : ℝ → ι → X} {v : ℝ}
    (c : RatCurve p (permMatrix g) x v) : Curve p g x v := by
  let := Fintype.ofFinite ι
  intro h hp w lo
  have hen : entropy (fun _ : ι => Bool) = Nat.card ι * log 2 := by
    simp [entropy, finsum_eq_sum_of_fintype, Nat.card_eq_fintype_card]
  rw [← hen, ← ratCost_permMatrix]
  exact (c h hp lo).2

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.Curvature
