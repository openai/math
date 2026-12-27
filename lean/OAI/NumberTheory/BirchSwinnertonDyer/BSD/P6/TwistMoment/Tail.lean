module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.TwistMoment.Large.Square


@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.TwistMoment

open Filter
open scoped Topology Real Complex

namespace Large

open MeasureTheory

variable (s : Setup)

/-- Factor besides L in the recovery contour. -/
def edging (t : Setup) (b : ℕ+) (z : ℂ) :=
  dress t z * t.globe.cut b z * (2 * cexp (2*ht b*z))

lemma edging_eq (t : Setup) (b : ℕ+) (z : ℂ) (hz : -1 < z.re) :
    pole s.j (t.recover b) z =
      pole s.j (edging t b) z * t.globe.std z := by
  rw [pole, pole, Setup.recover, t.globe.compL_eq hz, t.globe_N, edging, dress]
  ring

variable {η : ℝ}

lemma edging_tab (he : 0 < η) :
    ∃ C, ∀ (T : ℝ) (P : Pack s T) (b : ℕ+) (z : ℂ), z.re = η → ∀ f ∈ P.J,
      Tab (pole s.j (edging (P.t f) b) z) (C + η*(T+3*ht b) - 6*wind z.im) := by
  obtain ⟨C, h⟩ := gamma_rapid (1+η) (1+η) (by positivity) 6
  obtain ⟨D, g⟩ := Globe.cut_tab he
  refine ⟨(η^(1+s.j))⁻¹ + (C+D+‖(2:ℂ)‖+η*scale s.N), fun T P b z hz f hf => ?_⟩
  rw [add_assoc, add_sub_assoc]
  apply Tab.pole _ he (by rw [hz]; exact le_abs_self _)
  refine ((((tab_exp _).mul (h (1+z) (by simp [hz]) (by simp [hz]))).mul
    (g _ _ _ (by linarith))).mul ((tab_self _).mul (tab_exp _))).mono ?_
  rw [P.scale_eq f hf]
  simp [hz]
  linarith [mul_le_mul_of_nonneg_left (P.height f hf) he.le]

/-- Enlarge to P.J only on the η line, in the second moment estimate. -/
lemma recovered_bill (he : 0 < η) (small : η ≤ 1/4) :
    ∃ C, ∀ (T : ℝ) (P : Pack s T) (b : ℕ+) (I : Finset ℕ+),
      I ⊆ P.J → (∀ f ∈ I, s.Good (b^2*f)) →
      Bill I (fun f => s.first (b^2*f)) (C + T/2 + η*(9*T+3*ht b)) := by
  obtain ⟨C, h⟩ := second_moment s he small
  obtain ⟨D, g⟩ := edging_tab s he
  refine ⟨C+D, fun T P b I sub good =>
    bill_line (fun f hf => (P.spins f (sub hf)).recovered (good f hf) he (by linarith)) ?_⟩
  intro z hz
  -- Reduce on I to just L, then enlarge for that norm.
  refine ((((h T P z hz).subset sub).scale (fun f hf => g T P b z hz f (sub hf))).congr
    (fun _ _ => edging_eq s _ b z (by linarith))).mono ?_
  unfold target
  linarith

lemma full_packet (p : s.Panorama) {T : ℝ} (hT : 0 ≤ T) :
    ∃ P : Pack s T, ∀ f : ℕ+, Squarefree f.val → f.Coprime s.M0 → ht f ≤ T → f ∈ P.J := by
  classical
  let J := (upto T).filter fun f => Squarefree f.val ∧ f.Coprime s.M0
  have e : ∀ f, ∃ t, f ∈ J → s.Spins f t := by
    intro f
    by_cases hf : f ∈ J
    · obtain ⟨_, a, b⟩ := Finset.mem_filter.mp hf
      obtain ⟨t, h⟩ := p.spins f a b
      exact ⟨t, fun _ => h⟩
    · exact ⟨s, fun h => (hf h).elim⟩
  choose t ht' using e
  refine ⟨⟨hT, J, ?_, t, ht'⟩, fun f a b c => Finset.mem_filter.mpr ⟨(mem_upto _ _).mpr c, a, b⟩⟩
  intro f hf
  obtain ⟨c, a, b⟩ := Finset.mem_filter.mp hf
  exact ⟨cp_odd s.eight b, a, (mem_upto _ _).mp c⟩

lemma recovered_width (p : s.Panorama) (he : 0 < η) (small : η ≤ 1/4) :
    ∃ C, ∀ (S : ℝ) (b : ℕ+), 2*ht b ≤ S →
      ∀ (I : Finset ℕ+),
      (∀ f ∈ I, Squarefree f.val ∧ s.Good (b^2*f) ∧ ht (b^2*f) ≤ S) →
      ∑ f ∈ I, ‖s.first (b^2*f)‖ ≤ rexp (C + (1+9*η)*S + (-2*ht b)) := by
  obtain ⟨C, h⟩ := recovered_bill s he small
  refine ⟨C, fun S b hb I hi => ?_⟩
  obtain ⟨P, hP⟩ := full_packet s p (sub_nonneg.mpr hb)
  have sub : I ⊆ P.J := by
    intro f hf
    obtain ⟨a, g, r⟩ := hi f hf
    simp at r
    exact hP f a ((split_down g).cp s.pm) (by linarith)
  refine ((h _ P b I sub (fun f hf => (hi f hf).2.1)).collect
    (fun f hf => P.height f (sub hf))).trans ?_
  apply Real.exp_le_exp.mpr
  linarith [mul_nonneg he.le (ht_nonneg b)]

lemma widths (p : s.Panorama) (he : 0 < η) (small : η ≤ 1/4) :
    ∃ C, ∀ (S Y : ℝ) (D : Finset ℕ+),
      (∀ d ∈ D, s.Good d ∧ ht d ≤ S ∧ Y ≤ ht (width d)) →
      ∑ d ∈ D, ‖s.first d‖ ≤ rexp (C + (1+9*η)*S - Y) := by
  obtain ⟨C, h⟩ := recovered_width s p he small
  refine ⟨Real.log 2+C, fun S Y D hd => ?_⟩
  rw [group D]
  have t := square_tail (L:=Y) (D.image width) (by
    intro b hb
    obtain ⟨d, hd', rfl⟩ := Finset.mem_image.mp hb
    exact (hd d hd').2.2)
  refine le_trans ?_ ((mul_le_mul_of_nonneg_left t
    (Real.exp_nonneg (C+(1+9*η)*S))).trans (le_of_eq ?_))
  · rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun b hb => ?_
    rw [← Real.exp_add]
    apply h
    · obtain ⟨d, hd', rfl⟩ := Finset.mem_image.mp hb
      exact (width_ht d).trans (hd d hd').2.1
    · intro f hf
      obtain ⟨m, sq⟩ := of_fiber hf
      exact ⟨sq, (hd _ m).1, (hd _ m).2.1⟩
  · rw [sub_eq_add_neg, Real.exp_add _ (-Y), add_assoc,
      Real.exp_add (Real.log 2), Real.exp_log (by norm_num : (0:ℝ) < 2)]
    ring

/-- Multiplicity in the sieve costs a divisor bound. -/
lemma multiplicity (he : 0 < η) :
    ∃ C, ∀ (S : ℝ) (I : Finset (ℕ+ × ℕ+)),
      (∀ i ∈ I, i.1^2 ∣ i.2 ∧ ht i.2 ≤ S) →
      ∑ i ∈ I, ‖s.first i.2‖ ≤ rexp (C+η*S) * ∑ d ∈ I.image Prod.snd, ‖s.first d‖ := by
  obtain ⟨C, h⟩ := tau_exp he
  refine ⟨C, fun S I hi => ?_⟩
  rw [← Finset.sum_fiberwise_of_maps_to'
    (fun i hi' => Finset.mem_image_of_mem Prod.snd hi') (fun d => ‖s.first d‖),
    Finset.mul_sum]
  refine Finset.sum_le_sum fun d hd => ?_
  rw [Finset.sum_const, nsmul_eq_mul]
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  refine le_trans ?_ ((h d).trans (Real.exp_le_exp.mpr ?_))
  · apply Nat.cast_le.mpr
    refine card_fee _ Prod.fst ?_ _ ?_
    · intro i mi j mj e
      exact Prod.ext e ((Finset.mem_filter.mp mi).2.trans (Finset.mem_filter.mp mj).2.symm)
    · intro i mi
      obtain ⟨mi', rfl⟩ := Finset.mem_filter.mp mi
      exact dvd_trans (dvd_pow_self _ (by decide)) (hi i mi').1
  · obtain ⟨i, mi, rfl⟩ := Finset.mem_image.mp hd
    gcongr
    exact (hi i mi).2

end Large

theorem Setup.Panorama.tail {s : Setup} (h : s.Panorama) : s.Tail := by
  intro ε he
  let η := min (ε/10) (1/4)
  have pos : 0 < η := by unfold η; positivity
  obtain ⟨C, mul⟩ := Large.multiplicity s pos
  obtain ⟨D, w⟩ := Large.widths s h pos (min_le_right ..)
  refine ⟨C+D+(1+10*η), fun X hx I hi =>
    (mul (X+1) I (fun i mi => ⟨(hi i mi).1, (hi i mi).2.2.2.2⟩)).trans
      ((mul_le_mul_of_nonneg_left (w (X+1) (X/12) _ ?_) (by positivity)).trans ?_)⟩
  · intro d hd
    obtain ⟨i, mi, rfl⟩ := Finset.mem_image.mp hd
    obtain ⟨a, g, l, _, r⟩ := hi i mi
    exact ⟨g, r, l.le.trans (ht_le (Large.width_div a))⟩
  · rw [← Real.exp_add, Real.exp_le_exp]
    linarith [mul_le_mul_of_nonneg_right (show η ≤ ε/10 from min_le_left ..) hx]

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.TwistMoment
