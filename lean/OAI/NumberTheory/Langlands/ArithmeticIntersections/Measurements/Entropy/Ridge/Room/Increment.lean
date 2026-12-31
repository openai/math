module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy.Ridge.Length

/-!
# Dyadic increment from perturbation
-/

public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy.Ridge.Room

open Real (log exp)

variable (R : Room)

/-- The price of transferring from two packs to the updated high pack.
`Z → Z'` high, `Y → Y'` low. -/
private theorem update {L r N M M' : ℕ} {x y s e A D₀ G ε : ℝ} {Y Z Y' Z' : Report}
    (hs : 0 ≤ s) (hp : 0 ≤ R.p x y + s)
    (hpl : R.p (x-e) (y+e) + s/2 ≤ R.p x y + s)
    (hg : G ≤ R.p x y + s)
    (hw : log M' ≤ log M + D₀)
    {loss : ℝ} (hn : 0 ≤ loss) (hyl : Y'.entropy ≤ Y.entropy)
    (hgain : Z.entropy + L * (Y.entropy - Y'.entropy) + loss - A ≤ Z'.entropy)
    (hz : L * Y.entropy + R.d * (log M - L * log N) - A ≤ Z'.entropy)
    (hc : R.u * (Z'.height - Z.height) ≤
      L * R.u * (Y.height - Y'.height) + G * loss + A + ε) :
    R.F (L*r) x y M' Z' (4*s) ≤
      R.F (L*r) x y M Z s +
      L * (R.F r (x-e) (y+e) N Y (s/2) - R.F r (x-e) (y+e) N Y' (s/2)) +
      8*L * (R.F r (x-e) (y+e) N Y (s/2) - R.F r (x-e) (y+e) N Y (s/8)) +

      (4*s*R.d*D₀ + (1+R.p x y+4*s)*A + 6*s*(L*r:ℕ)*e) + ε := by
  have hd := R.dp
  unfold F D
  push_cast
  linear_combination hc + 4*s*R.d*hw + 3*s*hz + (R.p x y + s) * hgain
    + loss * hg + (Y.entropy - Y'.entropy)*L * hpl

private theorem improve {L r N M : ℕ} (hL : 0 < L) (hr : 0 < r)
    {x y s e E : ℝ} (hxy : x < y) (he : x-e < y+e)
    (hN : 0 < N) (hM : 0 < M)
    (h : ∀ Y Z, R.packet r (x-e) (y+e) N Y → R.packet (L*r) x y M Z →
      R.B (L*r) x y M (4*s) ≤ R.F (L*r) x y M Z s +
      L * (R.F r (x-e) (y+e) N Y (s/2) - R.B r (x-e) (y+e) N (s/2)) +
      8*L * (R.F r (x-e) (y+e) N Y (s/2) - R.B r (x-e) (y+e) N (s/8)) + E) :
    R.B (L*r) x y M (4*s) - R.B (L*r) x y M s ≤
      8*L * (R.B r (x-e) (y+e) N (s/2) - R.B r (x-e) (y+e) N (s/8)) + E := by
  rw [sub_le_comm]
  apply R.le_B (by positivity) hxy hM
  intro Z hz

  refine le_of_forall_pos_le_add fun ε hε => ?_
  obtain ⟨Y, hy, near⟩ := R.near_B hr he hN (s/2) (div_pos hε (show 0 < (9:ℝ)*L by positivity))
  rw [← sub_le_iff_le_add', le_div_iff₀ (by positivity : (0:ℝ)<9*L)] at near
  linear_combination h Y Z hy hz + near

private theorem increment
    {P L r n t : ℕ} (hP : 0 < P) (hL : 0 < L) (hr : 0 < r)
    (broad : R.h = 2*R.l)
    {b D₀ G s : ℝ} (hs : 0 ≤ s)
    (hb : 200 * exp (-b) ≤ s/2) (hG : G ≤ s)
    (step : Perturb R.S.pack R.d R.l R.u P r L n t b (L * exp (-b)) D₀ G)
    {x y : ℝ} (hx : -4 ≤ x-exp (-b)) (hxy : x < y)
    (hy : y ≤ 4) (hw : y-x ≤ 0.61) :
    let N := P^n
    let M := P^(L*n+t)
    let e := exp (-b)
    R.B (L*r) x y M (4*s) - R.B (L*r) x y M s ≤
      8*L * (R.B r (x-e) (y+e) N (s/2) - R.B r (x-e) (y+e) N (s/8)) +
      (4*s*R.d*D₀ + (101+4*s)*L*e + 6*s*(L*r:ℕ)*e) := by
  intro N M e
  have he : 0 ≤ e := by unfold e; positivity
  have h0 : -4 ≤ x := hx.trans (sub_le_self _ he)
  have hl : x-e < y+e := by linarith

  have hN : 0 < N := pow_pos hP _
  have hM : 0 < M := pow_pos hP _
  have hp := R.p_nonneg hxy
  have hp' : R.p (x-e) (y+e) + s/2 ≤ R.p x y + s := by
    have : R.p (x-e) (y+e) - R.p x y ≤ s/2 := by
      apply le_of_mul_le_mul_right _ R.dp
      exact (R.expand_mul hx (h0.trans hxy.le) he).trans (hb.trans
        (le_mul_of_one_le_right (by positivity) R.hd))
    linarith
  have log_eq : log M - L*log N = t*log P := by
    unfold M N
    push_cast
    rw [Real.log_pow, Real.log_pow]
    push_cast
    ring
  apply R.improve hL hr hxy hl hN hM
  intro Y Z hyn hzn
  refine le_of_forall_pos_le_add fun ε hε => ?_
  unfold Perturb Measurements.Entropy.Ridge.broad at step
  rw [← broad] at step
  obtain ⟨M',Y',Z',loss,hm',hdvd,hwidth,hy',hz',hn,hyl,hgain,hent,hc⟩ :=
    step h0 hxy hy hw hyn hzn ε hε
  rw [mul_assoc R.d, ← log_eq] at hent
  have h4 : 0 ≤ 4*s := by positivity
  refine (R.width_dvd (mul_pos hL hr) hxy hM hm' hdvd h4).trans ?_
  refine (R.B_le (mul_pos hL hr) hxy hm' h4 hz').trans ?_
  refine (R.update (x := x) (y := y) hs (add_nonneg hp hs) hp' (by linarith)
    hwidth hn hyl hgain hent hc).trans ?_

  rw [← mul_assoc _ (L:ℝ) (exp (-b))]
  gcongr
  · obtain ⟨Y₁,h₁,hlt⟩ := hy' R.u (R.p (x-e) (y+e) + s/2)
    refine (R.B_le hr hl hN (by positivity) h₁).trans ?_
    unfold F D
    linear_combination hlt
  · exact R.B_le hr hl hN (by positivity) hyn
  · linarith [R.p_le (y := y) h0]

open intervalIntegral MeasureTheory Set

private theorem transfer {f g : ℝ → ℝ}
    (hf : ∀ a b, IntervalIntegrable f volume a b)
    (hg : ∀ a b, IntervalIntegrable g volume a b)
    {T T' d : ℝ} (hT : 0 ≤ T) (hd : 0 ≤ d) (hT' : T+d ≤ T')
    {c ε : ℝ} (hc : 0 ≤ c)
    (hpos : ∀ t ∈ Ioc 0 T', 0 ≤ g t)
    (h : ∀ t ∈ Ioo 0 T, f t ≤ c*g (t+d)+ε) :
    (∫ t in (0:ℝ)..T, f t) ≤ c * (∫ t in (0:ℝ)..T', g t) + T * ε := by
  have hgi : IntervalIntegrable (fun t => g (t+d)) volume 0 T := by
    simpa using (hg d (T+d)).comp_add_right d
  refine (intervalIntegral.integral_mono_on_of_le_Ioo hT (hf _ _)
    ((hgi.const_mul c).add intervalIntegrable_const) h).trans ?_
  rw [intervalIntegral.integral_add (hgi.const_mul c) intervalIntegrable_const,
    intervalIntegral.integral_const, smul_eq_mul, sub_zero,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_comp_add_right, zero_add]
  exact add_le_add (mul_le_mul_of_nonneg_left
    (intervalIntegral.integral_mono_interval hd (by linarith) hT'
      (Filter.eventually_of_mem (ae_restrict_mem measurableSet_Ioc) hpos) (hg _ _)) hc) le_rfl


theorem J_increment
    {P L r n t : ℕ} (hP : P = 2 ∨ P = 3) (hL : 0 < L) (hr : 0 < r) (hn : r ≤ n)
    (broad : R.h = 2*R.l)
    {b D₀ G s : ℝ} (hs : 0 ≤ s)
    (hb : 200 * exp (-b) ≤ s/2) (he : exp (-b) ≤ 0.005)
    (hG : G ≤ s) (hD : 0 ≤ D₀)
    (step : Perturb R.S.pack R.d R.l R.u P r L n t b (L * exp (-b)) D₀ G)
    {z T : ℝ} (hz : |z| ≤ 3) (hT : 0 ≤ T) (ht : T ≤ 0.61) :
    let N := P^n
    let M := P^(L*n+t)
    R.J (L*r) z T M (4*s) - R.J (L*r) z T M s ≤
      8*L * (R.J r z (T+0.01) N (s/2) - R.J r z (T+0.01) N (s/8)) +
      (4*s*R.d*D₀ + (101+4*s)*L*exp (-b) + 6*s*(L*r:ℕ)*exp (-b)) := by
  intro N M
  have hp : 0 < P := by omega
  have hN : 0 < N := pow_pos hp _
  have hM : 0 < M := pow_pos hp _
  have hm := mul_pos hL hr
  unfold J
  rw [← intervalIntegral.integral_sub, ← intervalIntegral.integral_sub]
  · rw [abs_le] at hz
    have hd := R.dp
    refine le_trans ?_ (add_le_add le_rfl (mul_le_of_le_one_left (by positivity)
      (show T ≤ 1 by linarith)))

    refine transfer
      (fun _ _ => (R.integrable hm hM (by positivity)).sub (R.integrable hm hM hs))
      (fun _ _ => (R.integrable hr hN (by positivity)).sub (R.integrable hr hN (by positivity)))
      hT (show 0 ≤ 2*exp (-b) by positivity) (by linarith) (by positivity) ?_ ?_
    · intro w hw
      rw [mid, ite_eq_left hw.1, mid, ite_eq_left hw.1]
      refine sub_nonneg.mpr (R.B_mono hr (by linarith [hw.1]) hN hP ?_
        (pow_dvd_pow _ hn) (by positivity) (by linarith))
      linarith [hw.2, log_P hP]
    · intro w hw
      have h : 0 < w + 2*exp (-b) := add_pos hw.1 (by positivity)
      simp only [mid, ite_eq_left hw.1, ite_eq_left h]
      rw [show z - (w + 2*exp (-b))/2 = z-w/2-exp (-b) by ring,
        show z + (w + 2*exp (-b))/2 = z+w/2+exp (-b) by ring]
      rcases hw with ⟨_,_⟩
      exact R.increment hp hL hr broad hs hb hG step
        (by linarith) (by linarith) (by linarith) (by linarith)
  · exact R.integrable hr hN (by positivity)
  · exact R.integrable hr hN (by positivity)
  · exact R.integrable hm hM (by positivity)
  · exact R.integrable hm hM hs

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy.Ridge.Room
