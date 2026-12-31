module

public import OAI.NumberTheory.Langlands.CAT0Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Tactic.Positivity

/-!
# Second-penalty stability (SR:19)

Integrate the *local* energy inequality along a resolvent curve.
Purely metric proof by multiplicatively fine intervals; no
differentiability or endpoint continuity needed.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.BlochKato.HS.Clock

variable {X H : Type} [MetricSpace X] [CAT0 X] [PseudoMetricSpace H]

/-- Energy budget A=2Σ and price B=1/ab in the application.
E is twice the envelope. -/
structure Bounds (A B : ℝ) (p : ℝ → X → X) (w : X → H) (y : X) (E : ℝ → ℝ) : Prop where
  ann : 0 ≤ A
  bnn : 0 ≤ B
  gain {s t : ℝ} : 0 < s → s ≤ t → (t-s) * (dist y (p t y) / t)^2 ≤ E t - E s
  resolvent {s t : ℝ} : 0 < s → s ≤ t → p s (interp y (p t y) (1-s/t)) = p t y
  nonexp {t : ℝ} : 0 < t → ∀ x z, dist (p t x) (p t z) ≤ dist x z
  secant {s : ℝ} : 0 < s → ∀ z C,
    (∀ r ∈ Set.Icc (0:ℝ) 1, dist (interp y z r) (p s (interp y z r)) / s ≤ C) →
    dist (w (p s y)) (w (p s z))^2 ≤ dist y z ^ 2 * ((A+B*C^2)/(1+s)^2)


private lemma patch {q : ℝ} (hq : 1 < q) (R : ℝ → ℝ → Prop)
    (one : ∀ s t, 0 < s → s ≤ t → t ≤ s*q → R s t)
    (two : ∀ s t u, 0 < s → s ≤ t → t ≤ u → R s t → R t u → R s u)
    (s t : ℝ) (hs : 0 < s) (h : s ≤ t) : R s t := by
  obtain ⟨n,hn⟩ := pow_unbounded_of_one_lt (t/s) hq
  rw [div_lt_iff₀' hs] at hn
  induction n generalizing s with
  | zero =>
    rw [pow_zero,mul_one] at hn
    exact (hn.not_ge h).elim
  | succ n ih =>
    have hq' := (lt_mul_iff_one_lt_right hs).mpr hq
    rcases le_total t (s*q) with hu|hu
    · exact one s t hs h hu
    · rw [pow_succ', ← mul_assoc] at hn
      exact two s (s*q) t hs hq'.le hu (one _ _ hs hq'.le le_rfl)
        (ih (s*q) (hs.trans hq') hu hn)

variable {A B : ℝ} {p : ℝ → X → X} {w : X → H} {y : X} {E : ℝ → ℝ}
  (h : Bounds A B p w y E) {s t : ℝ}

private def ratio (s : ℝ) := s/(1+s)

include h

private lemma small (hs : 0 < s) (ht : s ≤ t) {q} (hq : 1 < q) (hqt : t ≤ s*q) :
    dist (w (p s y)) (w (p t y)) ^ 2 ≤
      (E t - E s) * (A*q*(ratio t - ratio s) + B*(2*q-1)^2*(E t-E s)) := by
  have tp := hs.trans_le ht
  have ht₀ := sub_nonneg.mpr ht
  have hs₁ : 0 < 1+s := by linarith only [hs]
  have ht₁ : 0 < 1+t := by linarith only [tp]
  have st₀ := sub_nonneg.mpr ((div_le_one tp).mpr ht)
  have st₁ := sub_le_self 1 (div_nonneg hs.le tp.le)
  let z := interp y (p t y) (1-s/t)
  let v := dist y (p t y) / t
  let C := (2*q-1)*v
  have hv : 0 ≤ v := div_nonneg dist_nonneg tp.le
  have e : p s z = p t y := h.resolvent hs ht
  have d : dist y z = (t-s)*v := by
    rw [dist_comm, dist_interp_left _ _ st₀ st₁]
    unfold v; field_simp
  have dz : dist z (p s z) = s*v := by
    rw [e, dist_interp_right _ _ st₀ st₁]; unfold v; ring
  have seg r (hr : r ∈ Set.Icc (0:ℝ) 1) :
      dist (interp y z r) (p s (interp y z r)) / s ≤ C := by
    let u := interp y z r
    have du : dist u z ≤ (t-s)*v := by
      rw [dist_interp_right _ _ hr.1 hr.2, ← d]
      exact mul_le_of_le_one_left dist_nonneg (sub_le_self _ hr.1)
    apply (div_le_iff₀' hs).mpr
    change dist u (p s u) ≤ _
    refine (dist_triangle u z _).trans ?_
    unfold C
    linarith only [dist_triangle_right z (p s u) (p s z), dz, du,
      h.nonexp hs u z, mul_le_mul_of_nonneg_right hqt hv]
  have g := h.secant hs z C seg
  rw [d, e] at g
  have energy : (t-s)*v^2 ≤ E t-E s := h.gain hs ht
  have nn := (mul_nonneg ht₀ (sq_nonneg v)).trans energy
  have area : (t-s)/(1+s)^2 ≤ q*(ratio t-ratio s) := by
    have h' : 1+t ≤ q*(1+s) := by linarith only [hq,hqt]
    have i := mul_le_mul_of_nonneg_left h' ht₀
    unfold ratio
    field_simp
    linarith only [i]
  have tick : (t-s)*v^2/(1+s)^2 ≤ E t-E s :=
    le_trans (div_le_self (mul_nonneg ht₀ (sq_nonneg _))
      (one_le_pow₀ (le_add_of_nonneg_right hs.le))) energy
  have hA := h.ann
  have hB := h.bnn
  refine g.trans ?_
  calc
    _ = ((t-s)*v^2) *
        (A*((t-s)/(1+s)^2) + (B*(2*q-1)^2)*((t-s)*v^2/(1+s)^2)) := by unfold C; ring
    _ ≤ _ := mul_le_mul energy (add_le_add
      (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left area hA)
      (mul_le_mul_of_nonneg_left tick (by positivity))) (by positivity) nn

omit h in
private lemma combine {a b c d x y : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hc : 0 ≤ c) (hd : 0 ≤ d) (hx : x^2 ≤ a*b) (hy : y^2 ≤ c*d) :
    (x+y)^2 ≤ (a+c)*(b+d) := by
  have m : 2*x*y ≤ a*d+c*b := by
    apply le_of_sq_le_sq _ (by positivity)
    linarith only [mul_le_mul hx hy (sq_nonneg _) (mul_nonneg ha hb),
      sq_nonneg (a*d-c*b)]
  linarith only [hx,hy,m]

omit [CAT0 X] in
private lemma nn (hs : 0 < s) (ht : s ≤ t) {q : ℝ} (hq : 1 < q) :
    0 ≤ E t-E s ∧ 0 ≤ A*q*(ratio t-ratio s)+B*(2*q-1)^2*(E t-E s) := by
  have i := (mul_nonneg (sub_nonneg.mpr ht) (sq_nonneg _)).trans (h.gain hs ht)
  have tp := hs.trans_le ht
  have j : 0 ≤ ratio t-ratio s := by
    unfold ratio
    field_simp; linarith only [ht]
  have a := h.ann
  have b := h.bnn
  have q' := zero_lt_one.trans hq
  exact ⟨i,by positivity⟩

private lemma global_q (hs : 0 < s) (ht : s ≤ t) {q} (hq : 1 < q) :
    dist (w (p s y)) (w (p t y)) ^ 2 ≤
      (E t - E s) * (A*q*(ratio t - ratio s) + B*(2*q-1)^2*(E t-E s)) := by
  refine patch hq
    (fun s t => dist (w (p s y)) (w (p t y)) ^ 2 ≤
      (E t - E s) * (A*q*(ratio t - ratio s) + B*(2*q-1)^2*(E t-E s)))
    (fun _ _ hs ht => small h hs ht hq) ?_ s t hs ht
  intro s t u hs ht hu i j
  obtain ⟨a,b⟩ := nn h hs ht hq
  obtain ⟨c,d⟩ := nn h (hs.trans_le ht) hu hq
  exact (pow_le_pow_left₀ dist_nonneg (dist_triangle _ (w (p t y)) _) 2).trans
    ((combine a b c d i j).trans (by apply le_of_eq; ring))

open _root_.Filter Topology

lemma Bounds.dist_sq (hs : 0 < s) (ht : s ≤ t) :
    dist (w (p s y)) (w (p t y)) ^ 2 ≤ (E t-E s) * (A+B*(E t-E s)) := by
  have c : Continuous (fun q => (E t - E s) * (A*q*(ratio t - ratio s)
    + B*(2*q-1)^2*(E t-E s))) := by fun_prop
  have i := ge_of_tendsto (c.continuousWithinAt (s := Set.Ioi 1) (x := 1))
    (eventually_nhdsWithin_of_forall fun _ hq => global_q h hs ht hq)
  norm_num at i
  obtain ⟨m,_⟩ := nn h hs ht (one_lt_two (α := ℝ))
  have tp := hs.trans_le ht
  have r : ratio t-ratio s ≤ 1 := by
    unfold ratio
    exact (sub_le_self _ (by positivity)).trans (div_le_one_of_le₀
      (le_add_of_nonneg_left zero_le_one) (by positivity))
  exact i.trans (mul_le_mul_of_nonneg_left
    (add_le_add (mul_le_of_le_one_right h.ann r) le_rfl) m)

lemma Bounds.endpoints {e : ℝ} (he : ∀ s t : ℝ, 0 < s → 0 < t → E t-E s ≤ e)
    {u v : H} (hu : Tendsto (fun s => w (p s y)) (𝓝[>] 0) (𝓝 u))
    (hv : Tendsto (fun t => w (p t y)) atTop (𝓝 v)) :
    dist u v ^ 2 ≤ e * (A + B * e) := by
  apply le_of_tendsto ((hu.dist tendsto_const_nhds).pow 2)
  filter_upwards [self_mem_nhdsWithin] with s hs
  apply le_of_tendsto ((tendsto_const_nhds.dist hv).pow 2)
  filter_upwards [eventually_ge_atTop s] with t ht
  have hi := he s t hs (lt_of_lt_of_le hs ht)
  have m := (nn h hs ht (one_lt_two (α := ℝ))).1
  exact (h.dist_sq hs ht).trans (mul_le_mul hi
    (add_le_add le_rfl (mul_le_mul_of_nonneg_left hi h.bnn))
    (add_nonneg h.ann (mul_nonneg h.bnn m)) (m.trans hi))

end OAI.NumberTheory.Langlands.BlochKato.HS.Clock
