module

public import OAI.NumberTheory.Langlands.BlochKato.Joint.Sheet.Recovery

/-!
# Changing horizontal units in the sheet
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.Joint

open Filter MeasureTheory Topology
open scoped ENNReal

variable {L : Type} [CompleteLattice L] [Ranked L] [CutOK L]

namespace Lot

variable {S : House L} (A : Lot S) {u : ℝ} (hu : 0 < u)

def scale {u : ℝ} (hu : 0 < u) : Lot S where
  bill z := u * A.bill z
  zero := by rw [A.zero,mul_zero]
  super x y := by
    rw [← mul_add, ← mul_add]
    exact mul_le_mul_of_nonneg_left (A.super x y) hu.le
  fence {ε} e := by
    obtain ⟨t,k⟩ := A.fence (div_pos e hu)
    refine ⟨u*t,fun z g => ?_⟩
    linarith only [mul_le_mul_of_nonneg_left (k z g) hu.le, mul_div_cancel₀ ε hu.ne']

omit [CutOK L] in
lemma scale_ask (t z) : (A.scale hu).ask t z = u * A.ask (t/u) z := by
  simp only [scale,ask]
  field_simp

omit [CutOK L] in
lemma scale_sight (t z) (s : A.Sight (t/u) z) : (A.scale hu).Sight t z := by
  refine ⟨s.good,fun y g => ?_⟩
  rw [scale_ask,scale_ask]
  exact mul_le_mul_of_nonneg_left (s.add y g) hu.le

lemma scale_call (t) : (A.scale hu).call.A (u*t) = u * A.call.A t := by
  have e z : (A.scale hu).ask (u*t) z = u * A.ask t z := by
    rw [scale_ask,mul_div_cancel_left₀ _ hu.ne']
  refine le_antisymm ((A.scale hu).call_le fun z g =>
     (e z).trans_le (by gcongr; exact A.test _ g))
    ((le_div_iff₀' hu).mp (A.call_le fun z g =>
      (le_div_iff₀' hu).mpr ((e z).symm.trans_le ((A.scale hu).test _ g))))

private lemma scale_density (t) :
    (A.scale hu).call.density (u*t) = u * A.call.density t := by
  unfold Call.density Call.L
  rw [scale_call,← mul_neg,scale_call]
  rw [show (A.scale hu).call.total = u * A.call.total from rfl]
  ring


open intervalIntegral in
lemma scaled_bound (h : (A.scale hu).call.Finite) :
    A.call.Finite ∧ u^2 * A.call.E ≤ (A.scale hu).call.E := by
  rw [← le_div_iff₀' (sq_pos_of_pos hu)]
  apply A.call.of_bound
  intro t _
  have e := integral_comp_mul_left (a := 0) (b := t) (A.scale hu).call.density hu.ne'
  simp_rw [scale_density] at e
  rw [intervalIntegral.integral_const_mul,mul_zero,← Call.cap,← Call.cap,smul_eq_mul] at e
  field_simp at e ⊢
  linarith only [e,h.sum (u*t) (u*t)]

omit [CutOK L] in
lemma ext {A B : Lot S} (h : ∀ z, A.bill z = B.bill z) : A = B := by
  cases A
  cases B
  congr
  exact funext h

end Lot

namespace Sheet

variable (W : Sheet L)

private def archive {u : Bool → ℝ} (p : ∀ i, 0 < u i) : Sheet L where
  S := W.S
  lot i := (W.lot i).scale (p i)
  seats d i a b := ENNReal.ofReal (u i * u (!i)) * W.seats d i (a/u i) (b/u (!i))
  symm d i a b := by rw [W.symm,mul_comm (u i),Bool.not_not]
  vanishes d i a b h := by
    rw [W.vanishes, mul_zero]
    exact fun z f g => h z ((W.lot i).scale_sight _ _ _ f) ((W.lot _).scale_sight _ _ _ g)
  all h e i a b := by
    rw [← ENNReal.mul_iSup]
    exact mul_le_mul_right (W.all h e i _ _) _
  step d i a b {s t c} hs ht h := by
    have p₁ := p i
    have p₂ := p (!i)
    have k := mul_pos p₁ p₂
    rw [sub_div, sub_div]
    conv_rhs =>
      arg 2
      rw [← mul_div_cancel₀ c k.ne', ENNReal.ofReal_mul k.le]
    rw [← mul_add]
    gcongr
    refine W.step d i _ _ (by positivity) (by positivity) ?_
    intro z f g
    have v := h z ((W.lot i).scale_sight _ _ _ f) ((W.lot _).scale_sight _ _ _ g)
    rw [Lot.scale_ask,Lot.scale_ask] at v
    field_simp
    linarith only [v]

variable {l : ℝ} (p : 0 < l)

private def ruler {l : ℝ} (p : 0 < l) : Sheet L :=
  W.archive (u := Bool.rec l 1) (fun i => by cases i; exact p; exact one_pos)

private lemma Gh : (W.ruler p).G = (W.D l p).call := by
  apply congrArg Lot.call
  apply Lot.ext
  intro z
  simp [D,ruler,archive, Lot.mix,Lot.scale]

private lemma diagonal (t s) :
    (W.ruler p).R false t s = l * W.R false (t/l) s := by
  simp only [R,H,A,Lot.total,ruler,archive, Bool.not_false,Lot.scale,mul_one,div_one,
    ENNReal.toReal_mul, ENNReal.toReal_ofReal p.le]
  field_simp

theorem ray_cost (m : (W.D l p).call.Finite) {x}
    (h : Tendsto (fun t => W.R false (t/l) t) atTop (𝓝 x)) :
    W.Sunny x ∧ l^2 * (W.A false).E + (W.A true).E ≤
      64 * ((W.D l p).call.E + max (-(l*x)) 0) := by
  have k : (W.ruler p).Sunny (l*x) :=
    ⟨by rwa [Mild,Gh], (h.const_mul l).congr (fun _ => (W.diagonal p _ _).symm)⟩
  obtain ⟨a,h₁⟩ := (W.lot false).scaled_bound p (k.axis false)
  obtain ⟨b,h₂⟩ := (W.lot true).scaled_bound one_pos (k.axis true)
  rw [one_pow, one_mul] at h₂
  have t := k.cost
  rw [budget,Gh] at t
  refine ⟨?_,(add_le_add h₁ h₂).trans t⟩
  constructor
  · refine Call.combine a b one_pos one_pos ?_ ?_
    · rw [W.total false,one_mul,one_mul]; rfl
    · intro t
      rw [one_mul,one_mul]
      refine (W.D 1 one_pos).call_le ?_
      intro z g
      apply le_trans _ (add_le_add ((W.lot false).test t g) ((W.lot true).test t g))
      simp only [Lot.ask,D,Lot.mix]
      exact le_of_eq (by ring)
  · have v : Tendsto (fun t => (W.ruler p).R false (l*t) t) atTop (𝓝 (l*x)) := by
      refine k.limit_box false (tendsto_id.const_mul_atTop p) tendsto_id (max l (1/l)) ?_
      filter_upwards [eventually_ge_atTop (0:ℝ)] with t t0
      exact ⟨mul_le_mul_of_nonneg_right (le_max_left ..) t0,
        by rw [← mul_assoc]; nlinarith only [t0, (div_le_iff₀ p).mp (le_max_right l (1/l))]⟩
    have z := v.div_const l
    rw [mul_div_cancel_left₀ x p.ne'] at z
    refine z.congr fun t => ?_
    rw [diagonal,mul_div_cancel_left₀ t p.ne',mul_div_cancel_left₀ _ p.ne']
    rfl

theorem ray_uniform (m : (W.D l p).call.Finite) {x}
    (h : Tendsto (fun t => W.R false (t/l) t) atTop (𝓝 x))
    {a b K : ℝ} (k : 0 ≤ K) (pa : 0 ≤ a) (pb : 0 ≤ b)
    (ratio : l*a ≤ K*b) (ratio' : b ≤ K*(l*a)) :
    l * |W.R false a b| ≤ (1+32*K) * ((W.D l p).call.E + max (-(l*x)) 0) := by
  have s : (W.ruler p).Sunny (l*x) :=
    ⟨by rwa [Mild,Gh], (h.const_mul l).congr (fun _ => (W.diagonal p _ _).symm)⟩
  have u := s.uniform false k (mul_nonneg p.le pa) pb ratio ratio'
  rwa [budget,Gh,diagonal,mul_div_cancel_left₀ _ p.ne',abs_mul,abs_of_pos p] at u

end Sheet

end OAI.NumberTheory.Langlands.BlochKato.Joint
