module

public import OAI.NumberTheory.Langlands.BlochKato.Joint.Sheet

/-!
# The converse in the two-axis RR estimate
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.Joint

open Filter MeasureTheory Topology
open scoped ENNReal

/-! We keep the §S6 argument (bounds along the diagonal,
then along a horizontal connecting segment). In each estimate
we integrate an increment inequality by parts in meshed form.
We do **not** start with an axis degree on the completion. -/

open intervalIntegral

namespace Sheet

variable {L : Type} [CompleteLattice L] [Ranked L] [CutOK L] {W : Sheet L}
local notation "r" => rk (⊤ : L)

private lemma visible {i t z} (h : (W.lot i).Sight t z) {d} (p : 0 ≤ d) :
    d * (rk z - r) ≤ (W.A i).L (t+d) - (W.A i).L t := by
  unfold Call.L A
  linarith only [h.secant p]

private lemma move {a b c d e : ℝ} (h : a-c ≤ e+b-d) :
    a-b - (c-d) ≤ e := by linarith

private lemma Mild.diagonal_step (h : W.Mild) (i) {t d} (p : 0 ≤ t) (q : 0 ≤ d) :
    W.diag t - W.diag (t-d) ≤
      d * (W.G.L t + r*d) + t*((W.A i).L (t+d) - (W.A i).L t) := by
  rw [W.diag_eq i,W.diag_eq i,R,R]
  refine move (h.step i t t q q ?_)
  intro z u v
  rw [Call.L,W.total i]
  unfold Lot.ask
  linarith only [mul_le_mul_of_nonneg_left (W.G_test i t u.good) q,
    mul_le_mul_of_nonneg_left (visible u q) p]

private lemma Mild.diagonal (h : W.Mild) (i) {t} (p : 0 ≤ t) :
    W.diag t - W.diag 0 ≤ W.G.P t - (W.A i).P t + t*(W.A i).L t := by
  have c : Continuous (fun s => W.G.L s - (W.A i).L s) := W.G.L_cont.sub (W.A i).L_cont
  have := mesh_parts (H := W.diag) p c (W.A i).L_cont r 0 1
    (fun s d q e _ => by
      linarith only [h.diagonal_step i (e.trans (sub_le_self _ q.le)) q.le])
  rw [intervalIntegral.integral_sub (W.G.L_cont.intervalIntegrable ..)
    ((W.A i).L_cont.intervalIntegrable ..)] at this
  simpa [Call.P] using this

namespace Sunny

variable {x : ℝ} (h : W.Sunny x)
include h

/-- The right tail. First bound the area over the final height;
then exhaust. -/
lemma P (i t) : (W.A i).P t ≤ 2 * W.budget x := by
  have g : W.G.Finite := h.mild
  have lim := (W.A i).L_lim.const_mul t
  rw [mul_zero] at lim
  rw [← sub_zero ((W.A i).P t)]
  apply le_of_tendsto (tendsto_const_nhds.sub lim)
  filter_upwards [eventually_ge_atTop t,eventually_ge_atTop 0] with s ts p
  linarith only [h.mild.diagonal i p,h.lower p,h.mild.upper (le_refl 0),
    g.P s,(W.A i).P_fence ts,W.cost x,W.budget_nonneg x]

end Sunny

/-! Horizontal step from (-t,t) to (t,t), with a change of estimate at 0.
For the first half use
`v(z)+t*r(z) ≤ A_G(a/2)+(t+a/2)*r(z)`
by nonnegativity of `h(z)+a*r(z)` on eligible cuts. -/

private lemma Mild.first_step (h : W.Mild) (i) {t a d} (p : 0 ≤ t+a/2) (q : 0 ≤ d) :
    W.H i a t - W.H i (a-d) t ≤
      d * W.G.A (a/2) + (t+a/2)*((W.A i).A (a+d) - (W.A i).A a) := by
  refine h.horizontal _ _ _ q (fun z u _ => ?_)
  have := mul_nonneg q u.nonneg
  unfold A
  unfold Lot.ask at *
  linarith only [this,mul_le_mul_of_nonneg_left (W.G_test i (a/2) u.good) q,
    mul_le_mul_of_nonneg_left (u.secant q) p]

private lemma Mild.first (h : W.Mild) (i) {t} (p : 0 ≤ t) :
    W.R i 0 t ≤ 2 * W.G.E + t*(W.A i).L 0 - (W.A i).N t / 2 := by
  have g : W.G.Finite := h
  have a : Continuous (fun a : ℝ => W.G.A (a/2)) :=
    W.G.continuous.comp (continuous_id.div_const _)
  have b : Continuous (fun a => (W.A i).A a / 2) := (W.A i).continuous.div_const _
  have c : Continuous (fun a => W.G.A (a/2) - (W.A i).A a / 2) := a.sub b
  have v := mesh_parts (H := fun a => W.H i a t) (neg_nonpos.mpr p)
    c (W.A i).continuous 0 t (1/2) (fun s d q e _ => by
      linarith only [h.first_step i (show 0 ≤ t+s/2 by linarith only [p,e,q]) q.le])
  rw [intervalIntegral.integral_sub (a.intervalIntegrable ..) (b.intervalIntegrable ..),
    intervalIntegral.integral_div, integral_comp_div _ (by norm_num), neg_div, zero_div,smul_eq_mul] at v
  have n := g.N (t/2)
  unfold R Call.L
  unfold Call.N at *
  have e := h.corner i (-t)
  rw [neg_neg] at e
  linarith only [v,n,e,W.G.E_nonneg,mul_nonneg p ((W.A i).nonneg (-t))]

private lemma Mild.second_step (h : W.Mild) (i) {t a d} (p : a ≤ t) (q : 0 ≤ d) :
    W.R i a t - W.R i (a-d) t ≤
      d * (W.A (!i)).L a + (t-a)*((W.A i).L (a+d) - (W.A i).L a) := by
  refine move (h.horizontal i a t q (fun z u _ => ?_))
  have v : (W.lot (!i)).bill z + a * rk z ≤ (W.A (!i)).A a :=
    (W.lot (!i)).test _ u.good
  rw [Call.L]
  unfold Lot.ask
  linarith only [mul_le_mul_of_nonneg_left v q,
    mul_le_mul_of_nonneg_left (visible u q) (sub_nonneg.mpr p)]

private lemma Mild.second (h : W.Mild) (i) {t} (p : 0 ≤ t) :
    W.diag t - W.R i 0 t ≤
      (W.A (!i)).P t + (W.A i).P t - t*(W.A i).L 0 := by
  have a := (W.A (!i)).L_cont
  have b := (W.A i).L_cont
  have c : Continuous (fun s => (W.A (!i)).L s + (W.A i).L s) := a.add b
  have v := mesh_parts (H := fun s => W.R i s t) p c b 0 t (-1)
    (fun s d q _ e => by linarith only [h.second_step i e q.le])
  rw [intervalIntegral.integral_add (a.intervalIntegrable ..) (b.intervalIntegrable ..)] at v
  rw [W.diag_eq i]
  simpa [Call.P,sub_eq_add_neg] using v

namespace Sunny

variable {x : ℝ} (h : W.Sunny x)
include h

lemma axis_bound (i) : (W.A i).Finite ∧ (W.A i).E ≤ 32 * W.budget x :=
  (W.A i).of_bound fun t ht => by
    linarith only [h.mild.first i ht, h.mild.second i ht, h.lower ht,
      h.P i t, h.P (!i) t, W.cost x]

lemma axis (i) : (W.A i).Finite := (h.axis_bound i).1

lemma cost : (W.A false).E + (W.A true).E ≤ 64 * W.budget x := by
  linarith only [(h.axis_bound false).2,(h.axis_bound true).2]

lemma mix {l} (hl : 0 < l) : (W.D l hl).call.Finite := by
  refine Call.combine (h.axis false) (h.axis true) hl one_pos ?_ ?_
  · rw [W.D_total,one_mul]
  · intro t
    refine (W.D l hl).call_le (fun z hz => ?_)
    have a := (W.lot false).test t hz
    have b := (W.lot true).test t hz
    simp only [Lot.ask,A,D,Lot.mix] at *
    linarith only [mul_le_mul_of_nonneg_left a hl.le,b]

end Sunny

/-- Horizontal comparison of residuals, also when χ is −∞. -/
lemma Mild.stepR (h : W.Mild) (i b) {s t} (le : s ≤ t) :
    W.R i t b - W.R i s b ≤ (t-s)*(W.A (!i)).L b := by
  nth_rw 1 [show s = t-(t-s) by ring]
  refine move (h.horizontal i t b (sub_nonneg.mpr le) (fun z u _ => ?_))
  rw [Call.L]
  unfold A
  linarith only [mul_le_mul_of_nonneg_left ((W.lot (!i)).test b u.good) (sub_nonneg.mpr le)]

lemma Mild.box (h : W.Mild) (i) {s t a b} (sa : s ≤ a) (sb : s ≤ b)
    (at' : a ≤ t) (bt : b ≤ t) {M} (wide : t-s ≤ M*s) :
    let e := M*(s*(W.A i).L s + s*(W.A (!i)).L s)
    W.diag t - e ≤ W.R i a b ∧ W.R i a b ≤ W.diag s + e := by
  dsimp
  have step (i : Bool) {x y z} (sx : s ≤ x) (xy : x ≤ y) (yt : y ≤ t) (sz : s ≤ z) :
      W.R i y z - W.R i x z ≤ M*s*(W.A (!i)).L s :=
    (h.stepR i z xy).trans (mul_le_mul ((sub_le_sub yt sx).trans wide)
      ((W.A _).L_anti sz) ((W.A _).L_nonneg _)
      ((sub_nonneg.mpr (sb.trans bt)).trans wide))
  constructor
  · have v := step (!i) sb bt le_rfl (sa.trans at')
    rw [W.R_flip,W.R_flip (!i),Bool.not_not] at v
    rw [W.diag_eq i]
    linarith only [step i sa at' le_rfl sb,v]
  · have v := step (!i) le_rfl sb bt sa
    rw [W.R_flip,W.R_flip (!i),Bool.not_not] at v
    rw [W.diag_eq i]
    linarith only [step i le_rfl sa at' le_rfl,v]

/-! ## Comparable widths and freedom of polarization -/

private lemma narrow {a b M : ℝ} (pa : 0 ≤ a) (pb : 0 ≤ b) (ab : a ≤ M*b) (ba : b ≤ M*a) :
    max a b - min a b ≤ M * min a b := by
  rcases le_total a b with l|l
  · rw [min_eq_left l,max_eq_right l]
    exact (sub_le_self _ pa).trans ba
  · rw [min_eq_right l,max_eq_left l]
    exact (sub_le_self _ pb).trans ab

private lemma plus {α : Type*} {f : Filter α} {x : EReal} {g h : α → ℝ}
    (l : Tendsto (fun a => (g a : EReal)) f (𝓝 x)) (e : Tendsto h f (𝓝 0)) :
    Tendsto (fun a => ((g a + h a : ℝ) : EReal)) f (𝓝 x) := by
  simpa [Function.comp_def] using (EReal.continuousAt_add (p := (x,(0:ℝ)))
    (by simp) (by simp)).tendsto.comp (l.prodMk_nhds (EReal.tendsto_coe.mpr e))

theorem Mild.limit_box (h : W.Mild) (axis : ∀ i, (W.A i).Finite)
    {x : EReal} (lim : Tendsto (fun t => (W.diag t : EReal)) atTop (𝓝 x))
    (i) {α : Type*} {f : Filter α} {a b : α → ℝ}
    (ha : Tendsto a f atTop) (hb : Tendsto b f atTop) (M : ℝ)
    (width : ∀ᶠ s in f, a s ≤ M*b s ∧ b s ≤ M*a s) :
    Tendsto (fun s => (W.R i (a s) (b s) : EReal)) f (𝓝 x) := by
  let lo s := min (a s) (b s)
  let hi s := max (a s) (b s)
  have l : Tendsto lo f atTop := tendsto_atTop.mpr fun t => by
    filter_upwards [ha.eventually (eventually_ge_atTop t), hb.eventually (eventually_ge_atTop t)]
      with _ using le_min
  have u : Tendsto hi f atTop := tendsto_atTop_mono (fun _ => le_max_left ..) ha
  have e := (((axis i).tail_lim.comp l).add ((axis (!i)).tail_lim.comp l)).const_mul M
  rw [zero_add,mul_zero] at e
  have pu := plus (show Tendsto (fun s => (W.diag (lo s) : EReal)) f (𝓝 x) from lim.comp l) e
  have ne := e.neg
  rw [neg_zero] at ne
  have pl := plus (show Tendsto (fun s => (W.diag (hi s) : EReal)) f (𝓝 x) from lim.comp u) ne
  have v := l.eventually (eventually_ge_atTop 0)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' pl pu ?_ ?_
  all_goals
    filter_upwards [width,v] with s w z
    have := h.box i (min_le_left ..) (min_le_right ..)
      (le_max_left ..) (le_max_right ..)
      (narrow (le_min_iff.mp z).1 (le_min_iff.mp z).2 w.1 w.2)
  · exact EReal.coe_le_coe_iff.mpr this.1
  · exact EReal.coe_le_coe_iff.mpr this.2

namespace Sunny

variable {x : ℝ} (h : W.Sunny x)
include h

theorem uniform (i) {a b M} (m : 0 ≤ M) (pa : 0 ≤ a) (pb : 0 ≤ b)
    (ab : a ≤ M*b) (ba : b ≤ M*a) :
    |W.R i a b| ≤ (1+32*M) * W.budget x := by
  have pu := le_min pa pb
  obtain ⟨lo,hi⟩ := h.mild.box i (min_le_left ..) (min_le_right ..)
    (le_max_left ..) (le_max_right ..) (narrow pa pb ab ba)
  have t j : min a b * (W.A j).L (min a b) ≤ 16*W.budget x := by
    linarith only [(h.axis j).tail pu,(h.axis_bound j).2]
  have e := mul_le_mul_of_nonneg_left (add_le_add (t i) (t (!i))) m
  exact abs_le.mpr ⟨by linarith only [lo,e,h.lower (le_max_of_le_left pa) (t:=max a b)],
    by linarith only [hi,e,h.mild.upper pu,W.cost x,W.budget_nonneg x]⟩

theorem limit_box (i) {α : Type*} {f : Filter α} {a b : α → ℝ}
    (ha : Tendsto a f atTop) (hb : Tendsto b f atTop) (M : ℝ)
    (width : ∀ᶠ s in f, a s ≤ M*b s ∧ b s ≤ M*a s) :
    Tendsto (fun s => W.R i (a s) (b s)) f (𝓝 x) := by
  exact EReal.tendsto_coe.mp
    (h.mild.limit_box h.axis (EReal.tendsto_coe.mpr h.limit) i ha hb M width)

/-- §S6 polar via the tilted diagonal and both width intercepts. -/
theorem tilted {l} (hl : 0 < l) (c : ℝ) :
    x + (c*((W.A true).total-l*(W.A false).total) - r*l*c^2)
      ≤ (W.D l hl).call.E / (4*l) := by
  have a : Tendsto (fun t => t+c) atTop atTop := tendsto_atTop_add_const_right _ _ tendsto_id
  have b : Tendsto (fun t => t-c) atTop atTop := tendsto_atTop_add_const_right _ _ tendsto_id
  have e := h.limit_box false a (b.const_mul_atTop hl) (max (2/l) (2*l)) (by
    filter_upwards [a.eventually (eventually_ge_atTop 0),b.eventually (eventually_ge_atTop 0),
      eventually_ge_atTop (3*c),eventually_ge_atTop (-(3*c))] with t u v m n
    constructor
    · refine le_trans ?_ (mul_le_mul_of_nonneg_right (le_max_left ..) (mul_nonneg hl.le v))
      rw [← mul_assoc,div_mul_cancel₀ _ hl.ne']
      linarith only [m]
    · refine le_trans ?_ (mul_le_mul_of_nonneg_right (le_max_right ..) u)
      linarith only [mul_le_mul_of_nonneg_left n hl.le])
  apply le_of_tendsto (e.add_const _)
  filter_upwards [eventually_ge_atTop 0] with t ht
  rw [← W.residual hl]
  exact (W.crosses hl c).upper (h.mix hl) ht

theorem polar {l} (hl : 0 < l) : x ≤ (W.D l hl).call.E / (4*l) := by
  simpa using h.tilted hl 0

theorem centered {l} (hl : 0 < l) :
    x - (W.A false).total * (W.A true).total / r ≤
      ((W.D l hl).call.E - (W.D l hl).call.total ^ 2 / r) / (4*l) := by
  by_cases hr : r = 0
  · simp only [hr,div_zero,sub_zero]
    exact h.polar hl
  have e := h.tilted hl (((W.A true).total-l*(W.A false).total) / (2*l*r))
  rw [W.D_total,sub_div,le_sub_iff_add_le]
  refine le_trans (le_of_eq ?_) e
  field_simp
  ring

end Sunny

end Sheet
end OAI.NumberTheory.Langlands.BlochKato.Joint
