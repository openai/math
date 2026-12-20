module
public import OAI.NumberTheory.BSD.C11.B.Slope.Collapse
public import OAI.NumberTheory.BSD.C10.Loss.WOn
public import OAI.NumberTheory.BSD.C10.Variation.Dual
import OAI.NumberTheory.BSD.Prob.Degree.Call
import OAI.NumberTheory.RankCircuits.Cash

@[expose] public noncomputable section
set_option autoImplicit false

open OAI.NumberTheory.HeckeWeil.AR Filter
open scoped Topology Matrix Matrix.Norms.Frobenius

namespace OAI.NumberTheory.BSD.C11.Slope
open C10 QHerm DualVariation Penalty

variable {ι : Type} [Fintype ι] {L : Type*} [RankLat L]
  {D : QDegree ι L} {W : QCol ι → ℝ → Penalty L → ℝ}

abbrev Plane (ι : Type) := QCol ι × ℝ

/-! Two endpoint penalty weights, independent. -/

def base (D : QDegree ι L) (A : L) (t : ℝ) (x : QCol ι) : ℝ :=
  (D.d A).eval x + t * len A

private lemma base_cont (D : QDegree ι L) (A : L) :
    Continuous (fun w : Plane ι => base D A w.2 w.1) := by
  unfold base
  fun_prop

private def test (D : QDegree ι L) (W : QCol ι → ℝ → Penalty L → ℝ)
    (A B : L) (p : Penalty L) (r s t : ℝ) (x : QCol ι) : ℝ :=
  W x (t+r) (p + (one r A + one s B)) - base D A (t+r) x

private lemma anti (b : BoxBase D W) {A B : L} (hA : D.reg A) (hB : D.reg B)
    {p : Penalty L} (hp : ∀ u ∈ p, D.reg u)
    (t : ℝ) (x : QCol ι) {r s r' s' : ℝ} (hr : 0 ≤ r) (hs : 0 ≤ s)
    (hr' : r ≤ r') (hs' : s ≤ s') :
    test D W A B p r' s' t x ≤ test D W A B p r s t x := by
  obtain ⟨_,_,i,h,k⟩ := b.horizontal x
  have reg (r s : ℝ) : ∀ u ∈ p + (one r A + one s B), D.reg u := by
    intro u hu
    simp only [mem_add, mem_one] at hu
    rcases hu with h|rfl|rfl
    · exact hp _ h
    · exact hA
    · exact hB
  unfold test base
  rw [← k.pressure _ _ (reg r s), ← k.pressure _ _ (reg r' s'), sub_le_iff_le_add]
  refine h.pressure_le (fun y hy => ?_)
  refine le_trans ?_ (add_le_add (sub_le_sub (h.le_pressure hy _ _) le_rfl) le_rfl)
  simp only [add_push, one_push, add_cost, one_cost, max_eq_left hr, max_eq_left hs,
    max_eq_left (hr.trans hr'), max_eq_left (hs.trans hs')]
  rw [← k.len_eq A]
  cash only [
    mul_nonneg (sub_nonneg.mpr hr') (gap_nonneg (i A) y),
    congrArg ((r'-r) * ·) (gap_sub_rev (i A) y),
    mul_nonneg (sub_nonneg.mpr hs') (gap_nonneg y (i B))]

private lemma test_joint (b : BoxBase D W) {A B : L}
    (hA : D.reg A) (hle : A ≤ B) (hB : D.reg B)
    {p : Penalty L} (hp : ∀ u ∈ p, D.reg u) (hc : p.cost A = 0)
    (lo hi : ℝ) :
    Joint (fun N w => W w.1 (N+w.2) (p + (one (N+lo) A + one (N-hi) B)) -
          base D A (N+w.2) w.1)
      (fun w : Plane ι => WOn W w.1 A B (w.2-lo) p) := by
  intro w
  let l := (atTop : Filter ℝ) ×ˢ 𝓝 w
  have hx : Tendsto (fun z => z.2.1) l (𝓝 w.1) :=
    continuous_fst.continuousAt.tendsto.comp tendsto_snd
  have ht : Tendsto (fun z => z.2.2-lo) l (𝓝 (w.2-lo)) :=
    (continuous_snd.continuousAt.tendsto.comp tendsto_snd).sub_const lo
  have hs (a : ℝ) : Tendsto (fun z => z.1+a) l atTop :=
    tendsto_atTop_add_const_right _ _ tendsto_fst
  have aux (a : ℝ) : Tendsto
      (fun z => test D W A B p (z.1+a) (z.1+a) (z.2.2-lo) z.2.1) l
      (𝓝 (WOn W w.1 A B (w.2-lo) p)) := by
    have h := b.tendsto_WOn_pair hA hle hB p hp hx ht (hs a)
    have hb := (base_cont D A).continuousAt.tendsto.comp (hx.prodMk_nhds ht)
    have H := h.sub hb
    simp only [QDegree.d_probe, hc, sub_zero, Function.comp_apply, base,
      add_sub_cancel_left] at H
    exact H.congr (fun z => by unfold test base pairPen; ring)
  suffices Tendsto (fun z => test D W A B p (z.1+lo) (z.1+ -hi) (z.2.2-lo) z.2.1) l
      (𝓝 (WOn W w.1 A B (w.2-lo) p)) from this.congr fun z => by
    rw [test, show z.2.2-lo+(z.1+lo) = z.1+z.2.2 by ring, ← sub_eq_add_neg z.1 hi]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' (aux (max lo (-hi))) (aux (min lo (-hi))) ?_ ?_
  · filter_upwards [(hs lo).eventually (eventually_ge_atTop 0),
      (hs (-hi)).eventually (eventually_ge_atTop 0)] with z hr hs
    exact anti b hA hB hp _ _ hr hs (by gcongr; exact le_max_left ..) (by gcongr; exact le_max_right ..)
  · filter_upwards [(hs (min lo (-hi))).eventually (eventually_ge_atTop 0)] with z hr
    exact anti b hA hB hp _ _ hr hr (by gcongr; exact min_le_left ..) (by gcongr; exact min_le_right ..)

/-- Boolean `true` for positive side (baseline lower cut); `false` negative
side (baseline upper cut). -/
def σ (s : Bool) : ℝ := if s then 1 else -1
def η (s : Bool) : ℝ := if s then 0 else 1

@[simp] lemma σ_true : σ true = 1 := rfl
@[simp] lemma σ_false : σ false = -1 := rfl
@[simp] lemma η_true : η true = 0 := rfl
@[simp] lemma η_false : η false = 1 := rfl

structure Slice (D : QDegree ι L) (W : QCol ι → ℝ → Penalty L → ℝ) where
  box : BoxBase D W
  A : L
  B : L
  hA : D.reg A
  hB : D.reg B
  le : A ≤ B
  g : QHerm ι
  d_eq : (len B - len A) • g = D.d B - D.d A

namespace Slice
variable (I : Slice D W)

def mass : ℝ := len I.B - len I.A

def γ (w : Plane ι) : ℝ := I.mass * (I.g.eval w.1 + w.2)

lemma γ_cont : Continuous I.γ := by unfold γ; fun_prop

lemma d_eval (x : QCol ι) : I.mass * I.g.eval x = (D.d I.B).eval x - (D.d I.A).eval x := by
  rw [← eval_smul, mass, I.d_eq, eval_sub]

lemma base_sub (w : Plane ι) (N : ℝ) :
    base D I.B (N+w.2) w.1 - base D I.A (N+w.2) w.1 = I.γ w + N * I.mass := by
  rw [base, base, γ, mul_add, I.d_eval, mass]
  ring

/-- Excess over side baseline. `z` is signed (i.e., use negative on negative side). -/
def ex (s : Bool) (z N : ℝ) (w : Plane ι) : ℝ :=
  W w.1 (N+w.2) (charge N I.A I.B z) - base D I.A (N+w.2) w.1 -
    η s * (I.γ w - z*I.mass)

lemma ex_joint_zero (N : ℝ) :
    (fun w => I.ex true 0 N w - I.ex false 0 N w) = I.γ := by
  funext w
  simp [ex]

lemma delta_eq (s : Bool) (lo hi N : ℝ) :
    delta W N I.A I.B lo hi = fun w =>
      I.ex s lo N w - I.ex s hi N w + (hi-lo) * (η s * I.mass) := by
  funext w
  unfold delta ex
  ring

lemma charge_reg (N z : ℝ) : ∀ u ∈ charge N I.A I.B z, D.reg u := by
  intro u hu
  simp only [charge, mem_add, mem_one] at hu
  rcases hu with rfl|rfl
  · exact I.hA
  · exact I.hB

lemma ex_cont (s : Bool) (z N : ℝ) : Continuous (I.ex s z N) :=
  (((I.box.continuous _ (I.charge_reg N z)).sub (base_cont D I.A)).comp
    (continuous_fst.prodMk (continuous_const.add continuous_snd))).sub
    (continuous_const.mul (I.γ_cont.sub continuous_const))

def curve (s : Bool) (x : QCol ι) (z : ℝ) : ℝ :=
  WOn W x I.A I.B (-z) 0 - η s * (I.mass * I.g.eval x - z * I.mass)

lemma ex_joint (s : Bool) (z : ℝ) :
    Joint (I.ex s z) (fun w => I.curve s w.1 (z-w.2)) := by
  intro w
  have h := test_joint I.box I.hA I.le I.hB (p := 0) (by simp) (by simp) z z w
  simp only [zero_add] at h
  dsimp only
  rw [curve, neg_sub, show I.mass * I.g.eval w.1 - (z-w.2) * I.mass =
    I.γ w - z*I.mass by unfold γ; ring]
  exact h.sub (((I.γ_cont.continuousAt.tendsto.comp tendsto_snd).sub_const _).const_mul _)

lemma curve_scale (s : Bool) (x : QCol ι) {r : ℝ} (hr : 0 < r) (z : ℝ) :
    I.curve s (r • x) z = r^2 * I.curve s x (z/r^2) := by
  have h := I.box.scale_WOn I.hA I.le I.hB x (-(z/r^2)) 0 (by simp) r hr
  rw [mul_neg, mul_div_cancel₀ _ (pow_pos hr 2).ne', zero_scale] at h
  rw [curve, curve, h, eval_smul_vec]
  field_simp

/-! Sweep endpoints -/

def endpt (s : Bool) := if s then I.A else I.B

lemma endpt_reg (s : Bool) : D.reg (I.endpt s) := by
  cases s
  · exact I.hB
  · exact I.hA

lemma endpoint_W (s : Bool) (w : Plane ι) (N : ℝ) (hN : 0 ≤ N) :
    W w.1 (N+w.2) (charge N I.A I.B (σ s * N)) =
      W w.1 (N+w.2) (one N (I.endpt s) + one N (I.endpt s)) := by
  obtain ⟨_,_,i,h,k⟩ := I.box.horizontal w.1
  rw [← k.pressure _ _ (I.charge_reg _ _), ← k.pressure _ _ (by simpa using I.endpt_reg s)]
  unfold Degree.pressure
  refine congrArg (fun d : Degree _ => d.call _) (h.penalize_congr (fun y _ => ?_))
  have h2 : 0 ≤ N+N := add_nonneg hN hN
  cases s <;> simp [charge, endpt, max_eq_left hN, max_eq_left h2, add_mul]

lemma endpoint (s : Bool) :
    Joint (fun N => I.ex s (σ s * N) N) (fun _ => 0) := by
  intro w
  have h := I.endpt_reg s
  have lim := test_joint I.box h le_rfl h (p := 0) (by simp) (by simp) 0 0 w
  obtain ⟨_,_,i,d,k⟩ := I.box.horizontal w.1
  simp only [add_zero, sub_zero, zero_add] at lim
  rw [← k.pressureBetween h le_rfl h _ _ (by simp),
    d.pressureBetween_diag_zero (k.agree _ h).1] at lim
  refine lim.congr' ?_
  filter_upwards [tendsto_fst.eventually (eventually_ge_atTop 0)]
  rintro ⟨N,z⟩ hN
  dsimp only
  rw [ex, I.endpoint_W s z N hN]
  cases s
  · simp only [endpt, Bool.false_eq_true, ↓reduceIte, η_false, σ_false]
    cash only [I.base_sub z N]
  · simp [endpt]

/-! Via moves -/

def span (U : L) : ℝ := len U - len I.A

def via (s : Bool) (lo hi : ℝ) (U : L) (N : ℝ) (w : Plane ι) : ℝ :=
  W w.1 (N+w.2) (viaCharge N I.A I.B lo hi U) - base D I.A (N+w.2) w.1 -
    η s * (I.γ w - hi*I.mass + (hi-lo)*I.span U)

lemma viaDelta_eq (s : Bool) (lo hi : ℝ) (U : L) (N : ℝ) :
    viaDelta W N I.A I.B lo hi U = fun w =>
      I.via s lo hi U N w - I.ex s hi N w + (hi-lo) * (η s * I.span U) := by
  funext w
  unfold viaDelta via ex
  ring

lemma viaCharge_reg (lo hi : ℝ) {U : L} (hU : D.reg U) (N : ℝ) :
    ∀ u ∈ viaCharge N I.A I.B lo hi U, D.reg u := by
  intro u hu
  simp only [viaCharge, mem_add, mem_one] at hu
  rcases hu with rfl|rfl|rfl
  · exact hU
  · exact I.hA
  · exact I.hB

lemma via_cont (s : Bool) (lo hi : ℝ) {U : L} (hU : D.reg U) (N : ℝ) :
    Continuous (I.via s lo hi U N) :=
  (((I.box.continuous _ (I.viaCharge_reg lo hi hU N)).sub (base_cont D I.A)).comp
    (continuous_fst.prodMk (continuous_const.add continuous_snd))).sub
    (continuous_const.mul ((I.γ_cont.sub continuous_const).add continuous_const))

lemma via_nonneg (s : Bool) {lo hi : ℝ} {U : L} (hU : D.reg U)
    (ha : I.A ≤ U) (hb : U ≤ I.B) {N : ℝ} (hl : -N ≤ lo) (hle : lo ≤ hi)
    (w : Plane ι) :
    0 ≤ I.via s lo hi U N w := by
  obtain ⟨_,_,i,d,k⟩ := I.box.horizontal w.1
  rw [via, ← k.pressure _ _ (I.viaCharge_reg lo hi hU N),
    sub_nonneg, le_sub_iff_add_le]
  obtain ⟨hr,hd⟩ := k.agree _ (I.endpt_reg s)
  refine le_trans ?_ (d.le_pressure hr _ _)
  rw [k.len_eq, k.cost_push, hd, QDegree.d_probe, ← base]
  cases s
  · simp only [endpt, Bool.false_eq_true, ↓reduceIte, η_false, viaCharge, span,
      add_cost, one_cost, max_eq_left (sub_nonneg.mpr hle),
      max_eq_left (show 0 ≤ N+lo from by linarith only [hl]), gap_eq,
      inf_eq_right.mpr hb, inf_eq_right.mpr I.le, inf_idem]
    have h := I.base_sub w N
    unfold mass at h ⊢
    cash only [h]
  · simp [endpt, viaCharge, gap_eq, inf_eq_left.mpr ha, inf_eq_left.mpr I.le]

def viaCurve (s : Bool) (lo hi : ℝ) (U : L) (w : Plane ι) : ℝ :=
  WOn W w.1 I.A I.B (w.2-lo) (one (hi-lo) U) -
    η s * (I.γ w - hi*I.mass + (hi-lo)*I.span U)

lemma via_joint (s : Bool) (lo hi : ℝ) {U : L} (hU : D.reg U)
    (ha : I.A ≤ U) :
    Joint (I.via s lo hi U) (I.viaCurve s lo hi U) := by
  intro w
  have h := test_joint I.box I.hA I.le I.hB (p := one (hi-lo) U) (by simpa)
    (by simp [gap_eq, inf_eq_left.mpr ha]) lo hi w
  exact h.sub ((((I.γ_cont.continuousAt.tendsto.comp tendsto_snd).sub_const _).add_const
    _).const_mul _)

def cut (U : L) := clamp I.A I.B U

lemma cut_reg {U : L} (hU : D.reg U) : D.reg (I.cut U) :=
  D.reg_sup I.hA (D.reg_inf hU I.hB)

lemma le_cut (U : L) : I.A ≤ I.cut U := le_sup_left
lemma cut_le (U : L) : I.cut U ≤ I.B := sup_le I.le inf_le_right

lemma span_cut (U : L) :
    I.span (I.cut U) = len (I.B ⊓ U) - len (I.A ⊓ U) := by
  rw [span, cut, clamp, inf_comm U]
  have h := len_val I.A (I.B ⊓ U)
  rw [← inf_assoc, inf_eq_left.mpr I.le] at h
  cash only [h]

/-! Reading curve limits in a horizontal realization. -/

variable {M : Type*} [RankLat M]

structure Realizes (x : QCol ι) (d : Degree M) (bar : L → M) : Prop where
  call : I.curve true x = d.call
  put : I.curve false x = d.put
  viaLower (s : Bool) {U : L} (hU : D.reg U) {lo hi : ℝ} (hle : lo ≤ hi)
    {y : M} (hy : d.Opt hi y) :
    (hi-lo) * (len (y ⊓ bar U) - η s * len (bar U)) ≤
      I.viaCurve s lo hi (I.cut U) (x,0) - I.curve s x hi

lemma Realizes.lipschitz {I : Slice D W} {x : QCol ι} {d : Degree M} {bar : L → M}
    (r : I.Realizes x d bar) (s : Bool) :
    LipschitzWith ⟨total M, total_nonneg M⟩ (I.curve s x) := by
  cases s
  · rw [r.put]; exact d.lipschitzWith_put
  · rw [r.call]; exact d.lipschitzWith_call

lemma realizes {x : QCol ι} {i : L → M} {h : Degree M} [Fact (i I.A ≤ i I.B)]
    (k : Horizontal D W x i h)
    (bar : L → Set.Icc (i I.A) (i I.B)) (hbar : ∀ U, (bar U).val = i (I.cut U)) :
    I.Realizes x (h.interval (k.agree _ I.hA).1 (k.agree _ I.hB).1) bar := by
  let d := h.interval (k.agree _ I.hA).1 (k.agree _ I.hB).1
  have e (z : ℝ) : WOn W x I.A I.B (-z) 0 = d.call z := by
    rw [← k.callBetween I.hA I.le I.hB, show d.call = _ from h.call_interval ..]
  constructor
  · funext z
    simp only [curve, e, η_true, zero_mul, sub_zero, d]
  · funext z
    rw [h.put_interval, Degree.putBetween, k.callBetween I.hA I.le I.hB, k.len_eq,
      k.len_eq, (k.agree _ I.hA).2, (k.agree _ I.hB).2]
    simp only [QDegree.d_probe, curve, η_false, I.d_eval]
    unfold mass
    ring
  · intro s U hU lo hi hle y hy
    have p : WOn W x I.A I.B (-lo) (one (hi-lo) (I.cut U)) =
        d.pressure (-lo) (one (hi-lo) (bar U)) := by
      rw [← k.pressureBetween I.hA I.le I.hB _ _ (by simpa using I.cut_reg hU)]
      unfold d
      rw [h.pressure_interval, one_push, one_push, hbar]
    have lenBar : I.span (I.cut U) = len (bar U) := by
      rw [ShaFiniteness.len_Icc, hbar, k.len_eq, k.len_eq, span]
    simp only [viaCurve, zero_sub, p, γ, lenBar, curve, e]
    change d.Opt _ _ at hy
    have ineq := d.le_pressure hy.reg (-lo) (one (hi-lo) (bar U))
    rw [one_cost, max_eq_left (sub_nonneg.mpr hle), gap_eq] at ineq
    cash only [ineq, hy.eq]

end Slice
end OAI.NumberTheory.BSD.C11.Slope
