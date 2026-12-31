module

public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Backdrop.Delay.Generator
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Backdrop.Delay.Rate
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Optics.Cyl.ArrivalAPI
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.RealArith

/-!
# Propagation of gap and angular budgets along signals
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Backdrop.Delay

set_option autoImplicit false
@[expose] public section
noncomputable section

open SmoothBranching SmoothBranching.Extensions
open scoped VacuumCollapse.Extensions.Matrix SmoothBranching.RealArith

open Kerr Optics _root_.Set _root_.Filter
open scoped _root_.ContDiff _root_.Matrix Matrix.Norms.Elementwise Topology
open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Elementwise SmoothBranching.FastInstances.Normed
sb_fix_matrix

/-!
## Contributions to the outside budget

One account measures gap, compressed by a rational function to absorb
quadratic errors over the full gap range. The other measures angular
separation from a generator. The power two matches the quadratic cost
for angular deviations from the outward light direction.
-/

section

/-- Scaling up the gap contribution. -/
def price (B : ℝ) := 20 * (1 + 5*B)^3

/-- Rational gap account. -/
def reserve (d : Backdrop) (B : ℝ) (z : V 4) :=
  price B * d.h.gap z / (1 + 5*B*d.h.gap z)

/-- Angular error squared. -/
def sep (d : Backdrop) (n : V 3) (z : V 4) := rad (ang z - d.D (z 0) n)^2

lemma sep_nonneg (d : Backdrop) (n : V 3) (z : V 4) : 0 ≤ sep d n z := sq_nonneg _

variable {d : Backdrop} {C B : ℝ} {z v : V 4} {n : V 3}

/-! ### Gap -/

private lemma high (hb : 0 < B) : 2 ≤ price B ∧ 1 + 5*B ≤ price B := by
  unfold price
  constructor <;> rarith [hb, hb * hb, hb * hb * hb]

lemma price_two (hb : 0 < B) : 2 ≤ price B := (high hb).1

private lemma scale (hb : 0 < B) {a : ℝ} (ha : 0 < a) (hu : a ≤ 1 + 5*B) :
    20 * a^2 * B ≤ price B := by
  have h := pow_le_pow_left₀ ha.le hu 2
  unfold price
  rarith [h * hb, sq_nonneg (1+5*B), sq_nonneg (1+5*B) * hb]

private lemma charge {r r' k a m : ℝ} (hb : 0 < B) (ha : 0 < a) (hu : a ≤ 1+5*B)
    (h : m^2 ≤ B * (k*r*a - r')) :
    price B / a^2 * r' ≤ k * (price B*r/a) - 20*m^2 := by
  have hp : 0 ≤ k*r*a - r' :=
    nonneg_of_mul_nonneg_right ((sq_nonneg m).trans h) hb
  have i : 20 * a^2 * m^2 ≤ price B * (k*r*a - r') := by
    refine (mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ 20 * a^2)).trans ?_
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (scale hb ha hu) hp
  rw [div_mul_eq_mul_div, div_le_iff₀ (sq_pos_of_pos ha), sub_mul, mul_assoc k, pow_two a,
    ← mul_assoc (price B*r/a), div_mul_cancel₀ _ ha.ne']
  rarith [i]

namespace Rate
variable (hd : Rate d C B)
include hd

private lemma lo (hr : 0 ≤ d.h.gap z) : 0 < 1 + 5*B*d.h.gap z := by
  rarith [hd.Bpos * hr]

private lemma hi (hz : z ∈ screen) : 1 + 5*B*d.h.gap z ≤ 1 + 5*B := by
  rarith [hd.Bpos * hd.gap_one hz]

lemma reserve_est (hz : z ∈ screen) (hr : 0 ≤ d.h.gap z) :
    d.h.gap z ≤ reserve d B z ∧ reserve d B z ≤ price B * d.h.gap z := by
  rw [reserve, le_div_iff₀ (hd.lo hr), div_le_iff₀ (hd.lo hr)]
  have hp : 0 ≤ price B := by rarith [price_two hd.Bpos]
  exact ⟨by rarith [(hd.hi hz).trans (high hd.Bpos).2 * hr],
    by rarith [hp * hr * hd.Bpos * hr]⟩

lemma reserve_cd (hz : z ∈ screen) (hr : 0 ≤ d.h.gap z) :
    ContDiffAt ℝ 1 (reserve d B) z :=
  (contDiffAt_const.mul (hd.gap_cd hz)).div
    (contDiffAt_const.add (contDiffAt_const.mul (hd.gap_cd hz))) (hd.lo hr).ne'

lemma reserve_rate (s : Step d z v) (hr : 0 ≤ d.h.gap z) :
    fderiv ℝ (reserve d B) z v ≤
      (κ d (z 0) + 4*C*d.m.env (z 0)) * reserve d B z - 20 * miss d z v^2 := by
  have dy : HasDerivAt (fun r => price B*r/(1+5*B*r)) (price B/(1+5*B*d.h.gap z)^2)
      (d.h.gap z) := by
    apply (((hasDerivAt_id' _).const_mul (price B)).div
      (((hasDerivAt_id' _).const_mul (5*B)).const_add 1) (hd.lo hr).ne').congr_deriv
    rarith
  unfold reserve
  rw [((HasTan.of_diff ((hd.gap_cd s.mem).differentiableAt one_ne_zero)).chain dy).eq]
  refine charge hd.Bpos (hd.lo hr) (hd.hi s.mem)
    ((hd.outer s hr).trans (mul_le_mul_of_nonneg_left ?_ hd.Bpos.le))
  have h := mul_nonneg hd.Cpos.le (hd.env0 (z 0))
  rarith [h * hr, h * hd.Bpos * hr * hr, (hd.κ_bounds (z 0)).1 * hd.Bpos * hr * hr]

end Rate

/-! ### Angle -/

private lemma sep_eq (d : Backdrop) (n : V 3) :
    sep d n = fun z => (ang z - d.D (z 0) n) ⬝ᵥ (ang z - d.D (z 0) n) :=
  funext fun _ => rad_sq _

namespace Setup
variable (hd : Setup d C)
include hd

lemma sep_cd (hz : z ∈ screen) (hn : rad n = 1) : ContDiffAt ℝ 1 (sep d n) z := by
  have ct : ContDiffAt ℝ 1 (fun z => ang z - d.D (z 0) n) z :=
    (contDiffAt_ang (xlt hz)).sub ((hd.cd_D hz.1 hn).comp (f := (· 0)) z (contDiffAt_apply ..))
  rw [sep_eq]
  exact ct.dotProduct ct

lemma sep_rate (s : Step d z v) (hn : rad n = 1) :
    fderiv ℝ (sep d n) z v ≤
      4*C*d.m.env (z 0) * sep d n z + 2 * √(sep d n z) * miss d z v := by
  have tan := (HasTan.of_diff (differentiableAt_ang (xlt s.mem))).sub (s.comp (hd.dD s.mem.1 hn))
  have dt := hd.drift s.mem.1 (rad_ang (xlt s.mem)) (hd.Drad s.mem.1 hn)
  have err := (le_abs_self _).trans (abs_dotProduct_le (ang z - d.D (z 0) n)
    (fderiv ℝ ang z v - d.turns (z 0, ang z)))
  nth_rw 1 [sep_eq]
  rw [(tan.dot tan).eq, dotProduct_comm]
  rw [sep, Real.sqrt_sq (rad_nonneg _), miss]
  rw [dotProduct_sub] at dt err ⊢
  rarith [err, dt]

end Setup
end

/-!
## The red-shift budget

Weight the two accounts relative to the target time. Read backwards,
the angular weight grows very slightly while the radial weight grows
exponentially; the small margin gained in this way pays for the cross
term. Up to a bounded Gronwall factor (from the integrable error)
the budget cannot increase.
-/

section

open Real (exp)

def exterior (d : Backdrop) := screen ∩ {z | 0 ≤ d.h.gap z}

structure Strong (d : Backdrop) (C B L : ℝ) : Prop extends Rate d C B where
  large : B ≤ L
  rich : exp (4*C) * price B ≤ L

private def budget (d : Backdrop) (B : ℝ) (n : V 3) (T : ℝ) (z : V 4) :=
  exp (d.K T - d.K (z 0)) * reserve d B z +
    (2 - exp (d.K (z 0) - d.K T)) * sep d n z

variable {d : Backdrop} {C B L T : ℝ} {z v P Q : V 4} {n : V 3}

private lemma young {p q a m : ℝ} (hq : 0 ≤ q) (he : q*p = 1) (ha : 0 ≤ a) :
    4*√a*m ≤ (1/5)*q*a + 20*p*m^2 := by
  rarith [hq * sq_nonneg (√a - 10*p*m), Real.sq_sqrt ha * q, he * (√a*m), he * (p*m^2)]

private lemma balance {p q y a y' a' k e m : ℝ}
    (hp : 0 ≤ p) (hq : 0 ≤ q) (hu : q ≤ 1) (he : q*p = 1)
    (hk : 1/5 ≤ k) (ha : 0 ≤ a) (hm : 0 ≤ m)
    (dy : y' ≤ (k+e) * y - 20*m^2)
    (da : a' ≤ e*a + 2*√a*m) :
    p * -k * y + p*y' + (-(q*k)*a + (2-q)*a') ≤ e * (p*y + (2-q)*a) := by
  have hw : 0 ≤ 2-q := by rarith [hu]
  rarith [hp * dy, hw * da, young (m := m) hq he ha, hq * hk * ha,
    hq * Real.sqrt_nonneg a * hm]

namespace Strong
variable (hd : Strong d C B L)
include hd

lemma Lpos : 0 < L := hd.Bpos.trans_le hd.large

private lemma cd (hz : z ∈ exterior d) (hn : rad n = 1) (T : ℝ) :
    ContDiffAt ℝ 1 (budget d B n T) z := by
  have h : ContDiffAt ℝ 1 (fun z => d.K (z 0)) z :=
    hd.cd_K.contDiffAt.comp z (contDiffAt_apply ..)
  exact ((contDiffAt_const.sub h).exp.mul (hd.reserve_cd hz.1 hz.2)).add
    ((contDiffAt_const.sub (h.sub contDiffAt_const).exp).mul (hd.sep_cd hz.1 hn))

private lemma de (hz : z ∈ exterior d) (hn : rad n = 1) (ht : z 0 ≤ T) (s : Step d z v) :
    fderiv ℝ (budget d B n T) z v ≤ 4*C*d.m.env (z 0) * budget d B n T z := by
  have dy := HasTan.of_diff (v := v)
    ((hd.reserve_cd hz.1 hz.2).differentiableAt one_ne_zero)
  have da := HasTan.of_diff (v := v)
    ((hd.sep_cd hz.1 hn).differentiableAt one_ne_zero)
  have dk := s.comp (hd.dK _)
  have kt := HasTan.const z v (d.K T)
  have db := (((kt.sub dk).exp.mul dy).add
    (((HasTan.const z v (2:ℝ)).sub (dk.sub kt).exp).mul da)).eq
  unfold budget
  rw [db, zero_sub, sub_zero, zero_sub]
  exact balance (Real.exp_pos _).le (Real.exp_pos _).le
    (Real.exp_le_one_iff.mpr (sub_nonpos.mpr (hd.mono ht)))
    (by rw [← Real.exp_add, sub_add_sub_cancel, sub_self, Real.exp_zero])
    (hd.κ_bounds _).1 (sep_nonneg ..) (miss_nonneg ..)
    (hd.reserve_rate s hz.2) (hd.sep_rate s hn)

private lemma terminal (hz : z ∈ exterior d) :
    d.h.gap z + sep d n z ≤ budget d B n (z 0) z := by
  rw [budget, sub_self, Real.exp_zero]
  rarith [(hd.reserve_est hz.1 hz.2).1]

private lemma initial (hz : z ∈ exterior d) :
    budget d B n T z ≤ price B * (sep d n z + exp (d.K T - d.K (z 0)) * d.h.gap z) := by
  rw [budget]
  rarith [(hd.reserve_est hz.1 hz.2).2 * Real.exp_pos (d.K T - d.K (z 0)),
    price_two hd.Bpos * sep_nonneg d n z, Real.exp_pos (d.K (z 0) - d.K T) * sep_nonneg d n z]

lemma joint (h : d.cyl.lor.Causal (exterior d) P Q) (hn : rad n = 1) :
    d.h.gap Q + sep d n Q ≤
      L * (sep d n P + exp (d.K (Q 0) - d.K (P 0)) * d.h.gap P) := by
  have hp := h.left_mem
  have hq := h.right_mem
  let T := Q 0
  have hc : d.cyl.lor.Causal (exterior d ∩ {z | z 0 ≤ T}) P Q :=
    restrict h (fun _ _ hr => ⟨hr.left_mem, hd.time_le (hr.mono inter_subset_left)⟩)
  have gr := hd.gronwall hc (fun _ hz => hz.1.1) (w := fun t => 4*C * J d t)
    (contDiff_const.mul hd.cd_J) (fun t => (hd.dJ t).const_mul _)
    (fun _ hz => hd.cd hz.1 hn T) (fun _ hz _ s => hd.de hz.1 hn hz.2 s)
  refine (hd.terminal hq).trans (gr.trans
    ((mul_le_mul_of_nonneg_left (hd.initial hp) (Real.exp_pos _).le).trans ?_))
  rw [← mul_assoc]
  refine mul_le_mul_of_nonneg_right ?_ (add_nonneg (sep_nonneg ..)
    (mul_nonneg (Real.exp_pos _).le hp.2))
  refine le_trans (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ?_)
    (zero_le_two.trans (price_two hd.Bpos))) hd.rich
  rarith [hd.Cpos * hd.J0 hp.1.1, hd.Cpos * hd.J1 hq.1.1]

/-- Forget the angular contribution by targeting the generator of P. -/
lemma joint_gap (h : d.cyl.lor.Causal (exterior d) P Q) :
    d.h.gap Q ≤ L * exp (d.K (Q 0) - d.K (P 0)) * d.h.gap P := by
  have hp := h.left_mem.1
  obtain ⟨n, hn, e⟩ := (hd.bij hp.1).surjOn (show ang P ∈ _ from rad_ang (xlt hp))
  have ineq := hd.joint h hn
  have hs : sep d n P = 0 := by rw [sep, e, sub_self, rad_zero]; rarith
  rw [hs] at ineq
  rarith [ineq, sep_nonneg d n Q]

end Strong
end

/-!
## Delay: consequences for causal order

The exterior estimate first applies to paths entirely on one side
of the horizon. Apply it to the final segment after a last crossing to
exclude signals coming out through the horizon. We then integrate the
interior estimate and obtain the stronger conclusion that strictly
interior points can only signal to strictly interior points.
-/

section

open Real (exp)

namespace Strong

variable [Lor.PathTheory]
variable {d : Backdrop} {C B L : ℝ} {P Q : V 4}
variable (hd : Strong d C B L)
include hd

lemma no_exit (h : d.cyl.Causal P Q) (hp : d.h.gap P ≤ 0) : d.h.gap Q ≤ 0 := by
  by_contra! hq
  let V' := interior {z | 0 < d.h.gap z}
  have pos {z} (hz : z ∈ screen) (hz' : 0 < d.h.gap z) : z ∈ V' :=
    mem_interior_iff_mem_nhds.mpr ((hd.gap_cd hz).continuousAt (Ioi_mem_nhds hz'))
  have vin : V' ⊆ {z | 0 < d.h.gap z} := interior_subset
  have vp : P ∉ V' := fun h => hp.not_gt (vin h)
  obtain ⟨R, hR, _, hr⟩ := Lor.Causal.enter h isOpen_interior vp (pos h.right_mem hq)
  have sub : screen ∩ closure V' ⊆ exterior d := by
    rintro z ⟨hz, hz'⟩
    refine ⟨hz, ?_⟩
    change 0 ≤ d.h.gap z
    by_contra! hg
    obtain ⟨y, hy, hy'⟩ := mem_closure_iff_nhds.mp hz' _
      ((hd.gap_cd hz).continuousAt (Iio_mem_nhds hg))
    exact (show d.h.gap y < 0 from hy).asymm (vin hy')
  have gapR : d.h.gap R ≤ 0 := le_of_not_gt fun hg =>
    hR.2 (isOpen_interior.subset_interior_iff.mpr Subset.rfl (pos hr.left_mem.1 hg))
  exact hq.not_ge ((hd.joint_gap (hr.mono sub)).trans
    (mul_nonpos_of_nonneg_of_nonpos (mul_nonneg hd.Lpos.le (Real.exp_pos _).le) gapR))

lemma inside (h : d.cyl.Causal P Q) (hp : d.h.gap P ≤ 0) :
    d.h.gap Q ≤ exp ((Q 0 - P 0) / L) * d.h.gap P := by
  have hc : d.cyl.lor.Causal (screen ∩ {z | d.h.gap z ≤ 0}) P Q :=
    restrict h (fun _ hz _ => ⟨hz.right_mem, hd.no_exit hz hp⟩)
  rw [sub_div]
  refine hd.gronwall hc inter_subset_left (w := fun t => t / L)
    (contDiff_id.div_const L) (fun t => (hasDerivAt_id' t).div_const L)
    (fun _ hz => hd.gap_cd hz.1) ?_
  intro z hz v s
  refine (hd.inner s hz.2).trans ?_
  rw [div_mul_eq_mul_div, one_mul, div_le_div_iff₀ hd.Bpos hd.Lpos]
  exact mul_le_mul_of_nonpos_left hd.large hz.2

private lemma nonneg (h : d.cyl.Causal P Q) (hq : 0 ≤ d.h.gap Q) :
    0 ≤ d.h.gap P := by
  by_contra! hp
  exact hq.not_gt ((hd.inside h hp.le).trans_lt
    (mul_neg_of_pos_of_neg (Real.exp_pos _) hp))

private lemma restrict_ext (h : d.cyl.Causal P Q) (hq : 0 ≤ d.h.gap Q) :
    d.cyl.lor.Causal (exterior d) P Q :=
  restrict h (fun _ _ hz => ⟨hz.left_mem, hd.nonneg hz hq⟩)

lemma outside (h : d.cyl.Causal P Q) (hp : 0 ≤ d.h.gap P) :
    d.h.gap Q ≤ L * exp (d.K (Q 0) - d.K (P 0)) * d.h.gap P := by
  rcases le_total 0 (d.h.gap Q) with hq|hq
  · exact hd.joint_gap (hd.restrict_ext h hq)
  · exact hq.trans (mul_nonneg (mul_nonneg hd.Lpos.le (Real.exp_pos _).le) hp)

lemma angular {n} (h : d.cyl.Causal P Q) (hq : 0 ≤ d.h.gap Q) (hn : rad n = 1) :
    sep d n Q ≤ L * (sep d n P + exp (d.K (Q 0) - d.K (P 0)) * d.h.gap P) :=
  (le_add_of_nonneg_left hq).trans (hd.joint (hd.restrict_ext h hq) hn)

lemma causal_generator {n m : V 3} {s t : ℝ} (hn : rad n = 1) (hm : rad m = 1) (hs : 0 ≤ s) :
    d.cyl.Causal (d.generator n s) (d.generator m t) ↔ n = m ∧ s ≤ t := by
  constructor
  · intro h
    have st : s ≤ t := hd.time_le h
    have ht := hs.trans st
    have e := hd.angular h (hd.generator_gap ht hm).ge hn
    rw [sep, sep, hd.generator_ang ht hm, hd.generator_ang hs hn, hd.generator_gap hs hn,
      generator_time, generator_time, sub_self, rad_zero] at e
    refine ⟨((hd.bij ht).injOn hm hn ?_).symm, st⟩
    by_contra hne
    rarith [e, sq_pos_of_pos (rad_pos_iff.mpr (sub_ne_zero.mpr hne))]
  · rintro ⟨rfl, hst⟩
    exact (hd.causalOn hn).causal_of_le (fun _ hu => hd.generator_mem hu hn)
      hst (fun _ hu => hs.trans hu.1)

/-- A chronological endpoint could be deformed to strictly larger gap. -/
lemma strict [Cyl.API] (h : d.cyl.Chron P Q) (hp : d.h.gap P ≤ 0) :
    d.h.gap Q < 0 := by
  by_contra! hq
  have hz : Q ∈ screen := h.right_mem
  have hl := xlt hz
  have hn := rad_ang hl
  have hx : 0 < x Q := tube_pos (hd.tube hz
    ((hd.no_exit (hd.stage.causal_of_chron h) hp).trans (by rarith)))
  let f (r : ℝ) := polar (Q 0) r (ang Q)
  have tf : Tendsto f (𝓝[<] x Q) (𝓝 Q) := by
    have cf : Continuous f := continuous_const.tx
      ((continuous_const.sub continuous_id').smul continuous_const)
    have t := cf.tendsto (x Q)
    rw [show f (x Q) = Q from polar_repr Q] at t
    exact t.mono_left nhdsWithin_le_nhds
  have td : Tendsto (fun r => (P, f r)) (𝓝[<] x Q) (𝓝[d.cyl.dom ×ˢ d.cyl.dom] (P, Q)) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨tendsto_const_nhds.prodMk_nhds tf, ?_⟩
    filter_upwards [Ioo_mem_nhdsLT hx] with r hr
    refine ⟨h.left_mem, hz.1, ?_⟩
    change x (polar _ r _) ∈ _
    rw [x_polar _ (hr.2.trans hl) hn]
    exact ⟨hr.1.le, hr.2.le.trans hz.2.2⟩
  obtain ⟨r, hpr, hr⟩ :=
    ((td.eventually (hd.stage.chron_open h)).and (eventually_mem_nhdsWithin)).exists
  change r < x Q at hr
  have nonpos : d.h.gap (polar (Q 0) r (ang Q)) ≤ 0 :=
    hd.no_exit (hd.stage.causal_of_chron hpr) hp
  rw [Height.gap_polar _ _ (hr.trans hl) hn] at nonpos
  rw [Height.gap] at hq
  rarith [hr, hq, nonpos]

end Strong
end

end
end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Backdrop.Delay
