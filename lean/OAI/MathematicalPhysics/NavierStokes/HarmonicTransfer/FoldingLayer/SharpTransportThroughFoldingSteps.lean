module

import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.FoldingLayer.Orbit
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.FoldingLayer.Coarse
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.FoldingLayer.PrimStatement

/-!
# Sharp transport through the folding steps (Paper II A5)

* `Orbit.Start.Carries`: one-step scalar recurrence with coefficients controlled
  in a conormal alphabet through order n.
* `Orbit.Start.induct`: sharp bound for its solutions through order n,
  using one less order on slope.
* Thus bounds for `Orbit.slope` itself by bootstrap; next vertical derivative
  of slope; and forward transport of any scalar.
* Finish tubes, including mass estimate via vertical primitive.

-/

open OAI.Analysis.AsymptoticField.AnalyticDisc OAI.Analysis.AsymptoticField.ConormalBounds
open scoped OAI.Analysis.AsymptoticField.StandardScale OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

noncomputable section
namespace HarmonicTransfer.FoldingLayer
open Analysis.AsymptoticField Meridian Long Set
variable [Scale]

open scoped FastCol
open Filter Function
open Route (src dst)

variable {r : Route} {P i j : 𝓡}

namespace Orbit

/-- An orbit and initial slope. -/
structure Start (r : Route) (P : 𝓡) extends Orbit r where
  b0 : Lab → 𝓡
  frame0 : Frame b0 (r.rate P 0)

namespace Start

variable (o : Start r P)

abbrev b := o.slope o.b0

abbrev alphabet (i) := alf (o.b i) (r.rate P i)

abbrev field (d : Ray) (i) := d.field (o.b i) (r.rate P i)

theorem b_joint : Joint r.nodes o.b := o.slope_joint o.frame0.con.reg

include o in
theorem large (hi : i ∈ r.nodes) : 1 ≤ ‖r.rate P i‖ := by
  have init := o.frame0.large
  rw [(o.route.node o.route.zero_node).norm_rate, o.route.q_zero, norm_one, one_mul] at init
  rw [(o.route.node hi).norm_rate]
  exact one_le_mul_of_one_le_of_one_le (o.route.node hi).norm_q_lb init

theorem field_joint (d : Ray) : Joint r.nodes (o.field d) := by
  cases d
  · exact o.b_joint.leaf
  · exact RegularOn.const _
  · exact (((Suspension.discrete (o.route.ni_rate P)).inv
      (fun _ h => norm_pos_iff.mp (zero_lt_one.trans_le (o.large h)))).comp
        RegularOn.id.fst (fun _ h => h.1)).smul (RegularOn.const _)

theorem recurrence (hi : i ∈ r.steps) (x) :
    o.b (i + 1) (r.fwd i x) = r.shrink i x * o.b i x + r.shear i x :=
  (o.route.step hi).slope _ (o.push hi _ x)

section Recurrence

abbrev Bound (n : ℕ) (i : 𝓡) (f : Lab → 𝓡) (A : ℝ) :=
  ∀ x, CoLe n (o.alphabet i) f x A

/-- One-step scalar recurrence. -/
def Carries (n : ℕ) (i : 𝓡) (f g : Lab → 𝓡) (A : ℝ) : Prop :=
  ∃ a e, (∀ x, g (r.fwd i x) = a x * f x + e x) ∧ (∀ x, |a x| ≤ 1) ∧
    o.Bound n i a 1 ∧ o.Bound n i e A

def Ready (n : ℕ) : Prop :=
  ∀ m < n, ∀ j ∈ r.nodes, o.Bound m j (o.b j) 1

variable {n : ℕ} {A : ℝ}

theorem bound_jet (h : o.Ready n) (hi : i ∈ r.nodes) {x f}
    (hf : JetBound {d | ‖d‖ ≤ 1} f x A) :
    CoLe n (o.alphabet i) (f : Lab → 𝓡) x A := by
  cases n with
  | zero => exact coLe_step hf.reg (CJet.coAt hf).le (by simp)
  | succ m =>
    exact coLe_of_cjet hf (fun _ => coLe_field (h m (Nat.lt_succ_self _) _ hi _) (o.large hi))

theorem Carries.pred {o : Start r P} {f g} (h : o.Carries (n + 1) i f g A) :
    o.Carries n i f g A := by
  obtain ⟨a, e, hfg, h₁, h₂, h₃⟩ := h
  exact ⟨a, e, hfg, h₁, fun _ => (h₂ _).pred, fun _ => (h₃ _).pred⟩

theorem carry_derivative (hi : i ∈ r.steps)
    {f g a e m : Lab → 𝓡} {w w' : Lab → Lab}
    (step : ∀ x, g (r.fwd i x) = a x * f x + e x)
    (push : ∀ x, cv w (r.fwd i) x = m x • w' (r.fwd i x))
    (hf : o.Bound n i f A) (hg : Regular g)
    (ha : o.Bound n i a 1) (da : o.Bound n i (cv w a) 1)
    (de : o.Bound n i (cv w e) A)
    (hm : o.Bound n i m 1) (unit : ∀ x, ‖m x‖ = 1) (small : ∀ x, |a x| ≤ m x) :
    o.Carries n i (cv w f) (cv w' g) A := by
  have nz x : m x ≠ 0 := norm_pos_iff.mp (zero_lt_one.trans_eq (unit x).symm)
  have inv x := (hm x).inv (nz x) (unit x).ge
  refine ⟨fun x => (m x)⁻¹ * a x, fun x => (m x)⁻¹ * (cv w a x * f x + cv w e x),
    fun x => ?_, fun x => ?_, fun x => ?_, fun x => ?_⟩
  · have eq : e = fun x => g (r.fwd i x) - a x * f x := by funext; rw [step, add_sub_cancel_left]
    have rr := (o.route.step hi).regular_fwd
    have ra := (ha x).reg
    have rf := (hf x).reg
    have rg := (hg.after rr).cdr uniqueDiffOn_univ (x := x) trivial
    rw [mul_assoc, ← mul_add, eq_inv_mul_iff_mul_eq₀ (nz x),
      ← smul_eq_mul, ← cv_after hg rr (push x), eq]
    simp only [cv, ← dirDerivWithin_univ, rg.dirDerivWithin_sub
      (ra.mul rf).cdr, ra.cdr.dirDerivWithin_mul rf.cdr]
    abel
  · rw [abs_mul, abs_inv, inv_mul_le_iff₀ (abs_pos.mpr (nz x)), mul_one]
    exact (small x).trans (le_abs_self _)
  · simpa using (inv x).mul (ha x)
  · simpa using (inv x).mul (((da x).mul (hf x)).add (de x))

theorem carries_cv (hi : i ∈ r.steps) (h : o.Ready n) (d : Ray) {f g}
    (hf : o.Bound n i f A) (hg : Regular g)
    (hc : o.Carries (n + 1) i f g A) :
    o.Carries n i (cv (o.field d i) f) (cv (o.field d (i + 1)) g) A := by
  obtain ⟨a, e, hfg, h₁, h₂, h₃⟩ := hc
  have leg := o.route.step hi
  exact o.carry_derivative hi hfg
    (fun x => leg.forward (o.route.rate_step P hi) d x (o.push hi _ x)) hf hg
    (fun x => (h₂ x).pred) (fun x => (h₂ x).cv d.mem) (fun x => (h₃ x).cv d.mem)
    (fun x => o.bound_jet h (src hi) (leg.jet_factor d x)) (leg.norm_factor d)
    (fun x => (h₁ x).trans (leg.expanding d x))

/-- Propagation to every later index once slope is bounded through order n-1. -/
theorem induct (h : o.Ready n) (hi : i ∈ r.nodes)
    {f} (hf : Joint r.nodes f) (hy : o.Bound n i (f i) A)
    (hc : ∀ k ∈ r.steps, i ≤ k → o.Carries n k (f k) (f (k + 1)) A)
    (hj : j ∈ r.nodes) (hij : i ≤ j) :
    o.Bound n j (f j) A := by
  induction n generalizing f j with
  | zero =>
    intro x
    refine coLe_step ((hf.slice hj).regAt univ_mem) ?_ (by simp)
    rw [← o.self hj x]
    refine o.route.dspan.propagate (hf.along (o.track hj x)) hi hj hij (hy _).le ?_
    intro k hk ik
    obtain ⟨a, e, hstep, h₁, -, h₃⟩ := hc _ hk ik
    refine ⟨_, (h₃ (o.pull k j x)).le, ?_⟩
    rw [o.from_fwd hk hj, hstep, add_sub_cancel_right, cmag_real, cmag_real, abs_mul]
    exact mul_le_of_le_one_left (abs_nonneg _) (h₁ _)
  | succ n ih =>
    have h' : o.Ready n := fun _ hm => h _ (Nat.lt_succ_of_lt hm)
    have less {k} := ih (j := k) h' hf (fun x => (hy x).pred)
      (fun k hk hik => (hc k hk hik).pred)
    intro x
    have low := less hj hij x
    refine coLe_step low.reg low.le ?_
    rintro m hm w hw
    cases Nat.succ.inj hm
    obtain ⟨d, rfl⟩ := alf_cases hw
    exact ih h' (hf.cv (o.field_joint d)) (fun y => (hy y).cv d.mem)
      (fun k hk hik => o.carries_cv hk h' d (less (src hk) hik)
        (hf.slice (dst hk)) (hc k hk hik)) hj hij x

theorem bound_b (n) (hi : i ∈ r.nodes) : o.Bound n i (o.b i) 1 := by
  induction n using Nat.strong_induction_on generalizing i with
  | h n ih =>
    have h : o.Ready n := fun m hm _ => ih m hm
    refine o.induct h o.route.zero_node o.b_joint ?_ ?_ hi hi.2.1
    · unfold Bound alphabet b
      rw [o.slope_zero]
      exact fun x => (o.frame0.con.co x).coLe _
    · intro k hk _
      have leg := o.route.step hk
      refine ⟨_, _, o.recurrence hk, ?_,
        fun x => o.bound_jet h (src hk) (leg.jet_shrink x),
        fun x => o.bound_jet h (src hk) (leg.jet_shear x)⟩
      intro x
      rw [abs_of_pos (leg.shrink_pos x)]
      exact (leg.shrink_bound x).trans (by norm_num)

theorem ready (n) : o.Ready n := fun m _ _ => o.bound_b m

omit o in
theorem vv_jet {f : Lab → 𝓡} {x}
    (hf : JetBound {d | ‖d‖ ≤ 1} f x A) :
    JetBound {d | ‖d‖ ≤ 1} (vv f) x A := by
  simpa only [dirDerivWithin_cv] using hf.cd (norm_asymptoticUnitVec_le 2)

theorem carries_vv (hi : i ∈ r.steps) :
    o.Carries n i (vv (o.b i)) (vv (o.b (i + 1))) 1 := by
  have leg := o.route.step hi
  refine o.carry_derivative hi (o.recurrence hi) leg.vertical (o.bound_b n (src hi))
    (o.b_joint.slice (dst hi))
    (fun x => o.bound_jet (o.ready _) (src hi) (leg.jet_shrink x))
    (fun x => o.bound_jet (o.ready _) (src hi) (vv_jet (leg.jet_shrink x)))
    (fun x => o.bound_jet (o.ready _) (src hi) (vv_jet (leg.jet_shear x)))
    (fun x => o.bound_jet (o.ready _) (src hi) ?_) ?_ ?_
  · simpa [div_eq_mul_inv, leg.norm_B] using (leg.jet_jac x).mul (JetBound.const (r.B i)⁻¹)
  · intro x
    rw [norm_div, leg.norm_jac, leg.norm_B, div_one]
  · intro x
    rw [abs_of_pos (leg.shrink_pos x)]
    exact div_le_div_of_nonneg_left (leg.jac_pos x).le leg.B_pos
      (le_self_pow₀ leg.B_lb' (by decide))

theorem frame (hi : i ∈ r.nodes) : Frame (o.b i) (r.rate P i) := by
  have hc : Con (o.b i) (r.rate P i) (o.b i) 1 :=
    ⟨o.b_joint.slice hi, o.slope_period hi o.frame0.con.per,
      fun x => coAt_iff_coLe.mpr fun n => o.bound_b n hi x⟩
  refine ⟨o.large hi, o.slope_axis hi o.frame0.axis,
    o.slope_blink hi o.frame0.even, hc,
    regular_vv hc.reg, hc.per.vv, fun x => coAt_iff_coLe.mpr fun n => ?_⟩
  refine o.induct (o.ready n) o.route.zero_node (o.b_joint.cv (RegularOn.const (asymptoticUnitVec 2)))
    ?_ (fun _ hk _ => o.carries_vv hk) hi hi.2.1 x
  unfold Bound alphabet b
  rw [o.slope_zero]
  exact fun y => (o.frame0.con_vv.co y).coLe _

theorem transport (hi : i ∈ r.nodes) (hj : j ∈ r.nodes) (hij : i ≤ j)
    {f : Lab → 𝓡} (hf : Con (o.b i) (r.rate P i) f A) :
    Con (o.b j) (r.rate P j) (fun x => f (o.pull i j x)) A := by
  have joint : Joint r.nodes (fun k x => f (o.pull i k x)) := hf.reg.after (o.pull_to hi)
  refine ⟨joint.slice hj, fun _ _ h => hf.per.sub (o.pull_period hi hj _ h),
    fun x => coAt_iff_coLe.mpr fun n => o.induct (o.ready n) hi joint ?_ ?_ hj hij x⟩
  · simp only [o.self hi]
    exact fun y => (hf.co y).coLe _
  · intro k hk _
    exact ⟨fun _ => 1, fun _ => 0, by simp [o.to_fwd hi hk], by simp,
      fun _ => (coAt_const norm_one.le).coLe _,
      fun _ => (coAt_const (norm_zero.trans_le hf.nonneg)).coLe _⟩

-- Squared excess above slope threshold, to be weighted by excursion q.
private def excess {K : Type} [Field K] [LinearOrder K] (x : K) : K :=
  max 0 (20 * |x| - 1)

omit [Scale] in
private theorem excess_step {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    {s e B : K} (hs : 0 < s) (hs' : s ≤ 1 / 10) (he : |e| ≤ 1 / 100)
    (hB : 0 < B) (cut : s ^ 2 * B ≤ 1) (x) :
    excess (s * x + e) ^ 2 * B ≤ excess x ^ 2 := by
  have h : excess (s * x + e) ≤ s * excess x := by
    have t := abs_add_le (s * x) e
    rw [abs_mul, abs_of_pos hs] at t
    exact max_le (mul_nonneg hs.le (le_max_left ..))
      (le_trans (by linarith) (mul_le_mul_of_nonneg_left (le_max_right ..) hs.le))
  refine (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (le_max_left ..) h _) hB.le).trans ?_
  rw [mul_pow, mul_right_comm]
  exact mul_le_of_le_one_left (sq_nonneg _) cut

/-- Terminal tangential slope is genuinely small, not just subpower. -/
theorem small (hq : 1 < ‖r.q r.N‖) (x) : |o.b r.N x| ≤ 0.1 := by
  have hn := o.route.N_node
  let g i := o.b i (o.pull i r.N x)
  suffices |g r.N| ≤ 0.1 by simpa [g, o.self hn]
  have ne : NearlyInternalOn (fun i => excess (g i)) r.nodes :=
    (NearlyInternalOn.const _).max (((NearlyInternalOn.const _).mul
      (o.b_joint.along (o.track hn x)).abs).sub (NearlyInternalOn.const _))
  have dec := NearlyInternalOn.irange_ge ((ne.pow 2).mul o.route.q_ni) o.route.zero_node hn hn.2.1
    fun k hk _ => by
      have l := o.route.step hk
      dsimp only [g]
      rw [o.route.link hk, mul_comm (r.q k), ← mul_assoc,
        o.from_fwd hk hn, o.recurrence hk]
      exact mul_le_mul_of_nonneg_right (excess_step (l.shrink_pos _) (l.shrink_bound _)
        (l.shear_bound _) l.B_pos (l.shrink_drive _) _) (o.route.node (src hk)).q_pos.le
  rw [o.route.q_zero, mul_one] at dec
  by_contra! hx
  have one : 1 ≤ excess (g r.N) := le_max_of_le_right (by linarith only [hx])
  have p := (o.route.node hn).q_pos.le
  refine hq.not_ge ((norm_mono p ((le_mul_of_one_le_left p (one_le_pow₀ one)).trans dec)).trans ?_)
  rw [norm_pow]
  have h : excess (g 0) ≤ 20 * |g 0| := max_le (by positivity) (sub_le_self _ zero_le_one)
  refine pow_le_one₀ (norm_nonneg _) ((norm_mono (le_max_left ..) h).trans ?_)
  simpa [norm_mul, norm_abs_eq_norm] using (show ‖g 0‖ ≤ 1 from
    (o.frame o.route.zero_node).con.le _)

end Recurrence

section L2

theorem volume_step (hi : i ∈ r.steps)
    {g : Lab → 𝓡} {A} (hg : Con (o.b (i + 1)) (r.rate P (i + 1)) g A)
    (h : ∀ x, 0 ≤ g x) :
    torus.intR g ≤ r.B i ^ 2 * torus.intR (fun x => g (r.fwd i x)) := by
  -- Change of variables via vertical primitive, just for this inequality.
  let w x := prim g (r.fwd i x)
  have spec := Coarse.spec (hg.coarse (o.frame (dst hi)))
  have leg := o.route.step hi
  have reg : Regular w := spec.reg.after leg.regular_fwd
  have per : Per w := by
    unfold w
    rw [← o.next hi]
    exact fun _ _ h => spec.per.sub (o.pull_period (dst hi) (src hi) _ h)
  have zero : torus.intR (vv w) = 0 := torus_cv reg per _
  have eq x : r.B i * vv w x =
      r.jacLab i x * g (r.fwd i x) - r.jacLab i x * bar g x := by
    unfold w
    rw [leg.vv_comp spec.reg, spec.vv_eq, ← mul_assoc,
      mul_div_cancel₀ _ leg.B_pos.ne', mul_sub]
    rfl
  have bd x : r.B i * vv w x + r.c i * bar g x ≤
      (r.c i * r.B i ^ 2) * g (r.fwd i x) := by
    rw [eq]
    have hbar : 0 ≤ bar g x := av_nonneg hg.reg.ni h _
    refine (add_le_add (sub_le_sub
      (mul_le_mul_of_nonneg_right (leg.jac_ub x) (h _))
      (mul_le_mul_of_nonneg_right (leg.jac_lb x) hbar)) le_rfl).trans ?_
    rw [sub_add_cancel]
  have a := torus.mono
    (((NearlyInternalOn.const _).mul (regular_vv reg).ni).add
      ((NearlyInternalOn.const _).mul (ni_bar hg.reg.ni)))
    ((NearlyInternalOn.const _).mul (hg.reg.ni.after leg.regular_fwd.ni))
    (fun x _ => bd x)
  rwa [torus.intR_add, torus.intR_const_mul, torus.intR_const_mul, torus.intR_const_mul,
    zero, mul_zero, zero_add, torus_bar, mul_assoc, mul_le_mul_iff_right₀ leg.c_pos] at a

theorem volume_transport (hi : i ∈ r.nodes) (hj : j ∈ r.nodes) (hij : i ≤ j)
    {f : Lab → 𝓡} {A} (hf : Con (o.b i) (r.rate P i) f A) (h : ∀ x, 0 ≤ f x) :
    torus.intR (fun x => f (o.pull i j x)) ≤
      (r.q j / r.q i) ^ 2 * torus.intR f := by
  let g k x := f (o.pull i k x)
  have ni : NearlyInternalOn (fun k => torus.intR (g k) / r.q k ^ 2) r.nodes :=
    (torus.niOn (hf.reg.ni.after (o.pull_to hi).ni)).div (o.route.q_ni.pow 2)
      (fun _ hk => pow_ne_zero _ (o.route.node hk).q_ne)
  have eq : g i = f := funext fun x => congrArg f (o.self hi x)
  rw [div_pow, div_mul_eq_mul_div, mul_div_assoc, ← div_le_iff₀'
    (pow_pos (o.route.node hj).q_pos _)]
  refine (le_trans ?_ (show torus.intR (g i) / _ ≤ _ from by rw [eq]))
  refine NearlyInternalOn.irange_ge ni hi hj hij ?_
  intro k hk ik
  have step := o.volume_step hk (o.transport hi (dst hk)
    (ik.trans (le_add_of_nonneg_right zero_le_one)) hf) (fun _ => h _)
  simp only [o.to_fwd hi hk] at step
  rw [o.route.link hk, mul_comm, mul_pow, div_mul_eq_div_div]
  exact div_le_div_of_nonneg_right
    ((div_le_iff₀' (pow_pos (o.route.step hk).B_pos _)).mpr step) (sq_nonneg _)

theorem mass_transport (hi : i ∈ r.nodes) (hj : j ∈ r.nodes) (hij : i ≤ j)
    {f : Lab → 𝓡} {A} (hf : Con (o.b i) (r.rate P i) f A) :
    mass (fun x => f (o.pull i j x)) ≤ (‖r.q j‖ / ‖r.q i‖) * mass f := by
  have ni := hf.reg.ni.after (o.pull_regular hi hj).ni
  refine le_of_sq_le_sq ?_ (mul_nonneg (by positivity) (mass_nonneg _))
  rw [mass_sq, mul_pow, mass_sq, ← norm_div, ← norm_pow, ← norm_mul]
  refine norm_mono (torus.intR_nonneg (ni.pow 2) (fun _ _ => sq_nonneg _))
    (o.volume_transport hi hj hij (A := A * A) (f := fun x => f x ^ 2) ?_ (fun _ => sq_nonneg _))
  simpa only [sq] using hf.mul hf

end L2

/-- Exact vertical scaling at clear points. -/
theorem vertical_clear (hi : i ∈ r.nodes) (hj : j ∈ r.nodes) (hij : i ≤ j)
    {x} (hx : 2 ≤ r.level i (o.pull i j x)) :
    vv (o.pull i j) x = (r.rate P j / r.rate P i) • asymptoticUnitVec 2 := by
  let y k := o.pull k j x
  let a k := (r.rate P k)⁻¹ • vv (o.pull i k) (y k)
  have ne {k} (hk : k ∈ r.nodes) : r.rate P k ≠ 0 := (o.frame hk).ne
  have ni : NearlyInternalOn a r.nodes :=
    ((o.route.ni_rate P).inv (fun _ hk => ne hk)).smul
      (((o.pull_to hi).cv (RegularOn.const (asymptoticUnitVec 2))).along (o.track hj x))
  have eq := NearlyInternalOn.irange_eq ni hi hj hij fun k hk ik => by
    have leg := o.route.step hk
    have clr : 2 ≤ r.level k (y k) :=
      o.clear hi (src hk) ik (by norm_num) (by
        dsimp only [y]
        rwa [o.comp hi (src hk) hj])
    have vv' : fderiv 𝓡 (r.fwd k) (y k) (asymptoticUnitVec 2) =
        (r.c k / r.B k) • asymptoticUnitVec 2 :=
      leg.jac_clear (o.route.node (src hk)) (one_le_two.trans clr) ▸ leg.vertical _
    have d := o.d_comp hi (dst hk) (src hk) (y k) (asymptoticUnitVec 2)
    have yt : y (k + 1) = r.fwd k (y k) := o.from_fwd hk hj _
    rw [o.next hk, vv', map_smul, ← yt] at d
    unfold a vv cv
    rw [← d, smul_smul, o.route.rate_step P hk]
    congr 1
    rw [inv_div]
    ring
  unfold a y at eq
  rw [o.self hj, show o.pull i i = id from funext (o.self hi),
    show vv (id : Lab → Lab) = fun _ => asymptoticUnitVec 2 from by funext; simp [vv, cv]] at eq
  rw [← smul_inv_smul₀ (ne hj) (vv _ x), eq, smul_smul, div_eq_mul_inv]

def tube : Tube r P := ⟨o.b, o.pull⟩

theorem good : (o.tube).Good where
  route := o.route
  b_ni := o.b_joint.ni
  pull_ni := o.reg.ni
  frame := o.frame
  push hi := o.push hi o.b0
  self := o.self
  comp := o.comp
  pull_succ := o.next
  small := o.small
  reg := o.pull_regular
  neg := o.neg
  theta := o.theta
  periodic := o.pull_period
  clear := o.clear
  con hi hj hij _ _ hf := o.transport hi hj hij hf
  mass_le := o.mass_transport
  vertical := o.vertical
  vertical_clear := o.vertical_clear

end Start
end Orbit

public theorem Route.Good.exists_tube (hr : r.Good) {b} (hb : Frame b (r.rate P 0)) :
    ∃ t : Tube r P, t.Good ∧ t.b 0 = b := by
  obtain ⟨o⟩ := hr.orbit
  let s : Orbit.Start r P := ⟨o, b, hb⟩
  exact ⟨s.tube, s.good, o.slope_zero b⟩

end HarmonicTransfer.FoldingLayer

end

end OAI.MathematicalPhysics.NavierStokes
